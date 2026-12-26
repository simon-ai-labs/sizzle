namespace Selvage.Frontend.Binding
{
    /// <summary>
    /// Translates <c>Spec.Invariant</c> and <c>Spec.Decreases</c>. In addition to what a postcondition may name there are the local variables. A
    /// parameter that the method assigns is read as it is at the loop; what was passed is <c>Spec.Old</c> of it.
    /// </summary>
    internal sealed class LoopTranslator : ObjectTranslator
    {
        private readonly HashSet<ISymbol> _assigned;
        private readonly List<ISymbol> _locals = new List<ISymbol>();

        private LoopTranslator(IrTarget target, IMethodSymbol method, HashSet<ISymbol> assigned, System.Action<Diagnostic> report)
            : base(method.Name, target, method, report)
        {
            _assigned = assigned;
        }

        /// <summary>True for a call whose place is a loop.</summary>
        [Verify]
        public static bool IsLoopClause(string name)
        {
            Spec.Ensures((bool r) => !r == (name != "Invariant" && name != "Decreases"));

            return name == "Invariant" || name == "Decreases";
        }

        /// <summary>
        /// The clauses of every loop of the method in the order of the source text, none if no loop has one, and <c>null</c> after a diagnostic.
        /// </summary>
        public static IReadOnlyList<IrLoop>? Read(SemanticModel model, SyntaxNode syntax, IMethodSymbol method, IReadOnlyList<InvocationExpressionSyntax> calls, System.Action<Diagnostic> report)
        {
            if (calls.Count == 0)
            {
                return new IrLoop[0];
            }

            var loops = syntax.DescendantNodes(n => !(n is AnonymousFunctionExpressionSyntax || n is LocalFunctionStatementSyntax))
                .OfType<StatementSyntax>().Where(s => s is ForStatementSyntax || s is WhileStatementSyntax || s is DoStatementSyntax || s is CommonForEachStatementSyntax).ToList();
            var clauses = loops.ToDictionary(l => l, l => Leading(l).Where(calls.Contains).ToList());
            var complete = true;
            string Name(InvocationExpressionSyntax call) => AttributeContracts.CalledName(model, call);
            void Refuse(Location at, string why)
            {
                report(Diagnostic.Create(SelDiagnostics.IncompleteRule, at, method.Name, why));
                complete = false;
            }

            foreach (var call in calls.Except(clauses.Values.SelectMany(c => c)))
            {
                report(Diagnostic.Create(SelDiagnostics.MisplacedClause, call.GetLocation(), method.Name, Name(call), "the body of a for, while or do loop of the method itself"));
                complete = false;
            }

            foreach (var loop in loops)
            {
                if (loop.Ancestors().OfType<StatementSyntax>().Any(loops.Contains))
                {
                    Refuse(loop.GetFirstToken().GetLocation(), "a loop inside another one is not covered; Spec.Invariant and Spec.Decreases work for loops that follow each other");
                }
                else if (clauses[loop].Count(c => Name(c) == "Decreases") != 1)
                {
                    Refuse(loop.GetFirstToken().GetLocation(), "every loop of the method needs exactly one Spec.Decreases at the start of its body");
                }
            }

            foreach (var call in calls.Where(c => !(c.ArgumentList.Arguments[0].Expression is ParenthesizedLambdaExpressionSyntax { Body: ExpressionSyntax _ })))
            {
                Refuse(call.GetLocation(), "Spec." + Name(call) + " expects a lambda of the form () => " + (Name(call) == "Decreases" ? "number" : "condition"));
            }

            if (!complete || ContractBinder.TargetOf(method) is not { } target)
            {
                return null;
            }

            var assigned = new HashSet<ISymbol>(model.GetOperation(syntax)!.Descendants().SelectMany(PathTranslator.Assigned).OfType<IParameterSymbol>(), SymbolEqualityComparer.Default);
            var read = new List<IrLoop>();
            foreach (var loop in loops)
            {
                var translator = new LoopTranslator(target, method, assigned, report);
                IrExpr? invariant = IrExpr.Bool(true), measure = null;
                foreach (var call in clauses[loop])
                {
                    var value = translator.TranslateLoopClause((IInvocationOperation)model.GetOperation(call)!);
                    if (value is null)
                    {
                        complete = false;
                    }
                    else if (Name(call) == "Decreases")
                    {
                        measure = value;
                    }
                    else
                    {
                        invariant = invariant!.Kind == IrKind.Const ? value : IrExpr.Binary(IrOp.And, IrType.Bool, false, invariant, value);
                    }
                }

                if (complete)
                {
                    read.Add(new IrLoop(translator.Observations, translator._locals.Select(l => l.Name).ToList(), invariant!, measure!));
                }
            }

            return complete ? read : null;
        }

        /// <summary>The calls that are the first statements of the body.</summary>
        private static IEnumerable<InvocationExpressionSyntax> Leading(StatementSyntax loop)
        {
            var body = loop is ForStatementSyntax f ? f.Statement : loop is WhileStatementSyntax w ? w.Statement : loop is DoStatementSyntax d ? d.Statement : null;
            return (body as BlockSyntax)?.Statements.TakeWhile(s => s is ExpressionStatementSyntax { Expression: InvocationExpressionSyntax _ })
                .Select(s => (InvocationExpressionSyntax)((ExpressionStatementSyntax)s).Expression) ?? Enumerable.Empty<InvocationExpressionSyntax>();
        }

        protected override IrExpr? Translate(IOperation op)
        {
            var root = op is ILocalReferenceOperation { ConstantValue: { HasValue: false } } local ? IrLoop.Local + Index(local.Local) : Changed(op) is { } parameter ? IrLoop.Current + Argument(parameter) : -1;
            if (root < 0)
            {
                return base.Translate(op);
            }

            if (ContractBinder.MapType(op.Type) is { } type)
            {
                return Observe(IrObservation.Value(new IrPlace(root, new IrField[0], true), type));
            }

            Unsupported(op.Syntax, Describe(op));
            return null;
        }

        protected override IrPlace? PlaceOf(IOperation op)
        {
            if (Changed(op) is null)
            {
                return base.PlaceOf(op);
            }

            Unsupported(op.Syntax, Describe(op));
            return null;
        }

        private IParameterSymbol? Changed(IOperation op) => op is IParameterReferenceOperation { Parameter: var p } && !ReadsOld && _assigned.Contains(p) ? p : null;

        private int Index(ISymbol local)
        {
            var known = _locals.FindIndex(l => SymbolEqualityComparer.Default.Equals(l, local));
            if (known < 0)
            {
                known = _locals.Count;
                _locals.Add(local);
            }

            return known;
        }
    }
}

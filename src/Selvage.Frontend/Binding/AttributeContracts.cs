namespace Selvage.Frontend.Binding
{
    /// <summary>A domain case from <c>[Example]</c>.</summary>
    public sealed class DeclaredExample
    {
        public DeclaredExample(IReadOnlyList<string> arguments, string? returns, string? note)
        {
            Arguments = arguments; Returns = returns; Note = note;
        }

        public IReadOnlyList<string> Arguments { get; }
        public string? Returns { get; }
        public string? Note { get; }
    }

    /// <summary>A rule as declared on a method via attribute.</summary>
    public sealed class DeclaredRule
    {
        public DeclaredRule(string id, IMethodSymbol method, Location location, string? title, string? owner, string? proof,
            string? statement, string? level, int version, IReadOnlyList<DeclaredExample> examples)
        {
            Id = id; Method = method; Location = location; Title = title; Owner = owner; Proof = proof;
            Statement = statement; Level = level; Version = version; Examples = examples;
        }

        public string Id { get; }
        public IMethodSymbol Method { get; }

        /// <summary>The method name in the source text. Check results appear there.</summary>
        public Location Location { get; }
        public string? Title { get; }
        public string? Owner { get; }
        public string? Proof { get; }
        public string? Statement { get; }
        public string? Level { get; }
        public int Version { get; }
        public IReadOnlyList<DeclaredExample> Examples { get; }

        /// <summary>Set for a rule with <c>[Transition]</c> and <c>Spec.State</c>.</summary>
        internal Workflow? Workflow { get; set; }

        /// <summary>Where the postconditions are written, in the order in which the rule joins them: <c>Spec.Step</c>, then every <c>Spec.Ensures</c>.</summary>
        public IReadOnlyList<Location> Postconditions { get; set; } = new Location[0];

        /// <summary>What the source text says about the loops of the method, in their order.</summary>
        public IReadOnlyList<IrLoop> Loops { get; set; } = new IrLoop[0];

        /// <summary>True for contract rules from <c>[Requires]</c> and <c>[Ensures]</c>.</summary>
        public bool IsContract
        {
            [Verify]
            get
            {
                Spec.Ensures((bool r) => r == (Statement == null));

                return Statement is null;
            }
        }
    }

    /// <summary>
    /// The finite workflow of a rule with <c>[Transition]</c> and <c>Spec.State</c>, together with where its conditions stand in the bound
    /// rule: the precondition is <c>bounds &amp;&amp; state &amp;&amp; requires...</c>, the postcondition <c>result == step &amp;&amp; ensures...</c>.
    /// </summary>
    internal sealed class Workflow
    {
        public int Initial;
        public int States;
        public int Actions;
        public int Requires;
        public int Ensures;
        public Location State = Location.None;
        public Location Step = Location.None;

        /// <summary>
        /// Reports an initial state and a step that <c>Spec.State</c> leaves out. The rule covers every state that satisfies the condition,
        /// so it stays true without them, but it is silent about a state the workflow is in. A successor counts as a state if the
        /// value itself lies below the number of states; what a larger value encodes is not known here.
        /// </summary>
        public void Check(IrRule rule, string method, Action<Diagnostic> report)
        {
            var valid = rule.Requires!;
            for (var i = 0; i < Requires; i++)
            {
                valid = valid.Children[0];
            }

            valid = valid.Children[1];
            var step = rule.Ensures;
            for (var i = 0; i < Ensures; i++)
            {
                step = step.Children[0];
            }

            step = step.Children[1];
            IrValue[] At(int state, int action) => new[] { IrValue.Of(state), IrValue.Of(action) };
            bool IsValid(int state) => IrEvaluator.Evaluate(valid, At(state, 0), null).IsTrue;

            if (!IsValid(Initial))
            {
                report(Diagnostic.Create(SelDiagnostics.InvalidInitialState, State, method, Initial));
            }

            for (var state = 0; state < States; state++)
            {
                for (var action = 0; action < Actions; action++)
                {
                    if (!IrEvaluator.Evaluate(rule.Requires!, At(state, action), null).IsTrue)
                    {
                        continue;
                    }

                    var next = IrEvaluator.Evaluate(step, At(state, action), null);
                    if (!next.IsOverflow && next.Number >= 0 && next.Number < States && !IsValid((int)next.Number))
                    {
                        report(Diagnostic.Create(SelDiagnostics.StepLeavesStates, Step, method, state, action, (int)next.Number));
                        return;
                    }
                }
            }
        }
    }

    /// <summary>
    /// Result of the lowering: a compilation with an additional, generated source text in which
    /// every contract rule is written as <c>Verify.For(...).Rule(...).Requires(...).Ensures(...)</c>.
    /// The binder then processes both notations with the same translation.
    /// </summary>
    public sealed class Lowering
    {
        private readonly SyntaxTree? _tree;
        private readonly List<Segment> _segments;

        internal Lowering(Compilation compilation, SyntaxTree? tree, List<Segment> segments, ImmutableArray<DeclaredRule> declared, IReadOnlyList<BoundRule> direct)
        {
            Compilation = compilation; _tree = tree; _segments = segments; Declared = declared; Direct = direct;
        }

        /// <summary>Rules about objects. They name private members, so they are bound where they stand and not in the generated text.</summary>
        public IReadOnlyList<BoundRule> Direct { get; }

        public Compilation Compilation { get; }
        public ImmutableArray<DeclaredRule> Declared { get; }

        /// <summary>The generated source text, if there are contract rules on methods.</summary>
        public SyntaxTree? Tree => _tree;

        /// <summary>Rule to which a position in the generated source text belongs.</summary>
        public string? RuleAt(Location location)
            => location.SourceTree == _tree && _tree != null ? Find(location.SourceSpan.Start)?.Rule : null;

        /// <summary>Maps a position in the generated source text to the attribute or the method.</summary>
        public Location Map(Location location)
        {
            if (_tree is null || location.SourceTree != _tree)
            {
                return location;
            }

            var segment = Find(location.SourceSpan.Start);
            if (segment is null)
            {
                return Location.None;
            }

            if (segment.PreciseStart < 0 || segment.Origin.SourceTree is null)
            {
                return segment.Origin;
            }

            int offset = location.SourceSpan.Start - segment.Start;
            int length = System.Math.Max(1, System.Math.Min(location.SourceSpan.Length, segment.Length - offset));
            return Location.Create(segment.Origin.SourceTree, new TextSpan(segment.PreciseStart + offset, length));
        }

        /// <summary>The same diagnostic at the mapped location.</summary>
        public Diagnostic Map(Diagnostic diagnostic)
        {
            if (_tree is null || diagnostic.Location.SourceTree != _tree)
            {
                return diagnostic;
            }

            return Diagnostic.Create(diagnostic.Descriptor.Id, diagnostic.Descriptor.Category, diagnostic.GetMessage(CultureInfo.InvariantCulture),
                diagnostic.Severity, diagnostic.DefaultSeverity, true, diagnostic.WarningLevel,
                title: diagnostic.Descriptor.Title, location: Map(diagnostic.Location));
        }

        private Segment? Find(int position)
        {
            Segment? best = null;
            foreach (var s in _segments)
            {
                if (position >= s.Start && position < s.Start + s.Length && (best is null || s.Length < best.Length))
                {
                    best = s;
                }
            }

            return best;
        }

        internal sealed class Segment
        {
            public int Start;
            public int Length;
            public string Rule = "";
            public Location Origin = Location.None;

            /// <summary>Position in the original source text if it can be mapped character by character; otherwise -1.</summary>
            public int PreciseStart = -1;
        }
    }

    /// <summary>
    /// Reads <c>[Verify]</c> with the Spec calls in the method body.
    /// Attributes are recognized by the symbol from Selvage.Contracts, never by name alone.
    /// </summary>
    public static class AttributeContracts
    {
        /// <summary>The most parameters a method with a rule can have.</summary>
        public const int MaxParameters = 5;

        private const string Contracts = "Selvage.Contracts";

        public static Lowering Lower(Compilation compilation, System.Action<Diagnostic> report, CancellationToken cancellationToken = default)
        {
            var declared = ImmutableArray.CreateBuilder<DeclaredRule>();
            var segments = new List<Lowering.Segment>();
            var direct = new List<BoundRule>();
            // All types of this name: the singular form answers null as soon as a second assembly has one, whether it is accessible or not.
            if (!compilation.GetTypesByMetadataName("Selvage.VerifyAttribute").Any(t => t.ContainingAssembly?.Name == Contracts))
            {
                return new Lowering(compilation, null, segments, declared.ToImmutable(), direct);
            }

            var text = new StringBuilder();
            var names = new GlobalNames(compilation);
            var options = compilation.SyntaxTrees.FirstOrDefault()?.Options as CSharpParseOptions ?? CSharpParseOptions.Default;
            // Before C# 8, the default for netstandard2.0, there is nothing to switch off, and the directive itself is an error.
            var nullable = options.LanguageVersion < LanguageVersion.CSharp8 ? "" : "#nullable disable\n";
            text.Append("// <auto-generated/> Generated by Selvage from contract attributes.\n").Append(nullable).Append(names.Head).Append("namespace SelvageGenerated\n{\n");
            int count = 0;
            foreach (var tree in compilation.SyntaxTrees.OrderBy(t => t.FilePath, System.StringComparer.Ordinal))
            {
                cancellationToken.ThrowIfCancellationRequested();
                SemanticModel? model = null;
                Orphans(compilation, tree, report, cancellationToken);
                foreach (var node in tree.GetRoot(cancellationToken).DescendantNodes())
                {
                    if (Marked(node) is not { } name)
                    {
                        continue;
                    }

                    model ??= compilation.GetSemanticModel(tree);
                    if ((node is LambdaExpressionSyntax ? model.GetSymbolInfo(node, cancellationToken).Symbol : model.GetDeclaredSymbol(node, cancellationToken)) is IMethodSymbol method)
                    {
                        Read(compilation, names, method, name.GetLocation(), declared, direct, segments, text, ref count, report);
                    }
                }
            }

            if (count == 0)
            {
                return new Lowering(compilation, null, segments, declared.ToImmutable(), direct);
            }

            text.Append("}\n");
            var generated = CSharpSyntaxTree.ParseText(text.ToString(), options, "Selvage.Generated.Contracts.g.cs", Encoding.UTF8, cancellationToken);
            return new Lowering(compilation.AddSyntaxTrees(generated), generated, segments, declared.ToImmutable(), direct);
        }

        /// <summary>The name, or what stands in its place, of everything with attributes that the compiler lets carry one for methods.</summary>
        private static SyntaxToken? Marked(SyntaxNode node) => node switch
        {
            MethodDeclarationSyntax { AttributeLists.Count: > 0 } method => method.Identifier,
            AccessorDeclarationSyntax { AttributeLists.Count: > 0 } accessor => accessor.Keyword,
            OperatorDeclarationSyntax { AttributeLists.Count: > 0 } binary => binary.OperatorToken,
            ConversionOperatorDeclarationSyntax { AttributeLists.Count: > 0 } conversion => conversion.OperatorKeyword,
            DestructorDeclarationSyntax { AttributeLists.Count: > 0 } destructor => destructor.Identifier,
            LocalFunctionStatementSyntax { AttributeLists.Count: > 0 } local => local.Identifier,
            LambdaExpressionSyntax { AttributeLists.Count: > 0 } lambda => lambda.ArrowToken,
            _ => null,
        };

        /// <summary>Whether a rule can speak about this kind of method: an ordinary one, or an accessor of a property or an indexer.</summary>
        internal static bool CanCarryARule(IMethodSymbol method) => BindingDecisions.CanCarryARule(method.MethodKind);

        private static void Read(Compilation compilation, GlobalNames names, IMethodSymbol method, Location location, ImmutableArray<DeclaredRule>.Builder declared,
            List<BoundRule> direct, List<Lowering.Segment> segments, StringBuilder text, ref int count, System.Action<Diagnostic> report)
        {
            if (IsVerified(method))
            {
                ReadVerify(compilation, names, method, location, declared, direct, segments, text, ref count, report);
            }
        }

        private static bool IsVerified(IMethodSymbol method)
            => method.GetAttributes().Any(a => a.AttributeClass is INamedTypeSymbol t && t.Name == "VerifyAttribute"
                && t.ContainingNamespace?.ToDisplayString() == "Selvage" && t.ContainingAssembly?.Name == Contracts);

        /// <summary>
        /// Clauses in a member without <c>[Verify]</c>. The compiler removes the calls, so without a
        /// diagnostic the rule would disappear without a trace.
        /// </summary>
        private static void Orphans(Compilation compilation, SyntaxTree tree, System.Action<Diagnostic> report, CancellationToken cancellationToken)
        {
            var model = compilation.GetSemanticModel(tree);
            foreach (var call in SpecCalls(model, tree.GetRoot(cancellationToken)))
            {
                var member = call.Ancestors().First(a => a is MemberDeclarationSyntax || a is AccessorDeclarationSyntax);
                var symbol = model.GetDeclaredSymbol(member, cancellationToken);
                if (!(symbol is IMethodSymbol method && IsVerified(method)))
                {
                    report(Diagnostic.Create(SelDiagnostics.OrphanedClause, call.GetLocation(), CalledName(model, call),
                        symbol?.Name ?? "this place"));
                }
            }

            // Calls to contract markers outside a clause would survive compilation.
            var root = tree.GetRoot(cancellationToken);
            var clauses = new Lazy<List<TextSpan>>(() => SpecCalls(model, root).Select(c => c.Span).ToList());
            foreach (var call in Calls(model, root, name => name == "Old" || name == "SameValues" || name == "SameValuesInAnyOrder").Where(c => !clauses.Value.Any(s => s.Contains(c.Span))))
            {
                report(Diagnostic.Create(SelDiagnostics.IncompleteRule, call.GetLocation(), model.GetEnclosingSymbol(call.SpanStart, cancellationToken)?.Name ?? "?",
                    CalledName(model, call) != "Old"
                        ? "Spec." + CalledName(model, call) + " belongs in Spec.Requires or Spec.Ensures"
                        : "Spec.Old belongs in Spec.Ensures; here it is an ordinary call that returns the present value"));
            }
        }

        /// <summary>The name written at the call; <c>null</c> where none can be read, for example in <c>((Spec.Ensures))(...)</c>.</summary>
        private static string? WrittenName(InvocationExpressionSyntax call)
            => call.Expression is MemberAccessExpressionSyntax access ? access.Name.Identifier.ValueText : (call.Expression as SimpleNameSyntax)?.Identifier.ValueText;

        /// <summary>The name of the method behind one of the <see cref="Calls"/>, however the call is written.</summary>
        internal static string CalledName(SemanticModel model, InvocationExpressionSyntax call) => Called(model, call)!.Name;

        /// <summary>The called method. An argument that does not compile leaves only a candidate; the call is a clause nevertheless.</summary>
        private static IMethodSymbol? Called(SemanticModel model, InvocationExpressionSyntax call)
        {
            var info = model.GetSymbolInfo(call);
            return (info.Symbol ?? info.CandidateSymbols.FirstOrDefault()) as IMethodSymbol;
        }

        /// <summary>Whether the method is one of <c>Selvage.Spec</c>, and not of another class of that name.</summary>
        internal static bool IsSpec(IMethodSymbol method)
            => method.ContainingType?.Name == "Spec" && method.ContainingNamespace?.ToDisplayString() == "Selvage" && method.ContainingAssembly?.Name == Contracts;

        private static bool IsClauseName(string name) => name == "Requires" || name == "Ensures" || name == "Throws" || name == "State" || name == "Step" || LoopTranslator.IsLoopClause(name);

        /// <summary>
        /// The statements of the contract block: the Spec calls at the start of the body. Constants and
        /// local functions may stand between them, because neither of them executes anything.
        /// </summary>
        private static HashSet<SyntaxNode> ContractBlock(SemanticModel model, SyntaxNode method)
        {
            var block = new HashSet<SyntaxNode>();
            var body = method is AccessorDeclarationSyntax accessor ? accessor.Body : (method as MethodDeclarationSyntax)?.Body;
            foreach (var statement in body?.Statements ?? default)
            {
                if (statement is ExpressionStatementSyntax { Expression: InvocationExpressionSyntax call } && SpecCalls(model, statement).Contains(call))
                {
                    block.Add(call);
                }
                else if (!(statement is LocalDeclarationStatementSyntax { IsConst: true } || statement is LocalFunctionStatementSyntax || statement is EmptyStatementSyntax))
                {
                    break;
                }
            }

            return block;
        }

        /// <summary>The calls to <c>Selvage.Spec</c> in the body of a method, in source order.</summary>
        public static IEnumerable<InvocationExpressionSyntax> SpecCalls(SemanticModel model, SyntaxNode method) => Calls(model, method, IsClauseName);

        /// <summary>Those of them that are the contract. The clauses at loops only help the proof.</summary>
        public static IEnumerable<InvocationExpressionSyntax> ContractCalls(SemanticModel model, SyntaxNode method) => SpecCalls(model, method).Where(c => !LoopTranslator.IsLoopClause(CalledName(model, c)));

        private static IEnumerable<InvocationExpressionSyntax> Calls(SemanticModel model, SyntaxNode method, Func<string, bool> named)
        {
            foreach (var call in method.DescendantNodes().OfType<InvocationExpressionSyntax>())
            {
                // The name is only a cheap filter before the semantic model is asked; the symbol decides. A call without a
                // readable name is asked about as well: the compiler leaves out a clause however it is written, so one that
                // is not seen here would be gone from the rule and from the DLL without a word.
                if ((!(WrittenName(call) is { } written) || named(written)) && Called(model, call) is { } target && IsSpec(target) && named(target.Name))
                {
                    yield return call;
                }
            }
        }

        /// <summary>
        /// The internal identifier of a method marked with [Verify]: up to eight characters of the name
        /// for the reader, then 32 bits of the hash over the whole method identity. The documentation
        /// comment ID names namespace, type, method and parameters, so that methods of the same name
        /// in different types and overloads differ. Stable across builds.
        /// </summary>
        public static string VerifyId(IMethodSymbol method)
        {
            var name = new string(method.Name.ToUpperInvariant().Where(c => (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')).ToArray());
            if (name.Length == 0 || name[0] < 'A')
            {
                name = "V" + name;
            }

            name = name.Substring(0, System.Math.Min(name.Length, 8));
            var identity = method.GetDocumentationCommentId() ?? method.ToDisplayString(SymbolDisplayFormat.CSharpErrorMessageFormat);
            using (var sha = System.Security.Cryptography.SHA256.Create())
            {
                var hash = sha.ComputeHash(Encoding.UTF8.GetBytes(identity));
                return name + string.Concat(hash.Take(4).Select(b => b.ToString("X2", CultureInfo.InvariantCulture)));
            }
        }

        private static void ReadVerify(Compilation compilation, GlobalNames names, IMethodSymbol method, Location location, ImmutableArray<DeclaredRule>.Builder declared,
            List<BoundRule> direct, List<Lowering.Segment> segments, StringBuilder text, ref int count, System.Action<Diagnostic> report)
        {
            var id = VerifyId(method);
            string? problem = null;
            // An accessor has no name in C# that a delegate could take, so its rule is always bound directly.
            var objects = method.MethodKind != MethodKind.Ordinary || ContractBinder.IsAboutObjects(method);
            if (!CanCarryARule(method))
            {
                problem = "only an ordinary method or an accessor of a property can carry a rule";
            }
            else if (method.IsGenericMethod || method.ContainingType.IsGenericType)
            {
                problem = "only non-generic methods of non-generic types";
            }
            else if (ContractBinder.NoHome(method) is { } noHome)
            {
                problem = noHome;
            }
            else if (method.Parameters.Length > MaxParameters)
            {
                problem = "it has " + method.Parameters.Length.ToString(CultureInfo.InvariantCulture) + " parameters; a rule supports at most five";
            }
            else if (method.Parameters.Length == 0 && method.IsStatic && method.MethodKind != MethodKind.PropertyGet)
            {
                // A static getter has none either, but it stands for one value, and a rule can say which.
                problem = "it is static and has no parameters; there is no input a rule could speak about";
            }
            else if (!objects && (!compilation.IsSymbolAccessibleWithin(method, compilation.Assembly) || !Visible(compilation, method.ContainingType)))
            {
                problem = "a static method on values must be visible within the assembly (at least internal), and so must its class";
            }

            var syntax = method.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax();
            if (problem != null || syntax is null)
            {
                report(Diagnostic.Create(SelDiagnostics.UnsupportedTarget, location, method.Name, problem ?? "the source text of the method is missing"));
                return;
            }

            var model = compilation.GetSemanticModel(syntax.SyntaxTree);
            var transition = method.GetAttributes().FirstOrDefault(a => a.AttributeClass is INamedTypeSymbol t && t.Name == "TransitionAttribute"
                && t.ContainingNamespace?.ToDisplayString() == "Selvage" && t.ContainingAssembly?.Name == Contracts);
            (ExpressionSyntax Body, string Parameter)? stateClause = null;
            Location? stateLocation = null;
            ExpressionSyntax? stepClause = null;
            string? bounds = null;
            int states = 0, actions = 0, initial = 0;
            if (transition != null)
            {
                int Number(string key) => transition.NamedArguments.Where(a => a.Key == key).Select(a => a.Value.Value as int? ?? 0).FirstOrDefault();
                (states, actions, initial) = (Number("StateCount"), Number("ActionCount"), Number("InitialState"));
                if (!method.IsStatic || method.Parameters.Length != 2 || method.Parameters.Any(p => p.Type.SpecialType != SpecialType.System_Int32)
                    || method.ReturnType.SpecialType != SpecialType.System_Int32 || !IrTyping.IsWorkflow(states, actions, initial))
                {
                    report(Diagnostic.Create(SelDiagnostics.UnsupportedTarget, location, method.Name,
                        "[Transition] expects int Method(int state, int action), 1 to 64 states and actions and an initial state within the bounds"));
                    return;
                }

                var s0 = "@" + method.Parameters[0].Name;
                var a0 = "@" + method.Parameters[1].Name;
                bounds = "0 <= " + s0 + " && " + s0 + " < " + states.ToString(CultureInfo.InvariantCulture)
                    + " && 0 <= " + a0 + " && " + a0 + " < " + actions.ToString(CultureInfo.InvariantCulture);
            }

            var requires = new List<ExpressionSyntax>();
            var ensures = new List<ExpressionSyntax>();
            Location? ensuresLocation = null;
            string? resultName = null;
            var throws = false;
            var written = SpecCalls(model, syntax).ToList();
            var calls = written.Where(c => !LoopTranslator.IsLoopClause(CalledName(model, c))).ToList();
            // The text of a clause is copied for a rule on values alone, and the names of BigInteger would be lost on the way.
            objects |= calls.Exists(c => CalledName(model, c) == "Throws" || (transition is null && model.GetOperation(c)?.DescendantsAndSelf().Any(o => ContractBinder.IsBigInteger(o.Type)) == true));
            var contractBlock = ContractBlock(model, syntax);
            var misplaced = calls.Where(c => !contractBlock.Contains(c)).ToList();
            foreach (var call in misplaced)
            {
                report(Diagnostic.Create(SelDiagnostics.MisplacedClause, call.GetLocation(), method.Name, CalledName(model, call), "the method body; here it would silently hold for every call"));
            }

            if (misplaced.Count > 0)
            {
                return;
            }

            // A clause that does not compile has no meaning. The compiler's own error blocks the rule, at its own position.
            var invalid = written.SelectMany(c => model.GetDiagnostics(c.Span)).Where(d => d.DefaultSeverity == DiagnosticSeverity.Error).ToList();
            if (invalid.Count > 0)
            {
                invalid.ForEach(report);
                return;
            }

            foreach (var call in calls)
            {
                var name = CalledName(model, call);
                var argument = call.ArgumentList.Arguments[0].Expression;

                if (name == "State" || name == "Step")
                {
                    if (transition is null || (name == "State" ? stateClause != null : stepClause != null))
                    {
                        report(Diagnostic.Create(SelDiagnostics.IncompleteRule, call.GetLocation(), method.Name, transition is null
                            ? "Spec." + name + " belongs to a method with [Transition]"
                            : "Spec." + name + " appears at most once per method"));
                        return;
                    }

                    if (name == "Step")
                    {
                        stepClause = argument;
                        continue;
                    }

                    var one = argument is ParenthesizedLambdaExpressionSyntax p1 && p1.ParameterList.Parameters.Count == 1
                        ? p1.ParameterList.Parameters[0].Identifier.ValueText
                        : (argument as SimpleLambdaExpressionSyntax)?.Parameter.Identifier.ValueText;
                    if (one is null || !(((LambdaExpressionSyntax)argument).Body is ExpressionSyntax stateBody))
                    {
                        report(Diagnostic.Create(SelDiagnostics.IncompleteRule, call.GetLocation(), method.Name, "Spec.State expects a lambda of the form (int s) => condition"));
                        return;
                    }

                    // The lambda parameter stands for the state, i.e. the first parameter of the method.
                    stateClause = (stateBody, one);
                    stateLocation = argument.GetLocation();
                }
                else if (name == "Requires")
                {
                    requires.Add(argument);
                }
                else if (name == "Throws")
                {
                    if (transition != null)
                    {
                        report(Diagnostic.Create(SelDiagnostics.IncompleteRule, call.GetLocation(), method.Name, "a method with [Transition] returns for every valid pair of state and action; Spec.Throws does not belong to it"));
                        return;
                    }

                    var exception = ((IMethodSymbol)model.GetSymbolInfo(call).Symbol!).TypeArguments[0];
                    if (!IrExceptions.Known.Contains(exception.ToDisplayString()) || !ContractBinder.IsPlatform(exception.ContainingAssembly, method))
                    {
                        var at = call.DescendantNodes().OfType<GenericNameSyntax>().First().TypeArgumentList.Arguments[0];
                        report(Diagnostic.Create(SelDiagnostics.UnknownException, at.GetLocation(), method.Name, exception.ToDisplayString()));
                        return;
                    }

                    throws = true;
                }
                else if (name == "Ensures" && method.ReturnsVoid)
                {
                    if (!(argument is ParenthesizedLambdaExpressionSyntax { ParameterList: { Parameters: { Count: 0 } }, Body: ExpressionSyntax condition }))
                    {
                        report(Diagnostic.Create(SelDiagnostics.IncompleteRule, call.GetLocation(), method.Name,
                            "the method returns nothing; Spec.Ensures expects a lambda of the form () => condition"));
                        return;
                    }

                    ensures.Add(condition);
                }
                else if (name == "Ensures")
                {
                    string? parameter = argument is ParenthesizedLambdaExpressionSyntax wide && wide.ParameterList.Parameters.Count == 1
                        ? wide.ParameterList.Parameters[0].Identifier.ValueText
                        : (argument as SimpleLambdaExpressionSyntax)?.Parameter.Identifier.ValueText;
                    if (parameter is null || !(((LambdaExpressionSyntax)argument).Body is ExpressionSyntax clause)
                        || (resultName != null && resultName != parameter))
                    {
                        report(Diagnostic.Create(SelDiagnostics.IncompleteRule, call.GetLocation(), method.Name, parameter != null && resultName != null && resultName != parameter
                            ? "all Spec.Ensures of a method name the return value the same ('" + resultName + "')"
                            : "Spec.Ensures expects a lambda of the form (long result) => condition"));
                        return;
                    }

                    // The clause is bound against the return type of the method; another type written in the
                    // lambda would be replaced without a word.
                    var stated = ((IMethodSymbol)model.GetSymbolInfo(call).Symbol!).TypeArguments[0];
                    if (!SymbolEqualityComparer.Default.Equals(stated, method.ReturnType))
                    {
                        var at = argument is ParenthesizedLambdaExpressionSyntax typed ? typed.ParameterList.Parameters[0].GetLocation() : argument.GetLocation();
                        report(Diagnostic.Create(SelDiagnostics.UnsupportedConversion, at, method.Name, "return value",
                            method.ReturnType.ToDisplayString(), stated.ToDisplayString()));
                        return;
                    }

                    ensures.Add(clause);
                    ensuresLocation ??= argument.GetLocation();
                    resultName = parameter;
                }
            }

            if (transition != null && stepClause is null)
            {
                report(Diagnostic.Create(SelDiagnostics.IncompleteRule, location, method.Name, "Spec.Step with the expected successor value is missing for [Transition]"));
                return;
            }

            resultName ??= stepClause != null ? "result" : null;
            if (ensures.Count == 0 && stepClause is null && !throws)
            {
                report(Diagnostic.Create(SelDiagnostics.IncompleteRule, location, method.Name, "the postcondition (Spec.Ensures) is missing"));
                return;
            }

            if (method.Parameters.Any(p => p.Name == resultName))
            {
                report(Diagnostic.Create(SelDiagnostics.IncompleteRule, ensuresLocation ?? location, method.Name,
                    "the lambda parameter of Spec.Ensures has the same name as a parameter of the method"));
                return;
            }

            if (LoopTranslator.Read(model, syntax, method, written.Except(calls).ToList(), report) is not { } loops)
            {
                return;
            }

            declared.Add(new DeclaredRule(id, method, location, method.Name, null, null, null, null, 1, new List<DeclaredExample>())
            {
                Loops = loops,
                Postconditions = new[] { stepClause }.OfType<ExpressionSyntax>().Concat(ensures).Select(e => (e.Parent is LambdaExpressionSyntax whole ? whole : e).GetLocation()).ToList(),
            });

            if (objects)
            {
                if (ContractBinder.BindObjects(method, id, location, calls.Select(c => model.GetOperation(c)), report) is { } rule)
                {
                    direct.Add(rule);
                }

                return;
            }

            // The clauses are judged where the user wrote them: only there do the names mean what the user
            // meant. What is lowered afterwards consists of parameters, constants and operators.
            var accepted = ContractBinder.Accepts(method, location, calls.Select(c => model.GetOperation(c)), report);
            var sources = new Dictionary<ExpressionSyntax, (string Text, bool Changed)>();
            foreach (var clause in requires.Concat(ensures).Concat(new[] { stateClause?.Body, stepClause }).OfType<ExpressionSyntax>())
            {
                if (accepted && Inline(names, model, clause, clause == stateClause?.Body ? stateClause?.Parameter : null, method.Parameters[0].Name,
                    node => report(Diagnostic.Create(SelDiagnostics.UnsupportedConstruct, node.GetLocation(), method.Name, node.ToString()))) is { } source)
                {
                    sources.Add(clause, source);
                }
                else
                {
                    accepted = false;
                }
            }

            if (!accepted)
            {
                return;
            }

            var inputs = string.Join(", ", method.Parameters.Select(p => "@" + p.Name));
            // C# demands that these are the very types of the method, and the compiler reports a missing name.
            var types = string.Join(", ", method.Parameters.Select(p => p.Type).Concat(new[] { method.ReturnType }).Select(names.Of));
            int start = text.Length;
            text.Append("    static class C").Append(count.ToString(CultureInfo.InvariantCulture)).Append("\n    {\n        static readonly object R = global::Selvage.Contracts.Verify.For<")
                .Append(types).Append(">(").Append(names.Of(method.ContainingType)).Append(".@").Append(method.Name)
                .Append(").Rule(\"").Append(id).Append("\")");
            var inner = new List<Lowering.Segment>();
            if (requires.Count > 0 || bounds != null)
            {
                text.Append("\n            .Requires((").Append(inputs).Append(") => ");
                if (bounds != null)
                {
                    var whole = new Lowering.Segment { Start = text.Length, Rule = id, Origin = stateLocation ?? location };
                    text.Append("(").Append(bounds).Append(stateClause is null ? "" : " && (" + sources[stateClause.Value.Body].Text + ")").Append(")");
                    whole.Length = text.Length - whole.Start;
                    inner.Add(whole);
                    text.Append(requires.Count > 0 ? " && " : "");
                }

                for (var i = 0; i < requires.Count; i++)
                {
                    text.Append(i == 0 ? "(" : " && (");
                    inner.Add(Source(requires[i], sources[requires[i]], id, text));
                    text.Append(")");
                }

                text.Append(")");
            }

            text.Append("\n            .Ensures((").Append(inputs).Append(", @").Append(resultName).Append(") => ");
            if (stepClause != null)
            {
                text.Append("(@").Append(resultName).Append(" == (");
                inner.Add(Source(stepClause, sources[stepClause], id, text));
                text.Append("))").Append(ensures.Count > 0 ? " && " : "");
            }

            for (var i = 0; i < ensures.Count; i++)
            {
                text.Append(i == 0 ? "(" : " && (");
                inner.Add(Source(ensures[i], sources[ensures[i]], id, text));
                text.Append(")");
            }

            text.Append(");\n    }\n");
            segments.Add(new Lowering.Segment { Start = start, Length = text.Length - start, Rule = id, Origin = location });
            segments.AddRange(inner);
            if (stateClause != null)
            {
                declared[declared.Count - 1].Workflow = new Workflow
                {
                    Initial = initial, States = states, Actions = actions, Requires = requires.Count, Ensures = ensures.Count,
                    State = stateLocation!, Step = stepClause!.GetLocation(),
                };
            }

            count++;
        }

        /// <summary>Copies an expression character for character so that diagnostics appear at the position in the method body.</summary>
        private static Lowering.Segment Source(ExpressionSyntax expression, (string Text, bool Changed) source, string rule, StringBuilder text)
        {
            var segment = new Lowering.Segment { Start = text.Length, Length = source.Text.Length, Rule = rule, Origin = expression.GetLocation(), PreciseStart = source.Changed ? -1 : expression.SpanStart };
            text.Append(source.Text);
            return segment;
        }

        /// <summary>
        /// The expression as text for transfer into the contract. The contract is bound outside the class,
        /// where a name can be missing or mean something else. Therefore no name but that of a parameter is
        /// taken over: constants are replaced by their value, types by a full name that means the same type there, and
        /// optionally a lambda parameter by a parameter of the method. A constant keeps its type.
        /// The tokens are those the compiler has chosen; no <c>#if</c> between them is decided again.
        /// <c>null</c> if a name cannot be replaced; it is handed to <paramref name="refuse"/>.
        /// </summary>
        private static (string Text, bool Changed)? Inline(GlobalNames names, SemanticModel model, ExpressionSyntax expression, string? from, string to, System.Action<SyntaxNode> refuse)
        {
            var replacements = new Dictionary<SyntaxNode, string>();
            foreach (var node in expression.DescendantNodesAndSelf().OfType<ExpressionSyntax>())
            {
                if (!(node is NameSyntax) && !(node is MemberAccessExpressionSyntax))
                {
                    continue;
                }

                if (node.Ancestors().Any(replacements.ContainsKey) || node.Parent is MemberAccessExpressionSyntax parent && parent.Name == node)
                {
                    continue; // The access as a whole is replaced.
                }

                var symbol = model.GetSymbolInfo(node).Symbol;
                if (symbol is IParameterSymbol)
                {
                    if (from != null && symbol.Name == from)
                    {
                        replacements[node] = "@" + to;
                    }

                    continue;
                }

                if (SyntaxFacts.IsInTypeOnlyContext(node) && symbol is ITypeSymbol type && names.Of(type) is { } name)
                {
                    replacements[node] = name;
                    continue;
                }

                // A constant of a type without a literal here, such as string, is replaced together with the
                // expression around it that is a truth value or a number.
                var constant = node.AncestorsAndSelf().TakeWhile(expression.Contains).OfType<ExpressionSyntax>()
                    .Select(e => (Node: e, Literal: Literal(names, model, e))).FirstOrDefault(c => c.Literal != null);
                if (constant.Literal is null)
                {
                    refuse(node);
                    return null;
                }

                replacements[constant.Node] = constant.Literal;
            }

            if (replacements.Count == 0)
            {
                return (WithoutDirectives(expression).ToString(), false);
            }

            // Outer matches first; a replaced node contains no further matches.
            var outer = replacements.Keys.Where(n => !n.Ancestors().Any(replacements.ContainsKey)).ToList();
            return (WithoutDirectives(expression.ReplaceNodes(outer, (node, _) =>
                (SyntaxFacts.IsInTypeOnlyContext((ExpressionSyntax)node) ? SyntaxFactory.ParseTypeName(replacements[node]) : SyntaxFactory.ParseExpression(replacements[node]))
                    .WithTriviaFrom(node))).ToString(), true);
        }

        /// <summary>
        /// The expression with spaces in place of the directives and of the text that they switch off. A <c>#define</c> holds only in the file
        /// it stands in, so the generated file could choose other tokens than the compiler did. Every token keeps its position.
        /// A <c>#pragma</c> chooses no tokens and stays: the warnings it switches off can be errors in the project.
        /// </summary>
        private static ExpressionSyntax WithoutDirectives(ExpressionSyntax expression)
            => expression.ReplaceTrivia(expression.DescendantTrivia().Where(t => t.IsKind(SyntaxKind.DisabledTextTrivia) || t.IsDirective && !t.IsKind(SyntaxKind.PragmaWarningDirectiveTrivia)),
                (trivia, _) => SyntaxFactory.Whitespace(new string(' ', trivia.FullSpan.Length)));

        /// <summary>The value of a constant expression as a literal of its type, or of the type its position gives it; <c>null</c> if there is none.</summary>
        private static string? Literal(GlobalNames names, SemanticModel model, ExpressionSyntax expression)
        {
            var value = model.GetConstantValue(expression).Value;
            var info = model.GetTypeInfo(expression);
            if (value is null || (ContractBinder.MapType(info.Type) is null ? info.ConvertedType : info.Type) is not { } type || ContractBinder.MapType(type) is not { } kind)
            {
                return null;
            }

            if (kind == IrType.Bool)
            {
                return (bool)value ? "true" : "false";
            }

            // A character is the number behind it wherever a number is expected.
            var digits = System.Convert.ToString(value is char letter ? (int)letter : value, CultureInfo.InvariantCulture)!;
            // No literal has one of these types, and the type decides which operator is meant: uint - short is computed in long, uint - 1 in uint.
            if (type.TypeKind == TypeKind.Enum || kind == IrType.Int32 && type.SpecialType != SpecialType.System_Int32)
            {
                return names.Of(type) is { } name ? "((" + name + ")(" + digits + "))" : null;
            }

            digits += kind == IrType.Int64 ? "L" : kind == IrType.UInt32 ? "U" : kind == IrType.UInt64 ? "UL" : "";
            return digits[0] == '-' ? "(" + digits + ")" : digits;
        }

        /// <summary>True if the contract, which stands outside the class and in another file, can name the type.</summary>
        private static bool Visible(Compilation compilation, ITypeSymbol type)
        {
            for (var outer = type as INamedTypeSymbol; outer != null; outer = outer.ContainingType)
            {
                if (outer.IsFileLocal)
                {
                    return false;
                }
            }

            return compilation.IsSymbolAccessibleWithin(type, compilation.Assembly);
        }

        /// <summary>
        /// Names of types for the generated file. A type can have a namesake: in another library behind <c>extern alias</c>, or in the project itself,
        /// which hides the one of a library. Therefore the compiler is asked what a name means in such a file, and only a name of the very type is used.
        /// </summary>
        private sealed class GlobalNames
        {
            private readonly Compilation _compilation;
            private readonly List<string> _roots;
            private readonly Lazy<SemanticModel> _file;
            private readonly Dictionary<ITypeSymbol, string?> _known = new Dictionary<ITypeSymbol, string?>(SymbolEqualityComparer.Default);

            public GlobalNames(Compilation compilation)
            {
                _compilation = compilation;
                var aliases = compilation.References.SelectMany(r => r.Properties.Aliases).Where(a => a != MetadataReferenceProperties.GlobalAlias)
                    .Distinct(System.StringComparer.Ordinal).OrderBy(a => a, System.StringComparer.Ordinal).Select(a => "@" + a).ToList();
                Head = string.Concat(aliases.Select(a => "extern alias " + a + ";\n"));
                _roots = aliases.Prepend("global").ToList();
                _file = new Lazy<SemanticModel>(() =>
                {
                    var options = compilation.SyntaxTrees.FirstOrDefault()?.Options as CSharpParseOptions;
                    var tree = CSharpSyntaxTree.ParseText(Head, options, "Selvage.Generated.Names.g.cs");
                    return compilation.AddSyntaxTrees(tree).GetSemanticModel(tree);
                });
            }

            /// <summary>The aliases of all references, as the generated file declares them.</summary>
            public string Head { get; }

            /// <summary>A name that means this type in the generated file; null if there is none.</summary>
            public string? Of(ITypeSymbol type)
            {
                if (!_known.TryGetValue(type, out var name))
                {
                    _known[type] = name = Visible(_compilation, type) ? Find(type) : null;
                }

                return name;
            }

            private string? Find(ITypeSymbol type)
            {
                var full = type.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat);
                const string global = "global::";
                // Without it the name is a keyword such as long.
                return !full.StartsWith(global, System.StringComparison.Ordinal) ? full
                    : _roots.Select(r => r + "::" + full.Substring(global.Length)).FirstOrDefault(n => IsSame(type,
                        _file.Value.GetSpeculativeTypeInfo(Head.Length, SyntaxFactory.ParseTypeName(n), SpeculativeBindingOption.BindAsTypeOrNamespace).Type));
            }

            /// <summary>Whether both are one type. A type of the project itself is another symbol in each compilation, but its declaration is the same.</summary>
            private static bool IsSame(ITypeSymbol type, ITypeSymbol? found)
                => SymbolEqualityComparer.Default.Equals(type, found)
                    || type.DeclaringSyntaxReferences.FirstOrDefault() is { } declared && found?.DeclaringSyntaxReferences.FirstOrDefault() is { } other
                        && declared.SyntaxTree == other.SyntaxTree && declared.Span == other.Span;
        }
    }
}

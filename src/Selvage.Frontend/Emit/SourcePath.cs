namespace Selvage.Frontend.Emit
{
    /// <summary>
    /// A path through the source text of a method, up to its end or to the next decision, with the condition on the inputs that take it.
    /// It serves the message about an open rule: the rule is asked about again for these inputs alone. It is not evidence.
    /// </summary>
    public sealed class SourcePath
    {
        /// <summary>A decision on the path and how it went, for example <c>is true</c>.</summary>
        public sealed class Step
        {
            internal Step(SourceTrace.Place place, string outcome)
            {
                Place = place; Outcome = outcome;
            }

            public SourceTrace.Place Place { get; }
            public string Outcome { get; }
        }

        /// <summary>What is left to run. Without an operation it is the end of a switch, to which <c>break</c> leads.</summary>
        private sealed class Rest
        {
            public Rest(IOperation? operation, Rest? next)
            {
                Operation = operation; Next = next;
            }

            public IOperation? Operation { get; }
            public Rest? Next { get; }

            public static Rest? Before(IEnumerable<IOperation> operations, Rest? next) => operations.Reverse().Aggregate(next, (rest, o) => new Rest(o, rest));
        }

        private readonly PathTranslator values;
        private readonly IrExpr? condition;
        private readonly Rest? rest;
        private readonly IOperation? decision;

        /// <summary>The decision chooses the returned value and not the next statement.</summary>
        private readonly bool returns;

        private SourcePath(PathTranslator values, IrExpr? condition, IReadOnlyList<Step> steps, Rest? rest, IOperation? result)
        {
            this.values = values;
            this.condition = condition;
            Steps = steps;
            while (result is null && rest != null)
            {
                var operation = rest.Operation;
                rest = rest.Next;
                switch (operation)
                {
                    case null:
                    case IEmptyOperation _:
                    case ILocalFunctionOperation _:
                    case IExpressionStatementOperation { Operation: IInvocationOperation clause } when AttributeContracts.IsSpec(clause.TargetMethod):
                        break;
                    case IBlockOperation block:
                        rest = Rest.Before(block.Operations, rest);
                        break;
                    case IConditionalOperation _:
                    case ISwitchOperation _:
                        decision = operation;
                        this.rest = rest;
                        return;
                    case IReturnOperation { ReturnedValue: { } value }:
                        result = value;
                        break;
                    case IReturnOperation _:
                    case IThrowOperation _:
                    case IExpressionStatementOperation { Operation: IThrowOperation _ }:
                        End = SourceTrace.At(operation.Syntax);
                        return;
                    case IBranchOperation { BranchKind: BranchKind.Break }:
                        while (rest?.Operation != null)
                        {
                            rest = rest.Next;
                        }

                        break;
                    case IExpressionStatementOperation _:
                    case IVariableDeclarationGroupOperation _:
                        values.Run(operation);
                        break;
                    default:
                        // A loop, for example. What follows is not described.
                        return;
                }
            }

            if (result is null)
            {
                return;
            }

            returns = true;
            var inner = result;
            while (inner is IConversionOperation || inner is IParenthesizedOperation)
            {
                inner = inner is IConversionOperation conversion ? conversion.Operand : ((IParenthesizedOperation)inner).Operand;
            }

            if (inner is IConditionalOperation || inner is ISwitchExpressionOperation)
            {
                decision = inner;
            }
            else
            {
                End = SourceTrace.At(result.Syntax);
            }
        }

        internal static SourcePath Whole(IrRule rule, IMethodSymbol method, IBlockOperation body)
            => new SourcePath(new PathTranslator(rule, method, body), null, new Step[0], new Rest(body, null), null);

        /// <summary>The decisions so far, in the order in which they are taken.</summary>
        public IReadOnlyList<Step> Steps { get; }

        /// <summary>The returned value or the statement at which the path leaves the method, if it was followed that far.</summary>
        public SourceTrace.Place? End { get; }

        /// <summary>The rule for the inputs that take this path, with another postcondition.</summary>
        public IrRule Restrict(IrRule rule, IrExpr ensures)
            => new IrRule(rule.Id, rule.Target, rule.Requires is null ? condition : condition is null ? rule.Requires : And(rule.Requires, condition), ensures,
                rule.Observations is null ? null : values.Observations, rule.Throws, rule.Storage);

        /// <summary>The path continued for each way the next decision can go. Empty at the end, and where the condition cannot be expressed.</summary>
        public IReadOnlyList<SourcePath> Branches()
        {
            switch (decision)
            {
                case IConditionalOperation branch when values.Read(branch.Condition) is { } holds:
                    var place = SourceTrace.At(branch.Condition.Syntax);
                    return new[] { Then(holds, place, "is true", branch.WhenTrue, rest), Then(Not(holds), place, "is false", branch.WhenFalse, rest) };

                case ISwitchOperation choice when values.Read(choice.Value) is { } value:
                    return Choose(choice.Value, choice.Cases.Select(c => (c.Clauses.Any(l => l is IDefaultCaseClauseOperation),
                        c.Clauses.Where(l => !(l is IDefaultCaseClauseOperation)).Select(l => Selects(value, l)).ToList(), c.Clauses[0].Syntax, (IOperation?)null, Rest.Before(c.Body, new Rest(null, rest)))).ToList());

                case ISwitchExpressionOperation choice when values.Read(choice.Value) is { } value:
                    return Choose(choice.Value, choice.Arms.Select(a => (false, new List<IrExpr?> { Guarded(Matches(value, a.Pattern), a.Guard) }, a.Pattern.Syntax, (IOperation?)a.Value, (Rest?)null)).ToList());

                default:
                    return new SourcePath[0];
            }
        }

        /// <summary>The first alternative with a matching label is taken, then the one with <c>default</c>.</summary>
        private IReadOnlyList<SourcePath> Choose(IOperation value, List<(bool Default, List<IrExpr?> Labels, SyntaxNode Syntax, IOperation? Result, Rest? Next)> alternatives)
        {
            if (alternatives.Any(a => a.Labels.Contains(null)))
            {
                return new SourcePath[0];
            }

            var paths = new List<SourcePath>();
            var before = IrExpr.Bool(false);
            foreach (var (_, labels, syntax, result, next) in alternatives.Where(a => !a.Default))
            {
                var selected = labels.Aggregate((a, b) => Or(a!, b!))!;
                paths.Add(Then(And(Not(before), selected), SourceTrace.At(syntax), "is matched", result, next));
                before = Or(before, selected);
            }

            if (alternatives.Any(a => a.Labels.Any(l => l!.Value == "true")))
            {
                // Nothing passes a discard.
                return paths;
            }

            var other = alternatives.Where(a => a.Default).ToList();
            paths.Add(other.Count == 0 ? Then(Not(before), SourceTrace.At(value.Syntax), "matches no case", null, decision is ISwitchOperation ? rest : null)
                : Then(Not(before), SourceTrace.At(other[0].Syntax), "is matched", other[0].Result, other[0].Next));
            return paths;
        }

        private SourcePath Then(IrExpr holds, SourceTrace.Place place, string outcome, IOperation? next, Rest? after)
            => new SourcePath(values.Copy(), condition is null ? holds : And(condition, holds), Steps.Concat(new[] { new Step(place, outcome) }).ToList(),
                returns || next is null ? after : new Rest(next, after), returns ? next : null);

        private IrExpr? Selects(IrExpr value, ICaseClauseOperation clause)
        {
            switch (clause)
            {
                case ISingleValueCaseClauseOperation single:
                    return Compare(IrOp.Eq, value, single.Value);
                case IPatternCaseClauseOperation pattern:
                    return Guarded(Matches(value, pattern.Pattern), pattern.Guard);
                default:
                    return null;
            }
        }

        private IrExpr? Guarded(IrExpr? matches, IOperation? guard)
            => guard is null || matches is null ? matches : values.Read(guard) is { } holds ? And(matches, holds) : null;

        private IrExpr? Matches(IrExpr value, IPatternOperation pattern)
        {
            switch (pattern)
            {
                case IDiscardPatternOperation _:
                    return IrExpr.Bool(true);
                case IConstantPatternOperation constant:
                    return Compare(IrOp.Eq, value, constant.Value);
                case INegatedPatternOperation not:
                    return Matches(value, not.Pattern) is { } inner ? Not(inner) : null;
                case IBinaryPatternOperation both:
                    return Matches(value, both.LeftPattern) is { } left && Matches(value, both.RightPattern) is { } right
                        ? both.OperatorKind == BinaryOperatorKind.And ? And(left, right) : Or(left, right) : null;
                case IRelationalPatternOperation relation:
                    return Compare(relation.OperatorKind == BinaryOperatorKind.LessThan ? IrOp.Lt : relation.OperatorKind == BinaryOperatorKind.LessThanOrEqual ? IrOp.Le
                        : relation.OperatorKind == BinaryOperatorKind.GreaterThan ? IrOp.Gt : IrOp.Ge, value, relation.Value);
                default:
                    return null;
            }
        }

        private IrExpr? Compare(IrOp op, IrExpr value, IOperation constant)
            => values.Read(constant) is { } other && other.Type == value.Type ? IrExpr.Binary(op, IrType.Bool, false, value, other) : null;

        private static IrExpr Not(IrExpr a) => IrExpr.Unary(IrOp.Not, IrType.Bool, false, a);
        private static IrExpr And(IrExpr a, IrExpr b) => IrExpr.Binary(IrOp.And, IrType.Bool, false, a, b);
        private static IrExpr Or(IrExpr a, IrExpr b) => IrExpr.Binary(IrOp.Or, IrType.Bool, false, a, b);
    }
}

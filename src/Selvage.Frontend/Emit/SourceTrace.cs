namespace Selvage.Frontend.Emit
{
    /// <summary>
    /// Explains a counterexample in the source text: which return the input reaches, which
    /// postcondition the returned value violates and, for [Transition], via which sequence of
    /// actions the state is reached from the start. For this the C# text of the method is evaluated for
    /// the concrete input. This is a reading aid for the message, not evidence:
    /// the rule is refuted by the execution of the DLL.
    /// </summary>
    public sealed class SourceTrace
    {
        public sealed class Place
        {
            public string File = "";
            public int Line;
            public int Column;
            public string Text = "";
        }

        public sealed class Explanation
        {
            /// <summary>The return that the input reaches in the source text.</summary>
            public Place? Return;

            /// <summary>The first postcondition that the returned value violates.</summary>
            public Place? Clause;

            /// <summary>The clause does not hold because its own arithmetic leaves the range for this input.</summary>
            public bool ClauseOverflows;

            /// <summary>The expected value, if it can be determined unambiguously.</summary>
            public string? Expected;

            /// <summary>For [Transition]: the actions from the initial state to the counterexample.</summary>
            public string? Sequence;
        }

        private class Stop : Exception
        {
        }

        /// <summary>Checked arithmetic that leaves the range of its type.</summary>
        private sealed class Overflow : Stop
        {
        }

        /// <summary>A <c>break</c> on its way to the switch around it.</summary>
        private sealed class Break : Exception
        {
        }

        private const string Optional = "System.Nullable`1<";

        /// <summary>The null reference; the environment holds no null.</summary>
        private static readonly object Null = new object();

        private readonly Compilation compilation;
        private readonly IMethodSymbol method;
        private readonly IBlockOperation body;
        private readonly List<IAnonymousFunctionOperation> ensures = new List<IAnonymousFunctionOperation>();
        private IOperation? step;
        private IAnonymousFunctionOperation? state;
        private int initial = -1, states, actions;

        private SourceTrace(Compilation compilation, IMethodSymbol method, IBlockOperation body)
        {
            this.compilation = compilation;
            this.method = method;
            this.body = body;
        }

        public IReadOnlyList<string> ParameterNames => method.Parameters.Select(p => p.Name).ToList();

        public static SourceTrace? For(IMethodSymbol method, Compilation compilation)
        {
            if (Body(method, compilation) is not { } block)
            {
                return null;
            }

            var trace = new SourceTrace(compilation, method, block);
            foreach (var call in block.Operations.OfType<IExpressionStatementOperation>().Select(s => s.Operation).OfType<IInvocationOperation>())
            {
                if (!AttributeContracts.IsSpec(call.TargetMethod) || call.Arguments.Length != 1)
                {
                    continue;
                }

                var argument = Unwrap(call.Arguments[0].Value);
                switch (call.TargetMethod.Name)
                {
                    case "Ensures" when argument is IAnonymousFunctionOperation lambda:
                        trace.ensures.Add(lambda);
                        break;
                    case "State" when argument is IAnonymousFunctionOperation valid:
                        trace.state = valid;
                        break;
                    case "Step":
                        trace.step = argument;
                        break;
                }
            }

            var transition = method.GetAttributes().FirstOrDefault(a => a.AttributeClass?.Name == "TransitionAttribute");
            if (transition != null)
            {
                int Number(string key) => transition.NamedArguments.Where(a => a.Key == key).Select(a => a.Value.Value as int? ?? 0).FirstOrDefault();
                trace.initial = Number("InitialState");
                trace.states = Number("StateCount");
                trace.actions = Number("ActionCount");
            }

            return trace;
        }

        /// <summary>The paths through the method, for a message about a rule that is not shown on all of them.</summary>
        public SourcePath Paths(Ir.IrRule rule) => SourcePath.Whole(rule, method, body);

        private static IBlockOperation? Body(IMethodSymbol method, Compilation compilation)
            => method.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is { } syntax && compilation.ContainsSyntaxTree(syntax.SyntaxTree)
                && compilation.GetSemanticModel(syntax.SyntaxTree).GetOperation(syntax) is IMethodBodyOperation whole ? whole.BlockBody ?? whole.ExpressionBody : null;

        /// <summary>
        /// Where the method leaves for these objects, or null if the source text does not say it clearly. The arguments begin with
        /// <c>this</c> for an instance method; their objects are changed as the method does it.
        /// </summary>
        /// <param name="returned">Whether the method returned a value, so that it left at a return statement.</param>
        public Place? Leaves(IReadOnlyList<object?> arguments, bool returned)
        {
            var environment = new Dictionary<ISymbol, object>(SymbolEqualityComparer.Default);
            List<object> values;
            try
            {
                values = arguments.Select(FromHeap).ToList();
            }
            catch (Stop)
            {
                return returned ? OnlyReturn() : null;
            }

            if (!method.IsStatic)
            {
                environment[method] = values[0];
                values.RemoveAt(0);
            }

            for (var i = 0; i < values.Count; i++)
            {
                environment[method.Parameters[i]] = values[i];
            }

            try
            {
                return Run(body.Operations, environment, method, 0) is { } reached ? At(reached.Syntax) : null;
            }
            catch (Stop)
            {
                return returned ? OnlyReturn() : null;
            }
        }

        /// <summary>The return statement of a method that has one. A method that returned left there, whatever it called before.</summary>
        private Place? OnlyReturn()
        {
            var returns = Returns(body).Take(2).ToList();
            return returns.Count == 1 ? At(returns[0].Syntax) : null;
        }

        private static IEnumerable<IOperation> Returns(IOperation operation)
            => operation is IReturnOperation { ReturnedValue: { } } ? new[] { operation }
                : operation is IAnonymousFunctionOperation || operation is ILocalFunctionOperation ? Enumerable.Empty<IOperation>() : operation.ChildOperations.SelectMany(Returns);

        /// <summary>The place of a clause for the message.</summary>
        public static Place At(Location location) => At(location.SourceTree!.GetRoot().FindNode(location.SourceSpan, getInnermostNodeForTie: true));

        /// <summary>The value of a field for the reader, with the name of an enum value.</summary>
        public string DisplayField(Ir.IrField field, string value)
        {
            var type = compilation.GetTypeByMetadataName(field.DeclaringType.Replace('/', '+'))?.GetMembers().OfType<IFieldSymbol>().FirstOrDefault(f => f.MetadataName == field.Name)?.Type;
            return type is null ? value : Display(type, value);
        }

        /// <summary>The members of an enum as the compiler saw them, or null if the name does not stand for exactly one enum.</summary>
        public IReadOnlyDictionary<string, long>? EnumMembers(string metadataName)
            => compilation.GetTypeByMetadataName(metadataName.Replace('/', '+')) is { TypeKind: TypeKind.Enum } type
                ? type.GetMembers().OfType<IFieldSymbol>().Where(f => f.HasConstantValue).ToDictionary(f => f.Name, f => Member(f))
                : null;

        /// <summary>The value of an enum member as 64 bits; one of a <c>ulong</c> enum beyond <c>long.MaxValue</c> is negative here, as in the metadata reader.</summary>
        private static long Member(IFieldSymbol member) => member.ConstantValue is ulong large ? unchecked((long)large) : Convert.ToInt64(member.ConstantValue, CultureInfo.InvariantCulture);

        // A Nullable with a value is this value here, one without is null; a string is its number.
        private static object FromHeap(object? value) => value is Ir.IrObject at && (at.Type.StartsWith(Optional, StringComparison.Ordinal) || at.Type == Ir.IrText.Field.DeclaringType) ? FromHeap(at.Type == Ir.IrText.Field.DeclaringType ? at.Fields[Ir.IrText.Field] : at.Fields.Values.Single()) : value is Ir.IrValue scalar ? scalar.Type == Ir.IrType.Bool ? (object)scalar.IsTrue : scalar.Type == Ir.IrType.BigInteger ? (object)scalar.Number : Ir.IrNumber.Int64.Contains(scalar.Number) ? (long)scalar.Number : throw new Stop() : value ?? Null;

        private static object? ToHeap(object value)
            => value is bool flag ? Ir.IrValue.Of(flag) : value is long number ? Ir.IrValue.Of(number) : value is BigInteger big ? Ir.IrValue.Of(Ir.IrType.BigInteger, big) : ReferenceEquals(value, Null) ? null : value;

        /// <summary>Explains the input <paramref name="arguments"/> with the value returned by the DLL.</summary>
        public Explanation Explain(IReadOnlyList<string> arguments, string actual)
        {
            var explanation = new Explanation();
            if (arguments.Count != method.Parameters.Length)
            {
                return explanation;
            }

            var environment = new Dictionary<ISymbol, object>(SymbolEqualityComparer.Default);
            for (var i = 0; i < arguments.Count; i++)
            {
                var value = Parse(arguments[i], method.Parameters[i].Type);
                if (value is null)
                {
                    return explanation;
                }

                environment[method.Parameters[i]] = value;
            }

            try
            {
                // The clauses below speak about the parameters as passed, also if the method changes them.
                var reached = Run(body.Operations, new Dictionary<ISymbol, object>(environment, SymbolEqualityComparer.Default), method, 0);
                if (reached != null)
                {
                    explanation.Return = At(reached.Syntax);
                }
            }
            catch (Stop)
            {
            }

            var delivered = Parse(actual, method.ReturnType);
            if (delivered is null)
            {
                return explanation;
            }

            explanation.Return ??= OnlyReturn();

            if (step != null)
            {
                try
                {
                    var expected = Evaluate(step, environment);
                    if (!Equals(expected, delivered))
                    {
                        explanation.Clause = At(step.Syntax);
                        explanation.Expected = Display(method.ReturnType, Show(expected));
                    }
                }
                catch (Overflow)
                {
                    explanation.Clause = At(step.Syntax);
                    explanation.ClauseOverflows = true;
                }
                catch (Stop)
                {
                }
            }

            foreach (var clause in ensures)
            {
                if (explanation.Clause != null)
                {
                    break;
                }

                try
                {
                    if (Holds(clause, environment, delivered))
                    {
                        continue;
                    }

                    explanation.Clause = At(clause.Syntax);
                    if (delivered is bool flag && ensures.All(other => Holds(other, environment, !flag)))
                    {
                        explanation.Expected = Show(!flag);
                    }
                }
                catch (Overflow) when (explanation.Clause is null)
                {
                    explanation.Clause = At(clause.Syntax);
                    explanation.ClauseOverflows = true;
                }
                catch (Stop)
                {
                }
            }

            if (initial >= 0 && step != null && environment[method.Parameters[0]] is long target && environment[method.Parameters[1]] is long last)
            {
                explanation.Sequence = Sequence((int)target, (int)last, Show(delivered));
            }

            return explanation;
        }

        private bool Holds(IAnonymousFunctionOperation clause, Dictionary<ISymbol, object> environment, object result)
        {
            var scope = new Dictionary<ISymbol, object>(environment, SymbolEqualityComparer.Default);
            scope[clause.Symbol.Parameters[0]] = result;
            return Run(clause.Body.Operations, scope, clause.Symbol, 0) is IReturnOperation { ReturnedValue: { } value } && Evaluate(value, scope) is bool holds && holds;
        }

        /// <summary>
        /// Shortest sequence of actions that, according to <c>Spec.Step</c>, leads from the initial state to the state of the
        /// counterexample. The successor state is in the lowest four bits of the expected value.
        /// </summary>
        private string? Sequence(int target, int last, string delivered)
        {
            if (states < 1 || states > 64 || actions < 1 || actions > 64 || target < 0 || target >= states)
            {
                return null;
            }

            int? Next(int from, int action)
            {
                var scope = new Dictionary<ISymbol, object>(SymbolEqualityComparer.Default)
                {
                    [method.Parameters[0]] = (long)from,
                    [method.Parameters[1]] = (long)action,
                };
                try
                {
                    if (state != null && !Holds(state, scope, (long)from))
                    {
                        return null;
                    }

                    var value = Evaluate(step!, scope);
                    return value is long wide && wide >= 0 ? (int)(wide < 16 ? wide : wide & 15) : (int?)null;
                }
                catch (Stop)
                {
                    return null;
                }
            }

            var previous = new Dictionary<int, (int From, int Action)>();
            var queue = new Queue<int>();
            queue.Enqueue(initial);
            var seen = new HashSet<int> { initial };
            while (queue.Count > 0 && !seen.Contains(target))
            {
                var from = queue.Dequeue();
                for (var action = 0; action < actions; action++)
                {
                    if (Next(from, action) is int to && to < states && seen.Add(to))
                    {
                        previous[to] = (from, action);
                        queue.Enqueue(to);
                    }
                }
            }

            if (!seen.Contains(target))
            {
                return null;
            }

            var steps = new List<string>();
            for (var at = target; at != initial; at = previous[at].From)
            {
                steps.Add(ActionName(previous[at].Action) + " -> state " + at);
            }

            steps.Reverse();
            return "start in state " + initial + (steps.Count == 0 ? "" : ", " + string.Join(", ", steps)) + ", then " + ActionName(last) + ": returns " + delivered;
        }

        /// <summary>The name of the constant with which the method compares the action, otherwise the number.</summary>
        private string ActionName(int action)
        {
            var parameter = method.Parameters[1];
            foreach (var compare in body.Descendants().OfType<IBinaryOperation>())
            {
                if (compare.OperatorKind != BinaryOperatorKind.Equals && compare.OperatorKind != BinaryOperatorKind.NotEquals)
                {
                    continue;
                }

                foreach (var (variable, constant) in new[] { (compare.LeftOperand, compare.RightOperand), (compare.RightOperand, compare.LeftOperand) })
                {
                    if (Unwrap(variable) is IParameterReferenceOperation reference && SymbolEqualityComparer.Default.Equals(reference.Parameter, parameter)
                        && Unwrap(constant) is IFieldReferenceOperation field && field.Field.HasConstantValue && field.Field.ConstantValue is int value && value == action)
                    {
                        return field.Field.Name;
                    }
                }
            }

            return "action " + action.ToString(CultureInfo.InvariantCulture);
        }

        /// <summary>The return or throw that the statements reach, or null if they run to their end.</summary>
        private IOperation? Run(IEnumerable<IOperation> statements, Dictionary<ISymbol, object> environment, IMethodSymbol owner, int depth)
        {
            foreach (var statement in statements)
            {
                IOperation? reached = null;
                switch (statement)
                {
                    case IReturnOperation returned:
                        return returned;
                    case IThrowOperation thrown:
                        return thrown;
                    case IExpressionStatementOperation { Operation: IThrowOperation thrown }:
                        return thrown;
                    case IBlockOperation block:
                        reached = Run(block.Operations, environment, owner, depth);
                        break;
                    case IConditionalOperation branch:
                        var taken = Evaluate(branch.Condition, environment, depth) is bool yes && yes ? branch.WhenTrue : branch.WhenFalse;
                        reached = taken is null ? null : Run(new[] { taken }, environment, owner, depth);
                        break;
                    case ITryOperation { Catches.Length: 0, Finally: { } last } guarded:
                        reached = Run(guarded.Body.Operations, environment, owner, depth);
                        // The value is computed before the finally runs, but here it is asked for afterwards.
                        if (depth > 0 && reached is IReturnOperation { ReturnedValue: { ConstantValue.HasValue: false } })
                        {
                            throw new Stop();
                        }

                        reached = Run(last.Operations, environment, owner, depth) ?? reached;
                        break;
                    case ISwitchOperation choice:
                        reached = Switch(choice, environment, owner, depth);
                        break;
                    case IBranchOperation { BranchKind: BranchKind.Break }:
                        throw new Break();
                    case IVariableDeclarationGroupOperation declarations:
                        foreach (var variable in declarations.Declarations.SelectMany(d => d.Declarators))
                        {
                            if ((variable.Initializer ?? ((IVariableDeclarationOperation)variable.Parent!).Initializer) is { } initializer)
                            {
                                environment[variable.Symbol] = Evaluate(initializer.Value, environment, depth);
                            }
                        }

                        break;
                    case IEmptyOperation _:
                    case ILocalFunctionOperation _:
                    case IExpressionStatementOperation { Operation: IInvocationOperation clause } when AttributeContracts.IsSpec(clause.TargetMethod):
                        break;
                    case IExpressionStatementOperation { Operation: IAssignmentOperation or IIncrementOrDecrementOperation } change:
                        Evaluate(change.Operation, environment, depth);
                        break;
                    case IExpressionStatementOperation { Operation: IInvocationOperation call }:
                        Call(call, environment, depth);
                        break;
                    default:
                        throw new Stop();
                }

                if (reached != null)
                {
                    return reached;
                }
            }

            return null;
        }

        private IOperation? Switch(ISwitchOperation choice, Dictionary<ISymbol, object> environment, IMethodSymbol owner, int depth)
        {
            var value = Evaluate(choice.Value, environment, depth);
            bool Selects(ICaseClauseOperation clause)
            {
                switch (clause)
                {
                    case ISingleValueCaseClauseOperation single:
                        return Same(value, Evaluate(single.Value, environment, depth));
                    case IPatternCaseClauseOperation pattern:
                        return Matches(value, pattern.Pattern, environment, depth) && (pattern.Guard is null || (bool)Evaluate(pattern.Guard, environment, depth));
                    case IDefaultCaseClauseOperation _:
                        return false;
                    default:
                        throw new Stop();
                }
            }

            var chosen = choice.Cases.FirstOrDefault(c => c.Clauses.Any(Selects)) ?? choice.Cases.FirstOrDefault(c => c.Clauses.Any(l => l is IDefaultCaseClauseOperation));
            try
            {
                return chosen is null ? null : Run(chosen.Body, environment, owner, depth);
            }
            catch (Break)
            {
                return null;
            }
        }

        private static bool Same(object left, object right) => left is Ir.IrObject || right is Ir.IrObject ? ReferenceEquals(left, right) : Equals(left, right);

        private bool Matches(object value, IPatternOperation pattern, Dictionary<ISymbol, object> environment, int depth)
        {
            switch (pattern)
            {
                case IDiscardPatternOperation _:
                    return true;
                case IConstantPatternOperation constant:
                    return Same(value, Evaluate(constant.Value, environment, depth));
                case INegatedPatternOperation not:
                    return !Matches(value, not.Pattern, environment, depth);
                case IBinaryPatternOperation both:
                    return both.OperatorKind == BinaryOperatorKind.And
                        ? Matches(value, both.LeftPattern, environment, depth) && Matches(value, both.RightPattern, environment, depth)
                        : Matches(value, both.LeftPattern, environment, depth) || Matches(value, both.RightPattern, environment, depth);
                case IRelationalPatternOperation relation:
                    return !ReferenceEquals(value, Null) && Operate(relation.OperatorKind, value, Evaluate(relation.Value, environment, depth), relation.Value.Type, false) is bool holds && holds;
                case IDeclarationPatternOperation { MatchesNull: true, DeclaredSymbol: { } variable }:
                    environment[variable] = value;
                    return true;
                case IDeclarationPatternOperation { MatchedType: { } type } declared:
                    return IsA(value, type) && Bind(declared.DeclaredSymbol, value, environment);
                case ITypePatternOperation named:
                    return IsA(value, named.MatchedType);
                case IRecursivePatternOperation { MatchedType: { } type, DeconstructionSubpatterns.IsEmpty: true } parts:
                    return IsA(value, type)
                        && parts.PropertySubpatterns.All(p => Matches(p.Member is IMemberReferenceOperation member && value is Ir.IrObject at ? Read(at, member) : throw new Stop(), p.Pattern, environment, depth))
                        && Bind(parts.DeclaredSymbol, value, environment);
                default:
                    throw new Stop();
            }
        }

        private static bool Bind(ISymbol? variable, object value, Dictionary<ISymbol, object> environment)
        {
            if (variable != null)
            {
                environment[variable] = value;
            }

            return true;
        }

        private static object Read(Ir.IrObject at, IMemberReferenceOperation member)
            => FieldOf(member) is { } field && at.Fields.TryGetValue(field, out var content)
                ? content is Ir.IrValue number && Binding.ContractBinder.IsBigInteger(member.Type) ? number.Number : FromHeap(content) : throw new Stop();

        /// <summary>Whether the object is one of the class. Of an abstract class it was made as one of a derived class, and which one is not known here.</summary>
        private bool IsA(object value, ITypeSymbol type)
        {
            if (ReferenceEquals(value, Null))
            {
                return false;
            }

            if (value is long or bool)
            {
                // What a pattern takes out of a Nullable; the compiler admits no other type of a value.
                return true;
            }

            if (value is not Ir.IrObject at || compilation.GetTypeByMetadataName(at.Type.Replace('/', '+')) is not { } made)
            {
                throw new Stop();
            }

            for (INamedTypeSymbol? up = made; up != null; up = up.BaseType)
            {
                if (SymbolEqualityComparer.Default.Equals(up, type))
                {
                    return true;
                }
            }

            return made.IsAbstract ? throw new Stop() : false;
        }

        /// <summary>Runs a called method whose source text is at hand, for its value and its changes to objects.</summary>
        private object Call(IInvocationOperation call, Dictionary<ISymbol, object> environment, int depth)
        {
            if (depth > 20 || call.IsVirtual || Body(call.TargetMethod, compilation) is not { } called)
            {
                throw new Stop();
            }

            var inner = new Dictionary<ISymbol, object>(SymbolEqualityComparer.Default);
            if (call.Instance != null)
            {
                inner[call.TargetMethod] = Evaluate(call.Instance, environment, depth);
            }

            foreach (var argument in call.Arguments)
            {
                inner[argument.Parameter!] = Evaluate(argument.Value, environment, depth);
            }

            // What throws there leaves this method in the middle of an expression.
            return Run(called.Operations, inner, call.TargetMethod, depth + 1) switch
            {
                IReturnOperation { ReturnedValue: { } value } => Evaluate(value, inner, depth + 1),
                IThrowOperation _ => throw new Stop(),
                _ => Null,
            };
        }

        private object Assign(IOperation target, object value, Dictionary<ISymbol, object> environment, int depth)
        {
            switch (target)
            {
                case ILocalReferenceOperation local:
                    environment[local.Local] = value;
                    return value;
                case IParameterReferenceOperation parameter:
                    environment[parameter.Parameter] = value;
                    return value;
                case IMemberReferenceOperation { Instance: { } owner } member when FieldOf(member) is { } field && Evaluate(owner, environment, depth) is Ir.IrObject at:
                    at.Fields[field] = ToHeap(value);
                    return value;
                default:
                    throw new Stop();
            }
        }

        /// <summary>The constant a <c>static readonly</c> field starts with; null if it is none or a static constructor can give it another value.</summary>
        private IOperation? Initial(IFieldSymbol field)
            => field.ContainingType.StaticConstructors.All(c => c.IsImplicitlyDeclared)
                && field.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is VariableDeclaratorSyntax { Initializer: { } start } && compilation.ContainsSyntaxTree(start.SyntaxTree)
                && compilation.GetSemanticModel(start.SyntaxTree).GetOperation(start) is IFieldInitializerOperation { Value: { ConstantValue.HasValue: true } value } ? value : null;

        private static Ir.IrField? FieldOf(IMemberReferenceOperation member)
            => (member is IPropertyReferenceOperation property ? Binding.ObjectTranslator.Stored(property.Property) : (member as IFieldReferenceOperation)?.Field) is { } field
                ? new Ir.IrField(Binding.ContractBinder.MetadataName(field.ContainingType), field.MetadataName)
                : null;

        private object Evaluate(IOperation operation, Dictionary<ISymbol, object> environment, int depth = 0)
        {
            operation = Unwrap(operation);
            if (operation.ConstantValue.HasValue)
            {
                switch (operation.ConstantValue.Value)
                {
                    case bool flag:
                        return flag;
                    case int narrow:
                        return (long)narrow;
                    case long wide:
                        return wide;
                    case sbyte or byte or short or ushort or uint:
                        return Convert.ToInt64(operation.ConstantValue.Value, CultureInfo.InvariantCulture);
                    case string text:
                        return Ir.IrText.Number(text);
                    case null:
                        return Null;
                }
            }

            if (Exact(operation, environment, depth) is { } exact)
            {
                return exact;
            }

            switch (operation)
            {
                case IParameterReferenceOperation parameter when environment.TryGetValue(parameter.Parameter, out var value):
                    return value;
                case IObjectCreationOperation { Type.OriginalDefinition.SpecialType: SpecialType.System_Nullable_T } optional:
                    return optional.Arguments.IsEmpty ? Null : Evaluate(optional.Arguments[0].Value, environment, depth);
                // A new object or delegate (unwrapped to its target) is not null; more is not known about it. Made from values alone it cannot have changed another one.
                case IObjectCreationOperation creation when creation.Arguments.All(a => Binding.ContractBinder.MapType(a.Value.Type) != null) && creation.Initializer is null:
                case IAnonymousFunctionOperation _:
                case IMethodReferenceOperation _:
                    return new object();
                case ILocalReferenceOperation local when environment.TryGetValue(local.Local, out var held):
                    return held;
                case IInstanceReferenceOperation _ when environment.FirstOrDefault(e => e.Key is IMethodSymbol).Value is { } self:
                    return self;
                case IFieldReferenceOperation { Field: { IsStatic: true, IsReadOnly: true } constant }:
                    return Evaluate(Initial(constant) ?? throw new Stop(), new Dictionary<ISymbol, object>(SymbolEqualityComparer.Default), depth);
                case IMemberReferenceOperation { Instance: { } owner } member when FieldOf(member) != null:
                    return Evaluate(owner, environment, depth) is Ir.IrObject at ? Read(at, member) : throw new Stop();
                case ISimpleAssignmentOperation assignment:
                    return Assign(assignment.Target, Evaluate(assignment.Value, environment, depth), environment, depth);
                case ICompoundAssignmentOperation { OperatorMethod: null } compound when !Binding.ContractBinder.IsText(compound.Type):
                    return Assign(compound.Target, Lifted(compound.IsLifted, compound.OperatorKind, Evaluate(compound.Target, environment, depth), Evaluate(compound.Value, environment, depth), compound.Type, compound.IsChecked), environment, depth);
                case IIncrementOrDecrementOperation { OperatorMethod: null } step:
                    var before = Evaluate(step.Target, environment, depth);
                    var after = Assign(step.Target, Lifted(step.IsLifted, step.Kind == OperationKind.Increment ? BinaryOperatorKind.Add : BinaryOperatorKind.Subtract, before, 1L, step.Type, step.IsChecked), environment, depth);
                    return step.IsPostfix ? before : after;
                case IPropertyReferenceOperation { Instance: { } asked } has when Binding.ObjectTranslator.IsOptional(has.Property, "HasValue"):
                    return !ReferenceEquals(Evaluate(asked, environment, depth), Null);
                case IPropertyReferenceOperation { Instance: { } taken } value when Binding.ObjectTranslator.IsOptional(value.Property, "Value"):
                    return Evaluate(taken, environment, depth) is var there && ReferenceEquals(there, Null) ? throw new Stop() : there;
                case IInvocationOperation { Instance: { } read } call when Binding.ObjectTranslator.IsOptional(call.TargetMethod, "GetValueOrDefault"):
                    // The argument is evaluated before the call, also where the value is there.
                    var (some, otherwise) = (Evaluate(read, environment, depth),
                        call.Arguments.Length == 1 ? Evaluate(call.Arguments[0].Value, environment, depth) : Binding.ContractBinder.MapNumber(Binding.ContractBinder.OptionalValue(read.Type)) is null ? false : (object)0L);
                    return ReferenceEquals(some, Null) ? otherwise : some;
                case IInvocationOperation { TargetMethod: { Name: "Equals", ContainingType.SpecialType: SpecialType.System_String } } same when Binding.ObjectTranslator.IsOrdinal(same):
                    var texts = (same.Instance is { } text ? new[] { text } : new IOperation[0]).Concat(same.Arguments.Select(a => a.Value)).Select(o => Evaluate(o, environment, depth)).ToList();
                    return same.Instance != null && ReferenceEquals(texts[0], Null) ? throw new Stop() : texts[0].Equals(texts[1]);
                case IInvocationOperation { TargetMethod: { Name: "IsNullOrEmpty", ContainingType.SpecialType: SpecialType.System_String } } empty:
                    return Evaluate(empty.Arguments[0].Value, environment, depth) is var content && (ReferenceEquals(content, Null) || content.Equals(Ir.IrText.Number("")));
                case ICoalesceOperation choice when Binding.ContractBinder.OptionalValue(choice.Value.Type) != null || Binding.ContractBinder.IsText(choice.Value.Type):
                    return Evaluate(choice.Value, environment, depth) is var first && !ReferenceEquals(first, Null) ? first : Evaluate(choice.WhenNull, environment, depth);
                case IInvocationOperation call:
                    return Call(call, environment, depth);
                case IIsTypeOperation test:
                    return IsA(Evaluate(test.ValueOperand, environment, depth), test.TypeOperand) != test.IsNegated;
                case IIsPatternOperation test:
                    return Matches(Evaluate(test.Value, environment, depth), test.Pattern, environment, depth);
                case ISwitchExpressionOperation choose:
                    var subject = Evaluate(choose.Value, environment, depth);
                    var arm = choose.Arms.FirstOrDefault(a => Matches(subject, a.Pattern, environment, depth) && (a.Guard is null || (bool)Evaluate(a.Guard, environment, depth)));
                    return Evaluate((arm ?? throw new Stop()).Value, environment, depth);
                case IConversionOperation { OperatorMethod: null, Conversion: { IsReference: true, IsImplicit: true } } widening:
                    return Evaluate(widening.Operand, environment, depth);
                case IConversionOperation { OperatorMethod: null, Conversion.IsReference: true, Type: { } cast, IsTryCast: var quiet } narrowing:
                    var whole = Evaluate(narrowing.Operand, environment, depth);
                    return ReferenceEquals(whole, Null) || IsA(whole, cast) ? whole : quiet ? Null : throw new Stop();
                case IConversionOperation { OperatorMethod: null } conversion:
                    // Only what keeps the value; a narrowed or foreign value would lead to the wrong return.
                    var converted = Evaluate(conversion.Operand, environment, depth);
                    var target = Binding.ContractBinder.OptionalValue(conversion.Type);
                    if (target != null && ReferenceEquals(converted, Null))
                    {
                        return Null;
                    }

                    target ??= conversion.Type;
                    return Binding.ContractBinder.MapNumber(target) is { } into
                        ? converted is long number && into.Contains(number) ? converted : throw new Stop()
                        : converted is bool && Binding.ContractBinder.MapType(target) == Ir.IrType.Bool ? converted : throw new Stop();
                case IUnaryOperation { OperatorMethod: { } }:
                    // What an operator of the user does is not followed.
                    throw new Stop();
                case IUnaryOperation not when not.OperatorKind == UnaryOperatorKind.Not:
                    return Evaluate(not.Operand, environment, depth) is var denied && ReferenceEquals(denied, Null) ? Null : !(bool)denied;
                case IUnaryOperation minus when minus.OperatorKind == UnaryOperatorKind.Minus:
                    // Outside the range the DLL throws or wraps.
                    var operand = Evaluate(minus.Operand, environment, depth);
                    if (ReferenceEquals(operand, Null))
                    {
                        return Null;
                    }

                    var least = Binding.ContractBinder.Underlying(Binding.ContractBinder.OptionalValue(minus.Type) ?? minus.Type) == SpecialType.System_Int32 ? int.MinValue : long.MinValue;
                    return operand is not long present ? throw new Stop() : present == least ? throw Outside(minus.IsChecked) : -present;
                case IConditionalOperation choice when choice.WhenFalse != null:
                    return Evaluate((bool)Evaluate(choice.Condition, environment, depth) ? choice.WhenTrue : choice.WhenFalse, environment, depth);
                case IBinaryOperation { OperatorMethod: { } written } operators when operators.OperatorKind is BinaryOperatorKind.ConditionalAnd or BinaryOperatorKind.ConditionalOr
                    || (SymbolEqualityComparer.Default.Equals(written.ContainingAssembly, method.ContainingAssembly) && !Binding.ObjectTranslator.AsksForNull(operators)):
                    // Nor is what this one does, and whether two objects are the same does not answer it. A && on another type than bool is such an operator.
                    throw new Stop();
                case IBinaryOperation binary:
                    if (binary.OperatorKind == BinaryOperatorKind.ConditionalAnd)
                    {
                        return (bool)Evaluate(binary.LeftOperand, environment, depth) && (bool)Evaluate(binary.RightOperand, environment, depth);
                    }

                    if (binary.OperatorKind == BinaryOperatorKind.ConditionalOr)
                    {
                        return (bool)Evaluate(binary.LeftOperand, environment, depth) || (bool)Evaluate(binary.RightOperand, environment, depth);
                    }

                    // Another operator on strings makes a new one, whose number is not known.
                    if (Binding.ContractBinder.IsText(binary.Type))
                    {
                        throw new Stop();
                    }

                    return Lifted(binary.IsLifted, binary.OperatorKind, Evaluate(binary.LeftOperand, environment, depth), Evaluate(binary.RightOperand, environment, depth), binary.Type, binary.IsChecked);
                default:
                    throw new Stop();
            }
        }

        /// <summary>The described operations of BigInteger (ADR-36); null for any other operation. Here such a value is a boxed <c>BigInteger</c>.</summary>
        private object? Exact(IOperation operation, Dictionary<ISymbol, object> environment, int depth)
        {
            BigInteger Number(IOperation operand) => Evaluate(operand, environment, depth) switch
            {
                BigInteger big => big,
                long number => number,
                _ => throw new Stop(),
            };

            switch (operation)
            {
                case IObjectCreationOperation _ when Binding.ContractBinder.IsBigInteger(operation.Type):
                    throw new Stop();
                case IDefaultValueOperation _ when Binding.ContractBinder.IsBigInteger(operation.Type):
                case IPropertyReferenceOperation { Instance: null, Property: { Name: "Zero" } constant } when Binding.ContractBinder.IsBigInteger(constant.ContainingType):
                    return BigInteger.Zero;
                case IPropertyReferenceOperation { Instance: null, Property: { Name: "One" } constant } when Binding.ContractBinder.IsBigInteger(constant.ContainingType):
                    return BigInteger.One;
                case IPropertyReferenceOperation { Instance: { } asked, Property: { Name: "IsZero" or "IsOne" } property } when Binding.ContractBinder.IsBigInteger(property.ContainingType):
                    return Number(asked) == (property.Name == "IsOne" ? 1 : 0);
                case IConversionOperation { OperatorMethod: { } method } conversion when Binding.ContractBinder.IsBigInteger(method.ContainingType):
                    // A conversion back that does not fit throws.
                    var converted = Number(conversion.Operand);
                    return Binding.ContractBinder.IsBigInteger(conversion.Type) ? converted
                        : Binding.ContractBinder.MapNumber(conversion.Type) is Ir.IrNumber.Int32 or Ir.IrNumber.Int64 && Binding.ContractBinder.MapNumber(conversion.Type)!.Value.Contains(converted)
                            ? (object)(long)converted : throw new Stop();
                case IUnaryOperation { OperatorKind: UnaryOperatorKind.Minus, OperatorMethod: { } method } minus when Binding.ContractBinder.IsBigInteger(method.ContainingType):
                    return -Number(minus.Operand);
                case IBinaryOperation { OperatorMethod: { } method, IsLifted: false } binary when Binding.ContractBinder.IsBigInteger(method.ContainingType):
                    return Operate(binary.OperatorKind, Number(binary.LeftOperand), Number(binary.RightOperand));
                case ICompoundAssignmentOperation { OperatorMethod: { } method } compound when Binding.ContractBinder.IsBigInteger(method.ContainingType):
                    return Assign(compound.Target, Operate(compound.OperatorKind, Number(compound.Target), Number(compound.Value)), environment, depth);
                default:
                    return null;
            }
        }

        private static object Operate(BinaryOperatorKind what, BigInteger left, BigInteger right) => what switch
        {
            BinaryOperatorKind.Add => left + right,
            BinaryOperatorKind.Subtract => left - right,
            BinaryOperatorKind.Multiply => left * right,
            BinaryOperatorKind.Equals => left == right,
            BinaryOperatorKind.NotEquals => left != right,
            BinaryOperatorKind.LessThan => left < right,
            BinaryOperatorKind.LessThanOrEqual => left <= right,
            BinaryOperatorKind.GreaterThan => left > right,
            BinaryOperatorKind.GreaterThanOrEqual => left >= right,
            _ => throw new Stop(),
        };

        /// <summary>A checked operation overflows; an unchecked one wraps around, which is not computed here.</summary>
        private static Stop Outside(bool isChecked) => isChecked ? new Overflow() : new Stop();

        /// <summary>An operator whose operands may be missing. Then a comparison gives false, <c>false &amp; null</c> is false, <c>true | null</c> is true, and any other operator gives no value.</summary>
        private static object Lifted(bool isLifted, BinaryOperatorKind kind, object left, object right, ITypeSymbol? type, bool isChecked)
        {
            if (!isLifted || !(ReferenceEquals(left, Null) || ReferenceEquals(right, Null)))
            {
                return Operate(kind, left, right, Binding.ContractBinder.OptionalValue(type) ?? type, isChecked);
            }

            if (kind is BinaryOperatorKind.And or BinaryOperatorKind.Or)
            {
                var decides = kind == BinaryOperatorKind.Or;
                return Equals(left, decides) || Equals(right, decides) ? decides : Null;
            }

            return kind == BinaryOperatorKind.Equals ? ReferenceEquals(left, right)
                : kind == BinaryOperatorKind.NotEquals ? !ReferenceEquals(left, right)
                : type!.SpecialType == SpecialType.System_Boolean ? false : Null;
        }

        private static object Operate(BinaryOperatorKind kind, object left, object right, ITypeSymbol? type, bool isChecked)
        {
            if (left is Ir.IrObject || right is Ir.IrObject || ReferenceEquals(left, Null) || ReferenceEquals(right, Null))
            {
                return kind == BinaryOperatorKind.Equals ? ReferenceEquals(left, right) : kind == BinaryOperatorKind.NotEquals ? !ReferenceEquals(left, right) : throw new Stop();
            }

            if (left is bool a && right is bool b)
            {
                switch (kind)
                {
                    case BinaryOperatorKind.Equals:
                        return a == b;
                    case BinaryOperatorKind.NotEquals:
                        return a != b;
                }

                throw new Stop();
            }

            if (!(left is long x) || !(right is long y))
            {
                throw new Stop();
            }

            // A result beyond long.MaxValue exists in ulong, but is not computed here.
            var range = Binding.ContractBinder.MapNumber(type) ?? Ir.IrNumber.Int64;
            long Fit(long result) => range.Contains(result) ? result : throw Outside(isChecked);
            try
            {
                switch (kind)
                {
                    case BinaryOperatorKind.Add:
                        return Fit(checked(x + y));
                    case BinaryOperatorKind.Subtract:
                        return Fit(checked(x - y));
                    case BinaryOperatorKind.Multiply:
                        return Fit(checked(x * y));
                    case BinaryOperatorKind.Equals:
                        return x == y;
                    case BinaryOperatorKind.NotEquals:
                        return x != y;
                    case BinaryOperatorKind.LessThan:
                        return x < y;
                    case BinaryOperatorKind.LessThanOrEqual:
                        return x <= y;
                    case BinaryOperatorKind.GreaterThan:
                        return x > y;
                    case BinaryOperatorKind.GreaterThanOrEqual:
                        return x >= y;
                }
            }
            catch (OverflowException)
            {
                throw Outside(isChecked && range != Ir.IrNumber.UInt64);
            }

            throw new Stop();
        }

        private static IOperation Unwrap(IOperation operation)
        {
            while (true)
            {
                switch (operation)
                {
                    case IParenthesizedOperation parenthesized:
                        operation = parenthesized.Operand;
                        continue;
                    case IDelegateCreationOperation creation:
                        operation = creation.Target;
                        continue;
                    case IConversionOperation conversion when conversion.Conversion.IsIdentity || conversion.Operand is IAnonymousFunctionOperation:
                        operation = conversion.Operand;
                        continue;
                    default:
                        return operation;
                }
            }
        }

        private static object? Parse(string text, ITypeSymbol type)
        {
            if (type.SpecialType == SpecialType.System_Boolean)
            {
                return bool.TryParse(text, out var flag) ? flag : (object?)null;
            }

            if (Binding.ContractBinder.IsBigInteger(type))
            {
                return BigInteger.TryParse(text, NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture, out var big) ? big : (object?)null;
            }

            return long.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var number) ? number : (object?)null;
        }

        private static string Show(object value) => value is bool flag ? (flag ? "true" : "false") : Convert.ToString(value, CultureInfo.InvariantCulture) ?? "";

        /// <summary>A parameter value for the reader: <c>Red (0)</c> for a named enum value, <c>7 (no name in Color)</c> for another one.</summary>
        public string DisplayArgument(int index, string value) => index < method.Parameters.Length ? Display(method.Parameters[index].Type, value) : value;

        /// <summary>The same for the returned value; the name of an exception stays as it is.</summary>
        public string DisplayResult(string value) => Display(method.ReturnType, value);

        private static string Display(ITypeSymbol type, string value)
        {
            type = Binding.ContractBinder.OptionalValue(type) ?? type;
            if (type.TypeKind != TypeKind.Enum || !long.TryParse(value, NumberStyles.Integer, CultureInfo.InvariantCulture, out var number))
            {
                return value;
            }

            var member = type.GetMembers().OfType<IFieldSymbol>().FirstOrDefault(f => f.HasConstantValue && Member(f) == number);
            return member is null ? value + " (no name in " + type.Name + ")" : member.Name + " (" + value + ")";
        }

        internal static Place At(SyntaxNode node)
        {
            var span = node.GetLocation().GetLineSpan();
            var text = string.Join(" ", node.ToString().Split(new[] { ' ', '\t', '\r', '\n' }, StringSplitOptions.RemoveEmptyEntries));
            return new Place
            {
                File = span.Path,
                Line = span.StartLinePosition.Line + 1,
                Column = span.StartLinePosition.Character + 1,
                Text = text.Length > 120 ? text.Substring(0, 120) + "..." : text,
            };
        }
    }
}

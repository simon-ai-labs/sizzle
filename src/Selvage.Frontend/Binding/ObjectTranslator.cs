namespace Selvage.Frontend.Binding
{
    /// <summary>
    /// Translates the clauses of a rule about objects. In addition to the language of values it reads fields and
    /// automatic properties of <c>this</c>, of parameters and of the result, compares references and knows
    /// <c>Spec.Old</c>. Every place read becomes an observation, and the expression refers to its position.
    /// </summary>
    internal partial class ObjectTranslator : ExpressionTranslator
    {
        private readonly IMethodSymbol _method;
        private List<IrObservation> _observations = new List<IrObservation>();
        private Dictionary<IrObservation, int> _indices = new Dictionary<IrObservation, int>();
        private IParameterSymbol? _result;
        private bool _ensures;
        private bool _old;
        private bool _asksForNull;

        public ObjectTranslator(string rule, IrTarget target, IMethodSymbol method, System.Action<Diagnostic> report)
            : base(rule, target, report)
        {
            _method = method;
        }

        /// <summary>For code of the method in place of a clause: it reads the values before the call, and the given observations keep their positions.</summary>
        protected ObjectTranslator(IrTarget target, IMethodSymbol method, IEnumerable<IrObservation> observations)
            : this(method.Name, target, method, _ => { })
        {
            _old = true;
            foreach (var observation in observations)
            {
                Observe(observation);
            }
        }

        public IReadOnlyList<IrObservation> Observations => _observations;

        public void ObserveParameters()
        {
            for (var i = 0; i < _target.Parameters.Count; i++)
            {
                Observe(IrObservation.Value(new IrPlace(i, new IrField[0], true), _target.Parameters[i]));
            }
        }

        /// <summary>That no argument that is a struct is null; <c>null</c> without such an argument.</summary>
        public IrExpr? Structs()
        {
            return _method.Parameters.Where(p => ContractBinder.IsStruct(p.Type, _method.ContainingAssembly))
                .Select(p => Not(Observe(IrObservation.IsNull(new IrPlace(Argument(p), new IrField[0], true)))))
                .Aggregate((IrExpr?)null, (all, one) => all is null ? one : IrExpr.Binary(IrOp.And, IrType.Bool, false, all, one));
        }

        /// <summary>Whether what is being read lies in <c>Spec.Old</c>.</summary>
        protected bool ReadsOld => _old;

        protected int Argument(IParameterSymbol parameter) => parameter.Ordinal + (_target.IsInstance ? 1 : 0);

        /// <summary>The value of a clause at a loop, or <c>null</c> after a diagnostic. It may name the values before the call.</summary>
        protected IrExpr? TranslateLoopClause(IInvocationOperation clause)
        {
            _ensures = true;
            _old = false;
            return Translate(((IReturnOperation)((IAnonymousFunctionOperation)ContractBinder.Unwrap(clause.Arguments[0].Value)).Body.Operations[0]).ReturnedValue!);
        }

        /// <summary>The condition of a Spec call, or <c>null</c> after a diagnostic.</summary>
        public IrExpr? TranslateClause(IOperation? operation)
        {
            if (!(operation is IInvocationOperation clause))
            {
                // With a dynamic argument the call itself is bound only at run time.
                _report(Diagnostic.Create(SelDiagnostics.Dynamic, ((InvocationExpressionSyntax)operation!.Syntax).ArgumentList.Arguments[0].GetLocation(), _rule));
                return null;
            }

            _ensures = clause.TargetMethod.Name == "Ensures";
            _old = !_ensures;
            var argument = ContractBinder.Unwrap(clause.Arguments[0].Value);
            if (argument is IAnonymousFunctionOperation lambda)
            {
                _result = lambda.Symbol.Parameters.FirstOrDefault();
                argument = ((IReturnOperation)lambda.Body.Operations[0]).ReturnedValue!;
            }

            return Translate(argument);
        }

        /// <summary>Each kind of operation has a method of its own; one switch over all of them would be compiled into several times as many branches.</summary>
        protected override IrExpr? Translate(IOperation op)
        {
            switch (op)
            {
                case IInvocationOperation call:
                    return OfCall(call);

                case IPropertyReferenceOperation property:
                    return OfProperty(property);

                case IBinaryOperation binary:
                    return OfBinary(binary);

                case ICoalesceOperation choice when ContractBinder.OptionalValue(choice.Value.Type) != null && ContractBinder.MapType(choice.Type) != null:
                    return Optional(choice.Value) is not { } first || Translate(choice.WhenNull) is not { } second ? null
                        : first.Value.Type == second.Type ? IrExpr.Cond(second.Type, first.IsNull, second, first.Value)
                        : Refuse(op);

                case IIsPatternOperation { Pattern: IConstantPatternOperation pattern } test when IsNull(pattern.Value):
                    return Compare(test.Value, pattern.Value, false);

                case IIsPatternOperation { Pattern: INegatedPatternOperation { Pattern: IConstantPatternOperation pattern } } test when IsNull(pattern.Value):
                    return Compare(test.Value, pattern.Value, true);

                case IParameterReferenceOperation _:
                case IFieldReferenceOperation { ConstantValue: { HasValue: false } }:
                case IArrayElementReferenceOperation _:
                case IInstanceReferenceOperation _:
                    return OfPlace(op);

                default:
                    return base.Translate(op);
            }
        }

        private IrExpr? OfCall(IInvocationOperation call)
        {
            if (IsMarker(call, "SameValues") || IsMarker(call, "SameValuesInAnyOrder"))
            {
                return SameValues(call, IsMarker(call, "SameValuesInAnyOrder"));
            }

            if (IsOld(call))
            {
                return Old(call, () => Translate(call.Arguments[0].Value));
            }

            if (IsCall(call, "Equals", SpecialType.System_String) && call.TargetMethod.IsStatic && IsOrdinal(call))
            {
                return EqualTexts(call.Arguments[0].Value, call.Arguments[1].Value);
            }

            if (IsCall(call, "IsNullOrEmpty", SpecialType.System_String))
            {
                return Text(call.Arguments[0].Value) is { } asked ? IrExpr.Cond(IrType.Bool, asked.IsNull, IrExpr.Bool(true), IsEmpty(asked)) : null;
            }

            if (IsCall(call, "ReferenceEquals", SpecialType.System_Object))
            {
                return Compare(call.Arguments[0].Value, call.Arguments[1].Value, false);
            }

            if (IsOptional(call.TargetMethod, "GetValueOrDefault"))
            {
                var content = ContractBinder.OptionalValue(call.TargetMethod.ContainingType)!;
                return Optional(call.Instance!) is not { } maybe || (call.Arguments.Length == 0 ? Zero(content) : Translate(call.Arguments[0].Value)) is not { } otherwise
                    ? null : IrExpr.Cond(maybe.Value.Type, Evaluated(otherwise, maybe.IsNull), otherwise, maybe.Value);
            }

            return base.Translate(call);
        }

        private IrExpr? OfProperty(IPropertyReferenceOperation property)
        {
            if (IsLength(property.Property))
            {
                return Text(property.Instance!) is { } ruler ? Existing(property.Instance!, ruler.IsNull, ruler.Length) : null;
            }

            if (property.Property is { Name: "Length", ContainingType.SpecialType: SpecialType.System_Array })
            {
                return Into(property, property.Instance!, IrArray.Length) is { } counted ? Observe(IrObservation.Value(counted, IrType.Int32)) : null;
            }

            if (IsOptional(property.Property, "HasValue") || IsOptional(property.Property, "Value"))
            {
                return Optional(property.Instance!) is not { } known ? null
                    : property.Property.Name == "Value" ? Existing(property.Instance!, known.IsNull, known.Value) : Not(known.IsNull);
            }

            return ContractBinder.IsBigInteger(property.Property.ContainingType) || property.ConstantValue.HasValue ? base.Translate(property) : OfPlace(property);
        }

        private IrExpr? OfBinary(IBinaryOperation binary)
        {
            var (left, right) = (binary.LeftOperand, binary.RightOperand);
            var isUnequal = binary.OperatorKind == BinaryOperatorKind.NotEquals;
            var isComparison = isUnequal || binary.OperatorKind == BinaryOperatorKind.Equals;
            if (isComparison && ContractBinder.IsText(left.Type) && ContractBinder.IsText(right.Type))
            {
                return EqualTexts(left, right) is not { } texts ? null : isUnequal ? Not(texts) : texts;
            }

            if (IsRecordWithNull(binary) && !AsksForNull(binary))
            {
                _report(Diagnostic.Create(SelDiagnostics.OverloadedOperator, binary.Syntax.GetLocation(), _rule, binary.OperatorMethod!.Name,
                    "; the record is not sealed, or it or a base record has an Equals written by hand, which can say that an object equals null. 'is null' asks whether the object is there"));
                return null;
            }

            if (binary.OperatorMethod != null)
            {
                return IsRecordWithNull(binary) ? Compare(left, right, isUnequal) : base.Translate(binary);
            }

            if (binary.IsLifted && ContractBinder.MapType(binary.Type) != null && !IsNull(left) && !IsNull(right))
            {
                return Lifted(binary);
            }

            return isComparison && (IsReference(left) || IsReference(right)) ? Compare(left, right, isUnequal) : base.Translate(binary);
        }

        /// <summary>The value a parameter, the result, a field, a property or an entry of an array has.</summary>
        private IrExpr? OfPlace(IOperation op)
        {
            if (op is IParameterReferenceOperation { Parameter: var p } && SymbolEqualityComparer.Default.Equals(p, _result) && _target.Result.Scalar is { } returned)
            {
                if (_old)
                {
                    Unsupported(op.Syntax, "Spec.Old of the result, which does not exist before the call");
                    return null;
                }

                return IrExpr.Result(returned);
            }

            if (PlaceOf(op) is not { } place)
            {
                return null;
            }

            if (ContractBinder.MapType(op.Type) is { } type)
            {
                return Observe(IrObservation.Value(place, type));
            }

            Unsupported(op.Syntax, "a reference as a value: " + Describe(op));
            return null;
        }

        /* Nullable (ADR-20) */

        /// <summary>
        /// A <c>Nullable</c> in a clause: whether it is null, and its value, which exists only if it is not. The first is an error wherever C# throws
        /// while it computes the <c>Nullable</c>; whoever does not ask for the value relies on it.
        /// </summary>
        private readonly struct OptionalExpr
        {
            public OptionalExpr(IrExpr isNull, IrExpr value)
            {
                IsNull = isNull; Value = value;
            }

            public IrExpr IsNull { get; }
            public IrExpr Value { get; }
        }

        /// <summary>Whether this is the member of <c>Nullable</c> itself. A member of an extension block has the same receiver, can have the same name, and is code of the user.</summary>
        internal static bool IsOptional(ISymbol member, string name) => member.Name == name && ContractBinder.OptionalValue(member.ContainingType) != null;

        private static IrExpr Not(IrExpr condition) => IrExpr.Unary(IrOp.Not, IrType.Bool, false, condition);

        private static IrExpr Zero(ITypeSymbol type) => ContractBinder.MapType(type) is { } scalar && scalar != IrType.Bool ? IrExpr.Const(scalar, "0") : IrExpr.Bool(false);

        /// <summary>The condition, and an error wherever the operand is one: C# evaluates the operand, also where the condition does not need it.</summary>
        private IrExpr Evaluated(IrExpr operand, IrExpr condition)
            => CanFail(operand) ? IrExpr.Binary(IrOp.And, IrType.Bool, false, IrExpr.Binary(IrOp.Eq, IrType.Bool, false, operand, operand), condition) : condition;

        /// <summary>Whether the expression can be an error. The clauses where it cannot keep their contract as it is.</summary>
        private bool CanFail(IrExpr e) => e.Kind == IrKind.Param ? _observations[e.Index].Places.Any(CanFail) : Throws(e) || e.Children.Any(CanFail);

        /// <summary>A place behind a reference that can be null. <c>this</c> and a struct never are.</summary>
        private bool CanFail(IrPlace place)
            => place.Fields.Count > (place.Root == 0 && _target.IsInstance || _method.Parameters.Any(p => Argument(p) == place.Root && ContractBinder.IsStruct(p.Type, _method.ContainingAssembly)) ? 1 : 0);

        /// <summary>Whether the operator itself can be an error: checked arithmetic, and a division unless the divisor is a constant that fits every dividend.</summary>
        private static bool Throws(IrExpr e) => e.Checked || e.Op is IrOp.Div or IrOp.Rem && !(e.Children[1] is { Kind: IrKind.Const, Value: not ("0" or "-1") });

        /// <summary>
        /// What C# reads of a <c>Nullable</c> or a string only if it is not null, and an error if it is. A place that is null gives that error itself;
        /// the constant null has nothing to read, so the quotient by zero stands for it.
        /// </summary>
        private static IrExpr Existing(IOperation op, IrExpr isNull, IrExpr value)
        {
            if (!NamesNull(op))
            {
                return value;
            }

            var number = value.Type == IrType.Bool ? IrType.Int32 : value.Type;
            var missing = IrExpr.Binary(IrOp.Div, number, false, IrExpr.Const(number, "0"), IrExpr.Const(number, "0"));
            return IrExpr.Cond(value.Type, isNull, value.Type == IrType.Bool ? IrExpr.Binary(IrOp.Eq, IrType.Bool, false, missing, missing) : missing, value);
        }

        /// <summary>Whether the constant null is one of the operands the value comes from; the condition of a conditional is none.</summary>
        private static bool NamesNull(IOperation op) => IsNull(op) || op.ChildOperations.Skip(op is IConditionalOperation ? 1 : 0).Any(NamesNull);

        private IrExpr? Refuse(IOperation op)
        {
            Unsupported(op.Syntax, Describe(op));
            return null;
        }

        private OptionalExpr? Optional(IOperation op)
        {
            var value = ContractBinder.OptionalValue(op.Type)!;
            switch (op)
            {
                case IParenthesizedOperation parenthesized:
                    return Optional(parenthesized.Operand);

                case IConversionOperation { OperatorMethod: null } nothing when IsNull(nothing):
                    return new OptionalExpr(IrExpr.Bool(true), Zero(value));

                case IConversionOperation { OperatorMethod: null } conversion:
                    var from = ContractBinder.OptionalValue(conversion.Operand.Type);
                    var inner = from != null ? Optional(conversion.Operand)
                        : Translate(conversion.Operand) is { } content ? new OptionalExpr(Evaluated(content, IrExpr.Bool(false)), content) : (OptionalExpr?)null;
                    if (inner is not { } known)
                    {
                        return null;
                    }

                    if (Converted(known.Value, from ?? conversion.Operand.Type, value) is { } converted)
                    {
                        return new OptionalExpr(known.IsNull, converted);
                    }

                    Refuse(op);
                    return null;

                case IConditionalOperation { WhenFalse: { } no } choice:
                    return Translate(choice.Condition) is { } condition && Optional(choice.WhenTrue) is { } first && Optional(no) is { } second ? Either(condition, first, second) : null;

                case IBinaryOperation { OperatorMethod: null, IsLifted: true } binary when OperatorOf(binary, value) is { } arithmetic && value.SpecialType != SpecialType.System_Boolean:
                    if (Optional(binary.LeftOperand) is not { } left || Optional(binary.RightOperand) is not { } right || Combine(binary, arithmetic, left.Value, right.Value) is not { } sum)
                    {
                        return null;
                    }

                    var missing = Evaluated(right.IsNull, IrExpr.Binary(IrOp.Or, IrType.Bool, false, left.IsNull, right.IsNull));
                    return new OptionalExpr(Throws(sum) ? IrExpr.Binary(IrOp.Or, IrType.Bool, false, missing, Evaluated(sum, IrExpr.Bool(false))) : missing, sum);

                default:
                    return PlaceOf(op) is { } place ? new OptionalExpr(Observe(IrObservation.IsNull(place)),
                        Observe(IrObservation.Value(place.Then(ContractBinder.OptionalField(value)), ContractBinder.MapType(value)!.Value))) : null;
            }
        }

        /* Strings (ADR-21) */

        /// <summary>A string in a clause: whether it is null, and the number and the length of its text, which exist only if it is not.</summary>
        private readonly struct TextExpr
        {
            public TextExpr(IrExpr isNull, IrExpr number, IrExpr length)
            {
                IsNull = isNull; Number = number; Length = length;
            }

            public IrExpr IsNull { get; }
            public IrExpr Number { get; }
            public IrExpr Length { get; }
        }

        private static IrExpr IsEmpty(TextExpr text) => IrExpr.Binary(IrOp.Eq, IrType.Bool, false, text.Length, IrExpr.Int32(0));

        /// <summary>
        /// Two strings that are not null are equal if they have the same length and, unless they are empty, the same number, as the described comparisons say it.
        /// For the empty text the length alone decides.
        /// </summary>
        private static IrExpr SameText(TextExpr one, TextExpr other)
        {
            var literal = one.Number.Text ?? other.Number.Text;
            var numbers = IrExpr.Binary(IrOp.Eq, IrType.Bool, false, one.Number, other.Number);
            return literal == "" ? IsEmpty(one.Number.Text is null ? one : other)
                : IrExpr.Cond(IrType.Bool, IrExpr.Binary(IrOp.Eq, IrType.Bool, false, one.Length, other.Length), literal != null ? numbers : IrExpr.Cond(IrType.Bool, IsEmpty(one), IrExpr.Bool(true), numbers), IrExpr.Bool(false));
        }

        /// <summary>Two strings are equal if both are null or both have the same text.</summary>
        private IrExpr? EqualTexts(IOperation left, IOperation right)
            => Text(left) is { } one && Text(right) is { } other
                ? IrExpr.Cond(IrType.Bool, one.IsNull, other.IsNull, IrExpr.Cond(IrType.Bool, other.IsNull, IrExpr.Bool(false), SameText(one, other))) : null;

        private TextExpr? Text(IOperation op)
        {
            op = ContractBinder.Unwrap(op);
            if (op.ConstantValue is { HasValue: true, Value: var constant })
            {
                return constant is string text ? new TextExpr(IrExpr.Bool(false), IrExpr.Literal(text), IrExpr.Int32(text.Length)) : new TextExpr(IrExpr.Bool(true), IrExpr.Int64(0), IrExpr.Int32(0));
            }

            switch (op)
            {
                case IBinaryOperation { OperatorKind: BinaryOperatorKind.Add, OperatorMethod: null } _:
                case IInterpolatedStringOperation _:
                case IInvocationOperation call when IsConcat(call) || (IsOld(call) && !(ContractBinder.Unwrap(call.Arguments[0].Value) is IParameterReferenceOperation or IFieldReferenceOperation or IPropertyReferenceOperation)):
                    return Join(op)?.Read(Taken, Either);

                case IConditionalOperation { WhenFalse: { } no } choice:
                    return Translate(choice.Condition) is { } condition && Text(choice.WhenTrue) is { } first && Text(no) is { } second ? Either(condition, first, second) : null;

                // Another type on the left becomes a string by a user-defined conversion, which stands nowhere in the clause.
                case ICoalesceOperation choice when ContractBinder.IsText(choice.Value.Type):
                    return Text(choice.Value) is { } value && Text(choice.WhenNull) is { } otherwise ? Either(value.IsNull, otherwise, value) : null;

                default:
                    return PlaceOf(op) is { } place ? At(place) : null;
            }
        }

        /* Joined texts (ADR-31) */

        /// <summary>A text that is joined, or a choice between two of them: a part that is a choice moves out of the join.</summary>
        private sealed class JoinedExpr
        {
            private readonly IrExpr? condition;
            private readonly JoinedExpr? first;
            private readonly JoinedExpr? second;
            private readonly IrJoined? text;
            private readonly bool isJoin;

            /// <param name="isJoin">Whether the text comes out of a join and so is never null.</param>
            public JoinedExpr(IrJoined text, bool isJoin = false)
            {
                this.text = text; this.isJoin = isJoin;
            }

            public JoinedExpr(IrExpr condition, JoinedExpr first, JoinedExpr second)
            {
                this.condition = condition; this.first = first; this.second = second;
            }

            public JoinedExpr With(JoinedExpr right) => condition != null ? new JoinedExpr(condition, first!.With(right), second!.With(right))
                : right.condition != null ? new JoinedExpr(right.condition, With(right.first!), With(right.second!))
                : new JoinedExpr(IrJoined.Join(text!, right.text!), true);

            /// <summary>What the join of this text alone is: the empty text for null.</summary>
            public JoinedExpr Alone() => condition != null ? new JoinedExpr(condition, first!.Alone(), second!.Alone()) : new JoinedExpr(text!, true);

            public TextExpr Read(System.Func<IrJoined, bool, TextExpr> taken, System.Func<IrExpr, TextExpr, TextExpr, TextExpr> either)
                => condition is null ? taken(text!, isJoin) : either(condition, first!.Read(taken, either), second!.Read(taken, either));
        }

        /// <summary>The join of a single part is what <c>a ?? ""</c> says.</summary>
        private TextExpr Taken(IrJoined text, bool isJoin)
        {
            if (text.IsLiteral)
            {
                return text.Text is null && !isJoin ? new TextExpr(IrExpr.Bool(true), IrExpr.Int64(0), IrExpr.Int32(0)) : Named(text.Text ?? "");
            }

            if (text.Place is null)
            {
                var number = Observe(IrObservation.Joined(text, false));
                var length = Observe(IrObservation.Joined(text, true));
                return new TextExpr(Evaluated(length, IrExpr.Bool(false)), number, length);
            }

            var single = At(text.Place);
            return isJoin ? Either(single.IsNull, Named(""), single) : single;
        }

        private static TextExpr Named(string text) => new TextExpr(IrExpr.Bool(false), IrExpr.Literal(text), IrExpr.Int32(text.Length));

        private TextExpr At(IrPlace place) => new TextExpr(Observe(IrObservation.IsNull(place)), Observe(IrObservation.Value(place.Then(IrText.Field), IrType.Int64)),
            IrExpr.Binary(IrOp.BitAnd, IrType.Int32, false, Observe(IrObservation.Value(place.Then(IrText.Length), IrType.Int32)), IrExpr.Int32(IrText.LengthMask)));

        /// <summary>
        /// A text joined as the C# compiler joins it, so that the rule and the code name the same steps: the parts of nested <c>+</c> and interpolation in one row, neighbouring
        /// constants as one, and constants that are null or empty left out. The arguments of <c>string.Concat</c> stay as they are written, and so do the parts of a text the
        /// compiler builds piece by piece (<see cref="Pieces"/>).
        /// </summary>
        private JoinedExpr? Join(IOperation op)
        {
            op = ContractBinder.Unwrap(op);
            if (IsConstant(op, out var constant))
            {
                return new JoinedExpr(IrJoined.Of(constant));
            }

            switch (op)
            {
                case IInvocationOperation call when IsOld(call):
                    return Old(call, () => Join(call.Arguments[0].Value));

                case IInvocationOperation call when IsConcat(call):
                    return Row(call.Arguments.OrderBy(a => a.Parameter!.Ordinal).Select(a => Join(a.Value)).ToList());

                case IOperation _ when Pieces(op) is { } pieces:
                    if (!IsBuiltByRuntime(op.SemanticModel!.Compilation))
                    {
                        Unsupported(op.Syntax, "an interpolated string for which the project has a DefaultInterpolatedStringHandler of its own");
                        return null;
                    }

                    return Row(pieces.Select(Piece).ToList());

                case IBinaryOperation { OperatorKind: BinaryOperatorKind.Add, OperatorMethod: null } _:
                case IInterpolatedStringOperation _:
                    var parts = new List<IOperation>();
                    Flatten(op, parts);
                    var row = new List<JoinedExpr?>();
                    string? constants = null;
                    foreach (var part in parts)
                    {
                        if (IsConstant(part, out var text))
                        {
                            constants += text;
                            continue;
                        }

                        if (!string.IsNullOrEmpty(constants))
                        {
                            row.Add(new JoinedExpr(IrJoined.Of(constants)));
                        }

                        constants = null;
                        row.Add(ContractBinder.IsText(part.Type) ? Join(part) : RefuseJoin(part));
                    }

                    if (!string.IsNullOrEmpty(constants))
                    {
                        row.Add(new JoinedExpr(IrJoined.Of(constants)));
                    }

                    return row.Count == 0 ? new JoinedExpr(IrJoined.Of("")) : Row(row);

                case IConditionalOperation { WhenFalse: { } no } choice:
                    return Translate(choice.Condition) is { } condition && Join(choice.WhenTrue) is { } first && Join(no) is { } second ? new JoinedExpr(condition, first, second) : null;

                case ICoalesceOperation choice when ContractBinder.IsText(choice.Value.Type):
                    return Text(choice.Value) is { } value && Join(choice.WhenNull) is { } otherwise && Join(choice.Value) is { } kept ? new JoinedExpr(value.IsNull, otherwise, kept) : null;

                default:
                    return PlaceOf(op) is { } place ? new JoinedExpr(IrJoined.At(place)) : null;
            }
        }

        /// <summary>
        /// The parts of a text that the compiler builds with a <c>DefaultInterpolatedStringHandler</c> (ADR-40), or null for one it joins with <c>string.Concat</c>: an interpolation, or
        /// a sum of nothing but interpolations, with more than four parts, or with a hole that has no type, which only <c>null</c> does.
        /// </summary>
        private static List<IInterpolatedStringContentOperation>? Pieces(IOperation op)
        {
            var pieces = new List<IInterpolatedStringContentOperation>();
            return Collect(op) && (pieces.Count > 4 || pieces.Exists(p => p is IInterpolationOperation { Expression: var hole } && Written(hole).Type is null)) ? pieces : null;

            bool Collect(IOperation part)
            {
                part = ContractBinder.Unwrap(part);
                if (part is IInterpolatedStringOperation text)
                {
                    pieces.AddRange(text.Parts);
                    return true;
                }

                return part is IBinaryOperation { OperatorKind: BinaryOperatorKind.Add, OperatorMethod: null } sum && Collect(sum.LeftOperand) && Collect(sum.RightOperand);
            }

            static IOperation Written(IOperation hole) => hole is IConversionOperation { IsImplicit: true } conversion ? Written(conversion.Operand) : hole;
        }

        /// <summary>
        /// Whether the compiler takes the builder of .NET. A type of the same name in the project comes first, without a warning, and can do anything; with one in another library it
        /// is not said here which of them counts.
        /// </summary>
        private static bool IsBuiltByRuntime(Compilation compilation)
        {
            const string name = "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler";
            var core = compilation.GetSpecialType(SpecialType.System_Object).ContainingAssembly;
            return compilation.References.Select(compilation.GetAssemblyOrModuleSymbol).OfType<IAssemblySymbol>().Append(compilation.Assembly)
                .Select(a => a.GetTypeByMetadataName(name)).Where(t => t != null && compilation.IsSymbolAccessibleWithin(t, compilation.Assembly))
                .All(t => SymbolEqualityComparer.Default.Equals(t!.ContainingAssembly, core));
        }

        /// <summary>A part of such a text. Each one is a step of its own, also a constant.</summary>
        private JoinedExpr? Piece(IInterpolatedStringContentOperation piece)
        {
            // With an alignment or a format the hole is no longer the string itself.
            var value = piece switch { IInterpolatedStringTextOperation written => written.Text, IInterpolationOperation { Alignment: null, FormatString: null } hole => hole.Expression, _ => piece };
            return IsConstant(value, out var text) ? new JoinedExpr(IrJoined.Of(text ?? "")) : ContractBinder.IsText(value.Type) ? Join(value) : RefuseJoin(value);
        }

        private JoinedExpr? RefuseJoin(IOperation part)
        {
            Unsupported(part.Syntax, "a part of a joined text that is no string: " + Describe(part));
            return null;
        }

        private static JoinedExpr? Row(IReadOnlyList<JoinedExpr?> parts) => parts.Contains(null) ? null : parts.Count == 1 ? parts[0]!.Alone() : parts.Aggregate((all, next) => all!.With(next!));

        /// <summary>The operands of nested <c>+</c>, interpolation and <c>string.Concat</c> in the order in which they are joined.</summary>
        private static void Flatten(IOperation op, List<IOperation> parts)
        {
            op = ContractBinder.Unwrap(op);
            switch (op)
            {
                case { ConstantValue: { HasValue: true } }:
                case IOperation _ when Pieces(op) != null:
                    parts.Add(op);
                    break;
                case IBinaryOperation { OperatorKind: BinaryOperatorKind.Add, OperatorMethod: null } sum when ContractBinder.IsText(sum.Type):
                    Flatten(sum.LeftOperand, parts);
                    Flatten(sum.RightOperand, parts);
                    break;
                case IInvocationOperation call when IsConcat(call) && call.Arguments.Select(a => a.Parameter!.Ordinal).SequenceEqual(Enumerable.Range(0, call.Arguments.Length)):
                    foreach (var argument in call.Arguments)
                    {
                        Flatten(argument.Value, parts);
                    }

                    break;
                case IInterpolatedStringOperation text:
                    foreach (var part in text.Parts)
                    {
                        // With an alignment or a format the hole is no longer the string itself.
                        if (part is IInterpolationOperation { Alignment: null, FormatString: null } hole)
                        {
                            Flatten(hole.Expression, parts);
                        }
                        else
                        {
                            parts.Add(part is IInterpolatedStringTextOperation written ? written.Text : part);
                        }
                    }

                    break;
                default:
                    parts.Add(op);
                    break;
            }
        }

        /// <summary>A constant string, character or null. The compiler joins them itself.</summary>
        private static bool IsConstant(IOperation op, out string? text)
        {
            while (op is IConversionOperation { OperatorMethod: null, IsImplicit: true } conversion)
            {
                op = conversion.Operand;
            }

            var constant = op.ConstantValue;
            text = constant.HasValue ? constant.Value as string ?? (constant.Value as char?)?.ToString() : null;
            return constant.HasValue && (constant.Value is null || text != null);
        }

        /// <summary><c>string.Concat</c> of two, three or four strings.</summary>
        private static bool IsConcat(IInvocationOperation call) => IsCall(call, "Concat", SpecialType.System_String) && call.TargetMethod.Parameters is { Length: >= 2 and <= 4 } parameters && parameters.All(p => ContractBinder.IsText(p.Type));

        private static bool IsCall(IInvocationOperation call, string name, SpecialType type) => call.TargetMethod.Name == name && call.TargetMethod.ContainingType.SpecialType == type;

        private static bool IsLength(IPropertySymbol property) => property.Name == "Length" && ContractBinder.IsText(property.ContainingType);

        /// <summary>Whether <c>string.Equals</c> compares the texts as <c>==</c> does.</summary>
        internal static bool IsOrdinal(IInvocationOperation equals)
            => equals.TargetMethod.Parameters.Zip(equals.Arguments, (p, a) => ContractBinder.IsText(p.Type) || p.Type.Name == "StringComparison" && a.Value.ConstantValue is { HasValue: true, Value: (int)StringComparison.Ordinal }).All(o => o);

        private static OptionalExpr Either(IrExpr condition, OptionalExpr first, OptionalExpr second)
            => new OptionalExpr(IrExpr.Cond(IrType.Bool, condition, first.IsNull, second.IsNull), IrExpr.Cond(first.Value.Type, condition, first.Value, second.Value));

        private static TextExpr Either(IrExpr condition, TextExpr first, TextExpr second)
            => new TextExpr(IrExpr.Cond(IrType.Bool, condition, first.IsNull, second.IsNull), IrExpr.Cond(IrType.Int64, condition, first.Number, second.Number), IrExpr.Cond(IrType.Int32, condition, first.Length, second.Length));

        /// <summary>The value in the type of another <c>Nullable</c>, if that keeps every value.</summary>
        private static IrExpr? Converted(IrExpr value, ITypeSymbol? from, ITypeSymbol to)
        {
            var target = ContractBinder.MapType(to)!.Value;
            if (ContractBinder.MapNumber(to) is not { } wide || ContractBinder.MapNumber(from) is not { } narrow)
            {
                return value.Type == target ? value : null;
            }

            // The compiler has checked that a constant fits.
            return value.Kind == IrKind.Const ? wide.Contains(System.Numerics.BigInteger.Parse(value.Value!, System.Globalization.CultureInfo.InvariantCulture)) ? IrExpr.Const(target, value.Value!) : null
                : !IrTyping.Keeps(narrow, wide) ? null
                : value.Type == target ? value
                : target == IrType.Int64 ? IrExpr.Widen(value)
                : value.Type == IrType.UInt32 && target == IrType.UInt64 ? IrExpr.WidenUn(value) : null;
        }

        /// <summary>
        /// A comparison of two <c>Nullable</c>: equal are two without a value and two with the same; every order is false without a value, but only
        /// after C# has evaluated both sides.
        /// </summary>
        private IrExpr? Lifted(IBinaryOperation binary)
        {
            if (OperatorOf(binary, binary.LeftOperand.Type) is not { } op || !BindingDecisions.IsComparison(op))
            {
                return Refuse(binary);
            }

            if (Optional(binary.LeftOperand) is not { } left || Optional(binary.RightOperand) is not { } right || Combine(binary, op, left.Value, right.Value) is not { } values)
            {
                return null;
            }

            var otherwise = op == IrOp.Eq ? right.IsNull : op == IrOp.Ne ? Not(right.IsNull) : Evaluated(right.IsNull, IrExpr.Bool(false));
            return IrExpr.Cond(IrType.Bool, left.IsNull, otherwise, IrExpr.Cond(IrType.Bool, right.IsNull, IrExpr.Bool(op == IrOp.Ne), values));
        }

        private static bool IsOld(IInvocationOperation call) => IsMarker(call, "Old");

        private static bool IsMarker(IInvocationOperation call, string name)
            => call.TargetMethod.Name == name && AttributeContracts.IsSpec(call.TargetMethod);

        private T? Old<T>(IInvocationOperation call, System.Func<T?> read)
            where T : class
        {
            if (!_ensures)
            {
                _report(Diagnostic.Create(SelDiagnostics.IncompleteRule, call.Syntax.GetLocation(), _rule, "Spec.Old belongs in Spec.Ensures; a precondition always reads the values before the call"));
                return null;
            }

            var before = _old;
            _old = true;
            var value = read();
            _old = before;
            return value;
        }

        /// <summary>The <c>==</c> or <c>!=</c> that the compiler writes for a record, with null. Between two objects it compares the content, which is not part of the language.</summary>
        private static bool IsRecordWithNull(IBinaryOperation binary)
            => binary.OperatorMethod is { IsImplicitlyDeclared: true, ContainingType: { IsRecord: true } } && (IsNull(binary.LeftOperand) || IsNull(binary.RightOperand));

        /// <summary>
        /// Whether such a comparison is the test of the reference. The operator asks the virtual <c>Equals</c> of the object, and one written by hand
        /// can say that an object equals null. It can stand in a base record, whose <c>Equals</c> the one of the compiler asks first, or in a derived
        /// record, also in one of another assembly.
        /// </summary>
        internal static bool AsksForNull(IBinaryOperation binary)
        {
            if (!IsRecordWithNull(binary) || !binary.OperatorMethod!.ContainingType.IsSealed)
            {
                return false;
            }

            for (var record = binary.OperatorMethod.ContainingType; record is { IsRecord: true }; record = record.BaseType)
            {
                if (record.GetMembers("Equals").Any(m => !m.IsImplicitlyDeclared))
                {
                    return false;
                }
            }

            return true;
        }

        /// <summary>
        /// The constant null, also behind conversions of the language that leave it null. A user-defined conversion can make anything of null,
        /// and one to a type without null throws.
        /// </summary>
        private static bool IsNull(IOperation op)
            => ContractBinder.Unwrap(op) is var value && (value is IConversionOperation conversion
                ? conversion is { OperatorMethod: null, Type: { IsReferenceType: true } or { OriginalDefinition: { SpecialType: SpecialType.System_Nullable_T } } } && IsNull(conversion.Operand)
                : value.ConstantValue is { HasValue: true, Value: null });

        private static bool IsReference(IOperation op) => ContractBinder.MapType(op.Type) is null && op.Type?.TypeKind != TypeKind.Dynamic;

        private IrExpr? Compare(IOperation left, IOperation right, bool negate)
        {
            if (IsNull(left))
            {
                (left, right) = (right, left);
            }

            // Whether two equal strings are the same object is not known.
            if (!IsNull(right) && (IsHiddenText(left) || IsHiddenText(right)))
            {
                return Refuse(IsHiddenText(left) ? left : right);
            }

            if (ContractBinder.IsText(left.Type) && IsNull(right))
            {
                return Text(left) is not { } text ? null : negate ? Not(text.IsNull) : text.IsNull;
            }

            // About an object of no class of the assembly, such as the one a lock is taken on, a rule can ask whether it is there.
            _asksForNull = IsNull(right);
            var first = PlaceOf(left);
            _asksForNull = false;
            IrExpr? equal = null;
            if (IsNull(right))
            {
                equal = first is null ? null : Observe(IrObservation.IsNull(first));
            }
            else if (PlaceOf(right) is { } second && first != null)
            {
                equal = Observe(IrObservation.Same(first, second));
            }

            return equal is null ? null : negate ? IrExpr.Unary(IrOp.Not, IrType.Bool, false, equal) : equal;
        }

        /// <summary>A string, also where it is passed as an object.</summary>
        private static bool IsHiddenText(IOperation op)
            => ContractBinder.IsText(op.Type) || op is IConversionOperation conversion && IsHiddenText(conversion.Operand) || op is IParenthesizedOperation parenthesized && IsHiddenText(parenthesized.Operand);

        protected IrExpr Observe(IrObservation observation)
        {
            if (!_indices.TryGetValue(observation, out var index))
            {
                index = _observations.Count;
                _indices.Add(observation, index);
                _observations.Add(observation);
            }

            return IrExpr.Param(index, observation.Type);
        }

        /// <summary>The place an expression names, or <c>null</c> after a diagnostic.</summary>
        protected virtual IrPlace? PlaceOf(IOperation op)
        {
            switch (op)
            {
                case IParenthesizedOperation parenthesized:
                    return PlaceOf(parenthesized.Operand);

                case IConversionOperation { OperatorMethod: null, Conversion: { IsReference: true, IsImplicit: true } } widening:
                    return PlaceOf(widening.Operand);

                case IInvocationOperation call when IsOld(call):
                    return Old(call, () => PlaceOf(call.Arguments[0].Value));

                case IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ContainingTypeInstance }:
                    return Root(op, 0);

                case IParameterReferenceOperation { Parameter: var parameter }:
                    if (SymbolEqualityComparer.Default.Equals(parameter, _result))
                    {
                        if (_old)
                        {
                            Unsupported(op.Syntax, "Spec.Old of the result, which does not exist before the call");
                            return null;
                        }

                        return Root(op, IrPlace.ResultRoot);
                    }

                    // A parameter of a primary constructor lives in a field that has no name in C#.
                    if (!SymbolEqualityComparer.Default.Equals(parameter.ContainingSymbol, _method))
                    {
                        _report(Diagnostic.Create(SelDiagnostics.Capture, op.Syntax.GetLocation(), _rule, parameter.Name));
                        return null;
                    }

                    return Root(op, Argument(parameter));

                case IFieldReferenceOperation { Instance: { } owner, Field: var field }:
                    return Along(op, owner, field);

                case IArrayElementReferenceOperation entry:
                    if (entry.Indices.Length != 1 || !(entry.Indices[0].ConstantValue is { HasValue: true, Value: int index and >= 0 and <= IrArray.MaxIndex }))
                    {
                        Unsupported(op.Syntax, "an entry of an array at an index that is no constant from 0 to " + IrArray.MaxIndex.ToString(System.Globalization.CultureInfo.InvariantCulture));
                        return null;
                    }

                    return Into(op, entry.ArrayReference, IrArray.Entry(index));

                case IPropertyReferenceOperation { Instance: { } owner, Property: var property }:
                    if (Stored(property) is { } backing)
                    {
                        return Along(op, owner, backing);
                    }

                    _report(Diagnostic.Create(SelDiagnostics.UnknownCall, op.Syntax.GetLocation(), _rule, op.Syntax.ToString()));
                    return null;

                case IFieldReferenceOperation _:
                    _report(Diagnostic.Create(SelDiagnostics.Capture, op.Syntax.GetLocation(), _rule, op.Syntax.ToString()));
                    return null;

                case IInvocationOperation _:
                case IPropertyReferenceOperation _:
                case IObjectCreationOperation _:
                    _report(Diagnostic.Create(SelDiagnostics.UnknownCall, op.Syntax.GetLocation(), _rule, op.Syntax.ToString()));
                    return null;

                default:
                    Unsupported(op.Syntax, Describe(op));
                    return null;
            }
        }

        /// <summary>An argument or the result itself. What is passed does not change, so there is no other value of it before the call.</summary>
        private IrPlace? Root(IOperation op, int root)
        {
            var slot = root == IrPlace.ResultRoot ? _target.Result : _target.Arguments[root];
            if (slot.Scalar is null && slot.Element is null && ContractBinder.OptionalValue(op.Type) is null && !ContractBinder.IsText(op.Type) && !ContractBinder.IsObject(op.Type, _method.ContainingAssembly))
            {
                Unsupported(op.Syntax, Describe(op));
                return null;
            }

            return new IrPlace(root, new IrField[0], root != IrPlace.ResultRoot);
        }

        /// <summary>The length or an entry of the array that <paramref name="owner"/> names (ADR-29).</summary>
        private IrPlace? Into(IOperation op, IOperation owner, IrField step)
        {
            while (owner is IParenthesizedOperation or IConversionOperation { OperatorMethod: null, Conversion: { IsReference: true, IsImplicit: true } })
            {
                owner = owner is IConversionOperation widening ? widening.Operand : ((IParenthesizedOperation)owner).Operand;
            }

            if (owner is IInvocationOperation call && IsOld(call))
            {
                Unsupported(op.Syntax, "an array after Spec.Old; write Spec.Old around the whole access");
                return null;
            }

            _asksForNull = false;
            if (PlaceOf(owner) is not { } place)
            {
                return null;
            }

            if (!ContractBinder.IsArray(owner.Type, _method))
            {
                Unsupported(op.Syntax, Describe(op) + " on " + owner.Type?.ToDisplayString());
                return null;
            }

            return new IrPlace(place.Root, place.Fields.Concat(new[] { step }).ToList(), _old);
        }

        private IrPlace? Along(IOperation op, IOperation owner, IFieldSymbol field)
        {
            while (owner is IParenthesizedOperation parenthesized)
            {
                owner = parenthesized.Operand;
            }

            if (owner is IInvocationOperation call && IsOld(call))
            {
                Unsupported(op.Syntax, "a field after Spec.Old; write Spec.Old around the whole access");
                return null;
            }

            var plain = _asksForNull && field.Type.SpecialType == SpecialType.System_Object;
            _asksForNull = false;
            if (PlaceOf(owner) is not { } place)
            {
                return null;
            }

            if (!ContractBinder.IsObject(field.ContainingType, _method.ContainingAssembly) || field.RefKind != RefKind.None || ContractBinder.IsStruct(field.Type, _method.ContainingAssembly)
                || (!plain && !ContractBinder.IsArray(field.Type, _method) && ContractBinder.Outside("", field.Type, _method, true) != null))
            {
                Unsupported(op.Syntax, Describe(op) + " of type " + field.Type.ToDisplayString());
                return null;
            }

            return new IrPlace(place.Root, place.Fields.Concat(new[] { new IrField(ContractBinder.MetadataName(field.ContainingType), field.MetadataName) }).ToList(), _old);
        }

        /// <summary>
        /// The field a property reads: the hidden one of an automatic property, or the one its getter names and does nothing else.
        /// <c>null</c> for a property with other code, and for a virtual one, which a derived class can replace.
        /// </summary>
        internal static IFieldSymbol? Stored(IPropertySymbol property)
        {
            if (property.IsStatic || property.IsVirtual || property.IsAbstract || property.IsOverride || property.IsIndexer)
            {
                return null;
            }

            // A clause names the declaring half of a partial property, whose accessors have no code; what the getter does stands in the
            // implementing half. The property of a constructed type does not know its halves.
            var declared = property.OriginalDefinition;
            var written = declared.PartialImplementationPart ?? declared;
            switch (written.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax())
            {
                case PropertyDeclarationSyntax { ExpressionBody: { } arrow }:
                    return Named(property, arrow.Expression);

                case PropertyDeclarationSyntax { AccessorList: { } list } when list.Accessors.FirstOrDefault(a => a.Keyword.ValueText == "get") is { } getter
                    && (getter.Body != null || getter.ExpressionBody != null):
                    return Named(property, getter.ExpressionBody?.Expression
                        ?? (getter.Body!.Statements.Count == 1 && getter.Body.Statements[0] is ReturnStatementSyntax { Expression: { } returned } ? returned : null));

                // A property of a primary constructor of a record is declared by the parameter itself. The one hidden field of a partial
                // property belongs to the half with the initializer, and without one to the implementing half.
                default:
                    return property.ContainingType.GetMembers().OfType<IFieldSymbol>().FirstOrDefault(f => f.AssociatedSymbol?.OriginalDefinition is { } owner
                        && (SymbolEqualityComparer.Default.Equals(owner, declared) || SymbolEqualityComparer.Default.Equals(owner, written)));
            }
        }

        /// <summary>
        /// The instance field that <c>_name</c> or <c>this._name</c> means in this getter. No local name can hide it. A private field of a base
        /// class is not what the name means, and a field of another type is converted on the way.
        /// </summary>
        private static IFieldSymbol? Named(IPropertySymbol property, ExpressionSyntax? expression)
        {
            var name = (expression is MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax _ } access ? access.Name : expression) as IdentifierNameSyntax;
            for (var at = property.ContainingType; name != null && at != null; at = at.BaseType)
            {
                if (at.GetMembers(name.Identifier.ValueText) is { Length: > 0 } members)
                {
                    return members[0] is IFieldSymbol { IsStatic: false, IsConst: false } field && SymbolEqualityComparer.Default.Equals(field.Type, property.Type)
                        && (field.DeclaredAccessibility != Accessibility.Private || SymbolEqualityComparer.Default.Equals(at, property.ContainingType)) ? field : null;
                }
            }

            return null;
        }
    }
}

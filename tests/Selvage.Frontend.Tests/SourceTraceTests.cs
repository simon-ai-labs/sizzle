namespace Selvage.Frontend.Tests;

/// <summary>The explanation of a counterexample at the source: reached return, violated clause, expected value, action sequence.</summary>
[TestClass]
public sealed class SourceTraceTests
{
    private const string Amounts = """
        using Selvage;
        public static class Amounts
        {
            [Verify]
            public static long Outstanding(long total, long paid)
            {
                Spec.Requires(total >= 0L && paid >= 0L);
                Spec.Ensures((long result) => result >= 0L);
                Spec.Ensures((long result) => total >= paid ? result == checked(total - paid) : result == 0L);
                if (total > paid)
                {
                    return checked(total - paid);
                }

                return 0L;
            }

            public static long Pick(long a, bool flag)
            {
                {
                    if (flag) { if (a > 10L) { return 10L; } }
                    else { return -a; }
                }
                if (!flag) { return 1L; }
                return a;
            }

            public static long Twice(long a) => checked(a * 2L);

            public static long Local(long a)
            {
                Spec.Ensures((long r) => r == a);
                var copy = a;
                return copy;
            }

            public static long Loop(long a)
            {
                Spec.Ensures((long r) => r == a);
                for (var i = 0; i < 1; i++) { }
                return a;
            }

            public static long Loops(long a)
            {
                Spec.Ensures((long r) => r == a);
                for (var i = 0; i < 1; i++) { if (a > 5L) return 7L; }
                return a;
            }

            public static long Changed(long a)
            {
                Spec.Ensures((long r) => r == a);
                a = checked(a + 1L);
                return a;
            }

            public static bool MaySend(bool open, bool approved)
            {
                Spec.Ensures((bool allowed) => allowed == (open && approved));
                return open || approved;
            }

            public static bool Torn(bool open)
            {
                Spec.Ensures((bool r) => r == open);
                Spec.Ensures((bool r) => r != open);
                return open;
            }

            public static long Wide(long a)
            {
                return checked(a
                    + 1000000000000000001L + 1000000000000000002L + 1000000000000000003L + 1000000000000000004L
                    + 1000000000000000005L + 1000000000000000006L + 1000000000000000007L + 1000000000000000008L);
            }

            [System.Runtime.InteropServices.DllImport("native")]
            public static extern long Native(long a);
        }
        """;

    private const string Objects = """
        using System;
        using Selvage;
        public enum Mode { Open, Closed }
        public sealed class Box
        {
            private long _count;
            public Mode Mode;
            public Box? Next { get; private set; }

            public int Statement(int code)
            {
                switch (code)
                {
                    case 1: return 10;
                    case > 5 and < 9 when _count > 0L: return 11;
                    case 2: break;
                    default: return 12;
                }
                return 13;
            }

            public int Expression(int code)
            {
                var found = code switch { 1 or 2 => 20, not (> 0) => 21, var other when other == 3 => 22, _ => 23 };
                if (found == 20) { return 20; }
                if (found == 21) { return 21; }
                if (found == 22) { return 22; }
                return 23;
            }

            public int Shared(Box? other)
            {
                if (other is null) { return 30; }
                if (other == this) { return 31; }
                if (other.Mode == Mode.Closed && other.Next != null) { return 32; }
                return 33;
            }

            public int Changing(Box other)
            {
                _count += 2L;
                other._count++;
                Mode = Mode.Closed;
                other.Next = this;
                if (other.Next._count == 3L) { return 40; }
                if (_count == 4L) { return 41; }
                return 42;
            }

            public int Calls(long amount)
            {
                Add(amount);
                var twice = Doubled(_count);
                if (twice > 10L) { return 50; }
                return 51;
            }

            public int Locals(bool flag)
            {
                Func<long, long> add = value => checked(value + _count);
                int step;
                step = flag ? 1 : 2;
                if (step == 1) { return 60; }
                throw new InvalidOperationException();
            }

            public int Unknown(long amount)
            {
                if (Math.Abs(amount) > 3L) { return 70; }
                return 71;
            }

            public long Single(long amount) { var size = Math.Abs(amount); return size; }

            private void Add(long amount) { _count = checked(_count + amount); }
            private static long Doubled(long value) => checked(value * 2L);
        }
        """;

    private const string Kinds = """
        public abstract class Shape { public int Height { get; set; } }
        public sealed class Square : Shape { public int Width { get; set; } }
        public class Pole : Shape { public Shape? Top; }
        public sealed class Mast : Pole { public int Computed => 1; }
        public static class Shapes
        {
            public static int Is(Shape? shape)
            {
                if (shape is Square) { return 10; }
                if (!(shape is Pole)) { return 11; }
                if (shape is Mast mast && mast.Height > 3) { return 12; }
                return 13;
            }

            public static int Parts(Shape? shape)
            {
                if (shape is Square { Width: 1, Height: > 2 } square && square.Width == 1) { return 20; }
                if (shape is Pole { Top: Square { Width: 7 } }) { return 21; }
                if (shape is not (Square or Pole)) { return 22; }
                return 23;
            }

            public static int Computed(Shape shape)
            {
                if (shape is Mast { Computed: 1 }) { return 30; }
                return 31;
            }

            public static int As(Shape? shape)
            {
                var pole = shape as Pole;
                if (pole == null) { return 50; }
                if (((Mast)pole).Height == 3) { return 51; }
                return 52;
            }

            public static int Fresh(Shape shape)
            {
                var made = new object();
                if (made is Square) { return 40; }
                return 41;
            }
        }
        """;

    [TestMethod]
    public void ClassOfTheObjectChoosesTheReturn()
    {
        static IrObject Of(string type, long height = 0, long width = 0, IrObject? top = null) => new(1, type)
        {
            Fields =
            {
                [new("Shape", "<Height>k__BackingField")] = IrValue.Of(height), [new("Square", "<Width>k__BackingField")] = IrValue.Of(width), [new("Pole", "Top")] = top,
            },
        };
        static SourceTrace.Place? Leaves(string method, IrObject? shape) => Trace(Kinds, "Shapes", method).Leaves([shape], true);

        At(Leaves("Is", Of("Square")), Kinds, "return 10;");
        At(Leaves("Is", null), Kinds, "return 11;");
        At(Leaves("Is", Of("Mast", height: 4)), Kinds, "return 12;");
        At(Leaves("Is", Of("Mast", height: 3)), Kinds, "return 13;");
        At(Leaves("Is", Of("Pole", height: 4)), Kinds, "return 13;");
        At(Leaves("Parts", Of("Square", height: 3, width: 1)), Kinds, "return 20;");
        At(Leaves("Parts", Of("Square", height: 2, width: 1)), Kinds, "return 23;");
        At(Leaves("Parts", Of("Mast", top: Of("Square", width: 7))), Kinds, "return 21;");
        At(Leaves("Parts", Of("Mast")), Kinds, "return 23;");
        At(Leaves("Parts", null), Kinds, "return 22;");

        At(Leaves("As", null), Kinds, "return 50;");
        At(Leaves("As", Of("Square")), Kinds, "return 50;");
        At(Leaves("As", Of("Mast", height: 3)), Kinds, "return 51;");
        At(Leaves("As", Of("Mast")), Kinds, "return 52;");
        Assert.IsNull(Leaves("As", Of("Pole")), "The cast throws.");

        Assert.IsNull(Leaves("Is", Of("Shape")), "An abstract class stands for a derived one, and the source does not say which.");
        Assert.IsNull(Leaves("Computed", Of("Mast")), "The property is code of its own.");
        At(Leaves("Computed", Of("Pole")), Kinds, "return 31;");
        Assert.IsNull(Leaves("Fresh", Of("Pole")), "Nothing is known about a new object.");
    }

    [TestMethod]
    public void PartialPropertyOfAConstructedTypeIsReadAsItsImplementingHalfSays()
    {
        const string Source = """
            public partial class Holder<T>
            {
                public partial int Computed { get; set; } = 0;
                public partial int Computed { get => field + 1; set => field = value; }
                public partial int Stored { get; set; }
                public partial int Stored { get; set => field = value; }
            }
            public class Tens : Holder<int>
            {
                public int AskComputed() { if (Computed == 1) { return 10; } return 11; }
                public int AskStored() { if (Stored == 1) { return 20; } return 21; }
            }
            """;
        var one = new IrObject(1, "Tens") { Fields = { [new("Holder`1", "<Computed>k__BackingField")] = IrValue.Of(1L), [new("Holder`1", "<Stored>k__BackingField")] = IrValue.Of(1L) } };

        Assert.IsNull(Trace(Source, "Tens", "AskComputed").Leaves([one], true), "The getter returns 2, not the hidden field, and is code of its own.");
        At(Trace(Source, "Tens", "AskStored").Leaves([one], true), Source, "return 20;");
    }

    /// <summary>Only the clauses of Selvage do nothing. What another class named Spec does counts, on the trace and on the paths.</summary>
    [TestMethod]
    public void OwnClassNamedSpecIsNotTakenForTheClauses()
    {
        const string Source = """
            namespace Other { public static class Spec { public static void Requires(Coin c) { c.Count = 7; } } }
            public sealed class Coin { public int Count; }
            public static class Coins { public static int M(Coin c) { Other.Spec.Requires(c); if (c.Count == 7) { return 1; } return 2; } }
            """;
        var trace = Trace(Source, "Coins", "M");
        var one = new IrObject(1, "Coin") { Fields = { [new("Coin", "Count")] = IrValue.Of(3L) } };
        At(trace.Leaves([one], true), Source, "return 1;");

        var target = ContractBinder.TargetOf(TestSources.Method(TestSources.Compile(Source), "Coins", "M"))!;
        Assert.IsEmpty(trace.Paths(new IrRule("I01", target, null, IrExpr.Bool(true), [])).Branches(), "The value of the field after the call is not known.");
    }

    /// <summary>For a class without a value the operator still runs, and its result decides.</summary>
    [TestMethod]
    [DataRow("public static implicit operator int?(Money? m) => 7;", "(int?)m", null, DisplayName = "user-defined conversion of null")]
    [DataRow("public int? Cents;", "(int?)(object?)null", "return 1;", DisplayName = "conversion of the language")]
    public void NullStaysNullOnlyInAConversionOfTheLanguage(string member, string value, string? expected)
    {
        var source = "#nullable enable\npublic sealed class Money { " + member + " }\npublic static class Sums { public static int M(Money? m) { int? v = " + value + "; if (v == null) { return 1; } return 2; } }";
        var place = Trace(source, "Sums", "M").Leaves([null], true);
        if (expected is null)
        {
            Assert.IsNull(place, "The DLL returns 2; what the operator does is not followed.");
        }
        else
        {
            At(place, source, expected);
        }
    }

    /// <summary>A member of an extension block with the name of the one of <c>Nullable</c> does what its own code says.</summary>
    [TestMethod]
    [DataRow("a.GetValueOrDefault(5, 6) == 78", "return 1;")]
    [DataRow("a.GetValueOrDefault(5L) == 3", "return 2;")]
    [DataRow("a.GetValueOrDefault(5) == 3", "return 1;")]
    public void ExtensionMemberIsFollowedAndNotTakenForTheMemberOfNullable(string condition, string expected)
    {
        var source = "public static class Ext { extension(int? x) { public int GetValueOrDefault(int a, int b) => 78; public int GetValueOrDefault(long d) => 79; } }\n"
            + "public static class Sums { public static int M(int? a) { if (" + condition + ") { return 1; } return 2; } }";
        var three = new IrObject(0, "System.Nullable`1<System.Int32>") { Fields = { [new IrField("System.Nullable`1<System.Int32>", "value")] = IrValue.Of(3) } };
        Assert.AreEqual(expected, Trace(source, "Sums", "M").Leaves([three], true)?.Text);
    }

    /// <summary>What an operator of the assembly answers is its own business; the one the compiler writes for a sealed record asks for null.</summary>
    [TestMethod]
    [DataRow("sealed record Coin;", "a == null", "return 2;", DisplayName = "record")]
    [DataRow("sealed record Coin { public bool Equals(Coin? o) => true; public override int GetHashCode() => 0; }", "a == null", null, DisplayName = "record with an Equals of its own")]
    [DataRow("sealed record Coin { public bool Equals(Coin? o) => true; public override int GetHashCode() => 0; }", "a is null", "return 2;", DisplayName = "is null")]
    [DataRow("record Coin;", "a == null", null, DisplayName = "record that is not sealed")]
    [DataRow("sealed record Coin;", "a == new Coin()", null, DisplayName = "two records, by content")]
    [DataRow("sealed class Coin;", "a == null", "return 2;", DisplayName = "class")]
    [DataRow("sealed class Coin { public static bool operator ==(Coin? a, Coin? b) => true; public static bool operator !=(Coin? a, Coin? b) => false; }", "a == null", null, DisplayName = "class with an operator of its own")]
    [DataRow("sealed class Coin { public static bool operator !(Coin? a) => true; }", "!a", null, DisplayName = "operator on one object")]
    [DataRow("sealed class Coin { public static int operator -(Coin? a) => 1; }", "-a == 1", null, DisplayName = "minus of an object")]
    public void OperatorOfTheAssemblyIsNotTakenForTheTestOfTheReference(string type, string condition, string? expected)
    {
        var source = "#nullable enable\npublic " + type + "\npublic static class Coins { public static int M(Coin? a) { if (" + condition + ") { return 1; } return 2; } }";
        Assert.AreEqual(expected, Trace(source, "Coins", "M").Leaves([new IrObject(0, "Coin")], true)?.Text);
    }

    private static readonly IrField Count = new("Box", "_count"), Mode = new("Box", "Mode"), Next = new("Box", "<Next>k__BackingField");

    private static IrObject Box(int id, long count = 0, long mode = 0, IrObject? next = null)
        => new(id, "Box") { Fields = { [Count] = IrValue.Of(count), [Mode] = IrValue.Of(mode), [Next] = next } };

    private static void LeavesAt(string expected, string method, params object?[] arguments) => At(Trace(Objects, "Box", method).Leaves(arguments, true), Objects, expected);

    [TestMethod]
    public void SwitchAndPatternsLeadToTheReturnTheyChoose()
    {
        LeavesAt("return 10;", "Statement", Box(1), IrValue.Of(1L));
        LeavesAt("return 11;", "Statement", Box(1, count: 1), IrValue.Of(6L));
        LeavesAt("return 12;", "Statement", Box(1), IrValue.Of(6L));
        LeavesAt("return 12;", "Statement", Box(1, count: 1), IrValue.Of(9L));
        LeavesAt("return 13;", "Statement", Box(1), IrValue.Of(2L));
        LeavesAt("return 20;", "Expression", Box(1), IrValue.Of(2L));
        LeavesAt("return 21;", "Expression", Box(1), IrValue.Of(0L));
        LeavesAt("return 22;", "Expression", Box(1), IrValue.Of(3L));
        LeavesAt("return 23;", "Expression", Box(1), IrValue.Of(4L));
    }

    [TestMethod]
    public void ReferencesAreComparedByTheObjectTheyMean()
    {
        var self = Box(1);
        LeavesAt("return 30;", "Shared", self, null);
        LeavesAt("return 31;", "Shared", self, self);
        LeavesAt("return 32;", "Shared", self, Box(2, mode: 1, next: self));
        LeavesAt("return 33;", "Shared", self, Box(2, mode: 1));
        LeavesAt("return 33;", "Shared", self, Box(2, next: self));
    }

    [TestMethod]
    public void ChangedFieldsCountForWhatFollows()
    {
        LeavesAt("return 40;", "Changing", Box(1, count: 1), Box(2));
        LeavesAt("return 41;", "Changing", Box(1, count: 2), Box(2));
        LeavesAt("return 42;", "Changing", Box(1), Box(2));

        // One object as both: it is counted up by two and by one.
        var self = Box(1);
        LeavesAt("return 40;", "Changing", self, self);
    }

    [TestMethod]
    public void CalledMethodsRunWithTheirChanges()
    {
        LeavesAt("return 50;", "Calls", Box(1, count: 3), IrValue.Of(3L));
        LeavesAt("return 51;", "Calls", Box(1, count: 3), IrValue.Of(2L));
        LeavesAt("return 60;", "Locals", Box(1), IrValue.Of(true));
        LeavesAt("throw new InvalidOperationException();", "Locals", Box(1), IrValue.Of(false));
    }

    [TestMethod]
    public void WhatTheSourceDoesNotSayIsNotGuessed()
    {
        Assert.IsNull(Trace(Objects, "Box", "Unknown").Leaves([Box(1), IrValue.Of(5L)], true), "Two return statements, and the call is not known.");
        Assert.IsNotNull(Trace(Objects, "Box", "Single").Leaves([Box(1), IrValue.Of(5L)], true), "Only one place to return from.");
        Assert.IsNull(Trace(Objects, "Box", "Single").Leaves([Box(1), IrValue.Of(5L)], false), "It did not return.");
        Assert.IsNull(Trace(Objects, "Box", "Calls").Leaves([Box(1, count: long.MaxValue), IrValue.Of(1L)], false), "The overflow is inside the called method.");
    }

    [TestMethod]
    public void FieldsAreShownWithTheNameOfTheEnumValue()
    {
        var trace = Trace(Objects, "Box", "Shared");
        Assert.AreEqual("Closed (1)", trace.DisplayField(Mode, "1"));
        Assert.AreEqual("7 (no name in Mode)", trace.DisplayField(Mode, "7"));
        Assert.AreEqual("7", trace.DisplayField(Count, "7"));
        Assert.AreEqual("7", trace.DisplayField(new IrField("Missing", "x"), "7"));
    }

    private static SourceTrace Trace(string source, string type, string method)
    {
        var compilation = TestSources.Compile(source);
        var trace = SourceTrace.For(TestSources.Method(compilation, type, method), compilation);
        Assert.IsNotNull(trace);
        return trace;
    }

    /// <summary>The place is the given occurrence of <paramref name="snippet"/> in <paramref name="source"/>, with its text on one line.</summary>
    private static void At(SourceTrace.Place? place, string source, string snippet, int occurrence = 0)
    {
        Assert.IsNotNull(place, "Expected a place at '" + snippet + "'.");
        var index = -1;
        for (var i = 0; i <= occurrence; i++)
        {
            index = source.IndexOf(snippet, index + 1, StringComparison.Ordinal);
            Assert.IsGreaterThanOrEqualTo(0, index, "The test source does not contain '" + snippet + "'.");
        }

        var before = source.Substring(0, index);
        Assert.AreEqual("Code.cs", place.File);
        Assert.AreEqual(before.Count(c => c == '\n') + 1, place.Line, "Line of '" + snippet + "', got text: " + place.Text);
        Assert.AreEqual(index - before.LastIndexOf('\n'), place.Column, "Column of '" + snippet + "'.");
        Assert.AreEqual(snippet, place.Text);
    }

    [TestMethod]
    public void MethodsWithoutReadableSourceHaveNoTrace()
    {
        var compilation = TestSources.Compile(Amounts);
        Assert.IsNull(SourceTrace.For(TestSources.Method(compilation, "Amounts", "Native"), compilation), "An extern method has no body.");
        var abs = compilation.GetTypeByMetadataName("System.Math")!.GetMembers("Abs").OfType<IMethodSymbol>()
            .Single(m => m.Parameters[0].Type.SpecialType == SpecialType.System_Int64);
        Assert.IsNull(SourceTrace.For(abs, compilation), "A method from a referenced assembly has no source.");
    }

    [TestMethod]
    public void ParameterNamesAreThoseOfTheMethod()
        => CollectionAssert.AreEqual(new[] { "total", "paid" }, Trace(Amounts, "Amounts", "Outstanding").ParameterNames.ToArray());

    [TestMethod]
    public void ReachedReturnAndFirstViolatedClauseAreLocated()
    {
        var trace = Trace(Amounts, "Amounts", "Outstanding");

        var wrongDifference = trace.Explain(["5", "3"], "1");
        At(wrongDifference.Return, Amounts, "return checked(total - paid);");
        At(wrongDifference.Clause, Amounts, "(long result) => total >= paid ? result == checked(total - paid) : result == 0L");
        Assert.IsNull(wrongDifference.Expected, "For numbers the clause does not determine one expected value.");
        Assert.IsNull(wrongDifference.Sequence);

        var negative = trace.Explain(["5", "3"], "-1");
        At(negative.Clause, Amounts, "(long result) => result >= 0L");

        var other = trace.Explain(["3", "5"], "7");
        At(other.Return, Amounts, "return 0L;");
        At(other.Clause, Amounts, "(long result) => total >= paid ? result == checked(total - paid) : result == 0L");
    }

    [TestMethod]
    public void ValueThatSatisfiesEveryClauseHasNoViolatedClause()
    {
        var trace = Trace(Amounts, "Amounts", "Outstanding");
        var fine = trace.Explain(["5", "3"], "2");
        At(fine.Return, Amounts, "return checked(total - paid);");
        Assert.IsNull(fine.Clause);
        Assert.IsNull(fine.Expected);
        Assert.IsNull(trace.Explain(["3", "5"], "0").Clause);
        Assert.IsNull(trace.Explain(["3", "3"], "0").Clause, "Boundary: equal amounts.");
    }

    [TestMethod]
    public void InputsThatCannotBeReadExplainNothing()
    {
        var trace = Trace(Amounts, "Amounts", "Outstanding");
        foreach (var arguments in new string[][] { ["5"], ["5", "3", "1"], ["five", "3"], ["5", "true"] })
        {
            var nothing = trace.Explain(arguments, "1");
            Assert.IsNull(nothing.Return);
            Assert.IsNull(nothing.Clause);
            Assert.IsNull(nothing.Expected);
            Assert.IsNull(nothing.Sequence);
        }

        var unreadableResult = trace.Explain(["5", "3"], "overflow");
        At(unreadableResult.Return, Amounts, "return checked(total - paid);");
        Assert.IsNull(unreadableResult.Clause, "Without a delivered value no clause is judged.");

        var flags = Trace(Amounts, "Amounts", "MaySend");
        Assert.IsNull(flags.Explain(["1", "true"], "true").Return, "A truth value is written true or false.");
    }

    [TestMethod]
    public void NestedBlocksAndBranchesAreFollowedToTheReturn()
    {
        var trace = Trace(Amounts, "Amounts", "Pick");
        At(trace.Explain(["20", "true"], "0").Return, Amounts, "return 10L;");
        At(trace.Explain(["5", "true"], "0").Return, Amounts, "return a;");
        At(trace.Explain(["10", "true"], "0").Return, Amounts, "return a;");
        At(trace.Explain(["3", "false"], "0").Return, Amounts, "return -a;");
        At(trace.Explain(["3", "False"], "0").Return, Amounts, "return -a;");
    }

    [TestMethod]
    public void ExpressionBodyIsTheReturn()
        => At(Trace(Amounts, "Amounts", "Twice").Explain(["4"], "9").Return, Amounts, "checked(a * 2L)");

    [TestMethod]
    public void StatementsOutsideTheReadableSubsetLeaveTheReturnOpenButClausesAreStillJudged()
    {
        var explanation = Trace(Amounts, "Amounts", "Loops").Explain(["4"], "9");
        Assert.IsNull(explanation.Return);
        Assert.IsNotNull(explanation.Clause);

        // With one return statement it is clear where a method left that returned a value, but not where an exception came from.
        Assert.IsNotNull(Trace(Amounts, "Amounts", "Loop").Explain(["4"], "9").Return);
        Assert.IsNull(Trace(Amounts, "Amounts", "Loop").Explain(["4"], "overflow").Return);

        // A clause means the parameter as passed.
        Assert.IsNotNull(Trace(Amounts, "Amounts", "Changed").Explain(["4"], "5").Clause);
        Assert.IsNull(Trace(Amounts, "Amounts", "Changed").Explain(["4"], "4").Clause);

        At(Trace(Amounts, "Amounts", "Local").Explain(["4"], "9").Return, Amounts, "return copy;");
    }

    [TestMethod]
    public void ForTruthValuesTheExpectedValueIsTheOtherOneWhenItSatisfiesEveryClause()
    {
        var send = Trace(Amounts, "Amounts", "MaySend").Explain(["true", "false"], "true");
        At(send.Return, Amounts, "return open || approved;");
        At(send.Clause, Amounts, "(bool allowed) => allowed == (open && approved)");
        Assert.AreEqual("false", send.Expected);

        var refused = Trace(Amounts, "Amounts", "MaySend").Explain(["true", "true"], "false");
        Assert.AreEqual("true", refused.Expected);
        Assert.IsNull(Trace(Amounts, "Amounts", "MaySend").Explain(["true", "true"], "true").Clause);

        var torn = Trace(Amounts, "Amounts", "Torn").Explain(["true"], "true");
        At(torn.Clause, Amounts, "(bool r) => r != open");
        Assert.IsNull(torn.Expected, "The other value violates the first clause, so nothing is expected.");
    }

    [TestMethod]
    public void PlaceTextIsOnOneLineAndShortened()
    {
        var place = Trace(Amounts, "Amounts", "Wide").Explain(["1"], "0").Return;
        Assert.IsNotNull(place);
        Assert.AreEqual(123, place.Text.Length);
        StringAssert.StartsWith(place.Text, "return checked(a + 1000000000000000001L + 1000000000000000002L ");
        StringAssert.EndsWith(place.Text, "...");
        Assert.DoesNotContain("\n", place.Text);
        Assert.AreEqual(Amounts.Substring(0, Amounts.IndexOf("return checked(a", StringComparison.Ordinal)).Count(c => c == '\n') + 1, place.Line);
    }

    /// <summary>A method with one clause over <c>a</c>, <c>b</c> and the result <c>r</c>; true when the delivered value is reported as violating it.</summary>
    private static bool Violates(string clause, string a, string b, string actual, string type = "long", string returns = "long", string second = "")
    {
        var source = $$"""
            using Selvage;
            public static class Sample
            {
                public static {{returns}} M({{type}} a, {{type}} b)
                {
                    Spec.Ensures(({{returns}} r) => {{clause}});
                    {{second}}
                    return default;
                }
            }
            """;
        var explanation = Trace(source, "Sample", "M").Explain([a, b], actual);
        if (explanation.Clause is null)
        {
            return false;
        }

        Assert.AreEqual(second.Length == 0 || !clause.Contains('%') ? "(" + returns + " r) => " + clause : "(long r) => r < 0L", explanation.Clause.Text);
        return true;
    }

    [TestMethod]
    public void ArithmeticAndComparisonsOfAClauseAreEvaluatedForTheConcreteInput()
    {
        Assert.IsFalse(Violates("r == a + b", "2", "3", "5"));
        Assert.IsTrue(Violates("r == a + b", "2", "3", "6"));
        Assert.IsFalse(Violates("r == a - b", "2", "3", "-1"));
        Assert.IsTrue(Violates("r == a - b", "2", "3", "1"));
        Assert.IsFalse(Violates("r == a * b", "2", "3", "6"));
        Assert.IsTrue(Violates("r == a * b", "2", "3", "5"));
        Assert.IsFalse(Violates("r == -a", "2", "3", "-2"));
        Assert.IsTrue(Violates("r == -a", "2", "3", "2"));
        Assert.IsFalse(Violates("r != a", "2", "3", "3"));
        Assert.IsTrue(Violates("r != a", "2", "3", "2"));
        Assert.IsFalse(Violates("r < a", "2", "3", "1"));
        Assert.IsTrue(Violates("r < a", "2", "3", "2"));
        Assert.IsFalse(Violates("r <= a", "2", "3", "2"));
        Assert.IsTrue(Violates("r <= a", "2", "3", "3"));
        Assert.IsFalse(Violates("r > a", "2", "3", "3"));
        Assert.IsTrue(Violates("r > a", "2", "3", "2"));
        Assert.IsFalse(Violates("r >= a", "2", "3", "2"));
        Assert.IsTrue(Violates("r >= a", "2", "3", "1"));
        Assert.IsFalse(Violates("r == 7", "2", "3", "7"));
        Assert.IsTrue(Violates("r == 7", "2", "3", "8"));
        Assert.IsFalse(Violates("a > b ? r == a : r == b", "2", "3", "3"));
        Assert.IsTrue(Violates("a > b ? r == a : r == b", "2", "3", "2"));
        Assert.IsFalse(Violates("a > b ? r == a : r == b", "4", "3", "4"));
    }

    [TestMethod]
    public void IntAndBoolClausesAreEvaluatedInTheirOwnTypes()
    {
        Assert.IsFalse(Violates("r == a + b", "1", "2", "3", type: "int", returns: "int"));
        Assert.IsTrue(Violates("r == a + b", "1", "2", "4", type: "int", returns: "int"));
        Assert.IsFalse(Violates("r == 7", "1", "2", "7", type: "int", returns: "int"));
        Assert.IsFalse(Violates("r == a + b", "1", "2", "3", type: "int", returns: "long"), "An int sum is widened to the long result.");
        Assert.IsTrue(Violates("r == a + b", "1", "2", "4", type: "int", returns: "long"));
        Assert.IsFalse(Violates("r == (a == b)", "true", "true", "true", type: "bool", returns: "bool"));
        Assert.IsTrue(Violates("r == (a == b)", "true", "false", "true", type: "bool", returns: "bool"));
        Assert.IsFalse(Violates("r == (a != b)", "true", "false", "true", type: "bool", returns: "bool"));
        Assert.IsTrue(Violates("r == (a != b)", "true", "true", "true", type: "bool", returns: "bool"));
        Assert.IsFalse(Violates("r == (a || false)", "true", "false", "true", type: "bool", returns: "bool"));
    }

    [TestMethod]
    public void LogicShortCircuitsLikeTheLanguage()
    {
        // The right operand divides and cannot be evaluated; it must not be reached.
        Assert.IsTrue(Violates("r != a && r / b == 1L", "2", "0", "2"), "false && _ is false without the right operand.");
        Assert.IsTrue(Violates("!(r == a || r / b == 1L)", "2", "0", "2"), "true || _ is true without the right operand.");
        Assert.IsTrue(Violates("r == a && r == b", "2", "3", "2"));
        Assert.IsFalse(Violates("r == a && r != b", "2", "3", "2"));
        Assert.IsFalse(Violates("r == a || r == b", "2", "3", "3"));
        Assert.IsTrue(Violates("r == a || r == b", "2", "3", "4"));
    }

    [TestMethod]
    public void ClauseThatCannotBeEvaluatedIsNeverReportedAsViolated()
    {
        Assert.IsFalse(Violates("r % b == 5L", "2", "3", "2"), "The remainder is outside the readable subset.");
        Assert.IsFalse(Violates("r == a + b", "2000000000", "2000000000", "0", type: "int", returns: "int"), "The sum leaves the int range.");
        Assert.IsFalse(Violates("r == a - b", "-2000000000", "2000000000", "0", type: "int", returns: "int"));
        Assert.IsFalse(Violates("r == (a & b)", "true", "true", "false", type: "bool", returns: "bool"), "Logic without short-circuit is outside the subset.");
        Assert.IsFalse(Violates("r == \"x\".Length", "2", "3", "0"));
        Assert.IsFalse(Violates("r == System.Math.Abs(a)", "2", "3", "0"));
    }

    [TestMethod]
    [DataRow("r == checked(a + b)", "9223372036854775807", "1")]
    [DataRow("r == checked(a - b)", "-9223372036854775808", "1")]
    [DataRow("r == checked(a * b)", "9223372036854775807", "2")]
    public void ClauseThatOverflowsIsNamedAsOverflowing(string clause, string a, string b)
    {
        string Source(string text) => "using Selvage; public static class Sample { public static long M(long a, long b) { Spec.Ensures((long r) => " + text + "); return 0L; } }";

        var overflowing = Trace(Source(clause), "Sample", "M").Explain([a, b], "0");
        Assert.IsTrue(overflowing.ClauseOverflows);
        StringAssert.Contains(overflowing.Clause!.Text, clause);

        var violated = Trace(Source(clause), "Sample", "M").Explain(["3", "2"], "0");
        Assert.IsFalse(violated.ClauseOverflows, "The same clause is only false for other inputs.");
        Assert.IsNotNull(violated.Clause);
    }

    [TestMethod]
    public void ClauseThatCannotBeEvaluatedDoesNotHideTheNextOne()
        => Assert.IsTrue(Violates("r % b == 5L", "2", "3", "2", second: "Spec.Ensures((long r) => r < 0L);"));

    [TestMethod]
    public void StatementBodiedClausesAreRunAndOtherFormsAreNotClauses()
    {
        const string source = """
            using Selvage;
            namespace Fake
            {
                public static class Spec
                {
                    public static void Ensures<T>(System.Func<T, bool> condition) { }
                }
            }
            public static class Sample
            {
                private static bool Never(long r) => false;

                public static long Block(long a)
                {
                    Spec.Ensures((long r) => { if (a > 0L) { return r == a; } return r == 0L; });
                    return a;
                }

                public static long Unreadable(long a)
                {
                    Spec.Ensures((long r) => { for (var i = 0; i < 1; i++) { } return r == a; });
                    return a;
                }

                public static long Group(long a)
                {
                    Spec.Ensures<long>(Never);
                    return a;
                }

                public static long Foreign(long a)
                {
                    Fake.Spec.Ensures((long r) => r == a);
                    return a;
                }
            }
            """;
        var block = Trace(source, "Sample", "Block");
        Assert.IsNull(block.Explain(["4"], "4").Clause);
        Assert.IsNotNull(block.Explain(["4"], "5").Clause);
        Assert.IsNull(block.Explain(["-4"], "0").Clause);
        Assert.IsNotNull(block.Explain(["-4"], "-4").Clause);

        Assert.IsNull(Trace(source, "Sample", "Unreadable").Explain(["4"], "5").Clause);
        Assert.IsNull(Trace(source, "Sample", "Group").Explain(["4"], "5").Clause, "A method group is not read as a clause.");
        var foreign = Trace(source, "Sample", "Foreign").Explain(["4"], "5");
        Assert.IsNull(foreign.Clause, "Only Selvage.Spec states the rule.");
        At(foreign.Return, source, "return a;", occurrence: 3);
    }

    private const string Workflow = """
        using Selvage;
        public static class Workflow
        {
            private const int Approve = 1, Send = 2;

            [Verify]
            [Transition(InitialState = 0, StateCount = 5, ActionCount = 3)]
            public static int Decide(int state, int action)
            {
                Spec.State((int s) => s != 3);
                Spec.Step(action == Approve && state == 0 ? 1 : Send == action && state == 1 ? 18 : state == 2 ? 3 : state == 3 ? 4 : state);
                Spec.Ensures((int r) => r >= 0);
                if (action == Approve && state == 0) { return 1; }
                return state;
            }

            [Verify]
            [Transition(InitialState = 0, StateCount = 3, ActionCount = 2)]
            public static int Jump(int state, int action)
            {
                Spec.Step(action == 0 ? state / 1 : state == 1 ? -1 : 7);
                return state;
            }

            [Transition(InitialState = 0, StateCount = 3, ActionCount = 2)]
            public static int NoStep(int state, int action)
            {
                Spec.Ensures((int r) => r == state);
                return state;
            }

            [Transition(InitialState = 0, StateCount = 3, ActionCount = 2)]
            public static int Flagged(bool state, int action)
            {
                Spec.Step(action);
                return action;
            }

            public static int Plain(int state, int action)
            {
                Spec.Step(action);
                return state;
            }
        }
        """;

    private const string Step = "action == Approve && state == 0 ? 1 : Send == action && state == 1 ? 18 : state == 2 ? 3 : state == 3 ? 4 : state";

    [TestMethod]
    public void TransitionNamesTheExpectedSuccessorAndTheShortestActionSequence()
    {
        var trace = Trace(Workflow, "Workflow", "Decide");

        var send = trace.Explain(["1", "2"], "1");
        At(send.Return, Workflow, "return state;");
        At(send.Clause, Workflow, Step);
        Assert.AreEqual("18", send.Expected);
        Assert.AreEqual("start in state 0, Approve -> state 1, then Send: returns 1", send.Sequence);

        var atStart = trace.Explain(["0", "1"], "0");
        At(atStart.Return, Workflow, "return 1;");
        Assert.AreEqual("1", atStart.Expected);
        Assert.AreEqual("start in state 0, then Approve: returns 0", atStart.Sequence, "The initial state needs no steps.");

        // State 2 is reached through the value 18: the successor state is in the lowest four bits.
        var coded = trace.Explain(["2", "0"], "5");
        Assert.AreEqual("3", coded.Expected);
        Assert.AreEqual("start in state 0, Approve -> state 1, Send -> state 2, then action 0: returns 5", coded.Sequence);

        var last = trace.Explain(["3", "0"], "9");
        Assert.AreEqual("4", last.Expected);
        Assert.AreEqual("start in state 0, Approve -> state 1, Send -> state 2, action 0 -> state 3, then action 0: returns 9", last.Sequence);
    }

    [TestMethod]
    public void StateThatIsNotReachableThroughValidStatesHasNoSequence()
    {
        var trace = Trace(Workflow, "Workflow", "Decide");

        // State 4 follows only from state 3, which Spec.State excludes.
        var unreachable = trace.Explain(["4", "0"], "9");
        Assert.AreEqual("4", unreachable.Expected);
        Assert.IsNull(unreachable.Sequence);

        var outside = trace.Explain(["5", "0"], "5");
        Assert.IsNull(outside.Clause, "The delivered value is the expected one and satisfies the clause.");
        Assert.IsNull(outside.Sequence, "State 5 is outside StateCount.");
        Assert.IsNull(trace.Explain(["-1", "0"], "0").Sequence);
    }

    [TestMethod]
    public void DeliveredValueThatMatchesTheStepIsStillCheckedAgainstTheClauses()
    {
        var trace = Trace(Workflow, "Workflow", "Decide");
        var negativeState = trace.Explain(["-1", "0"], "-1");
        At(negativeState.Clause, Workflow, "(int r) => r >= 0");
        Assert.IsNull(negativeState.Expected);
    }

    [TestMethod]
    public void StepValuesThatAreNoStateEndTheSearch()
    {
        var trace = Trace(Workflow, "Workflow", "Jump");

        var seven = trace.Explain(["0", "1"], "0");
        Assert.AreEqual("7", seven.Expected);
        Assert.AreEqual("start in state 0, then action 1: returns 0", seven.Sequence);

        // From state 0 the step is unreadable (action 0) or leaves the state space (7): state 1 is never reached.
        var negative = trace.Explain(["1", "1"], "0");
        Assert.AreEqual("-1", negative.Expected);
        Assert.IsNull(negative.Sequence);

        var unreadable = trace.Explain(["1", "0"], "0");
        Assert.IsNull(unreadable.Clause, "A step that cannot be evaluated is not reported as violated.");
        Assert.IsNull(unreadable.Expected);
    }

    [TestMethod]
    public void SequenceNeedsATransitionWithStepOverIntStateAndAction()
    {
        Assert.IsNull(Trace(Workflow, "Workflow", "NoStep").Explain(["0", "1"], "2").Sequence, "Without Spec.Step there is no successor.");
        Assert.IsNotNull(Trace(Workflow, "Workflow", "NoStep").Explain(["0", "1"], "2").Clause);

        var flagged = Trace(Workflow, "Workflow", "Flagged").Explain(["true", "1"], "0");
        Assert.AreEqual("1", flagged.Expected);
        Assert.IsNull(flagged.Sequence);

        var plain = Trace(Workflow, "Workflow", "Plain").Explain(["0", "1"], "0");
        Assert.AreEqual("1", plain.Expected, "The step is compared even without [Transition].");
        Assert.IsNull(plain.Sequence);
    }

    [TestMethod]
    public void ValueThatAConversionOrNegationChangesNamesNoReturn()
    {
        const string source = """
            public static class Sample
            {
                public static int Low(long a)
                {
                    if (unchecked((int)a) == 0) return 1;
                    return 2;
                }

                public static int Unsigned(int a)
                {
                    if (unchecked((uint)a) > 5u) return 1;
                    return 2;
                }

                public static int Negated(int a)
                {
                    if (unchecked(-a) > 0) return 1;
                    return 2;
                }

                public static int Same(bool a)
                {
                    if ((bool)(object)a) return 1;
                    return 2;
                }
            }
            """;

        At(Trace(source, "Sample", "Low").Explain(["0"], "1").Return, source, "return 1;");
        At(Trace(source, "Sample", "Low").Explain(["7"], "2").Return, source, "return 2;");
        Assert.IsNull(Trace(source, "Sample", "Low").Explain(["4294967296"], "1").Return, "The DLL returns 1 here, not 2.");
        Assert.IsNull(Trace(source, "Sample", "Unsigned").Explain(["-1"], "1").Return);
        At(Trace(source, "Sample", "Negated").Explain(["-1"], "1").Return, source, "return 1;", 2);
        Assert.IsNull(Trace(source, "Sample", "Negated").Explain(["-2147483648"], "2").Return);
        Assert.IsNull(Trace(source, "Sample", "Same").Explain(["true"], "1").Return);
    }

    [TestMethod]
    public void TransitionBoundsOutsideOneToSixtyFourHaveNoSequence()
    {
        foreach (var bounds in new[] { "StateCount = 0, ActionCount = 2", "StateCount = 65, ActionCount = 2", "StateCount = 3, ActionCount = 0", "StateCount = 3, ActionCount = 65", "ActionCount = 2" })
        {
            var source = $$"""
                using Selvage;
                public static class Sample
                {
                    [Transition(InitialState = 0, {{bounds}})]
                    public static int Decide(int state, int action)
                    {
                        Spec.Step(state);
                        return state;
                    }
                }
                """;
            var explanation = Trace(source, "Sample", "Decide").Explain(["0", "1"], "2");
            Assert.AreEqual("0", explanation.Expected, bounds);
            Assert.IsNull(explanation.Sequence, bounds);
        }

        var largest = """
            using Selvage;
            public static class Sample
            {
                [Transition(InitialState = 63, StateCount = 64, ActionCount = 64)]
                public static int Decide(int state, int action)
                {
                    Spec.Step(state);
                    return state;
                }
            }
            """;
        Assert.AreEqual("start in state 63, then action 63: returns 2", Trace(largest, "Sample", "Decide").Explain(["63", "63"], "2").Sequence);
    }

    /// <summary>Two structs with the same content are two objects here, so an operator of the struct has no answer. Its fields do.</summary>
    [TestMethod]
    [DataRow("Fields", "return 1;")]
    [DataRow("Operator", null)]
    public void StructIsComparedByItsFieldsOnly(string method, string? expected)
    {
        const string source = """
            public struct P { public int X; public static bool operator ==(P a, P b) => a.X == b.X; public static bool operator !=(P a, P b) => a.X != b.X; }
            public static class Points
            {
                public static int Fields(P a, P b) { if (a.X == b.X) { return 1; } return 2; }
                public static int Operator(P a, P b) { if (a == b) { return 1; } return 2; }
            }
            """;
        static IrObject Of(int index) => new(index, "P") { Fields = { [new IrField("P", "X")] = IrValue.Of(IrType.Int32, 4) } };
        Assert.AreEqual(expected, Trace(source, "Points", method).Leaves([Of(0), Of(1)], true)?.Text);
    }

    [TestMethod]
    public void NullableIsItsValueOrNull()
    {
        const string source = """
            public enum Rank { Low, High }
            public sealed class Offer { public int? Limit; }
            public static class Offers
            {
                public static int Asked(int? a) { if (!a.HasValue) return 1; if (a.Value > 5) return 2; return a.GetValueOrDefault() == 3 ? 3 : 4; }
                public static int Default(int? a) { if (a.GetValueOrDefault(9) == 9) { return 1; } if ((a ?? 8) == 7) { return 2; } if (a.GetValueOrDefault() == 0) { return 3; } return 4; }
                public static int Lifted(int? a) { if (a + 1 == 4) { return 1; } if (a == null) { return 2; } if (a < 0) { return 3; } if (a != 7) { return 4; } return 5; }
                public static int Pattern(int? a) { switch (a) { case null: return 1; case > 5: return 2; case int x when x == 3: return 3; default: return 4; } }
                public static int Field(Offer o) { if (o.Limit is int x && x > 2) { o.Limit = null; } if (o.Limit is null) { return 1; } return 2; }
                public static int Next(int? a) { if (a.GetValueOrDefault(checked((a ?? 0) + 2147483647)) == 2) { return 1; } return 2; }
                public static int Flag(bool? a) { if (a.GetValueOrDefault()) { return 1; } if (a != null) { return 2; } return 3; }
                public static int Thrown(int? a) { if (a.Value > 0) { return 1; } return 2; }
                public static Rank? Named(Rank? a) => a;
            }
            """;
        static IrObject? Held(string number, object? value) => value is null ? null : new IrObject(0, $"System.Nullable`1<System.{number}>")
        {
            Fields = { [new IrField($"System.Nullable`1<System.{number}>", "value")] = value is bool flag ? IrValue.Of(flag) : IrValue.Of((int)value) },
        };
        static SourceTrace.Place? Leaves(string method, object? argument) => Trace(source, "Offers", method).Leaves([argument], true);
        foreach (var (method, value, expected) in new (string, int?, int)[]
        {
            ("Asked", null, 1), ("Asked", 6, 2), ("Asked", 3, 3), ("Default", null, 1), ("Default", 9, 1), ("Default", 7, 2), ("Default", 0, 3), ("Default", 1, 4),
            ("Lifted", 3, 1), ("Lifted", null, 2), ("Lifted", -4, 3), ("Lifted", 6, 4), ("Lifted", 7, 5),
            ("Pattern", null, 1), ("Pattern", 6, 2), ("Pattern", 3, 3), ("Pattern", 4, 4),
        })
        {
            StringAssert.Contains(Leaves(method, Held("Int32", value))!.Text, method == "Asked" && value is 3 ? "return a.GetValueOrDefault() == 3" : $"return {expected};", $"{method}({value})");
        }

        static IrObject Offer(int? limit) => new(1, "Offer") { Fields = { [new IrField("Offer", "Limit")] = Held("Int32", limit) } };
        Assert.AreEqual("return 1;", Leaves("Field", Offer(3))!.Text);
        Assert.AreEqual("return 1;", Leaves("Field", Offer(null))!.Text);
        Assert.AreEqual("return 2;", Leaves("Field", Offer(2))!.Text);
        Assert.AreEqual("return 1;", Leaves("Flag", Held("Boolean", true))!.Text);
        Assert.AreEqual("return 2;", Leaves("Flag", Held("Boolean", false))!.Text);
        Assert.AreEqual("return 3;", Leaves("Flag", null)!.Text);
        Assert.AreEqual("return 2;", Leaves("Next", Held("Int32", 0))!.Text);
        Assert.IsNull(Leaves("Next", Held("Int32", 2)), "The argument is evaluated before the call, also where the value is there, and this one throws.");
        Assert.IsNull(Leaves("Thrown", null), "Reading a value that is not there reaches no return.");
        Assert.AreEqual("High (1)", Trace(source, "Offers", "Named").DisplayArgument(0, "1"));
        Assert.AreEqual("null", Trace(source, "Offers", "Named").DisplayResult("null"));
    }

    [TestMethod]
    public void StringIsComparedByItsText()
    {
        const string source = """
            public static class Texts
            {
                public static int Level(string a) { switch (a) { case "high": return 1; case "low": return 2; case null: return 3; default: return 4; } }
                public static int Asked(string a) { if (string.IsNullOrEmpty(a)) { return 1; } if (a.Equals("x")) { return 2; } if (string.Equals(a, "y")) { return 3; } if (a != "z") { return 4; } return 5; }
                public static int Other(string a) { if ((a ?? "none") == "none") { return 1; } return 2; }
                public static int Joined(string a) { if (a + "x" == "yx") { return 1; } return 2; }
                public static int Extended(string a) { a += "x"; if (a == "yx") { return 1; } return 2; }
                public static int Missing(string a) { if (a.Equals("x")) { return 1; } return 2; }
            }
            """;
        static string? Leaves(string method, string? text) => Trace(source, "Texts", method)
            .Leaves([text is null ? null : new IrObject(0, "System.String") { Fields = { [IrText.Field] = IrValue.Of(IrType.Int64, IrText.Number(text)) } }], true)?.Text;
        foreach (var (method, text, expected) in new (string, string?, int)[]
        {
            ("Level", "high", 1), ("Level", "low", 2), ("Level", null, 3), ("Level", "High", 4),
            ("Asked", null, 1), ("Asked", "", 1), ("Asked", "x", 2), ("Asked", "y", 3), ("Asked", "a", 4), ("Asked", "z", 5), ("Other", null, 1), ("Other", "none", 1), ("Other", "x", 2),
        })
        {
            Assert.AreEqual($"return {expected};", Leaves(method, text), $"{method}({text})");
        }

        Assert.IsNull(Leaves("Joined", "y"), "The number of a string that is put together is not known.");
        Assert.IsNull(Leaves("Extended", "y"));
        Assert.IsNull(Leaves("Missing", null));
    }

    [TestMethod]
    public void ReadonlyFieldWithAConstantIsItsValue()
    {
        const string source = """
            public static class Limits
            {
                static readonly long Most = 7; static readonly int Read = int.Parse("1");
                public static int Over(long a) { if (a > Most) { return 1; } return 2; }
                public static int Unknown(int a) { if (a > Read) { return 1; } return 2; }
                public static int Late(int a) { if (a > Changed.Most) { return 1; } return 2; }
            }
            public static class Changed { public static readonly int Most = 7; static Changed() { Most = 8; } }
            """;
        string? Leaves(string method, IrType type, long value) => Trace(source, "Limits", method).Leaves([IrValue.Of(type, value)], true)?.Text;
        Assert.AreEqual("return 1;", Leaves("Over", IrType.Int64, 8));
        Assert.AreEqual("return 2;", Leaves("Over", IrType.Int64, 7));
        Assert.IsNull(Leaves("Unknown", IrType.Int32, 8));
        Assert.IsNull(Leaves("Late", IrType.Int32, 8));
    }

    [TestMethod]
    public void FinallyRunsBeforeTheCodeGoesOn()
    {
        const string source = """
            public static class Ends
            {
                public static int After(int a) { int x = 0; try { x = a; } finally { x = x + 1; } if (x > 5) { return 1; } return 2; }
                public static int Inside(int a) { int x = 0; try { if (a > 5) { return x; } } finally { x = 1; } return 2; }
                static int Read(int a) { int x = a; try { return x; } finally { x = 0; } }
                public static int Outer(int a) { if (Read(a) > 0) { return 1; } return 2; }
                public static int Caught(int a) { try { a = 1; } catch { a = 2; } return a; }
            }
            """;
        string? Leaves(string method, long a) => Trace(source, "Ends", method).Leaves([IrValue.Of(IrType.Int32, a)], true)?.Text;
        Assert.AreEqual("return 1;", Leaves("After", 5));
        Assert.AreEqual("return 2;", Leaves("After", 4));
        Assert.AreEqual("return x;", Leaves("Inside", 6));
        Assert.AreEqual("return 2;", Leaves("Inside", 5));
        Assert.IsNull(Leaves("Outer", 1), "The value of the return was computed before the finally.");
        Assert.AreEqual("return a;", Leaves("Caught", 1), "Behind a catch only the one return of the method is known.");
    }

    /// <summary>An operator on a value that is missing gives no value, a comparison gives false, and the walk goes on as C# does (issue 251).</summary>
    [TestMethod]
    [DataRow("int?", "", "-a == null", new object?[] { null, 5, int.MinValue }, "12?", DisplayName = "minus: the least value wraps, which is not computed")]
    [DataRow("long?", "", "-a < 0", new object?[] { null, 5L, -5L, long.MinValue }, "212?", DisplayName = "minus of long?")]
    [DataRow("bool?", "", "!a == null", new object?[] { null, true, false }, "122", DisplayName = "not")]
    [DataRow("bool?", "", "!a ?? true", new object?[] { null, true, false }, "121", DisplayName = "not, with a value for the missing one")]
    [DataRow("int?", "", "~a == null", new object?[] { null, 5 }, "??", DisplayName = "complement is not computed")]
    [DataRow("int?", "", "-a != 5", new object?[] { null, 5, -5 }, "112", DisplayName = "minus, compared for a difference")]
    [DataRow("int?", "var b = ++a;", "b == a", new object?[] { null, 5 }, "11", DisplayName = "increment before the use")]
    [DataRow("int?", "", "a is > 3", new object?[] { null, 3, 4 }, "221", DisplayName = "relational pattern")]
    [DataRow("int?", "", "a is not > 3", new object?[] { null, 3, 4 }, "112", DisplayName = "negated relational pattern")]
    [DataRow("int?", "", "-new int?(5) == a", new object?[] { null, 5, -5 }, "221", DisplayName = "made with a value")]
    [DataRow("int?", "", "new int?() == a", new object?[] { null, 0 }, "12", DisplayName = "made without a value")]
    [DataRow("bool?", "", "!new bool?(a == null) == true", new object?[] { null, true }, "21", DisplayName = "bool? made with a value")]
    [DataRow("bool?", "", "(a & false) == false", new object?[] { null }, "1", DisplayName = "null & false")]
    [DataRow("bool?", "", "(false & a) == false", new object?[] { null }, "1", DisplayName = "false & null")]
    [DataRow("bool?", "", "(a & true) == null", new object?[] { null }, "1", DisplayName = "null & true")]
    [DataRow("bool?", "", "(a | true) == true", new object?[] { null }, "1", DisplayName = "null | true")]
    [DataRow("bool?", "", "(a | false) == null", new object?[] { null }, "1", DisplayName = "null | false")]
    [DataRow("int?", "", "(a | 1) == null", new object?[] { null }, "1", DisplayName = "null | 1")]
    [DataRow("int?", "a += 1;", "a == null", new object?[] { null, 5 }, "12", DisplayName = "compound assignment")]
    [DataRow("int?", "a += 1;", "a < 0", new object?[] { null, 5, -5, int.MaxValue }, "221?", DisplayName = "compound assignment stays in the range of the value")]
    [DataRow("int?", "var b = a--;", "b == null && a == null", new object?[] { null, 5 }, "12", DisplayName = "decrement")]
    [DataRow("sbyte?", "a++;", "a < 0", new object?[] { null, (sbyte)5, sbyte.MaxValue }, "22?", DisplayName = "increment stays in the range of the value")]
    public void OperatorOnAMissingValueIsFollowedAsCSharpDoes(string type, string before, string condition, object?[] values, string returns)
    {
        var source = "public static class Sums { public static int M(" + type + " a) { " + before + " if (" + condition + ") { return 1; } return 2; } }";
        var trace = Trace(source, "Sums", "M");
        foreach (var (value, expected) in values.Zip(returns))
        {
            var held = value is null ? null : new IrObject(0, "System.Nullable`1<T>")
            {
                Fields = { [new IrField("System.Nullable`1<T>", "value")] = value is bool flag ? IrValue.Of(flag) : IrValue.Of(Convert.ToInt64(value, System.Globalization.CultureInfo.InvariantCulture)) },
            };
            var place = trace.Leaves([held], true);
            if (expected == '?')
            {
                Assert.IsNull(place, $"{value ?? "null"}: the source does not say it clearly.");
            }
            else
            {
                At(place, source, $"return {expected};");
            }
        }
    }

    /// <summary>What is no number, truth value or object of the assembly here leaves the return open; it must not end the walk with an exception.</summary>
    [TestMethod]
    [DataRow("", "a is { Length: 1 }", DisplayName = "property of a string in a pattern")]
    [DataRow("", "-new double() == a.Length", DisplayName = "number that is not modelled")]
    [DataRow("var x = new System.Data.SqlTypes.SqlBoolean(true); var both = x && x;", "both.IsTrue", DisplayName = "&& of a type of .NET")]
    [DataRow("var x = new System.Data.SqlTypes.SqlBoolean(true); var one = x || x;", "one.IsTrue", DisplayName = "|| of a type of .NET")]
    public void ValueThatIsNotModelledLeavesTheReturnOpen(string before, string condition)
    {
        var source = "public static class Sums { public static int M(string a) { " + before + " if (" + condition + ") { return 1; } return 2; } }";
        Assert.IsNull(Trace(source, "Sums", "M").Leaves([new IrObject(0, "System.String") { Fields = { [IrText.Field] = IrValue.Of(IrType.Int64, IrText.Number("x")) } }], true));
    }

    /// <summary>A method that calls itself in the condition of <c>?:</c> is followed only so far as one that does it elsewhere.</summary>
    [TestMethod]
    [DataRow(3, "return 2;")]
    [DataRow(20000, null)]
    public void RecursionInAConditionIsNotFollowedWithoutEnd(int value, string? expected)
    {
        const string source = "public static class Sums { static int F(int a) => (a == 0 || F(a - 1) == 0) ? 0 : 1; public static int M(int a) { if (F(a) == 1) { return 1; } return 2; } }";
        Assert.AreEqual(expected, Trace(source, "Sums", "M").Leaves([IrValue.Of(IrType.Int32, value)], true)?.Text);
    }
}

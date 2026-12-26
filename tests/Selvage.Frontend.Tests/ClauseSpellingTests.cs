extern alias analyzers;


namespace Selvage.Frontend.Tests;

/// <summary>
/// C# lets the name of a called method stand in parentheses, behind an alias or with characters nobody sees. Whatever the compiler
/// takes for a call to <c>Selvage.Spec</c> it also leaves out of the DLL, so each one has to count as a clause or be reported.
/// </summary>
[TestClass]
public sealed class ClauseSpellingTests
{
    /// <summary>One method for each kind of clause: on values, with an exception, on an object, with a loop and as a transition.</summary>
    private const string Members = """
        [Verify] public static int Values(int a) { Spec.Requires(a > 0); Spec.Ensures((int r) => r == a); Spec.Ensures((int r) => r > 0); return a; }
        [Verify] public static int Checked(int a) { Spec.Throws<System.ArgumentException>(a < 0); Spec.Ensures((int r) => r == a); if (a < 0) throw new System.ArgumentException(); return a; }
        [Verify] public static int Loop(int n) { Spec.Ensures((int r) => r == 0); while (n > 0) { Spec.Invariant(() => n <= Spec.Old(n)); Spec.Decreases(() => n); n--; } return 0; }
        [Verify, Transition(InitialState = 0, StateCount = 3, ActionCount = 2)]
        public static int Decide(int state, int action) { Spec.State((int s) => s <= 1); Spec.Step(state == 0 ? 1 : 0); return state == 0 ? 1 : 0; }
        public sealed class Box { private int _size; [Verify] public void Add(int by) { Spec.Requires(by > 0); Spec.Ensures(() => _size == Spec.Old(_size) + by); _size += by; } }
        """;

    private static CSharpCompilation Compile(string members)
        => TestSources.Compile("using Selvage; using S = Selvage.Spec; using static Selvage.Spec;\npublic static class C\n{\n" + members.ReplaceLineEndings("\n") + "\n}\n");

    private static BindingResult Bind(string members)
    {
        var compilation = Compile(members);
        var bound = ContractBinder.Bind(compilation);
        var editor = compilation.WithAnalyzers(ImmutableArray.Create<DiagnosticAnalyzer>(new analyzers::Selvage.Analyzers.ContractAnalyzer())).GetAnalyzerDiagnosticsAsync().GetAwaiter().GetResult();
        CollectionAssert.AreEquivalent(bound.Diagnostics.Select(d => d.ToString()).ToList(), editor.Select(d => d.ToString()).ToList(), "Editor and build report the same diagnostics.");
        return bound;
    }

    private static string Spell(string members, string spelling)
        => Regex.Replace(members, @"Spec\.(?<name>\w+(<[^>]*>)?)\(", m => spelling.Replace("NAME", m.Groups["name"].Value, StringComparison.Ordinal)
            .Replace("N\u200DAME", m.Groups["name"].Value.Insert(1, "\u200D"), StringComparison.Ordinal) + "(");

    /// <summary>What is proven, and what helps the proof at the loops.</summary>
    private static string[] Meaning(BindingResult result)
    {
        Assert.IsEmpty(result.Diagnostics, TestSources.Show(result.Diagnostics));
        return result.Rules.Select(r => IrJsonWriter.WriteRule(r.Rule))
            .Concat(result.Declared.SelectMany(d => d.Loops).Select(l => string.Join(",", l.Locals) + " " + Show(l.Invariant) + " " + Show(l.Measure))).ToArray();
    }

    private static string Show(IrExpr e) => e.Kind + ":" + e.Op + ":" + e.Value + ":" + e.Index + "(" + string.Join(",", e.Children.Select(Show)) + ")";

    [TestMethod]
    [DataRow("((Spec.NAME))")]
    [DataRow("(((Spec.NAME)))")]
    [DataRow("checked(Spec.NAME)")]
    [DataRow("unchecked((Spec.NAME))")]
    [DataRow("((S.NAME))")]
    [DataRow("((global::Selvage.Spec.NAME))")]
    [DataRow("((NAME))")]
    [DataRow("Spec.@NAME")]
    [DataRow("Spec.N\u200DAME")]
    [DataRow("Spec . /* a comment */ NAME ")]
    [DataRow("S.NAME")]
    [DataRow("NAME")]
    public void ClauseCountsHoweverItsNameIsWritten(string spelling)
        => CollectionAssert.AreEqual(Meaning(Bind(Members)), Meaning(Bind(Spell(Members, spelling))));

    [TestMethod]
    [DataRow("Requires(x > 0L)")]
    [DataRow("Ensures((long r) => r == 7L)")]
    [DataRow("Throws<System.ArgumentException>(x > 0L)")]
    [DataRow("Invariant(() => x > 0L)")]
    [DataRow("Decreases(() => x)")]
    [DataRow("State((int s) => s == 0)")]
    [DataRow("Step(0)")]
    public void ClauseInParenthesesIsReportedWhereItDoesNotBelong(string clause)
    {
        var name = clause[..clause.IndexOfAny(['<', '('])];
        var call = "((Spec." + clause.Insert(clause.IndexOf('(', StringComparison.Ordinal), "))");

        var misplaced = Bind("[Verify] public static long M(long x) { Spec.Ensures((long r) => r >= 0L); if (x < 0L) return 0L; " + call + "; return 0L; }").Diagnostics.Single();
        Assert.AreEqual("SEL1012", misplaced.Id);
        TestSources.AssertAt(misplaced, call);
        StringAssert.Contains(misplaced.GetMessage(), "Rule M: Spec." + name + " must be a statement of its own");

        var orphan = Bind("public static long M(long x) { " + call + "; return 0L; }").Diagnostics.Single();
        Assert.AreEqual("SEL1013", orphan.Id);
        TestSources.AssertAt(orphan, call);
        StringAssert.Contains(orphan.GetMessage(), "Spec." + name + " has no effect in 'M'");
    }

    [TestMethod]
    [DataRow("((Spec.Old))(x)", "Spec.Old belongs in Spec.Ensures")]
    [DataRow("checked(Spec.Old<string>)(x)", "Spec.Old belongs in Spec.Ensures")]
    [DataRow("((Spec.SameValues))(x, x)", "Spec.SameValues belongs in Spec.Requires or Spec.Ensures")]
    [DataRow("((Spec.SameValuesInAnyOrder))(x, x)", "Spec.SameValuesInAnyOrder belongs in Spec.Requires or Spec.Ensures")]
    public void MarkerInParenthesesOutsideAClauseIsReported(string call, string message)
    {
        var diagnostic = Bind("public static object M(string x) => " + call + ";").Diagnostics.Single();
        Assert.AreEqual("SEL1005", diagnostic.Id);
        TestSources.AssertAt(diagnostic, call);
        StringAssert.Contains(diagnostic.GetMessage(), message);
    }

    [TestMethod]
    [DataRow("Requires((dynamic)a > 0)", "SEL1011", "(dynamic)a > 0")]
    [DataRow("Ensures((long r) => r == 7L)", "SEL1006", "long r")]
    [DataRow("Throws<System.TimeZoneNotFoundException>(a > 7)", "SEL1016", "System.TimeZoneNotFoundException")]
    [DataRow("Step(7)", "SEL1005", "((Spec.Step))(7)")]
    public void ClauseInParenthesesIsRefusedAsThePlainOneIs(string clause, string id, string at)
    {
        var diagnostic = Bind("[Verify] public static int M(int a) { Spec.Ensures((int r) => r == a); ((Spec." + clause.Insert(clause.IndexOf('(', StringComparison.Ordinal), "))") + "; return a; }").Diagnostics.Single();
        Assert.AreEqual(id, diagnostic.Id, diagnostic.ToString());
        TestSources.AssertAt(diagnostic, at);
    }

    /// <summary>The neighbouring cases: calls without a name of their own, and own methods with the name of a clause.</summary>
    [TestMethod]
    [DataRow("((Own.Ensures))(x)")]
    [DataRow("((Own.Requires))(x)")]
    [DataRow("((System.Action<long>)Own.Ensures)(x)")]
    [DataRow("Own.All[0](x)")]
    [DataRow("Own.Make()(x)")]
    public void OtherCallWithoutAReadableNameIsNoClause(string call)
        => Assert.IsEmpty(Bind($$"""
            public static class Own
            {
                public static readonly System.Action<long>[] All = { Ensures };
                public static System.Action<long> Make() => Ensures;
                public static void Ensures(long x) { }
                public static void Requires(long x) { }
            }
            public static long Free(long x) { {{call}}; return x; }
            [Verify] public static long M(long x) { Spec.Ensures((long r) => r == x); {{call}}; return x; }
            """).Diagnostics);

    /// <summary>A clause cannot be called by way of a delegate or a pointer: the compiler refuses both, because it could not leave out the call.</summary>
    [TestMethod]
    [DataRow("System.Action<bool> f = Spec.Requires;", "CS1618")]
    [DataRow("var f = Spec.Requires;", "CS1618")]
    [DataRow("((System.Action<bool>)Spec.Requires)(x > 0L);", "CS1618")]
    [DataRow("new System.Action<System.Func<bool>>(Spec.Ensures)(() => true);", "CS1618")]
    [DataRow("unsafe { delegate*<bool, void> p = &Spec.Requires; p(x > 0L); }", "CS1618")]
    [DataRow("Spec.Requires!(x > 0L);", "CS8598")]
    public void CompilerRefusesOtherWaysToCallAClause(string statement, string error)
    {
        var tree = CSharpSyntaxTree.ParseText("using Selvage; public static class C { [Verify] public static long M(long x) { Spec.Ensures((long r) => r == x); " + statement + " return x; } }");
        var compilation = CSharpCompilation.Create("Refused", [tree], TestSources.Compile("").References, new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        CollectionAssert.Contains(compilation.GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error).Select(d => d.Id).ToList(), error);
    }

    /// <summary>What counts as a clause is exactly what the compiler leaves out: no spelling remains in the DLL.</summary>
    [TestMethod]
    [DataRow("((Spec.NAME))")]
    [DataRow("checked(S.NAME)")]
    [DataRow("Spec.N\u200DAME")]
    public void CompilerLeavesOutTheClauseHoweverItsNameIsWritten(string spelling)
    {
        using var file = new MemoryStream();
        var emitted = Compile(Spell(Members, spelling)).Emit(file);
        Assert.IsTrue(emitted.Success, string.Join("\n", emitted.Diagnostics));
        using var image = new System.Reflection.PortableExecutable.PEReader(ImmutableArray.Create(file.ToArray()));
        var md = System.Reflection.Metadata.PEReaderExtensions.GetMetadataReader(image);
        var called = md.MemberReferences.Select(r => md.GetString(md.GetMemberReference(r).Name)).ToList();
        CollectionAssert.Contains(called, ".ctor", "What the DLL calls is read.");
        Assert.IsEmpty(called.Intersect(["Requires", "Ensures", "Throws", "Invariant", "Decreases", "State", "Step", "Old"]));
    }
}

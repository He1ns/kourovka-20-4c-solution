# Independent GAP Verification for Kourovka Notebook Problem 20.4(c)
# Covers Theorem 1 (G_5, G_7), Corollary 2, Proposition 3 (Minimality), Proposition 4 (A_7 obstruction)

AssertEq := function(label, actual, expected)
    if actual <> expected then
        Error("ASSERTION FAILED [", label, "]: actual=", actual, ", expected=", expected);
    fi;
    Print("  [PASS] ", label, " = ", actual, "\n");
end;

CheckCutPcGroup := function(G)
    local cls, c, x, o, k, isReal, ratCount, cutOnlyCount;
    cls := ConjugacyClasses(G);
    ratCount := 0;
    cutOnlyCount := 0;
    for c in cls do
        x := Representative(c);
        o := Order(x);
        if o <= 2 then
            ratCount := ratCount + 1;
            continue;
        fi;
        isReal := (x^(-1) in c);
        for k in [2..QuoInt(o - 1, 2)] do
            if GcdInt(k, o) = 1 then
                if isReal then
                    if not (x^k in c) then
                        return rec(isCut := false, failOrder := o, failPower := k);
                    fi;
                else
                    if not ((x^k in c) or (x^(-k) in c)) then
                        return rec(isCut := false, failOrder := o, failPower := k);
                    fi;
                fi;
            fi;
        od;
        if isReal then
            ratCount := ratCount + 1;
        else
            cutOnlyCount := cutOnlyCount + 1;
        fi;
    od;
    return rec(isCut := true, totalClasses := Length(cls), rational := ratCount, strictlyCut := cutOnlyCount);
end;

AssertWitnessFailsCut := function(label, Gperm, g, expectedOrder, k)
    local iso, Gpc, x, ok;
    AssertEq(Concatenation(label, " witness order"), Order(g), expectedOrder);
    iso := IsomorphismPcGroup(Gperm);
    Gpc := Image(iso);
    x := Image(iso, g);
    ok := IsConjugate(Gpc, x, x^k) or IsConjugate(Gpc, x^(-1), x^k);
    AssertEq(Concatenation(label, " g^", String(k), " conj to g^{+-1}"), ok, false);
end;

Print("=== PART 1: Theorem 1 & Corollary 2 for G_5 <= S_25 (p = 5) ===\n");
v0_5 := (1,2,3,4,5);
s_5  := (1,6,11,16,21)(2,7,12,17,22)(3,8,13,18,23)(4,9,14,19,24)(5,10,15,20,25);
t1_5 := (6,11,21,16)(7,12,22,17)(8,13,23,18)(9,14,24,19)(10,15,25,20);
t2_5 := (2,3,5,4)(7,8,10,9)(12,13,15,14)(17,18,20,19)(22,23,25,24);

G5 := Group(v0_5, s_5, t1_5, t2_5);
AssertEq("Size(G5)", Size(G5), 250000);
AssertEq("IsSolvableGroup(G5)", IsSolvableGroup(G5), true);
AssertEq("DerivedLength(G5)", DerivedLength(G5), 3);

O5 := PCore(G5, 5);
AssertEq("Size(O5)", Size(O5), 15625);
AssertEq("Exponent(O5)", Exponent(O5), 25);
AssertEq("NilpotencyClassOfGroup(O5)", NilpotencyClassOfGroup(O5), 5);
AssertEq("O5 = FittingSubgroup(G5)", O5 = FittingSubgroup(G5), true);
AssertEq("Centralizer(G5, O5) = Center(O5)", Centralizer(G5, O5) = Center(O5), true);
AssertEq("Size(Center(O5))", Size(Center(O5)), 5);

iso5 := IsomorphismPcGroup(G5);
G5pc := Image(iso5);
res5 := CheckCutPcGroup(G5pc);
AssertEq("G5 isCut (all 115 conjugacy classes)", res5.isCut, true);
AssertEq("G5 totalClasses", res5.totalClasses, 115);
AssertEq("G5 rationalClasses", res5.rational, 83);
AssertEq("G5 strictlyCutClasses", res5.strictlyCut, 32);

tbl5 := CharacterTable(G5pc);
irrs5 := Irr(tbl5);
nonCutChars := 0;
for chi in irrs5 do
    vals := ValuesOfClassFunction(chi);
    F := Field(Rationals, vals);
    deg := Dimension(F);
    if deg > 2 then
        nonCutChars := nonCutChars + 1;
    elif deg = 2 and GaloisCyc(vals, -1) = vals then
        nonCutChars := nonCutChars + 1;
    fi;
od;
AssertEq("G5 non-cut irreducible characters (CharacterTable)", nonCutChars, 0);

Print("\n=== PART 2: Theorem 1 & Corollary 2 for G_7 <= S_49 (p = 7) ===\n");
v0_7 := (1,2,3,4,5,6,7);
s_7  := (1,8,15,22,29,36,43)(2,9,16,23,30,37,44)(3,10,17,24,31,38,45)(4,11,18,25,32,39,46)(5,12,19,26,33,40,47)(6,13,20,27,34,41,48)(7,14,21,28,35,42,49);
t1_7 := (8,22,15,43,29,36)(9,23,16,44,30,37)(10,24,17,45,31,38)(11,25,18,46,32,39)(12,26,19,47,33,40)(13,27,20,48,34,41)(14,28,21,49,35,42);
t2_7 := (2,4,3,7,5,6)(9,11,10,14,12,13)(16,18,17,21,19,20)(23,25,24,28,26,27)(30,32,31,35,33,34)(37,39,38,42,40,41)(44,46,45,49,47,48);

G7 := Group(v0_7, s_7, t1_7, t2_7);
AssertEq("Size(G7)", Size(G7), 207532836);
AssertEq("IsSolvableGroup(G7)", IsSolvableGroup(G7), true);
AssertEq("DerivedLength(G7)", DerivedLength(G7), 3);

O7 := PCore(G7, 7);
AssertEq("Size(O7)", Size(O7), 5764801);
AssertEq("Exponent(O7)", Exponent(O7), 49);
AssertEq("NilpotencyClassOfGroup(O7)", NilpotencyClassOfGroup(O7), 7);
AssertEq("O7 = FittingSubgroup(G7)", O7 = FittingSubgroup(G7), true);
AssertEq("Centralizer(G7, O7) = Center(O7)", Centralizer(G7, O7) = Center(O7), true);
AssertEq("Size(Center(O7))", Size(Center(O7)), 7);

iso7 := IsomorphismPcGroup(G7);
G7pc := Image(iso7);
res7 := CheckCutPcGroup(G7pc);
AssertEq("G7 isCut (all 3689 conjugacy classes)", res7.isCut, true);
AssertEq("G7 totalClasses", res7.totalClasses, 3689);
AssertEq("G7 rationalClasses", res7.rational, 3541);
AssertEq("G7 strictlyCutClasses", res7.strictlyCut, 148);

Print("\n=== PART 3: Proposition 3 (Minimality of C_{p-1} x C_{p-1}) ===\n");
ones_5 := Product([0..4], i -> s_5^(-i) * v0_5 * s_5^i);
e01_5  := v0_5 * (s_5^(-1) * v0_5 * s_5);
AssertWitnessFailsCut("p=5 M1 (2|c)",       Group(v0_5, s_5, t1_5, t2_5^2),        ones_5, 5, 2);
AssertWitnessFailsCut("p=5 M2 (2|b)",       Group(v0_5, s_5, t1_5^2, t2_5),        s_5,    5, 2);
AssertWitnessFailsCut("p=5 M3 (b=c mod 2)", Group(v0_5, s_5, t1_5*t2_5, t1_5^2),   e01_5,  5, 2);

ones_7 := Product([0..6], i -> s_7^(-i) * v0_7 * s_7^i);
e01_7  := v0_7 * (s_7^(-1) * v0_7 * s_7);
vQ_7   := (s_7^(-1)*v0_7*s_7) * (s_7^(-2)*v0_7*s_7^2) * (s_7^(-4)*v0_7*s_7^4);
AssertWitnessFailsCut("p=7 M1 (3|c)",        Group(v0_7, s_7, t1_7, t2_7^3),           ones_7,         7,  2);
AssertWitnessFailsCut("p=7 M2 (3|b)",        Group(v0_7, s_7, t1_7^3, t2_7),           s_7,            7,  2);
AssertWitnessFailsCut("p=7 M3 (c=b mod 3)",  Group(v0_7, s_7, t1_7*t2_7, t2_7^3),      e01_7,          7,  2);
AssertWitnessFailsCut("p=7 M4 (c=-b mod 3)", Group(v0_7, s_7, t1_7*t2_7^(-1), t2_7^3), e01_7,          7,  2);
AssertWitnessFailsCut("p=7 N1 (2|c)",        Group(v0_7, s_7, t1_7, t2_7^2),           v0_7 * t1_7^2,  21, 2);
AssertWitnessFailsCut("p=7 N2 (2|b)",        Group(v0_7, s_7, t1_7^2, t2_7),           s_7 * t2_7^2,   21, 2);
AssertWitnessFailsCut("p=7 N3 (b=c mod 2)",  Group(v0_7, s_7, t1_7*t2_7, t2_7^2),      vQ_7 * t1_7^2,  21, 2);

Print("\n=== PART 4: Proposition 4 (A_7 Obstruction in B_7(F_p)) ===\n");
CheckA7NonCut := function(p)
    local F, z, o, A, I7, u, k, B, pairs, idx, diagPos, eqs, row, i, j, l, ns, v, hasNonZeroDiag;
    F := GF(p);
    z := Zero(F);
    o := One(F);
    A := NullMat(7, 7, F);
    for pairs in [[1,2],[2,4],[3,4],[3,6],[4,5],[5,7],[6,7]] do
        A[pairs[1]][pairs[2]] := o;
    od;
    I7 := IdentityMat(7, F);
    u := I7 + A;
    AssertEq(Concatenation("Order(I7+A7) over GF(", String(p), ")"), Order(u), p);
    idx := NullMat(7, 7);
    diagPos := [];
    l := 0;
    for i in [1..7] do
        for j in [i..7] do
            l := l + 1;
            idx[i][j] := l;
            if i = j then Add(diagPos, l); fi;
        od;
    od;
    for k in [2..p-1] do
        B := u^k - I7;
        eqs := [];
        for i in [1..7] do
            for j in [i+1..7] do
                row := ListWithIdenticalEntries(28, z);
                for l in [i..j-1] do
                    if A[l][j] <> z then row[idx[i][l]] := row[idx[i][l]] + A[l][j]; fi;
                od;
                for l in [i+1..j] do
                    if B[i][l] <> z then row[idx[l][j]] := row[idx[l][j]] - B[i][l]; fi;
                od;
                Add(eqs, row);
            od;
        od;
        ns := NullspaceMat(TransposedMat(eqs));
        hasNonZeroDiag := false;
        for v in ns do
            if ForAny(diagPos, dp -> v[dp] <> z) then
                hasNonZeroDiag := true;
            fi;
        od;
        AssertEq(Concatenation("B_7(GF(", String(p), ")) k=", String(k), " diag-nonzero-exists"), hasNonZeroDiag, false);
    od;
end;

CheckA7NonCut(5);
CheckA7NonCut(7);
CheckA7NonCut(11);

Print("\nALL GAP VERIFICATION ASSERTIONS PASSED!\n");
QuitGap(0);

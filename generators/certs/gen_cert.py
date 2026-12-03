"""Render Long Table certificates (certs.json records) as Lean 4 theorems.

Usage:
  python3 -I gen_cert.py CERTS.json --select largest10 > snippet.lean   (worked example)
  python3 -I gen_cert.py CERTS.json --batch N --size 50 --ns KRCert03 > KRCert03.lean
  python3 -I gen_cert.py CERTS.json --check          (sympy re-check of every rendered identity)

Each record of kind 'cert' or 'origin' becomes
  theorem crit_<l0>_<l1> : ∃ x y z t w c : ℂ, E0 ∧ E1 ∧ E2 ∧ E3 ∧ E4 ∧ E5
with l0, l1 written in literally, in exactly the shape of `KorasRussell.LinwCrit l0 l1`
(so `LinwCrit.not_isCoord crit_…` typechecks with `l0 := ![…]`, `l1 := ![…]`).
Records of kind 'noncritical' are skipped.
"""
import json
import sys
from fractions import Fraction

HEADER = "-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)\n"

TOOLS = r'''
/-! ## Tools: a root of a complex polynomial given in Horner form -/

/-- Horner form with the constant term first and the leading coefficient `a` last:
`hornerC a [b₀, b₁, …, b_{n-1}] s = b₀ + s * (b₁ + s * (… + s * (b_{n-1} + s * a)))`. -/
def hornerC (a : ℂ) : List ℂ → ℂ → ℂ
  | [], _ => a
  | b :: l, s => b + s * hornerC a l s

/-- The polynomial whose value is `hornerC a l`. -/
def hornerPoly (a : ℂ) : List ℂ → Polynomial ℂ
  | [] => Polynomial.C a
  | b :: l => Polynomial.C b + Polynomial.X * hornerPoly a l

theorem hornerPoly_eval (a : ℂ) (l : List ℂ) (s : ℂ) :
    (hornerPoly a l).eval s = hornerC a l s := by
  induction l with
  | nil => simp only [hornerPoly, hornerC, Polynomial.eval_C]
  | cons b l ih =>
    simp only [hornerPoly, hornerC, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih]

theorem hornerPoly_degree (a : ℂ) (ha : a ≠ 0) (l : List ℂ) :
    (hornerPoly a l).degree = (l.length : WithBot ℕ) := by
  induction l with
  | nil =>
    rw [List.length_nil, Nat.cast_zero]
    exact Polynomial.degree_C ha
  | cons b l ih =>
    have hX : (Polynomial.X * hornerPoly a l).degree = ((l.length + 1 : ℕ) : WithBot ℕ) := by
      rw [mul_comm, Polynomial.degree_mul_X, ih, Nat.cast_add_one]
    have hlt : (Polynomial.C b).degree < (Polynomial.X * hornerPoly a l).degree :=
      Polynomial.degree_lt_degree (by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_eq_of_degree_eq_some hX]
        exact Nat.succ_pos _)
    show (Polynomial.C b + Polynomial.X * hornerPoly a l).degree =
      (((b :: l).length : ℕ) : WithBot ℕ)
    rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, hX, List.length_cons]

/-- Fundamental theorem of algebra in Horner form: `b + s * (… + s * a)` with `a ≠ 0` and at
least one `s` has a complex root. -/
theorem exists_root_horner (l : List ℂ) (a : ℂ) (ha : a ≠ 0) (b : ℂ) :
    ∃ s : ℂ, hornerC a (b :: l) s = 0 := by
  have hdeg : 0 < (hornerPoly a (b :: l)).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by
      rw [Polynomial.natDegree_eq_of_degree_eq_some (hornerPoly_degree a ha (b :: l))]
      exact Nat.succ_pos _)
  obtain ⟨s, hs⟩ := Complex.exists_root hdeg
  exact ⟨s, (hornerPoly_eval a (b :: l) s).symm.trans hs.eq_zero⟩
'''


def num(q):
    """A rational as a Lean term of type ℂ (parenthesised if not a nonnegative integer)."""
    q = Fraction(q)
    if q.denominator == 1:
        return str(q.numerator) if q.numerator >= 0 else f"({q.numerator})"
    return f"({q.numerator}/{q.denominator})"


def horner(cs, var="s"):
    """Coefficient list (lowest degree first) -> Horner expression string."""
    cs = [Fraction(c) for c in cs]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    if not cs:
        return "0"

    def wrap(e):
        return e if " " not in e else f"({e})"

    out = num(cs[-1])
    for c in reversed(cs[:-1]):
        out = f"{var} * {wrap(out)}" if c == 0 else f"{num(c)} + {var} * {wrap(out)}"
    return out


def lit(a):
    """Coefficient of l0/l1 (an integer) as written in the statement."""
    return num(a)


def statement(l0, l1):
    L0 = [lit(a) for a in l0]
    L1 = [lit(a) for a in l1]
    return ("∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧\n"
            f"      {L0[0]} + w * {L1[0]} = c * (1 + 2 * x * y) ∧ {L0[1]} + w * {L1[1]} = c * x ^ 2 ∧\n"
            f"      {L0[2]} + w * {L1[2]} = c * (2 * z) ∧ {L0[3]} + w * {L1[3]} = c * (3 * t ^ 2) ∧\n"
            f"      {L1[0]} * x + {L1[1]} * y + {L1[2]} * z + {L1[3]} * t = 0")


def code(v):
    return "".join({-1: "m", 0: "0", 1: "1"}[a] for a in v)


def name(rec):
    return f"crit_{code(rec['l0'])}_{code(rec['l1'])}"


def theorem(rec):
    l0, l1 = rec["l0"], rec["l1"]
    head = (f"/-- Class key {rec['key']}: `l0 = {l0}`, `l1 = {l1}` ({rec['kind']}"
            + (f", certified on the slice {rec['slice']} = 0" if rec.get("slice") else "")
            + "). -/\n"
            f"theorem {name(rec)} :\n    {statement(l0, l1)} := by\n")
    if rec["kind"] == "origin":
        w0 = Fraction(rec["w0"])
        c0 = Fraction(l0[0]) + w0 * Fraction(l1[0])
        body = (f"  exact ⟨0, 0, 0, 0, {num(w0)}, {num(c0)}, by norm_num, by norm_num, by norm_num,\n"
                f"    by norm_num, by norm_num, by norm_num⟩\n")
        return head + body
    P = [Fraction(a) for a in rec["P"]]
    assert len(P) >= 2 and P[-1] != 0
    b, mid, a = P[0], P[1:-1], P[-1]
    pts = [horner(rec[k]) for k in "XYZTWC"]
    Qs = [horner(q) for q in rec["Q"]]
    body = (f"  obtain ⟨s, hs⟩ := exists_root_horner [{', '.join(num(u) for u in mid)}] {num(a)}"
            f" (by norm_num) {num(b)}\n"
            f"  simp only [hornerC] at hs\n"
            f"  exact ⟨{pts[0]},\n    {pts[1]},\n    {pts[2]},\n    {pts[3]},\n    {pts[4]},\n"
            f"    {pts[5]},\n"
            + ",\n".join(f"    by linear_combination ({q}) * hs" for q in Qs) + "⟩\n")
    return head + body


# ---------------------------------------------------------------- checking with sympy
def check(rec):
    """Re-derive E_i - Q_i * P = 0 from the *rendered* strings (sympy, exact rationals)."""
    import sympy as sp
    s, x, y, z, t, w, c = sp.symbols("s x y z t w c")

    def parse(e):
        return sp.sympify(e.replace("^", "**"), locals={"s": s}, rational=True)

    l0 = [sp.Integer(a) for a in rec["l0"]]
    l1 = [sp.Integer(a) for a in rec["l1"]]
    if rec["kind"] == "origin":
        w0 = sp.Rational(str(Fraction(rec["w0"])))
        X = Y = Z = T = sp.Integer(0); W = w0; C = l0[0] + w0 * l1[0]
        P = None
    else:
        X, Y, Z, T, W, C = [parse(horner(rec[k])) for k in "XYZTWC"]
        P = parse(f"{horner(rec['P'])}")
    E = [X + X**2 * Y + Z**2 + T**3,
         l0[0] + W * l1[0] - C * (1 + 2 * X * Y),
         l0[1] + W * l1[1] - C * X**2,
         l0[2] + W * l1[2] - C * (2 * Z),
         l0[3] + W * l1[3] - C * (3 * T**2),
         l1[0] * X + l1[1] * Y + l1[2] * Z + l1[3] * T]
    if P is None:
        return all(sp.simplify(e) == 0 for e in E)
    Q = [parse(horner(q)) for q in rec["Q"]]
    return all(sp.expand(e - q * P) == 0 for e, q in zip(E, Q))


def main(argv):
    recs = json.load(open(argv[1]))
    usable = [r for r in recs if r["kind"] in ("cert", "origin")]
    if "--check" in argv:
        bad = [name(r) for r in usable if not check(r)]
        print(f"checked {len(usable)} records, {len(bad)} bad", bad[:10])
        return
    if "--select" in argv:
        which = argv[argv.index("--select") + 1]
        if which == "largest10":
            c10 = [r for r in usable if r["kind"] == "cert" and len(r["P"]) == 11]
            sel = [max(c10, key=lambda r: len(json.dumps(r)))]
        elif which == "origin":
            sel = [next(r for r in usable if r["kind"] == "origin" and Fraction(r["w0"]) != 0)]
        else:
            sel = [r for r in usable if name(r) == which]
        print("\n".join(theorem(r) for r in sel))
        return
    if "--aggregate" in argv:
        # final file: one theorem per class, ¬ IsCoord (linw ![l0] ![l1]) over ℂ.
        # Import lines are placeholders: the lead fills in the LongTable.P_<id> modules.
        size = int(argv[argv.index("--size") + 1]) if "--size" in argv else 50
        nb = (len(usable) + size - 1) // size
        out = [HEADER, "import Mathlib\n", "import LongTable.P_COORDLEMMA  -- CoordLemma.lean\n"]
        out += [f"import LongTable.P_BATCH{k:02d}  -- KRCert{k:02d}\n" for k in range(nb)]
        out.append("\nopen KorasRussell\n\n")
        for i, r in enumerate(usable):
            k = i // size
            v0 = ", ".join(str(a) for a in r["l0"]); v1 = ", ".join(str(a) for a in r["l1"])
            out.append(f"theorem notCoord_{code(r['l0'])}_{code(r['l1'])} :\n"
                       f"    ¬ IsCoord (linw (K := ℂ) ![{v0}] ![{v1}]) :=\n"
                       f"  LinwCrit.not_isCoord KRCert{k:02d}.{name(r)}\n\n")
        sys.stdout.write("".join(out))
        return
    if "--batch" in argv:
        k = int(argv[argv.index("--batch") + 1])
        size = int(argv[argv.index("--size") + 1]) if "--size" in argv else 50
        ns = argv[argv.index("--ns") + 1] if "--ns" in argv else f"KRCert{k:02d}"
        part = usable[k * size:(k + 1) * size]
        out = [HEADER, "import Mathlib\n\n",
               f"/-! # Koras–Russell LINW critical-point certificates, batch {k} "
               f"({len(part)} classes)\n\nEach theorem gives a point of `X × A¹` and a multiplier "
               "at which the gradient of `l0 + w·l1` is `c` times that of `R`, in the shape of "
               "`KorasRussell.LinwCrit`. -/\n\n",
               "noncomputable section\n\n", f"namespace {ns}\n", TOOLS, "\n"]
        out += [theorem(r) + "\n" for r in part]
        out.append(f"end {ns}\n")
        sys.stdout.write("".join(out))
        return


if __name__ == "__main__":
    main(sys.argv)

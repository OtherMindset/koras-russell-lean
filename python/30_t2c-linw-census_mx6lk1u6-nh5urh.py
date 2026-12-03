# T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis.
# X = {R = 0}, R = x + x^2 y + z^2 + t^3; a = l0 + w*l1 on X x A^1. S = X n {l1 = 0}, C_c = S n {l0 = c}.
# chi(F_c) = 1 - chi(S) + chi(C_c). A function is excluded if it has a critical point (N1) or some chi(F_c) != 1.
CHUNK = 8
import itertools
from sympy import (symbols, Poly, QQ, sqf_list, sqf_part, factor_list, discriminant, invert, Rational,
                   S as SS, expand, groebner, Matrix, gcd as pgcd)
x, y, z, t, w, u, v, e = symbols('x y z t w u v e')
R = x + x**2*y + z**2 + t**3
VARS = (x, y, z, t)
CVALS = [0, 1, -1, 2, Rational(1, 2), -3, Rational(5, 7)]

def lin(c): return sum(ci*vi for ci, vi in zip(c, VARS))

# ---------- exact Euler characteristic of an affine plane curve G(u, v) = 0 ----------
def kpoly(G1, P):
    cs = [Poly(c, u, domain=QQ).rem(P) for c in Poly(G1, v).all_coeffs()]
    while cs and cs[0].is_zero: cs.pop(0)
    return cs
def kinv(a, P): return Poly(invert(a.as_expr(), P.as_expr(), u), u, domain=QQ)
def krem(A, B, P):
    A = A[:]; ib = kinv(B[0], P)
    while A and len(A) >= len(B):
        q = (A[0]*ib).rem(P)
        for i in range(len(B)): A[i] = (A[i] - q*B[i]).rem(P)
        A.pop(0)
        while A and A[0].is_zero: A.pop(0)
    return A
def nroots(G1, P):
    """distinct roots v of G1(b, v), b a root of the irreducible P(u)"""
    A = kpoly(G1, P)
    if len(A) <= 1: return 0
    n = len(A) - 1
    B = [(A[i]*(n - i)).rem(P) for i in range(n)]
    while B and B[0].is_zero: B.pop(0)
    X1, Y1 = A, B
    while Y1: X1, Y1 = Y1, krem(X1, Y1, P)
    return n - (len(X1) - 1)
def irr(f):
    f = Poly(f, u, domain=QQ)
    if f.degree() <= 0: return []
    return [Poly(g, u, domain=QQ) for g, _ in factor_list(f.as_expr())[1] if Poly(g, u).degree() > 0]
def chi_curve(G):
    G = expand(G)
    if G == 0: raise ValueError("curve is the whole plane")
    if Poly(G, u, v).total_degree() == 0: return 0
    Gr = 1
    for g, _ in sqf_list(G)[1]: Gr *= g
    Gr = expand(Gr)
    cs = [Poly(c, u, domain=QQ) for c in Poly(Gr, v).all_coeffs()]
    h = cs[0]
    for c in cs[1:]: h = h.gcd(c)
    G1 = Poly(Gr, u, v, domain=QQ).exquo(Poly(h.as_expr(), u, v, domain=QQ)).as_expr()
    d = Poly(G1, v).degree(); chi = 0
    if d >= 1:
        L = Poly(G1, v).LC(); D = discriminant(G1, v) if d >= 2 else SS(1)
        bad = irr(expand(L*D))
        chi = d*(1 - sum(P.degree() for P in bad)) + sum(P.degree()*nroots(G1, P) for P in bad)
    for P in irr(h.as_expr()):
        chi += P.degree() - (P.degree()*nroots(G1, P) if d >= 1 else 0)
    return chi

# ---------- chi(S), S = X n {l1 = 0}: strata x = 0 (z = s^3, t = -s^2) and x != 0 (y eliminated) ----------
def nz_roots(f):
    f = Poly(sqf_part(Poly(f, e, domain=QQ).as_expr()), e, domain=QQ)
    while f.degree() > 0 and f.coeff_monomial(1) == 0: f = f.exquo(Poly(e, e, domain=QQ))
    return f.degree()
def chi_S(l1):
    al, be, ga, de = l1
    c0 = 1 if (be, ga, de) == (0, 0, 0) else chi_curve(be*v + ga*u**3 - de*u**2)
    if be == 0: return c0
    # fibres over x = e != 0: z^2 + t^3 + a1 z + a2 t + a0 = 0, Weierstrass cubics: chi -1 smooth, 0 nodal, 1 cuspidal
    a1, a2, a0 = Rational(-ga, be)*e**2, Rational(-de, be)*e**2, e - Rational(al, be)*e**3
    k0 = expand(a0 - a1**2/4); D = expand(-4*a2**3 - 27*k0**2)
    g = Poly(k0, e, domain=QQ) if expand(a2) == 0 else pgcd(Poly(a2, e, domain=QQ), Poly(k0, e, domain=QQ))
    ncusp = nz_roots(g.as_expr()) if g.degree() > 0 else 0
    if D == 0:
        return c0 + (0 if (expand(a2) == 0 and k0 == 0) else ncusp)
    return c0 + (nz_roots(D) - ncusp) + 2*ncusp

# ---------- C_c as a plane curve ----------
def curve(l1, l0c, c):
    p1 = next(i for i in range(4) if l1[i] != 0); p2 = next(i for i in range(4) if l0c[i] != 0)
    fr = [i for i in range(4) if i not in (p1, p2)]
    sub = {VARS[fr[0]]: u, VARS[fr[1]]: v}
    e2 = ((c - sum(l0c[i]*VARS[i] for i in range(4) if i != p2))/l0c[p2]).subs(sub)
    e1 = (-sum(l1[i]*VARS[i] for i in range(4) if i != p1)/l1[p1]).subs(sub).subs(VARS[p2], e2)
    sub[VARS[p2]] = e2; sub[VARS[p1]] = e1
    return expand(R.subs(sub, simultaneous=True))

def noncritical(l1, l0c):
    a = lin(l0c) + w*lin(l1)
    J = Matrix([[R.diff(q) for q in (x, y, z, t, w)], [a.diff(q) for q in (x, y, z, t, w)]])
    mins = [J[0, i]*J[1, j] - J[0, j]*J[1, i] for i in range(5) for j in range(i + 1, 5)]
    return groebner([R] + mins, x, y, z, t, w, order='grevlex').exprs == [1]

def n2_pass(l0, l1):
    """T2's N2 (equidistribution over F_p, p = 5, 7, 11), recounted by brute force"""
    for p in (5, 7, 11):
        pts = [(a_, b_, c_, d_) for a_ in range(p) for b_ in range(p) for c_ in range(p) for d_ in range(p)
               if (a_ + a_*a_*b_ + c_*c_ + d_**3) % p == 0]
        cnt = [0]*p
        for P in pts:
            A0 = sum(l0[i]*P[i] for i in range(4)); A1 = sum(l1[i]*P[i] for i in range(4))
            for ww in range(p): cnt[(A0 + ww*A1) % p] += 1
        if any(cc != p**3 for cc in cnt): return False
    return True

# ---------- LINW, classes (l1 up to sign, l0 modulo l1), this chunk ----------
coefs = list(itertools.product((-1, 0, 1), repeat=4))
def key(l0, l1):
    l0, l1 = list(l0), list(l1); piv = next(i for i in range(4) if l1[i] != 0)
    if l1[piv] < 0: l1 = [-c for c in l1]; l0 = [-c for c in l0]
    mu = Rational(l0[piv], l1[piv])
    return tuple(l1), tuple(Rational(l0[i]) - mu*l1[i] for i in range(4))
L1s = sorted(l1 for l1 in coefs if any(l1) and next(c for c in l1 if c) > 0)
mine = set(L1s[5*(CHUNK - 1):5*CHUNK])
classes = {}
for l1 in coefs:
    if not any(l1): continue
    for l0 in coefs:
        k = key(l0, l1)
        if k[0] in mine: classes.setdefault(k, []).append((l0, l1))
nfun = sum(len(m) for m in classes.values())
print(f"T2c chunk {CHUNK}/8: lines l1 {sorted(mine)}; {len(classes)} classes, {nfun} functions")
chiS = {l1: chi_S(l1) for l1 in mine}
print("chi(S):", {str(l1): chiS[l1] for l1 in sorted(mine)})
crit = []; chi_bad = []; surv = []
for k in sorted(classes):
    l1, l0c = k
    if not any(l0c) or not noncritical(l1, l0c):
        crit.append(k); continue
    prof = [chi_curve(curve(l1, l0c, c)) for c in CVALS]
    if any(1 - chiS[l1] + pc != 1 for pc in prof): chi_bad.append((k, prof))
    else: surv.append((k, prof))
fm = lambda ks: sum(len(classes[k]) for k in ks)
print(f"N1: {len(crit)} classes ({fm(crit)} functions) have a critical point")
print(f"fibre test: {len(chi_bad)} classes ({fm([k for k, _ in chi_bad])} functions) have some chi(F_c) != 1")
removed = passed = 0
for k, prof in surv:
    mem = classes[k]; st = [n2_pass(l0, l1) for l0, l1 in mem]
    removed += st.count(False); passed += st.count(True)
    print(f"  survivor: l1 {k[0]}, l0 mod l1 {tuple(str(q) for q in k[1])}; chi(C_c) {prof}; "
          f"{len(mem)} functions, N2-removed {st.count(False)}")
print(f"survivors: {len(surv)} classes ({fm([k for k, _ in surv])} functions): {removed} N2-removed, {passed} passed N2")
if removed:
    print(f"T2c chunk {CHUNK}/8 PASS: {removed} N2-removed functions survive N1 and the fibre test over C")
else:
    print(f"T2c chunk {CHUNK}/8 FAIL-X: no N2-removed function survives N1 and the fibre test over C")

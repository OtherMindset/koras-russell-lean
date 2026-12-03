# T2c recount (supports the attempt this builds on): the 166 classes of census class LINW that pass N1 in T2c.
# X = {R = 0}, R = x + x^2 y + z^2 + t^3; a = l0 + w*l1; S = X n {l1 = 0}; C_c = S n {l0 = c}; chi(F_c) = 1 - chi(S) + chi(C_c).
# For each class, chi(C_c) at seven values of c is computed exactly by projecting the plane curve C_c to each coordinate in turn.
# If chi(C_c) varies with c, some fibre F_c has chi != 1, whatever chi(S) is, so a is not a coordinate.
import itertools
from sympy import (symbols, Poly, QQ, sqf_list, sqf_part, factor_list, discriminant, invert, Rational,
                   S as SS, expand, gcd as pgcd)
x, y, z, t, u, v, e = symbols('x y z t u v e')
R = x + x**2*y + z**2 + t**3
VARS = (x, y, z, t)
CVALS = [0, 1, -1, 2, Rational(1, 2), -3, Rational(5, 7)]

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
def nz_roots(f):
    f = Poly(sqf_part(Poly(f, e, domain=QQ).as_expr()), e, domain=QQ)
    while f.degree() > 0 and f.coeff_monomial(1) == 0: f = f.exquo(Poly(e, e, domain=QQ))
    return f.degree()
def chi_S(l1):
    al, be, ga, de = l1
    c0 = 1 if (be, ga, de) == (0, 0, 0) else chi_curve(be*v + ga*u**3 - de*u**2)
    if be == 0: return c0
    a1, a2, a0 = Rational(-ga, be)*e**2, Rational(-de, be)*e**2, e - Rational(al, be)*e**3
    k0 = expand(a0 - a1**2/4); D = expand(-4*a2**3 - 27*k0**2)
    g = Poly(k0, e, domain=QQ) if expand(a2) == 0 else pgcd(Poly(a2, e, domain=QQ), Poly(k0, e, domain=QQ))
    ncusp = nz_roots(g.as_expr()) if g.degree() > 0 else 0
    if D == 0:
        return c0 + (0 if (expand(a2) == 0 and k0 == 0) else ncusp)
    return c0 + (nz_roots(D) - ncusp) + 2*ncusp
def curve(l1, l0c, c):
    p1 = next(i for i in range(4) if l1[i] != 0); p2 = next(i for i in range(4) if l0c[i] != 0)
    fr = [i for i in range(4) if i not in (p1, p2)]
    sub = {VARS[fr[0]]: u, VARS[fr[1]]: v}
    e2 = ((c - sum(l0c[i]*VARS[i] for i in range(4) if i != p2))/l0c[p2]).subs(sub)
    e1 = (-sum(l1[i]*VARS[i] for i in range(4) if i != p1)/l1[p1]).subs(sub).subs(VARS[p2], e2)
    sub[VARS[p2]] = e2; sub[VARS[p1]] = e1
    return expand(R.subs(sub, simultaneous=True))

# the classes of LINW (l1 up to sign with a positive leading coefficient, l0 reduced mod l1), with their sizes
coefs = list(itertools.product((-1, 0, 1), repeat=4))
def key(l0, l1):
    l0, l1 = list(l0), list(l1); piv = next(i for i in range(4) if l1[i] != 0)
    if l1[piv] < 0: l1 = [-c for c in l1]; l0 = [-c for c in l0]
    mu = Rational(l0[piv], l1[piv])
    return tuple(l1), tuple(Rational(l0[i]) - mu*l1[i] for i in range(4))
size = {}
for l1 in coefs:
    if not any(l1): continue
    for l0 in coefs:
        k = key(l0, l1); size[k] = size.get(k, 0) + 1
L1s = sorted(l1 for l1 in coefs if any(l1) and next(c for c in l1 if c) > 0)

# the classes that pass N1 in the T2c chunks: (l1, l0 mod l1), each 4 entries in -2..2
PASS_N1 = [((0, 0, 0, 1), (-1, 0, -1, 0)), ((0, 0, 0, 1), (-1, 0, 1, 0)), ((0, 0, 0, 1), (0, -1, 0, 0)), 
    ((0, 0, 0, 1), (0, 0, -1, 0)), ((0, 0, 0, 1), (0, 0, 1, 0)), ((0, 0, 0, 1), (0, 1, 0, 0)), 
    ((0, 0, 0, 1), (1, 0, -1, 0)), ((0, 0, 0, 1), (1, 0, 1, 0)), ((0, 0, 1, -1), (-1, 0, 0, -2)), 
    ((0, 0, 1, -1), (-1, 0, 0, 1)), ((0, 0, 1, -1), (-1, 0, 0, 2)), ((0, 0, 1, -1), (0, 0, 0, -2)), 
    ((0, 0, 1, -1), (0, 0, 0, -1)), ((0, 0, 1, -1), (0, 0, 0, 1)), ((0, 0, 1, -1), (0, 0, 0, 2)), 
    ((0, 0, 1, -1), (1, 0, 0, -2)), ((0, 0, 1, -1), (1, 0, 0, -1)), ((0, 0, 1, -1), (1, 0, 0, 2)), 
    ((0, 0, 1, 0), (-1, 0, 0, -1)), ((0, 0, 1, 0), (-1, 0, 0, 1)), ((0, 0, 1, 0), (0, -1, 0, 0)), 
    ((0, 0, 1, 0), (0, 0, 0, -1)), ((0, 0, 1, 0), (0, 0, 0, 1)), ((0, 0, 1, 0), (0, 1, 0, 0)), 
    ((0, 0, 1, 0), (1, 0, 0, -1)), ((0, 0, 1, 0), (1, 0, 0, 1)), ((0, 0, 1, 1), (-1, 0, 0, -2)), 
    ((0, 0, 1, 1), (-1, 0, 0, 1)), ((0, 0, 1, 1), (-1, 0, 0, 2)), ((0, 0, 1, 1), (0, 0, 0, -2)), 
    ((0, 0, 1, 1), (0, 0, 0, -1)), ((0, 0, 1, 1), (0, 0, 0, 1)), ((0, 0, 1, 1), (0, 0, 0, 2)), 
    ((0, 0, 1, 1), (1, 0, 0, -2)), ((0, 0, 1, 1), (1, 0, 0, -1)), ((0, 0, 1, 1), (1, 0, 0, 2)), 
    ((0, 1, 0, 0), (0, 0, -1, -1)), ((0, 1, 0, 0), (0, 0, -1, 0)), ((0, 1, 0, 0), (0, 0, -1, 1)), 
    ((0, 1, 0, 0), (0, 0, 0, -1)), ((0, 1, 0, 0), (0, 0, 0, 1)), ((0, 1, 0, 0), (0, 0, 1, -1)), 
    ((0, 1, 0, 0), (0, 0, 1, 0)), ((0, 1, 0, 0), (0, 0, 1, 1)), ((1, 0, -1, -1), (0, 0, -2, -1)), 
    ((1, 0, -1, -1), (0, 0, -2, 0)), ((1, 0, -1, -1), (0, 0, -1, -2)), ((1, 0, -1, -1), (0, 0, -1, 0)), 
    ((1, 0, -1, -1), (0, 0, -1, 1)), ((1, 0, -1, -1), (0, 0, 0, -2)), ((1, 0, -1, -1), (0, 0, 0, -1)), 
    ((1, 0, -1, -1), (0, 0, 0, 1)), ((1, 0, -1, -1), (0, 0, 0, 2)), ((1, 0, -1, -1), (0, 0, 1, -1)), 
    ((1, 0, -1, -1), (0, 0, 1, 0)), ((1, 0, -1, -1), (0, 0, 1, 2)), ((1, 0, -1, -1), (0, 0, 2, 0)), 
    ((1, 0, -1, -1), (0, 0, 2, 1)), ((1, 0, -1, 0), (0, -1, 0, 0)), ((1, 0, -1, 0), (0, 0, -2, -1)), 
    ((1, 0, -1, 0), (0, 0, -2, 1)), ((1, 0, -1, 0), (0, 0, -1, -1)), ((1, 0, -1, 0), (0, 0, -1, 1)), 
    ((1, 0, -1, 0), (0, 0, 0, -1)), ((1, 0, -1, 0), (0, 0, 0, 1)), ((1, 0, -1, 0), (0, 0, 1, -1)), 
    ((1, 0, -1, 0), (0, 0, 1, 1)), ((1, 0, -1, 0), (0, 0, 2, -1)), ((1, 0, -1, 0), (0, 0, 2, 1)), 
    ((1, 0, -1, 0), (0, 1, 0, 0)), ((1, 0, -1, 1), (0, 0, -2, 0)), ((1, 0, -1, 1), (0, 0, -2, 1)), 
    ((1, 0, -1, 1), (0, 0, -1, -1)), ((1, 0, -1, 1), (0, 0, -1, 0)), ((1, 0, -1, 1), (0, 0, 0, -2)), 
    ((1, 0, -1, 1), (0, 0, 0, -1)), ((1, 0, -1, 1), (0, 0, 0, 1)), ((1, 0, -1, 1), (0, 0, 0, 2)), 
    ((1, 0, -1, 1), (0, 0, 1, 0)), ((1, 0, -1, 1), (0, 0, 1, 1)), ((1, 0, -1, 1), (0, 0, 2, -1)), 
    ((1, 0, -1, 1), (0, 0, 2, 0)), ((1, 0, 0, -1), (0, -1, 0, -1)), ((1, 0, 0, -1), (0, 0, -1, -2)), 
    ((1, 0, 0, -1), (0, 0, -1, -1)), ((1, 0, 0, -1), (0, 0, -1, 0)), ((1, 0, 0, -1), (0, 0, -1, 1)), 
    ((1, 0, 0, -1), (0, 0, -1, 2)), ((1, 0, 0, -1), (0, 0, 1, -2)), ((1, 0, 0, -1), (0, 0, 1, -1)), 
    ((1, 0, 0, -1), (0, 0, 1, 0)), ((1, 0, 0, -1), (0, 0, 1, 1)), ((1, 0, 0, -1), (0, 0, 1, 2)), 
    ((1, 0, 0, -1), (0, 1, 0, 1)), ((1, 0, 0, 0), (0, -1, -1, -1)), ((1, 0, 0, 0), (0, -1, -1, 0)), 
    ((1, 0, 0, 0), (0, -1, -1, 1)), ((1, 0, 0, 0), (0, -1, 0, -1)), ((1, 0, 0, 0), (0, -1, 0, 0)), 
    ((1, 0, 0, 0), (0, -1, 0, 1)), ((1, 0, 0, 0), (0, -1, 1, -1)), ((1, 0, 0, 0), (0, -1, 1, 0)), 
    ((1, 0, 0, 0), (0, -1, 1, 1)), ((1, 0, 0, 0), (0, 0, -1, 0)), ((1, 0, 0, 0), (0, 0, 0, -1)), 
    ((1, 0, 0, 0), (0, 0, 0, 1)), ((1, 0, 0, 0), (0, 0, 1, 0)), ((1, 0, 0, 0), (0, 1, -1, -1)), 
    ((1, 0, 0, 0), (0, 1, -1, 0)), ((1, 0, 0, 0), (0, 1, -1, 1)), ((1, 0, 0, 0), (0, 1, 0, -1)), 
    ((1, 0, 0, 0), (0, 1, 0, 0)), ((1, 0, 0, 0), (0, 1, 0, 1)), ((1, 0, 0, 0), (0, 1, 1, -1)), 
    ((1, 0, 0, 0), (0, 1, 1, 0)), ((1, 0, 0, 0), (0, 1, 1, 1)), ((1, 0, 0, 1), (0, -1, 0, -1)), 
    ((1, 0, 0, 1), (0, 0, -1, -2)), ((1, 0, 0, 1), (0, 0, -1, -1)), ((1, 0, 0, 1), (0, 0, -1, 0)), 
    ((1, 0, 0, 1), (0, 0, -1, 1)), ((1, 0, 0, 1), (0, 0, -1, 2)), ((1, 0, 0, 1), (0, 0, 1, -2)), 
    ((1, 0, 0, 1), (0, 0, 1, -1)), ((1, 0, 0, 1), (0, 0, 1, 0)), ((1, 0, 0, 1), (0, 0, 1, 1)), 
    ((1, 0, 0, 1), (0, 0, 1, 2)), ((1, 0, 0, 1), (0, 1, 0, 1)), ((1, 0, 1, -1), (0, 0, -2, 0)), 
    ((1, 0, 1, -1), (0, 0, -2, 1)), ((1, 0, 1, -1), (0, 0, -1, -1)), ((1, 0, 1, -1), (0, 0, -1, 0)), 
    ((1, 0, 1, -1), (0, 0, -1, 2)), ((1, 0, 1, -1), (0, 0, 0, -2)), ((1, 0, 1, -1), (0, 0, 0, -1)), 
    ((1, 0, 1, -1), (0, 0, 0, 1)), ((1, 0, 1, -1), (0, 0, 0, 2)), ((1, 0, 1, -1), (0, 0, 1, -2)), 
    ((1, 0, 1, -1), (0, 0, 1, 0)), ((1, 0, 1, -1), (0, 0, 1, 1)), ((1, 0, 1, -1), (0, 0, 2, -1)), 
    ((1, 0, 1, -1), (0, 0, 2, 0)), ((1, 0, 1, 0), (0, -1, 0, 0)), ((1, 0, 1, 0), (0, 0, -2, -1)), 
    ((1, 0, 1, 0), (0, 0, -2, 1)), ((1, 0, 1, 0), (0, 0, -1, -1)), ((1, 0, 1, 0), (0, 0, -1, 1)), 
    ((1, 0, 1, 0), (0, 0, 0, -1)), ((1, 0, 1, 0), (0, 0, 0, 1)), ((1, 0, 1, 0), (0, 0, 1, -1)), 
    ((1, 0, 1, 0), (0, 0, 1, 1)), ((1, 0, 1, 0), (0, 0, 2, -1)), ((1, 0, 1, 0), (0, 0, 2, 1)), 
    ((1, 0, 1, 0), (0, 1, 0, 0)), ((1, 0, 1, 1), (0, 0, -2, -1)), ((1, 0, 1, 1), (0, 0, -2, 0)), 
    ((1, 0, 1, 1), (0, 0, -1, 0)), ((1, 0, 1, 1), (0, 0, -1, 1)), ((1, 0, 1, 1), (0, 0, 0, -2)), 
    ((1, 0, 1, 1), (0, 0, 0, -1)), ((1, 0, 1, 1), (0, 0, 0, 1)), ((1, 0, 1, 1), (0, 0, 0, 2)), 
    ((1, 0, 1, 1), (0, 0, 1, -1)), ((1, 0, 1, 1), (0, 0, 1, 0)), ((1, 0, 1, 1), (0, 0, 2, 0)), 
    ((1, 0, 1, 1), (0, 0, 2, 1))]
print(f"T2c recount: {len(size)} classes and {sum(size.values())} functions in LINW; {len(PASS_N1)} classes listed as passing N1")
vary = {}; const = []; mism = 0; nval = 0
for l1, l0c in PASS_N1:
    k = (tuple(l1), tuple(Rational(q) for q in l0c))
    assert k in size, k
    p1, p2 = [], []
    for c in CVALS:
        G = curve(l1, l0c, c)
        a1 = chi_curve(G); a2 = chi_curve(G.subs({u: v, v: u}, simultaneous=True))
        nval += 2; mism += (a1 != a2); p1.append(a1)
    ch = L1s.index(tuple(l1))//5 + 1
    if len(set(p1)) > 1: vary.setdefault(ch, []).append(k)
    else: const.append((k, p1[0], chi_S(l1)))
for ch in range(1, 9):
    ks = vary.get(ch, [])
    print(f"  chunk {ch}: {len(ks)} classes ({sum(size[k] for k in ks)} functions) with chi(C_c) varying in c")
print(f"projections: {nval} values of chi(C_c) computed, mismatches between the two projections: {mism}")
print(f"constant profiles: {len(const)} classes ({sum(size[k] for k, _, _ in const)} functions), "
      f"chi(C_c) and chi(S) values {sorted(set((a, b) for _, a, b in const))}, l1 lines {sorted(set(k[0] for k, _, _ in const))}")
nv = sum(len(ks) for ks in vary.values())
print(f"T2c recount: {nv} classes ({sum(size[k] for ks in vary.values() for k in ks)} functions) have chi(C_c) varying in c, "
      f"so each has a fibre with chi != 1, whatever chi(S) is")

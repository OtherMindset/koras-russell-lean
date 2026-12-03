# Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on).
# X = {R = 0}, R = x + x^2 y + z^2 + t^3. A class of functions a on X x A^1 is excluded if some fibre F_c = {a = c}
# has chi != 1 at c in CVALS (fibre test, exact, below) or a has a critical point (N1, Groebner basis over Q).
# Classes over C: a ~ lam*a, w ~ nu*w + mu, and the automorphism z -> -z of X; one integer member is tested.
CLASS = 'QUADW'      # 'LINW5': l0 + w*l1, coefficients in {-2..2}; 'QUADW': l0 + w*l1 + w^2*l2, coefficients in {-1,0,1}
CHUNK = 266
NCHUNKS = 400
import itertools
from math import gcd
from sympy import symbols, groebner, expand
from flint import fmpq_poly, fmpq, fmpq_mpoly_ctx
CTX = fmpq_mpoly_ctx.get(('u', 'v'), 'lex')
U, V = CTX.gens()

def upoly(m):
    """an mpoly in u alone as fmpq_poly"""
    cs = [fmpq(0)]*(m.degrees()[0] + 1) if not m.is_zero() else [fmpq(0)]
    for (i, j), c in zip(m.monoms(), m.coeffs()):
        cs[i] += c
    return fmpq_poly(cs)

def vcoeffs(G, P):
    """coefficients of G(u, v) in v (highest first), each reduced modulo P(u); leading zeros removed"""
    d = G.degrees()[1] if not G.is_zero() else 0
    cs = [[fmpq(0)]*1 for _ in range(d + 1)]
    acc = [dict() for _ in range(d + 1)]
    for (i, j), c in zip(G.monoms(), G.coeffs()):
        acc[j][i] = acc[j].get(i, fmpq(0)) + c
    out = []
    for j in range(d, -1, -1):
        if acc[j]:
            m = max(acc[j]); lst = [fmpq(0)]*(m + 1)
            for i, c in acc[j].items(): lst[i] = c
            out.append(fmpq_poly(lst) % P)
        else:
            out.append(fmpq_poly(0))
    while out and out[0].is_zero(): out.pop(0)
    return out

def kinv(a, P):
    g, s, t = a.xgcd(P)          # s*a + t*P = g, g a nonzero constant since P is irreducible and a != 0 mod P
    return (s/g[0]) % P if g.degree() == 0 else None

def krem(A, B, P):
    A = A[:]; ib = kinv(B[0], P)
    while A and len(A) >= len(B):
        q = (A[0]*ib) % P
        for i in range(len(B)): A[i] = (A[i] - q*B[i]) % P
        A.pop(0)
        while A and A[0].is_zero(): A.pop(0)
    return A

def nroots(G, P):
    """number of distinct roots v of G(b, v), b a root of the irreducible P; G must not vanish identically there"""
    A = vcoeffs(G, P)
    if len(A) <= 1: return 0
    n = len(A) - 1
    B = [(A[i]*(n - i)) % P for i in range(n)]
    while B and B[0].is_zero(): B.pop(0)
    X1, Y1 = A, B
    while Y1: X1, Y1 = Y1, krem(X1, Y1, P)
    return n - (len(X1) - 1)

def sections(alpha, c):
    """the polynomial in (u, v) whose roots in v count the singular fibres (or the x = 0 points), and the cusp factor"""
    ax, ay, az, at = alpha
    Q = ay**2 + ay*c*V - ax*ay*V**2 - az**2*V**3/4
    return Q, 4*at**3*ay*V**4 - 27*Q**2

def chi_H(alpha, c, P):
    """chi of X n {alpha . p = c} at a root of the irreducible P(u); alpha = 4 mpolys in u"""
    ax, ay, az, at = [upoly(q) % P for q in alpha]
    if not ay.is_zero():
        Q, M = sections(alpha, c)
        return 1 + nroots(M, P) + (nroots(Q, P) if at.is_zero() else 0)     # x = 0: A^1; x != 0: nodes + 2 cusps
    if az.is_zero() and at.is_zero():
        chiA = 1 if c == 0 else 0
        chiB = (1 if c != 0 else 0) if not ax.is_zero() else 0
        return chiA + chiB
    return nroots(alpha[2]*V**3 - alpha[3]*V**2 - c, P)                    # x = 0 roots in s; x != 0 part is C* x A^1

def exceptional(alpha, c):
    """E(u): its roots contain every w at which the section's chi differs from the generic value"""
    ax, ay, az, at = alpha
    E = fmpq_poly(1)
    for q in alpha:
        if not q.is_zero(): E *= upoly(q)
    G = sections(alpha, c)[1] if not ay.is_zero() else az*V**3 - at*V**2 - c
    if G.is_zero(): return E
    if G.degrees()[1] == 0: return E*upoly(G)
    cols = {}
    for (i, j), cf in zip(G.monoms(), G.coeffs()):
        cols.setdefault(j, {})[(i, 0)] = cf
    cs = [CTX.from_dict(cols[j]) for j in sorted(cols)]
    E *= upoly(cols and CTX.from_dict(cols[max(cols)]))       # leading coefficient in v
    cont = cs[0]
    for q in cs[1:]: cont = cont.gcd(q)
    if not cont.is_zero(): E *= upoly(cont)
    Gv = G.derivative('v')
    Pm = G / G.gcd(Gv)
    if Pm.degrees()[1] >= 2: E *= upoly(Pm.discriminant('v'))
    return E

def chi_F(ls, c, checks=(fmpq(1, 3), fmpq(-2, 7), fmpq(5, 11), fmpq(-13, 17), fmpq(7, 19))):
    """chi of the fibre {a = c} of a = sum_k w^k lin(ls[k]) on X x A^1 (ls: integer 4-tuples)"""
    c = fmpq(c)
    alpha = [sum((CTX.from_dict({(k, 0): fmpq(l[i])}) for k, l in enumerate(ls) if l[i]), CTX.from_dict({})) for i in range(4)]
    E = exceptional(alpha, c)
    gens = [chi_H(alpha, c, fmpq_poly([-w0, 1])) for w0 in checks if E(w0) != 0][:2]
    if len(gens) < 2 or gens[0] != gens[1]: raise ValueError("generic value not confirmed")
    if E.degree() <= 0: return gens[0]
    bad = [f for f, _ in E.factor()[1]] if E.degree() > 0 else []
    bad = [fmpq_poly(f) for f in bad if f.degree() > 0]
    deg = sum(P.degree() for P in bad)
    return gens[0]*(1 - deg) + sum(P.degree()*chi_H(alpha, c, P) for P in bad)

# ---------- N1: grad R vanishes nowhere on X (R_y = x^2, and R_x = 1 at x = 0), so a has a critical point iff
# R, da/dw and the 2x2 minors of (grad R, grad_xyzt a) have a common zero ----------
x, y, z, t, w = symbols('x y z t w')
R = x + x**2*y + z**2 + t**3; XYZT = (x, y, z, t); GR = [R.diff(q) for q in XYZT]
def lin(c): return sum(ci*vi for ci, vi in zip(c, XYZT))
def func(ls): return sum(w**k*lin(l) for k, l in enumerate(ls))
def noncritical(ls):
    a = func(ls); ga = [a.diff(q) for q in XYZT]
    mins = [expand(GR[i]*ga[j] - GR[j]*ga[i]) for i in range(4) for j in range(i + 1, 4)]
    return groebner([R, a.diff(w)] + mins, x, y, z, t, w, order='grevlex').exprs == [1]

# ---------- classes ----------
def prim(c):
    g = 0
    for ci in c: g = gcd(g, abs(ci))
    c = [ci//g for ci in c]
    return tuple(-ci for ci in c) if next(ci for ci in c if ci) < 0 else tuple(c)
def zf(c): return (c[0], c[1], -c[2], c[3])
def piv(c): return next(i for i in range(4) if c[i])
def key_lin(l0, l1):            # l1 up to a scalar, l0 modulo l1 up to a scalar
    p = piv(l1); r = [l1[p]*l0[i] - l0[p]*l1[i] for i in range(4)]
    return prim(l1), (prim(r) if any(r) else (0, 0, 0, 0))
def key_quad(l0, l1, l2):       # w -> w + mu kills l1's coefficient at l2's pivot; then fix the scalings of l2 and l1
    p = piv(l2); s = l2[p]
    m1 = [s*l1[i] - l1[p]*l2[i] for i in range(4)]
    m0 = [4*s*s*l0[i] - 2*s*l1[p]*l1[i] + l1[p]**2*l2[i] for i in range(4)]
    P2 = prim(l2); g2 = s//P2[p]
    if not any(m1): return P2, (0, 0, 0, 0), (prim(m0) if any(m0) else (0, 0, 0, 0)), 0
    P1 = prim(m1); q = piv(m1); g1 = m1[q]//P1[q]
    num = [g2*c for c in m0]; den = 4*g1*g1; d = den
    for c in num: d = gcd(d, abs(c))
    return P2, P1, tuple(c//d for c in num), den//d
if CLASS == 'LINW5':
    co = sorted(itertools.product(range(-2, 3), repeat=4)); tests = 'T2d'
    funcs = ((l0, l1) for l1 in co if any(l1) for l0 in co)
    key = lambda f: min(key_lin(*f), key_lin(*map(zf, f)))
else:
    co = sorted(itertools.product(range(-1, 2), repeat=4)); tests = 'T2e'
    funcs = ((l0, l1, l2) for l2 in co if any(l2) for l1 in co for l0 in co)
    key = lambda f: min(key_quad(*f), key_quad(*map(zf, f)))
classes, members, old = {}, {}, set()
for f in funcs:
    k = key(f); classes.setdefault(k, f); members[k] = members.get(k, 0) + 1
    if CLASS == 'LINW5' and max(map(abs, f[0] + f[1])) <= 1: old.add(k)
keys = sorted(classes); n = len(keys)
mine = keys[(CHUNK - 1)*n//NCHUNKS:CHUNK*n//NCHUNKS]
fm = lambda ks: sum(members[k] for k in ks)
nold = lambda ks: f", {sum(k in old for k in ks)} of them LINW classes" if CLASS == 'LINW5' else ""
print(f"{tests} chunk {CHUNK}/{NCHUNKS}: {CLASS} has {n} classes over C ({sum(members.values())} functions); "
      f"this chunk {len(mine)} classes ({fm(mine)} functions){nold(mine)}")
CVALS = [fmpq(0), fmpq(1), fmpq(-1), fmpq(2), fmpq(1, 2), fmpq(-3), fmpq(5, 7)]
bad, crit, surv = [], [], []
for k in mine:
    f = classes[k]
    if any(chi_F(f, c) != 1 for c in CVALS): bad.append(k)
    elif not noncritical(f): crit.append(k)
    else: surv.append(k)
print(f"fibre test: {len(bad)} classes ({fm(bad)} functions) have some chi(F_c) != 1")
print(f"N1: {len(crit)} of the other classes ({fm(crit)} functions) have a critical point")
new = [k for k in surv if k not in old]
print(f"survivors: {len(surv)} classes ({fm(surv)} functions){nold(surv)}")
for k in new: print(f"  new survivor: {func(classes[k])}; {members[k]} functions")
if new: print(f"{tests} chunk {CHUNK}/{NCHUNKS} PASS: {len(new)} new classes survive N1 and the fibre test over C")
else: print(f"{tests} chunk {CHUNK}/{NCHUNKS} FAIL-X: no new class survives N1 and the fibre test over C")

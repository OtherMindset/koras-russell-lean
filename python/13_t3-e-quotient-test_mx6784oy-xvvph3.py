# Item koras-russell-cylinder: test T3 of the E-quotient idea (plan #mx671k9a-guj81o), Claude council S3.
# Poloni coordinates (x, y, z, t, u) on Y = {P = 0} = X x A^1; E is Poloni's second LND (arXiv:2609.14090).
# Plain mathematics: no files, no network.
# Labels: the plan's unlabeled first statement of (i) is called (E) here; (c) is the plan's deduction from (a) and (b),
# printed, not computed. The components in (ii) are irreducible by their parametrizations: F1 = {xy = -1} x A^1_u,
# F2 and F3 are graphs over A^2, F4 = {z = s^3, t = -s^2, s in C*} x A^1_x. Dimensions are not computed.
# In (iii) the plane over (1, 0, 0) is F3 and the surface over (0, 0, 0) is F4. Second pass: Claude Sonnet 5.5.
import itertools
from sympy import symbols, expand, Rational, groebner, QQ

x, y, z, t, u, A, C, s = symbols('x y z t u A C s')
a0, c0, y0 = symbols('a0 c0 y0')
V = (x, y, z, t, u)
P = x**2*y + 2*x*z*u + z**2 + x + t**3
a = 1 + x*y + 2*z*u
c = z*y - 2*a*u
m = z*y + 2*a*u
E = {x: 3*t**2*m, y: 0, z: -3*a*y*t**2, t: a*c, u: -Rational(3, 2)*y**2*t**2}
def D(f):
    return expand(sum(f.diff(v)*E[v] for v in V))
fails = []
def need(label, ok):
    print(' ', label, ok)
    if not ok and not fails:
        fails.append(label.split(' ')[0])
def gb(gens, *vs, order='grevlex', dom=QQ):
    return groebner([expand(g) for g in gens], *vs, order=order, domain=dom)
def in_ideal(f, G):
    return G.reduce(expand(f))[1] == 0
def same_ideal(G1, G2):
    return all(in_ideal(g, G2) for g in G1.exprs) and all(in_ideal(g, G1) for g in G2.exprs)
def in_radical(f, gens):
    return list(gb(list(gens) + [1 - s*f], s, *V).exprs) == [1]

print('(i) ker E = C[a, c, y]')
need('(E) E(P) = 0, E(a) = E(c) = E(y) = 0, E(t) = a*c:',
     D(P) == 0 and D(a) == 0 and D(c) == 0 and D(y) == 0 and expand(D(t) - a*c) == 0)
need('(a) c*z + y*t^3 + a*(a - 1) = y*P, x*a = P - z^2 - t^3, 2*a*u = z*y - c:',
     expand(c*z + y*t**3 + a*(a - 1) - y*P) == 0 and expand(x*a - (P - z**2 - t**3)) == 0
     and expand(2*a*u - (z*y - c)) == 0)
Ga = gb([P, a, C - c], x, z, t, u, y, C, order='lex')
Gc = gb([P, c, A - a], x, z, t, u, y, A, order='lex')
need('(b) (P, a) and (P, c) contain no nonzero polynomial in (c, y), resp. (a, y):',
     [g for g in Ga.exprs if not (g.free_symbols & {x, z, t, u})] == []
     and [g for g in Gc.exprs if not (g.free_symbols & {x, z, t, u})] == [])
print('  (c) not computed; the plan\'s argument: f in ker E gives a^i c^j f = g in C[a,c,y]; if i > 0 then g is in aB,')
print('      so a | g in C[a,c,y] by (b); cancel and repeat, then c. So ker E = C[a, c, y]')

print('(ii) fixed points of E on Y: four irreducible surfaces (types by the parametrizations named)')
Ifix = [P] + [E[v] for v in V if E[v] != 0]
comps = [
    ('F1', '{z = t = 0, xy = -1}, u free: C* x A^1', [z, t, x*y + 1]),
    ('F2', '{t = 0, x = -z^2, 2u = zy}: A^2 (y, z)', [t, x + z**2, 2*u - z*y]),
    ('F3', '{y = u = 0, x = -z^2 - t^3}: A^2 (z, t)', [y, u, x + z**2 + t**3]),
    ('F4', '{y = 0, 2zu = -1, z^2 + t^3 = 0}, x free: C* x A^1', [y, 2*z*u + 1, z**2 + t**3]),
]
for name, desc, J in comps:
    GJ = gb(J, *V)
    print(' ', name, desc, '; E vanishes on it:', all(in_ideal(f, GJ) for f in Ifix))
prods = [expand(p1*p2*p3*p4) for p1, p2, p3, p4 in itertools.product(*[J for _, _, J in comps])]
print('  Fix(E) lies in F1 u F2 u F3 u F4 (all 81 products in the radical):', all(in_radical(p, Ifix) for p in prods))
for (n1, _, J1), (n2, _, J2) in itertools.combinations(comps, 2):
    G12 = gb(J1 + J2, *V)
    print('  ', n1, 'meets', n2, ':', 'empty' if list(G12.exprs) == [1] else list(G12.exprs))

print('(iii) fibres of (a, c, y) over {ac = 0}; a0, c0, y0 generic (Groebner bases over QQ(a0, c0, y0));')
print('      descriptions over the algebraic closure, for a0 != 0, 1, c0 != 0, y0 != 0')
K = QQ.frac_field(a0, c0, y0)
def fibre(av, cv, yv):
    return gb([P, a - av, c - cv, y - yv], *V, dom=K)
table = [
    ('a = 0, c = c0, y = y0: three disjoint reduced lines (t^3 = -c0^2/y0^2, z = c0/y0, y0 x + 2zu = -1)',
     (0, c0, y0), [y - y0, z - c0/y0, t**3 + c0**2/y0**2, y0*x + 2*z*u + 1]),
    ('a = 0, c = c0, y = 0: empty', (0, c0, 0), [1]),
    ('c = 0, a = a0, y = y0: three disjoint reduced lines (t^3 = -a0(a0-1)/y0, 2 a0 u = z y0, a0 x = -z^2 - t^3)',
     (a0, 0, y0), [y - y0, t**3 + a0*(a0 - 1)/y0, 2*a0*u - z*y0, a0*x + z**2 + t**3]),
    ('c = 0, a = 1, y = y0: one line of multiplicity 3 (t^3 = 0, 2u = z y0, x = -z^2)',
     (1, 0, y0), [y - y0, t**3, 2*u - z*y0, x + z**2]),
    ('c = 0, a = a0, y = 0: empty', (a0, 0, 0), [1]),
    ('c = 0, a = 1, y = 0: a reduced plane A^2 (u = 0, x = -z^2 - t^3; z, t free)',
     (1, 0, 0), [y, u, x + z**2 + t**3]),
    ('a = c = 0, y = y0: one line of multiplicity 3 (z = 0, t^3 = 0, y0 x = -1; u free)',
     (0, 0, y0), [y - y0, z, t**3, y0*x + 1]),
    ('a = c = 0, y = 0: a reduced surface C* x A^1 (z^2 + t^3 = 0, 2zu = -1; x free)',
     (0, 0, 0), [y, z**2 + t**3, 2*z*u + 1]),
]
for desc, vals, J in table:
    print(' ', desc, ':', same_ideal(fibre(*vals), gb(J, *V, dom=K)))

print('T3 FAIL: (i)' + fails[0] if fails else 'T3 PASS: ker E = C[a,c,y]; fixed-point and degenerate fibre tables written')

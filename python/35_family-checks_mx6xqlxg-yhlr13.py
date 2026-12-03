# Family checks for koras-russell-cylinder (S4 stretch). X = {R = 0}, R = x + x^2 y + z^2 + t^3, A = C[X].
# Checks the algebraic identities behind: (1) the x-family (Kaliman route), (2) the meridian windings that give
# H_1 = Z/2 or Z/3 for S = X n {l1 = 0} with l1 = a x + d t or a x + g z, (3) chi(S) >= 2 for l1 with a y-term
# and another term, (4) chi(S) = 2 for l1 = a x + g z + d t with g d != 0, (5) the C*-scaling used in S2,
# (6) the genus-1 fibres for l0 = alpha x + beta z + gamma t with alpha != 0 on {y = 0}, (7) the replica example
# for phi = z + t^3 in the y-family.
from sympy import (symbols, expand, diff, Poly, series, solve, simplify, factor, resultant, discriminant,
                   Matrix, groebner, Rational, together, cancel, S as SS)
x, y, z, t, w, c, e, al, be, ga, de, lam, mu = symbols('x y z t w c e al be ga de lam mu')
R = x + x**2*y + z**2 + t**3
ok = True
def check(name, cond):
    global ok
    print(name + ':', 'ok' if cond else 'FAIL')
    ok = ok and bool(cond)

# (1) x-family. Sample nonlinear f; on x = e != 0, y and w are polynomials in (z, t), so the fibre x = e of
# F_c = {f + w x^k = c} is the graph over A^2_{z,t}.
f = 3*y**2*z + x*t - 2*y*t**2 + z**3 + 5*x**2*y
for k in (1, 2, 3):
    ye = -(e + z**2 + t**3)/e**2
    fe = f.subs({x: e, y: ye})
    we = (c - fe)/e**k
    r1 = expand(R.subs({x: e, y: ye}))
    r2 = simplify((f + w*x**k - c).subs({x: e, y: ye, w: we}))
    check('x-family k=%d: fibre x=e is a graph over (z,t)' % k, r1 == 0 and r2 == 0)
# g = p(x) with p(0) != 0, e.g. p = x - 2: off p = 0 and x = 0 the fibre x = e is again a graph over (z,t); the fibre
# x = 0 is the graph of w = (c - f)/p(0) over X n {x = 0} = Gamma x A^1, singular along z = t = 0.
px = x - 2
ye = -(e + z**2 + t**3)/e**2
r3 = simplify((f + w*px - c).subs({x: e, y: ye, w: (c - f.subs({x: e, y: ye}))/px.subs(x, e)}))
check('g = x - 2: fibre x = e is a graph over (z,t)', r3 == 0)
check('  X n {x = 0} = {z^2 + t^3 = 0} x A^1_y', expand(R.subs(x, 0)) == z**2 + t**3)
# The zero fibre of x on F_c has ring (C[y,z,t]/(z^2+t^3, f0 - c))[w]; at (y0, 0, 0) the gradient of z^2+t^3 is 0,
# so the Jacobian of (z^2 + t^3, f0 - c) there has rank <= 1 < 2 = codimension needed for a smooth A^2 x-fibre.
f0 = f.subs(x, 0)
J = Matrix([[diff(g, v) for v in (y, z, t)] for g in (z**2 + t**3, f0)])
y0 = symbols('y0')
check('x-family: Jacobian rank at (y0,0,0) <= 1', J.subs({y: y0, z: 0, t: 0}).rank() <= 1)

# (2) Meridian windings. Near the line L = S n {x = 0}, x is a function of the other two variables.
def xseries(eq, s, n):
    # solve eq(x, s) = 0 for x as a power series in s with x(0) = 0, by fixed-point iteration
    X = SS(0)
    for _ in range(n):
        X = expand(X - eq.subs(x, X))
        X = sum(X.coeff(s, i)*s**i for i in range(0, 2*n + 1))
    return X
# l1 = al x + de t (de != 0): t = -al x/de, S: x + x^2 y + z^2 - al^3 x^3/de^3 = 0, leading term x = -z^2
eqT = x + x**2*y + z**2 - al**3*x**3/de**3
XT = xseries(eqT, z, 4)
check('l1 = al x + de t: x = -z^2 + O(z^4)', expand(XT).coeff(z, 2) == -1 and all(expand(XT).coeff(z, i) == 0 for i in (0, 1, 3)))
check('  series solves the equation to O(z^6)', all(expand(eqT.subs(x, XT)).coeff(z, i) == 0 for i in range(0, 6)))
# l1 = al x + ga z (ga != 0): z = -al x/ga, S: x + x^2 (y + al^2/ga^2) + t^3 = 0, leading term x = -t^3
eqZ = x + x**2*(y + al**2/ga**2) + t**3
XZ = xseries(eqZ, t, 4)
check('l1 = al x + ga z: x = -t^3 + O(t^6)', expand(XZ).coeff(t, 3) == -1 and all(expand(XZ).coeff(t, i) == 0 for i in (0, 1, 2, 4, 5)))
check('  series solves the equation to O(t^9)', all(expand(eqZ.subs(x, XZ)).coeff(t, i) == 0 for i in range(0, 9)))
# off x = 0 both surfaces are graphs over C* x C: y is solved from the equation
check('  S n {x != 0} is a graph (y solved)', simplify(eqT.subs(y, solve(eqT, y)[0])) == 0 and simplify(eqZ.subs(y, solve(eqZ, y)[0])) == 0)
# smoothness of S along x = 0: d/dx of the equation is 1 there
check('  d/dx = 1 on x = 0 (both)', diff(eqT, x).subs(x, 0) == 1 and diff(eqZ, x).subs(x, 0) == 1)

# (3) l1 = al x + be y + ga z + de t with be != 0. On S n {x = e}: y = -(al e + ga z + de t)/be.
cub = expand(be*R.subs({x: e, y: -(al*e + ga*z + de*t)/be}))
# complete the square in z: cub/be = (z - ga e^2/(2 be))^2 + t^3 + p t + k0
p = -de*e**2/be
k0 = e - al*e**3/be - ga**2*e**4/(4*be**2)
check('be != 0: fibre cubic = (z - ga e^2/(2be))^2 + t^3 + p t + k0', expand(cub/be - ((z - ga*e**2/(2*be))**2 + t**3 + p*t + k0)) == 0)
D = expand(4*p**3 + 27*k0**2)
Bb = expand(cancel(D/e**2))
check('  4p^3 + 27k0^2 = e^2 B(e), B(0) = 27', expand(D - e**2*Bb) == 0 and Bb.subs(e, 0) == 27)
coeffs = Poly(Bb, e).all_coeffs()[:-1]   # all coefficients of positive powers of e
sol = solve(coeffs, [al, ga, de], dict=True)
check('  B constant only if al = ga = de = 0', sol == [{al: 0, ga: 0, de: 0}])
print('  B(e) =', factor(Bb))

# (4) be = 0, ga de != 0: z = -(al x + de t)/ga; S n {x = 0} = two lines t = 0 and t = -de^2/ga^2.
eq4 = expand(R.subs(z, -(al*x + de*t)/ga))
r4 = factor(eq4.subs(x, 0))
check('be = 0, ga de != 0: x = 0 part is t^2 (t + de^2/ga^2) = 0', expand(r4 - t**2*(t + de**2/ga**2)) == 0)
t1 = -de**2/ga**2
gx, gt = diff(eq4, x).subs({x: 0, t: t1}), diff(eq4, t).subs({x: 0, t: t1})
check('  smooth at the second line (d/dt != 0)', simplify(gt) != 0 and simplify(gt - de**4/ga**4) == 0)

# (5) S2 scaling: phi_lam(x,y,z,t) = (lam^6 x, lam^-6 y, lam^3 z, lam^2 t) preserves X; with lam = ga/be and
# mu = 1/(ga lam^2), mu*(be z + ga t + w y) o phi_lam = z + t + w' y with w' = mu lam^-6 w.
Rl = R.subs({x: lam**6*x, y: y/lam**6, z: lam**3*z, t: lam**2*t}, simultaneous=True)
check('S2: R o phi_lam = lam^6 R', expand(Rl - lam**6*R) == 0)
L = ga/be; M = 1/(ga*L**2)
aimg = M*(be*lam**3*z + ga*lam**2*t + w*y/lam**6)
aimg = expand(aimg.subs(lam, L))
check('S2: scaled function is z + t + (const) w y', simplify(aimg - z - t - aimg.coeff(w)*w) == 0 and aimg.coeff(w).free_symbols <= {y, be, ga})

# (6) l0 = al x + be z + ga t, l1 = y, al != 0: C_c = {y = 0, l0 = c} in S_y = A^2_{z,t} (x = -z^2 - t^3):
# G = -al (z^2 + t^3) + be z + ga t - c. Its singular values c are finitely many, and the projective closure
# meets infinity in one smooth point, so for general c it is a smooth genus-1 curve minus a point (chi = -1).
G = -al*(z**2 + t**3) + be*z + ga*t - c
Gz, Gt = diff(G, z), diff(G, t)
zc = solve(Gz, z)[0]
res = factor(resultant(Gt.subs(z, zc), G.subs(z, zc), t))
check('al != 0: singular c-values are the roots of a nonzero polynomial', Poly(res, c).degree() >= 1)
Z, T, W = symbols('Z T W')
Gh = expand(W**3*G.subs({z: Z/W, t: T/W}))
pt = {Z: 1, T: 0, W: 0}
check('  closure meets W = 0 only at [1:0:0]', factor(Gh.subs(W, 0)) == -al*T**3)
check('  closure smooth at [1:0:0]', diff(Gh, W).subs(pt) != 0)

# (7) y-family, phi = z + t^3: d2 = x^2 d/dt - 3 t^2 d/dy kills R; h = x + z^2 - z = R - y (x^2 + s), s = phi/y;
# d2(s) = 3 t^2 (x^2 + s)/y, so (h d2)(s) = -3 t^2 (x^2 + s)^2 modulo R.
s_ = (z + t**3)/y
d2 = lambda q: x**2*diff(q, t) - 3*t**2*diff(q, y)
check('d2 kills R', expand(d2(R)) == 0)
check('h = R - y (x^2 + s)', simplify(x + z**2 - z - (R - y*(x**2 + s_))) == 0)
check('d2(s) = 3 t^2 (x^2 + s)/y', simplify(d2(s_) - 3*t**2*(x**2 + s_)/y) == 0)
check('(h d2)(s) = -3 t^2 (x^2 + s)^2 + R*(...)', simplify(((x + z**2 - z)*d2(s_) + 3*t**2*(x**2 + s_)**2) - R*3*t**2*(x**2 + s_)/y) == 0)

print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
assert ok, 'some check failed'

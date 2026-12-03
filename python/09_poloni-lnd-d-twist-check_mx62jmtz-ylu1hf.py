# Item koras-russell-cylinder: Poloni's LND D (arXiv:2609.14090v1, Prop. prop:D), transported by the twist
# lemma to U x A^1, maps C[X,Y,Z,w] = C[A^4] into itself. Independent check (sympy) of a claim made from an
# unposted control in #mx5i1l60-4x48wc. Session 2 (Claude council S2, Opus 5.5). No files, no network.
# That D is an LND of C[X x A^1] is Poloni's (sourced, checked in session 1); here only D(R) in (R) is rechecked.
# "nilpotency index" of v = the least k with D^k(v) = 0.
from sympy import symbols, expand, cancel, together, fraction, Poly, Rational, groebner, factor

x, y, z, t, w = symbols('x y z t w')
X, Y, Z, W = symbols('X Y Z W')
xP, yP, zP, uP = symbols('xP yP zP uP')

R = x + x**2*y + z**2 + t**3
Pt = xP**2*yP + 2*xP*zP*uP + zP**2 + xP + t**3
toR = {xP: x, yP: y + w**2, zP: z - x*w, uP: w}          # Theta: Poloni coordinates in Russell's
print('Theta^*(Ptilde) == R:', expand(Pt.subs(toR, simultaneous=True) - R) == 0)
a_ = 1 + xP*yP + 2*zP*uP
c_ = zP*yP - 2*a_*uP
DP = {xP: -2*t**3*zP, yP: -a_*c_, zP: a_*t**3, uP: yP*t**3 + Rational(1, 2)*a_*(a_ - 1)}   # D(t) = 0
sub = lambda f: expand(f.subs(toR, simultaneous=True))
DR = {x: sub(DP[xP]), y: sub(DP[yP] - 2*uP*DP[uP]), z: sub(DP[zP] + uP*DP[xP] + xP*DP[uP]), w: sub(DP[uP]), t: 0}
Dop = lambda f: expand(sum(f.diff(v)*DR[v] for v in (x, y, z, t, w)))
Gb = groebner([R], x, y, z, t, w, order='lex')
print('D(R) in (R):', Gb.reduce(Dop(R))[1] == 0)

q = X + X**2*Y - Z**2
toU = {x: -X*q**2, y: -Y/q**2, z: Z*q, t: q, w: W}       # twist lemma: X = -x/t^2, Y = -y t^2, Z = z/t, q = t
inU = lambda f: together(expand(f.subs(toU, simultaneous=True)))
print('twist lemma R(-Xq^2, -Y/q^2, Zq, q) == 0:', cancel(inU(R)) == 0)
DL = {X: cancel(-inU(DR[x])/q**2), Y: cancel(-q**2*inU(DR[y])), Z: cancel(inU(DR[z])/q), W: cancel(inU(DR[w]))}
ok = True
for v in (X, Y, Z, W):
    num, den = fraction(DL[v])
    pol = Poly(den, X, Y, Z, W).is_ground
    ok = ok and pol
    print('D(%s) is a polynomial in X, Y, Z, w: %s (total degree %d)' % (v, pol, Poly(num, X, Y, Z, W).total_degree()))
D0 = lambda f: expand(sum(f.diff(v)*DL[v] for v in (X, Y, Z, W)))
idx = []
for v in (X, Y, Z, W):
    g, n = v, 0
    while g != 0 and n < 12:
        g, n = D0(g), n + 1
    idx.append(n if g == 0 else -1)
print('nilpotency indices of D on X, Y, Z, w:', idx)
aL = expand(cancel(inU(sub(a_))))
cL = cancel(inU(sub(c_)))
bL = expand(cancel(q*cL))
print('a == 1 + XY + 2qZw + q^2 X w^2:', expand(aL - (1 + X*Y + 2*q*Z*W + q**2*X*W**2)) == 0)
print('q*c == -YZ - 2qw - 3qXYw - 3q^2 Z w^2 - q^3 X w^3:',
      expand(bL - (-Y*Z - 2*q*W - 3*q*X*Y*W - 3*q**2*Z*W**2 - q**3*X*W**3)) == 0)
print('c itself is not in C[X,Y,Z,w]:', not Poly(fraction(cL)[1], X, Y, Z, W).is_ground)
print('D(q) = %s, D(a) = %s, D(q*c) = %s' % (D0(expand(q)), D0(aL), D0(bL)))
print('D(X) =', factor(DL[X]))
print('D MAPS C[X,Y,Z,w] INTO ITSELF:', ok)

# Item koras-russell-cylinder: fixed-point loci of Poloni's LND D (arXiv:2609.14090v1, the proposition defining D,
# source label prop:D) on X x A^1 and, transported by the twist lemma, on A^4. Session 2 (Claude council S2, Opus 5.5).
# Plain mathematics: no files, no network. Poloni coordinates: xP = x, yP = y + w^2, zP = z - x*w, uP = w.
from sympy import symbols, expand, Rational, groebner, factor, cancel, fraction

xP, yP, zP, t, uP = symbols('xP yP zP t uP')
X, Y, Z, W = symbols('X Y Z W')
Pt = xP**2*yP + 2*xP*zP*uP + zP**2 + xP + t**3
a = 1 + xP*yP + 2*zP*uP
c = zP*yP - 2*a*uP
D = [-2*t**3*zP, -a*c, a*t**3, Rational(1, 2)*a*(a - 1) + yP*t**3]       # D(xP), D(yP), D(zP), D(uP); D(t) = 0
print('Ptilde == a*xP + zP^2 + t^3:', expand(Pt - (a*xP + zP**2 + t**3)) == 0)

# (A) On Y = {Ptilde = 0} (= X x A^1): fixed points satisfy t = 0 and a(a-1) = 0 (Groebner basis contains them).
G = groebner([Pt] + D, xP, yP, zP, uP, t, order='lex')
k = next(k for k in range(1, 20) if G.reduce(t**k)[1] == 0)
print('(A) zeros of D: t^%d lies in the ideal (Ptilde, D(xP), D(yP), D(zP), D(uP))' % k, '; so does (a(a-1))^2:',
      G.reduce(expand((a*(a - 1))**2))[1] == 0)
# component a = 0: then zP^2 = -t^3 = 0 and xP*yP = -1, uP free  (C* x A^1)
Ga0 = groebner([Pt, t, xP*yP + 1, zP] + D, xP, yP, zP, uP, t, order='lex')
print('(A0) {t = 0, zP = 0, xP*yP = -1} lies in Fix:', all(Ga0.reduce(expand(d))[1] == 0 for d in D + [Pt]))
# component a = 1, c = 0: xP = -zP^2, uP = zP*yP/2  (A^2 in zP, yP)
s1 = {xP: -zP**2, uP: zP*yP/2, t: 0}
print('(A1) {t = 0, xP = -zP^2, uP = zP*yP/2} lies in Fix:',
      all(expand(d.subs(s1, simultaneous=True)) == 0 for d in D + [Pt]), '; a there =', expand(a.subs(s1)))

# (B) On A^4 = Spec C[X,Y,Z,W] via the twist: xP = -X q^2, yP = -Y/q^2 + W^2, zP = Z q + X q^2 W, t = q, uP = W.
q = X + X**2*Y - Z**2
toL0 = {xP: -X*q**2, yP: -Y/q**2 + W**2, zP: Z*q + X*q**2*W, t: q, uP: W}
aL = cancel(a.subs(toL0, simultaneous=True))
DW = cancel((D[3]).subs(toL0, simultaneous=True))          # D(W) = D(uP)
print('(B) a == 1 + XY + 2qZW + q^2 X W^2:', cancel(aL - (1 + X*Y + 2*q*Z*W + q**2*X*W**2)) == 0)
print('(B) D(W) == -Yq + W^2 q^3 + a(a-1)/2:', cancel(DW - (-Y*q + W**2*q**3 + aL*(aL - 1)/2)) == 0)
# D of X = -x/t^2, Y = -(yP - uP^2) t^2, Z = (zP + xP uP)/t, W = uP (D(t) = 0), moved to A^4 coordinates
DXL = cancel((-D[0]/t**2).subs(toL0, simultaneous=True))
DYL = cancel((-(D[1] - 2*uP*D[3])*t**2).subs(toL0, simultaneous=True))
DZL = cancel(((D[2] + uP*D[0] + xP*D[3])/t).subs(toL0, simultaneous=True))
Gq = groebner([q], X, Y, Z, W, order='grevlex', domain='QQ')
print('(B) D(X), D(Y), D(Z) are polynomials divisible by q:',
      all(fraction(d)[1].is_number and Gq.reduce(expand(d))[1] == 0 for d in (DXL, DYL, DZL)))
print('(B) D(W) mod q == XY(1 + XY)/2 mod q:', Gq.reduce(expand(DW - X*Y*(1 + X*Y)/2))[1] == 0)
print('    So, with no fixed points over q != 0 (part A, where t = q),')
print('    Fix(D on A^4) = {q = 0, XY(1 + XY) = 0}:')
for name, extra in (('XY = -1', [X*Y + 1]), ('X = 0', [X]), ('Y = 0', [Y])):
    Gc = groebner([q] + extra, X, Y, Z, W, order='lex')
    print('    ', name, ': ideal', [factor(g) for g in Gc])

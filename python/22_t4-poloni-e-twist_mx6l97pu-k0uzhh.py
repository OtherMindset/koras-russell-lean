# T4 (plan: the post this builds on): Poloni's E through the twist lemma.
# L0 = C[X,Y,Z,w] = C[A^4], L1 = C[x,y,z,t,w] = C[X x A^1]; x = -X q^2, y = -Y/q^2, z = Z q, t = q, q = X + X^2 Y - Z^2.
from sympy import symbols, Rational, expand, cancel, together, fraction, Poly, div, simplify, series, factor
X, Y, Z, w = symbols('X Y Z w')
A, C, YP, T = symbols('A C YP T')
q = X + X**2*Y - Z**2
x, y, z, t = -X*q**2, -Y/q**2, Z*q, q
R = lambda x_, y_, z_, t_: x_ + x_**2*y_ + z_**2 + t_**3
print("(i) R(x,y,z,t) = 0 identically on L0:", cancel(R(x, y, z, t)) == 0)
# Poloni's coordinates on X x A^1 (u = w)
xs, ys, zs, ts, us = symbols('xs ys zs ts us')
Pt = lambda xp, yp, zp, tp, up: xp**2*yp + 2*xp*zp*up + zp**2 + xp + tp**3
print("    P~ = R in Poloni's coordinates:",
      expand(Pt(xs, ys + us**2, zs - xs*us, ts, us) - R(xs, ys, zs, ts)) == 0)
xP, yP, zP, uP = x, y + w**2, z - x*w, w
a = 1 + xP*yP + 2*zP*uP
c = zP*yP - 2*a*uP
# (ii) X a t^2 = zP^2 + t^3 with zP = -(yP t^3 + a(a-1))/c
zP_expr = -(yP*t**3 + a*(a - 1))/c
print("(ii) zP = -(yP t^3 + a(a-1))/c on L0:", cancel(zP - zP_expr) == 0)
print("     X a t^2 = zP^2 + t^3 on L0:", cancel(X*a*t**2 - (zP**2 + t**3)) == 0)
Xk = ((YP*T**3 + A*(A - 1))**2/C**2 + T**3)/(A*T**2)
print("     X = ((yP t^3 + a(a-1))^2/c^2 + t^3)/(a t^2) on L0:",
      cancel(Xk.subs({A: a, C: c, YP: yP, T: t}) - X) == 0)
lau = expand(Xk)
coeffs = {k: factor(lau.coeff(T, k)) for k in range(-2, 5)}
print("     Laurent expansion of X in t over K = C(a,c,yP):",
      " + ".join(f"({coeffs[k]})*t^{k}" for k in range(-2, 5) if coeffs[k] != 0))
print("     t^-2 coefficient:", coeffs[-2], "| nonzero:", coeffs[-2] != 0)
# (iii) orders along q = 0 of E(X), E(Y), E(Z), E(w)
m = zP*yP + 2*a*uP
E_xP, E_yP, E_zP, E_t, E_uP = 3*t**2*m, 0, -3*a*yP*t**2, a*c, -Rational(3, 2)*yP**2*t**2
E_x, E_w = E_xP, E_uP
E_y = E_yP - 2*uP*E_uP
E_z = E_zP + E_xP*uP + xP*E_uP
E = {'X': -E_x/t**2 + 2*x*E_t/t**3, 'Y': -E_y*t**2 - 2*y*t*E_t, 'Z': E_z/t - z*E_t/t**2, 'w': E_w}
qp = Poly(q, X, Y, Z, w)
def ordq(f):
    num, den = fraction(together(cancel(f)))
    def mult(p):
        p = Poly(expand(p), X, Y, Z, w); k = 0
        while True:
            qq, rr = div(p, qp)
            if not rr.is_zero or p.is_zero: return k
            p = qq; k += 1
    return mult(num) - mult(den)
print("(iii) orders along q' = 0:", {k: ordq(v) for k, v in E.items()})
if coeffs[-2] != 0:
    print("T4 FAIL: X has nonzero t^-2 coefficient a(a-1)^2/c^2 over K = C(a,c,yP), so X is not in K[t]; by the hand argument no LND of C[A^4] has the invariant field of E")
else:
    print("T4 PASS: X has zero t^-2 coefficient over K; the hand argument does not apply")

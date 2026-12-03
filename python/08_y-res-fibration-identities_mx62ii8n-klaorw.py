# Item koras-russell-cylinder, census residual Y_res (reading #mx5ghx9z-x5b99n, idea i-mx5g4hq8-3yelk9).
# Exact identities (sympy) behind the y-fibration of Y_res = X[(z+t)/y] and of the other fibres
# Y^c = X[(z+t-c)/y] = {x + x^2 y + (yW - t + c)^2 + t^3 = 0} of the 24 residual functions.
# Session 2 (Claude council S2, Opus 5.5). Plain mathematics: no files, no network.
from sympy import symbols, expand, sqrt, simplify, discriminant, factor, groebner

x, y, W, t, z, b, c = symbols('x y W t z b c')

def Yc(cc):
    return x + x**2*y + (y*W - t + cc)**2 + t**3

R = x + x**2*y + z**2 + t**3
Sb = x + b*x**2 + z**2 + t**3

# (1) Y_res = Y^0 is the affine modification X[(z+t)/y]: z = yW - t turns R into the equation of Y_res.
print('(1) R(z = yW - t) == equation of Y_res:', expand(R.subs(z, y*W - t) - Yc(0)) == 0)

# (2) Y_res is smooth: (F, dF/dx, dF/dy, dF/dW, dF/dt) is the unit ideal.
F = Yc(0)
G = groebner([F] + [F.diff(v) for v in (x, y, W, t)], x, y, W, t, order='grevlex')
print('(2) Y_res smooth:', list(G) == [1])

# (3) zero fibre of y on Y^c: the equation becomes x + (c - t)^2 + t^3, linear in x, so y^{-1}(0) = A^2 (W, t),
#     reduced and irreducible.
print('(3) Y^c at y = 0:', expand(Yc(c).subs(y, 0)) == expand(x + (c - t)**2 + t**3))

# (4) fibre of y over b != 0: z = bW - t + c is an invertible affine change of (W, t), giving S_b for every c.
print('(4) Y^c at y = b, W = (z + t - c)/b, equals S_b:',
      expand(Yc(c).subs(y, b).subs(W, (z + t - c)/b) - Sb) == 0)

# (5) S_b is the Danielewski surface UV = 1 - 4 b t^3, U, V = 2bx + 1 -/+ 2 sqrt(-b) z.
r = sqrt(-b)
U, V = 2*b*x + 1 - 2*r*z, 2*b*x + 1 + 2*r*z
print('(5) 4b*S_b == U*V - (1 - 4b t^3):', simplify(expand(4*b*Sb - (U*V - (1 - 4*b*t**3)))) == 0)

# (6) 1 - 4b t^3 has three simple roots for b != 0, so S_b has Euler characteristic 3 (three fibres
#     U V = 0 over the roots, C* elsewhere): S_b is not A^2.
print('(6) discriminant in t of 1 - 4b t^3:', factor(discriminant(1 - 4*b*t**3, t)))

# (7) consistency: the same y-structure on X itself (y = 0: x + z^2 + t^3, A^2; y = b: S_b).
print('(7) R at y = 0 is linear in x:', expand(R.subs(y, 0)) == x + z**2 + t**3, '; R at y = b is S_b:',
      expand(R.subs(y, b) - Sb) == 0)

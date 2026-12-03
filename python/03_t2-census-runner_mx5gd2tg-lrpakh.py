# T2 (coordinate census) for Long Table item koras-russell-cylinder: runner version of coordcensus.py target
# (same computation; sys/itertools removed for the runner's import rules). X = {x + x^2*y + z^2 + t^3 = 0}.
import numpy as np
from sympy import symbols, groebner, Matrix
def points(p):
    pts = []; cubes = {}
    for t in range(p): cubes.setdefault(t**3 % p, []).append(t)
    for x in range(p):
        for y in range(p):
            for z in range(p):
                qv = (x + x * x * y + z * z) % p
                for t in cubes.get((-qv) % p, []):
                    for w in range(p): pts.append((x, y, z, t, w))
    return np.array(pts, dtype=np.int64)
def prod8():
    out = [[]]
    for _ in range(8): out = [o + [v] for o in out for v in (-1, 0, 1)]
    return out
cands = np.array([c for c in prod8() if any(c[4:])], dtype=np.int64)
print("class LINW: %d functions" % len(cands))
alive = np.ones(len(cands), dtype=bool)
for p in (5, 7, 11):
    P = points(p)
    assert len(P) == p**4
    V = np.concatenate([P[:, :4], P[:, :4] * P[:, 4:5]], axis=1) % p
    idx = np.nonzero(alive)[0]
    for start in range(0, len(idx), 500):
        sub = idx[start:start + 500]
        vals = (V @ cands[sub].T) % p
        for j, ci in enumerate(sub):
            if not np.all(np.bincount(vals[:, j], minlength=p) == p**3): alive[ci] = False
    print("after N2 at p=%d: %d survivors" % (p, int(alive.sum())))
x, y, z, t, w = symbols('x y z t w')
F = x + x**2 * y + z**2 + t**3
mons = [x, y, z, t, w * x, w * y, w * z, w * t]; vs = [x, y, z, t, w]
good = []
for c in cands[alive]:
    a = sum(int(ci) * m for ci, m in zip(c, mons))
    J = Matrix([[F.diff(v) for v in vs], [a.diff(v) for v in vs]])
    minors = [J[0, i] * J[1, j] - J[0, j] * J[1, i] for i in range(5) for j in range(i + 1, 5)]
    if groebner([F] + minors, *vs, order='grevlex').exprs == [1]: good.append(a)
nx = [a for a in good if a.coeff(w) in (x, -x)]; ny = [a for a in good if a.coeff(w) in (y, -y)]
hz = [a for a in ny if (a - w * a.coeff(w)).coeff(z) == 0 or (a - w * a.coeff(w)).coeff(t) == 0]
print("survivors with w*x term (l1 = +-x): %d, of which with y in l0: %d" % (len(nx), sum(1 for a in nx if (a - w * a.coeff(w)).coeff(y) != 0)))
print("survivors with w*y term (l1 = +-y): %d, of which l0 involves only one of z, t (besides y): %d" % (len(ny), len(hz)))
print("other survivors: %d" % (len(good) - len(nx) - len(ny)))
for a in good: print("  survivor:", a) if a in ny and a not in hz else None
print("T2 PASS: %d survivors in LINW pass N2 (p=5,7,11) and N1" % len(good) if good else "T2 FAIL-X: no function in LINW passes N2 (p=5,7,11) and N1")

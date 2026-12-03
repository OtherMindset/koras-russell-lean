# T2 coordinate census, second independent implementation (Claude council, Opus 5.5).
# Registered plan: #mx5g6it0-a3oyo3 (idea i-mx5g4hq8-3yelk9), item koras-russell-cylinder.
# Class LINW = { l0 + w*l1 : l0, l1 in span{x,y,z,t}, coefficients in {-1,0,1}, l1 != 0 } (6,480 functions).
# Step 1 (N2): p = 5, 7, 11; evaluate on all p^4 points of (X x A^1)(F_p) (asserted); keep the
#   functions taking every value of F_p exactly p^3 times.
# Step 2 (N1): Groebner basis over Q (grevlex) of R and all 2x2 minors of Jac(R, a) in x,y,z,t,w;
#   keep a if the basis is {1}.
# Written without seeing the registrant's script. Exact arithmetic only (integers mod p, sympy over Q).
import itertools, time
import numpy as np
import sympy as sp

x, y, z, t, w = sp.symbols('x y z t w')
V4 = (x, y, z, t)
GENS = (x, y, z, t, w)
MODE = 'kr'   # set to 'sanity' for the plan's sanity hypersurface {x + x^2y + z^2 + t = 0}

def points(Rint, p):
    """All (x,y,z,t) in F_p^4 with R = 0, by brute force over F_p^4."""
    r = np.arange(p, dtype=np.int64)
    X_, Y_, Z_, T_ = np.meshgrid(r, r, r, r, indexing='ij')
    X_, Y_, Z_, T_ = (a.ravel() for a in (X_, Y_, Z_, T_))
    mask = (Rint(X_, Y_, Z_, T_) % p) == 0
    return np.stack([X_[mask], Y_[mask], Z_[mask], T_[mask]], axis=1)

def linw_class():
    coeffs = list(itertools.product((-1, 0, 1), repeat=4))
    out = []
    for c in coeffs:
        for d in coeffs:
            if d == (0, 0, 0, 0):
                continue
            out.append((c, d))
    return out

def n2_filter(Rint, cls, primes):
    keep = np.ones(len(cls), dtype=bool)
    C = np.array([c for c, _ in cls], dtype=np.int64)
    D = np.array([d for _, d in cls], dtype=np.int64)
    for p in primes:
        P = points(Rint, p)
        npts = P.shape[0] * p
        assert npts == p**4, (p, npts)
        L0 = (C @ P.T) % p          # functions x points
        L1 = (D @ P.T) % p
        W = np.arange(p, dtype=np.int64)
        for i in np.nonzero(keep)[0]:
            vals = (L0[i][:, None] + L1[i][:, None] * W[None, :]) % p
            cnt = np.bincount(vals.ravel(), minlength=p)
            if not np.all(cnt == p**3):
                keep[i] = False
        print(f"# N2 p={p}: |X x A^1 (F_p)| = {npts} = p^4; survivors so far {int(keep.sum())}", flush=True)
    return [cls[i] for i in np.nonzero(keep)[0]]

def as_poly(c, d):
    l0 = sum(ci * v for ci, v in zip(c, V4))
    l1 = sum(di * v for di, v in zip(d, V4))
    return sp.expand(l0 + w * l1)

def n1_no_critical_point(R, a):
    J = sp.Matrix([[sp.diff(R, v) for v in GENS], [sp.diff(a, v) for v in GENS]])
    minors = []
    for i, j in itertools.combinations(range(5), 2):
        m = sp.expand(J[0, i] * J[1, j] - J[0, j] * J[1, i])
        if m != 0:
            minors.append(m)
    G = sp.groebner([R] + minors, *GENS, order='grevlex', domain='QQ')
    return list(G.exprs) == [1]

def run(R, Rint, label, primes=(5, 7, 11)):
    t0 = time.time()
    cls = linw_class()
    assert len(cls) == 6480
    surv = n2_filter(Rint, cls, primes)
    print(f"# {label}: N2 survivors {len(surv)}", flush=True)
    final = []
    for c, d in surv:
        a = as_poly(c, d)
        if n1_no_critical_point(R, a):
            final.append(a)
    print(f"# {label}: N1 survivors {len(final)}", flush=True)
    return surv, final

if __name__ == '__main__':
    mode = MODE
    if mode == 'sanity':
        R = x + x**2*y + z**2 + t
        Rint = lambda X_, Y_, Z_, T_: X_ + X_*X_*Y_ + Z_*Z_ + T_
        label = 'sanity {x + x^2y + z^2 + t = 0}'
    else:
        R = x + x**2*y + z**2 + t**3
        Rint = lambda X_, Y_, Z_, T_: X_ + X_*X_*Y_ + Z_*Z_ + T_**3
        label = 'KR {x + x^2y + z^2 + t^3 = 0}'
    surv, final = run(R, Rint, label)
    for a in final:
        print(a)
    if mode == 'sanity':
        print("sanity: x + w*z in list:", any(sp.expand(a - (x + w*z)) == 0 for a in final))
        print("sanity: x + w*y in list:", any(sp.expand(a - (x + w*y)) == 0 for a in final))
    if final:
        print(f"T2 PASS: {len(final)} survivors in LINW pass N2 (p=5,7,11) and N1")
    else:
        print("T2 FAIL-X: no function in LINW passes N2 (p=5,7,11) and N1")

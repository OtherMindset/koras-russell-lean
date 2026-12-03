# T1: wall-crossing word search after the twist lemma (plan #mx5g6jde-5j4je9, idea i-mx5g4ih5-0lk722),
# item koras-russell-cylinder. Exact arithmetic over Q (python-flint fmpq_mpoly). Implementation written
# from the plan text (Claude council, Opus 5.5), without the registrant's script.
# K = C[U x A^1] = Q[X,Y,Z,w][1/q], q = X + X^2*Y - Z^2. An element is (G, M) = G/q^M, with q not dividing G.
# Twist lemma: x = -X*q^2, y = -Y/q^2, z = Z*q, t = q identifies K with C[X x A^1][1/t], X = {R = 0}.
# L1 = C[X x A^1] = Q[x,y,z,t,w]/(R), L0 = Q[X,Y,Z,w]. A word b passes if b(x), b(y), b(z), b(w) lie in L0
# and b^-1(X), b^-1(Y), b^-1(Z), b^-1(w) lie in L1 (t = q is fixed by every letter); then b(L1) = L0.
# Membership in L1 of G/q^M: write it as F/t^N in x,y,z,t,w and test F in (t^N, R) by the normal form for
# the Groebner basis {R, t^N} (lex x>y>z>t>w: the leading terms x^2*y and t^N are coprime).
import itertools, time
import flint
DEPTHS = (1, 2)
BUDGET = 1500.0      # seconds of search per depth; the clock starts after the alphabet is built

def ctx(names): return flint.fmpq_mpoly_ctx.get(tuple(names), 'lex')

class Eng:
    def __init__(s, C, q): s.C, s.q = C, q
    def canon(s, G, M):
        if G.is_zero(): return (G, 0)
        while M > 0:
            Qt, Rm = divmod(G, s.q)
            if not Rm.is_zero(): break
            G, M = Qt, M - 1
        if M < 0: G, M = G * s.q**(-M), 0
        return (G, M)
    def el(s, G, M=0): return s.canon(G, M)
    def add(s, a, b):
        m = max(a[1], b[1])
        return s.canon(a[0] * s.q**(m - a[1]) + b[0] * s.q**(m - b[1]), m)
    def mul(s, a, b): return s.canon(a[0] * b[0], a[1] + b[1])
    def subst(s, A, imgs):
        # A(imgs) for A a polynomial in len(imgs) variables, imgs = [(B_i, b_i)]: weighted homogenization in q
        n, terms = len(imgs), list(A.terms())
        if not terms: return (s.C.from_dict({}), 0)
        wt = lambda e: sum(e[i] * imgs[i][1] for i in range(n))
        E = max(wt(e) for e, c in terms)
        H = ctx(['g%d' % i for i in range(n)] + ['h'])
        Ah = H.from_dict({tuple(e) + (E - wt(e),): c for e, c in terms})
        return s.canon(Ah.compose(*[B for B, b in imgs], s.q, ctx=s.C), E)
    def apply(s, phi, a): # phi = images of the generators; a = (A, M)
        G, E = s.subst(a[0], phi)
        return s.canon(G, E + a[1])

def word_image(eng, letters, word, a):
    for i in reversed(word): a = eng.apply(letters[i], a)
    return a

def tuples_image(eng, tuples, a):
    for L in reversed(tuples): a = eng.apply(L, a)
    return a

# ---------------- the Russell cubic configuration ----------------
def kr_setup():
    C = ctx(['X', 'Y', 'Z', 'w']); X, Y, Z, W = C.gens()
    q = X + X**2 * Y - Z**2
    e = Eng(C, q)
    S = ctx(['x', 'y', 'z', 't', 'w']); x, y, z, t, w = S.gens()
    R = x + x**2 * y + z**2 + t**3
    # twist lemma, exactly: R(-X q^2, -Y/q^2, Z q, q) = 0
    tw = [e.el(-X * q**2), e.el(-Y, 2), e.el(Z * q), e.el(q), e.el(W)]
    assert e.subst(R, tw)[0].is_zero()
    def inL1(a):
        G, M = a
        terms = list(G.terms())
        if not terms: return True
        ex = [2 * e_[1] - 2 * e_[0] - e_[2] - M for e_, c in terms]
        N = max(0, -min(ex))
        F = S.from_dict({(e_[0], e_[1], e_[2], k + N, e_[3]): c * (-1)**(e_[0] + e_[1])
                         for (e_, c), k in zip(terms, ex)})
        r = divmod(F, R)[1]
        return all(ee[3] >= N for ee, c in r.terms())
    inL0 = lambda a: a[1] == 0
    gens = [e.el(X), e.el(Y), e.el(Z), e.el(W)]
    # configuration checks from the plan
    assert all(inL1(g) for g in tw), 'L1 contains its generators'
    assert not inL1(e.el(X)), 'X is not in L1'
    assert not inL0(e.el(Y, 2)), 'Y/q^2 is not in L0'
    letters, names = [], []
    def add_letter(img, name): letters.append(img); names.append(name)
    # (1) w -> q^{+-1} w
    add_letter(gens[:3] + [e.el(q * W)], 'w->q*w'); add_letter(gens[:3] + [e.el(W, 1)], 'w->w/q')
    # (2) exp(+- q^m h delta), delta = X^2 d/dZ + 2Z d/dY, m in {-2,-1,1}, h in {1, w, X}
    for m in (-2, -1, 1):
        for hn, h in (('1', C.constant(1)), ('w', W), ('X', X)):
            for eps in (1, -1):
                sv = e.el(eps * h * q**max(m, 0), max(-m, 0))
                Zi = e.add(gens[2], e.mul(sv, e.el(X**2)))
                Yi = e.add(e.add(gens[1], e.mul(sv, e.el(2 * Z))), e.mul(e.mul(sv, sv), e.el(X**2)))
                add_letter([gens[0], Yi, Zi, gens[3]], 'exp(%sq^%d*%s*delta)' % ('+' if eps > 0 else '-', m, hn))
    # (3) exp(+- q^m g d/dw), m in {-2,-1}, g in {X, Y, Z}
    for m in (-2, -1):
        for gn, g in (('X', X), ('Y', Y), ('Z', Z)):
            for eps in (1, -1):
                add_letter(gens[:3] + [e.el(W * q**(-m) + eps * g, -m)],
                           'exp(%sq^%d*%s*d/dw)' % ('+' if eps > 0 else '-', m, gn))
    # (4) exp(+- q^m D), m in {-4..-1}, D = Poloni's LND (arXiv:2609.14090v1, Prop. prop:D) in the adapted
    # coordinates (xP,yP,zP,t,uP) of Ptilde = xP^2 yP + 2 xP zP uP + zP^2 + xP + t^3, where
    # xP = x, yP = y + w^2, zP = z - x w, uP = w (Theta(x,y,z,t,u) = (x, y+u^2, z-xu, t, u)).
    P = ctx(['xP', 'yP', 'zP', 't', 'uP']); xP, yP, zP, tP, uP = P.gens()
    Pt = xP**2 * yP + 2 * xP * zP * uP + zP**2 + xP + tP**3
    assert Pt.compose(x, y + w**2, z - x * w, t, w, ctx=S) == R
    a_ = 1 + xP * yP + 2 * zP * uP; c_ = zP * yP - 2 * a_ * uP
    Dv = [-2 * tP**3 * zP, -a_ * c_, a_ * tP**3, P.constant(0), yP * tP**3 + flint.fmpq(1, 2) * a_ * (a_ - 1)]
    nf = lambda f: divmod(f, Pt)[1]
    def Dop(f): return nf(sum((f.derivative(i) * Dv[i] for i in range(5)), P.constant(0)))
    assert Dop(Pt).is_zero() and Dop(a_).is_zero() and Dop(c_).is_zero() and Dop(tP).is_zero()
    std = [xP, yP - uP**2, zP + xP * uP, uP]      # x, y, z, w in the adapted coordinates
    iters = []
    for f in std:
        L = [nf(f)]
        while not L[-1].is_zero():
            L.append(Dop(L[-1])); assert len(L) < 12, 'D not nilpotent on a generator'
        iters.append(L[:-1])
    toK = [e.el(-X * q**2), e.el(-Y + W**2 * q**2, 2), e.el(Z * q + X * q**2 * W), e.el(q), e.el(W)]
    Dimg = []
    for L in iters:   # D^k(v) as elements of K
        Dimg.append([e.subst(f, toK) for f in L])
    fact = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800]
    def Dletter(sv):   # exp(s D) on X, Y, Z, w for s = sv in Ker D (here s is a Laurent polynomial in q)
        im = []
        for L in Dimg:   # exp(s D)(v) = sum_k s^k D^k(v)/k!
            acc, sk = e.el(C.from_dict({})), e.el(C.constant(1))
            for k, (G, M) in enumerate(L):
                acc = e.add(acc, e.mul(sk, e.canon(G * flint.fmpq(1, fact[k]), M)))
                sk = e.mul(sk, sv)
            im.append(acc)
        xi, yi, zi, wi = im
        return [e.canon(-xi[0], xi[1] + 2), e.canon(-yi[0] * q**2, yi[1]), e.canon(zi[0], zi[1] + 1), wi]
    Ds = {}
    for m in (-4, -3, -2, -1):
        for eps in (1, -1):
            Ds[len(letters)] = e.el(C.constant(eps), -m)
            add_letter(Dletter(Ds[len(letters)]), 'exp(%sq^%d*D)' % ('+' if eps > 0 else '-', m))
    cache = {}
    def expand(word):
        # image tuples of the letters of a word, with each run of consecutive D letters merged into one:
        # exp(aD) o exp(bD) = exp((a+b)D) for a, b in Ker D (the two derivations commute)
        out, run = [], []
        for i in list(word) + [None]:
            if i is not None and i in Ds: run.append(i); continue
            if run:
                key = tuple(sorted(run))
                if len(run) == 1: out.append(letters[run[0]])
                else:
                    if key not in cache:
                        sv = e.el(C.from_dict({}))
                        for j in run: sv = e.add(sv, Ds[j])
                        cache[key] = Dletter(sv)
                    out.append(cache[key])
                run = []
            if i is not None: out.append(letters[i])
        return out
    inv = [i ^ 1 for i in range(len(letters))]   # letters come in consecutive (+, -) pairs
    check_letters(e, letters, names, inv, gens, q)
    assert letters[names.index('exp(+q^-1*D)')][0] != gens[0]   # D moves X (the plan: a solution must use D)
    src = [e.el(-X * q**2), e.el(-Y, 2), e.el(Z * q), e.el(W)]   # x, y, z, w (t = q is fixed by every letter)
    expand.Dletter = Dletter
    return e, letters, names, inv, src, inL1, gens, inL0, expand

def ev(a, pt):
    G, M = a
    return G(*pt) / (Q0(pt))**M if M else G(*pt)

def check_letters(e, letters, names, inv, gens, q):
    # every letter fixes q; l o l^-1 = id: exactly for letters of total degree < 20, else at 3 random rational points
    global Q0
    Q0 = lambda pt: q(*pt)
    import random
    rng = random.Random(1)
    for i, L in enumerate(letters):
        assert e.apply(L, e.el(q)) == e.el(q), names[i]
        if max(G.total_degree() for G, M in L) < 20:
            for g in gens: assert word_image(e, letters, [i, inv[i]], g) == g, names[i]
        else:
            for _ in range(3):
                pt = [flint.fmpq(rng.randint(-9, 9), rng.randint(1, 5)) for _ in gens]
                if Q0(pt) == 0: continue
                v = [ev(a, pt) for a in letters[i]]           # l(gens) at pt
                for k, g in enumerate(gens):
                    assert ev(letters[inv[i]][k], v) == ev(g, pt), names[i]

def passes(e, letters, inv, word, src, in_src, dst, in_dst, expand=None):
    # b(L_src) = L_dst: b^-1 maps dst generators into L_src and b maps src generators into L_dst
    ex = expand or (lambda w: [letters[i] for i in w])
    winv, fwd = ex([inv[i] for i in reversed(word)]), ex(word)
    for g in dst:
        if not in_src(tuples_image(e, winv, g)): return False
    for a in src:
        if not in_dst(tuples_image(e, fwd, a)): return False
    return True

def search(e, letters, inv, cfg, depth, budget):
    t0, n = time.time(), 0
    for word in itertools.product(range(len(letters)), repeat=depth):
        if any(inv[word[i]] == word[i + 1] for i in range(depth - 1)): continue   # reduces to a shorter word
        if time.time() - t0 > budget: return 'INCOMPLETE', n
        n += 1
        if passes(e, letters, inv, list(word), *cfg): return list(word), n
    return None, n

if __name__ == '__main__':
    tb = time.time()
    e, letters, names, inv, src, inL1, gens, inL0, expand = kr_setup()
    print('# alphabet RUSSELL-A1: %d letters, built and checked' % len(letters))
    assert len(letters) == 40
    total = 0
    for d in DEPTHS:
        res, n = search(e, letters, inv, (src, inL1, gens, inL0, expand), d, BUDGET)
        total += n
        if res == 'INCOMPLETE':
            print('T1 INCOMPLETE: length %d stopped at the %d s budget after %d of its reduced words' % (d, BUDGET, n)); break
        if res:
            print('T1 PASS: word %s maps C[X x A^1] onto C[A^4]' % ' '.join(names[i] for i in res)); break
        print('T1 FAIL-X: no word of length <= %d in alphabet RUSSELL-A1 (40 letters) (%d words)' % (d, total))

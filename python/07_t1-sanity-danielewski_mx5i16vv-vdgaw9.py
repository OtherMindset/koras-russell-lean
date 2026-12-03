# T1 SANITY (Danielewski pair) for the wall-crossing word search (plan #mx5g6jde-5j4je9, idea i-mx5g4ih5-0lk722),
# item koras-russell-cylinder. Same engine as the T1 script, exact arithmetic over Q (python-flint fmpq_mpoly).
# K = Q[x,z,w][1/x]; L_n = C[{x^n y = z^2 - 1} x A^1] = Q[x, z, (z^2-1)/x^n, w]. Membership of G/x^M in L_n:
# G in (x^M, x^n y - z^2 + 1), normal form for that Groebner basis in lex z>x>y>w (leading terms z^2, x^M).
# A small alphabet of its own (22 letters); it searches for a word b with b(L_a) = L_b, both orientations.
import itertools, time
import flint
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

# ---------------- Danielewski sanity configuration ----------------
def dan_setup():
    C = ctx(['x', 'z', 'w']); x, z, w = C.gens()
    e = Eng(C, x)
    def inL(n):   # L_n = C[{x^n y = z^2 - 1} x A^1] = Q[x, z, (z^2-1)/x^n, w]
        Dn = ctx(['z', 'x', 'y', 'w']); zz, xx, yy, ww = Dn.gens()
        Sn = xx**n * yy - zz**2 + 1
        def f(a):
            G, M = a
            F = Dn.from_dict({(ee[1], ee[0], 0, ee[2]): c for ee, c in G.terms()})
            return all(ee[1] >= M for ee, c in divmod(F, Sn)[1].terms())
        return f
    gens = [e.el(x), e.el(z), e.el(w)]
    letters, names = [], []
    letters += [[gens[0], gens[1], e.el(x * w)], [gens[0], gens[1], e.el(w, 1)]]; names += ['w->x*w', 'w->w/x']
    for m in (-1, 0, 1):
        for hn, h in (('1', C.constant(1)), ('w', w)):
            for eps in (1, -1):
                letters.append([gens[0], e.add(gens[1], e.el(eps * h * x**max(m, 0), max(-m, 0))), gens[2]])
                names.append('exp(%sx^%d*%s*d/dz)' % ('+' if eps > 0 else '-', m, hn))
    for m in (-2, -1):
        for gn, g in (('z', z), ('(z^3-z)/2', (z**3 - z) * flint.fmpq(1, 2))):
            for eps in (1, -1):
                letters.append([gens[0], gens[1], e.add(gens[2], e.el(eps * g, -m))])
                names.append('exp(%sx^%d*%s*d/dw)' % ('+' if eps > 0 else '-', m, gn))
    inv = [i ^ 1 for i in range(len(letters))]
    check_letters(e, letters, names, inv, gens, x)
    L = {1: [e.el(x), e.el(z), e.el(z**2 - 1, 1), e.el(w)], 2: [e.el(x), e.el(z), e.el(z**2 - 1, 2), e.el(w)]}
    return e, letters, names, inv, L, inL(1), inL(2)

if __name__ == '__main__':
    t0 = time.time()
    e, letters, names, inv, L, in1, in2 = dan_setup()
    for d in (1, 2, 3):
        for (a, b, ia, ib) in ((2, 1, in2, in1), (1, 2, in1, in2)):
            res, n = search(e, letters, inv, (L[a], ia, L[b], ib), d, BUDGET)
            if res and res != 'INCOMPLETE':
                print('DAN: length %d word maps L%d onto L%d: %s (%d words)' % (d, a, b, ' '.join(names[i] for i in res), n))
                break
        else:
            print('DAN: none at length %d' % d); continue
        break

# T1c chunk, first letters 48..55 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q], (G, M) = G/q^M.
# Sound prefilter: random curves through the boundary pushed through the letters over F_p (Laurent series,
# precision 120, retried at 1500); a computed pole proves non-membership. Survivors get the exact test.
import flint, time
DEPTHS = (1, 2, 3)            # word lengths; counts printed are cumulative
FIRST_LETTERS = range(48, 56)   # first letters searched: this chunk
BUDGET = 240               # seconds per length
ctx = lambda names: flint.fmpq_mpoly_ctx.get(tuple(names), 'lex')

class Eng:
 def __init__(s, C, q):
  s.C, s.q, s.H, s.Ds, s.cache, s.dl = C, q, {}, {}, {}, None
 def canon(s, G, M):
  if G.is_zero(): return (G, 0)
  while M > 0:
   d, r = divmod(G, s.q)
   if not r.is_zero(): break
   G, M = d, M - 1
  if M < 0: G, M = G * s.q ** (-M), 0
  return (G, M)
 def el(s, G, M=0): return s.canon(G, M)
 def add(s, a, b):
  m = max(a[1], b[1])
  return s.canon(a[0] * s.q ** (m - a[1]) + b[0] * s.q ** (m - b[1]), m)
 def mul(s, a, b): return s.canon(a[0] * b[0], a[1] + b[1])
 def sub(s, A, imgs):
  n, T = len(imgs), list(A.terms())
  if not T: return (s.C.from_dict({}), 0)
  wt = [sum(e[i] * imgs[i][1] for i in range(n)) for e, c in T]
  E = max(wt)
  if n not in s.H: s.H[n] = ctx(['g%d' % i for i in range(n)] + ['h'])
  Ah = s.H[n].from_dict({tuple(e) + (E - w,): c for (e, c), w in zip(T, wt)})
  return Ah.compose(*[B for B, b in imgs], s.q, ctx=s.C), E
 def apl(s, phi, a):
  H, E = s.sub(a[0], phi)
  return s.canon(H, E + a[1])

def run_word(eng, imgs, a):
 for L in reversed(imgs): a = eng.apl(L, a)
 return a

def grp(e, lets, idx):    # runs of D letters merged: exp(aD) exp(bD) = exp((a+b)D)
 out, run = [], []
 for i in list(idx) + [None]:
  if i is not None and i in e.Ds: run.append(i); continue
  if run:
   key = tuple(sorted(run))
   if len(run) == 1: out.append(lets[run[0]])
   else:
    if key not in e.cache:
     sv = e.el(e.C.from_dict({}))
     for j in run: sv = e.add(sv, e.Ds[j])
     e.cache[key] = e.dl(sv)
    out.append(e.cache[key])
   run = []
  if i is not None: out.append(lets[i])
 return out

# series over F_p: (v, P, a) = s^v P(s), known mod s^a
PR, LO, HI, EX = 2 ** 61 - 1, 120, 1500, 1 << 30
CAP = LO
def setcap(c):
 global CAP
 CAP = c
NP = lambda c: flint.nmod_poly(c, PR)
Z0, CUR, RS, UNC, RT, UH = NP([]), [None], [88172645463325252], [0], [0], [0]
ONE = (0, NP([1]), EX)
def rnd():
 RS[0] = (RS[0] * 6364136223846793005 + 1442695040888963407) % 2 ** 64
 return (RS[0] >> 3) % PR
def sr(v, P, a):
 a = min(a, CAP); n = a - v
 return (v, P.truncate(n) if n > 0 else Z0, a)
def smul(A, B):
 a = min(A[0] + B[2], B[0] + A[2], CAP); v = A[0] + B[0]
 return (v, A[1].mul_low(B[1], a - v) if a > v else Z0, a)
def sadd(A, B):
 v = min(A[0], B[0])
 return sr(v, A[1].left_shift(A[0] - v) + B[1].left_shift(B[0] - v), min(A[2], B[2]))
sneg = lambda A: (A[0], -A[1], A[2])
ssc = lambda A, c: (A[0], A[1] * (c % PR), A[2])
pole = lambda S: S[0] < 0 and not S[1].truncate(-S[0]).is_zero()
def Q(n):
 D = CUR[0]
 if n not in D: D[n] = smul(Q(n - 1), D[1]) if n > 0 else smul(Q(n + 1), D[-1])
 return D[n]
HF = (PR + 1) // 2
def pm_scale(e): return lambda P: P[:3] + (smul(Q(e), P[3]),)
def pm_delta(eps, m, hk):
 def f(P):
  X, Y, Z, W = P
  s = ssc(smul(Q(m), (ONE, W, X)[hk]), eps); x2 = smul(X, X)
  return (X, sadd(sadd(Y, ssc(smul(s, Z), 2)), smul(smul(s, s), x2)), sadd(Z, smul(s, x2)), W)
 return f
def pm_shear(eps, m, gi): return lambda P: P[:3] + (sadd(P[3], ssc(smul(Q(m), P[gi]), eps)),)
def pm_D(eps, m, h=0):    # exp(lam D), lam = eps * (1, a, c)[h] * q^m, all in ker D
 def f(P):
  X, Y, Z, W = P
  xq = smul(X, Q(2)); xP = sneg(xq); u = W
  yP = sadd(sneg(smul(Y, Q(-2))), smul(W, W)); zP = sadd(smul(Z, Q(1)), smul(xq, W))
  am = sadd(smul(xP, yP), ssc(smul(zP, u), 2)); a = sadd(ONE, am)
  c = sadd(smul(zP, yP), ssc(smul(a, u), -2)); ac = smul(a, c)
  lam = ssc(smul((ONE, a, c)[h], Q(m)), eps); l2 = smul(lam, lam)
  x1 = sadd(sadd(xP, ssc(smul(smul(zP, Q(3)), lam), -2)), sneg(smul(smul(a, Q(6)), l2)))
  y1 = sadd(yP, sneg(smul(ac, lam))); z1 = sadd(zP, smul(smul(a, Q(3)), lam))
  u1 = sadd(sadd(u, smul(lam, sadd(smul(yP, Q(3)), smul(a, ssc(am, HF))))),
     ssc(smul(smul(ac, Q(3)), l2), -HF))
  return (sneg(smul(x1, Q(-2))), sneg(smul(sadd(y1, sneg(smul(u1, u1))), Q(2))),
    smul(sadd(z1, smul(x1, u1)), Q(-1)), u1)
 return f
def fcurve():
 while True:
  X0, Z1, W0 = rnd() or 1, rnd(), rnd()
  Y0 = (Z1 * Z1 - X0) * pow(X0 * X0, -1, PR) % PR
  X, Y, Z, W = [(0, NP([c, rnd()]), CAP) for c in (X0, Y0, Z1, W0)]
  q = sadd(sadd(X, smul(smul(X, X), Y)), sneg(smul(Z, Z)))
  cf = q[1].coeffs()
  if len(cf) > 1 and int(cf[0]) == 0 and int(cf[1]) != 0: break
 u = q[1].right_shift(1)
 return ((X, Y, Z, W), {0: ONE, 1: (1, u, CAP), -1: (-1, u.inverse_series_trunc(CAP - 1), CAP - 2)})
def icurve():
 x0 = rnd() or 1
 x, z, w = [(0, NP([c, rnd()]), CAP) for c in (x0, rnd(), rnd())]
 xi = (0, x[1].inverse_series_trunc(CAP), CAP); t = (1, NP([1]), EX)
 y = sneg(smul(sadd(sadd(x, smul(z, z)), smul(t, smul(t, t))), smul(xi, xi)))
 sh = lambda S, k: (S[0] + k, S[1], S[2] + k)
 return ((sh(sneg(x), -2), sh(sneg(y), 2), sh(z, -1), w), {0: ONE, 1: t, -1: (-1, NP([1]), EX)})

def build_russell():
 C = ctx(['X', 'Y', 'Z', 'w']); X, Y, Z, W = C.gens()
 q = X + X ** 2 * Y - Z ** 2
 e = Eng(C, q)
 S = ctx(['x', 'y', 'z', 't', 'w']); x, y, z, t, w = S.gens()
 R = x + x ** 2 * y + z ** 2 + t ** 3
 tw = [e.el(-X * q ** 2), e.el(-Y, 2), e.el(Z * q), e.el(q), e.el(W)]
 assert e.sub(R, tw)[0].is_zero()
 def inL1(a):
  G, M = a
  T = list(G.terms())
  if not T: return True
  ex = [2 * f[1] - 2 * f[0] - f[2] - M for f, c in T]
  N = max(0, -min(ex))
  F = S.from_dict({(f[0], f[1], f[2], k + N, f[3]): c * (-1) ** (f[0] + f[1]) for (f, c), k in zip(T, ex)})
  return all(f[3] >= N for f, c in divmod(F, R)[1].terms())
 g = [e.el(X), e.el(Y), e.el(Z), e.el(W)]
 lets, names, pm = [], [], []
 def add(img, nm, f): lets.append(img); names.append(nm); pm.append(f)
 add(g[:3] + [e.el(q * W)], 'w->qw', pm_scale(1)); add(g[:3] + [e.el(W, 1)], 'w->w/q', pm_scale(-1))
 for m in (-2, -1, 1):
  for hk, hn in enumerate(('1', 'w', 'X')):
   for eps in (1, -1):
    s = e.el(eps * (C.constant(1), W, X)[hk] * q ** max(m, 0), max(-m, 0))
    Zi = e.add(g[2], e.mul(s, e.el(X ** 2)))
    Yi = e.add(e.add(g[1], e.mul(s, e.el(2 * Z))), e.mul(e.mul(s, s), e.el(X ** 2)))
    add([g[0], Yi, Zi, g[3]], 'exp(%sq^%d*%s*delta)' % ('+-'[eps < 0], m, hn), pm_delta(eps, m, hk))
 for m in (-2, -1):
  for gi, h in enumerate((X, Y, Z)):
   for eps in (1, -1):
    add(g[:3] + [e.add(g[3], e.el(eps * h * q ** max(m, 0), max(-m, 0)))],
     'exp(%sq^%d*%s*d/dw)' % ('+-'[eps < 0], m, 'XYZ'[gi]), pm_shear(eps, m, gi))
 P = ctx(['xP', 'yP', 'zP', 't', 'uP']); xP, yP, zP, tP, uP = P.gens()
 Pt = xP ** 2 * yP + 2 * xP * zP * uP + zP ** 2 + xP + tP ** 3
 a = 1 + xP * yP + 2 * zP * uP; c = zP * yP - 2 * a * uP
 Dv = [-2 * tP ** 3 * zP, -a * c, a * tP ** 3, P.constant(0), yP * tP ** 3 + flint.fmpq(1, 2) * a * (a - 1)]
 Dop = lambda f: divmod(sum((f.derivative(i) * Dv[i] for i in range(5)), P.constant(0)), Pt)[1]
 its = []
 for f in (xP, yP - uP ** 2, zP + xP * uP, uP):
  L = [divmod(f, Pt)[1]]
  while not L[-1].is_zero(): L.append(Dop(L[-1]))
  its.append(L[:-1])
 toK = [e.el(-X * q ** 2), e.el(-Y + W ** 2 * q ** 2, 2), e.el(Z * q + X * q ** 2 * W), e.el(q), e.el(W)]
 Dk = [[e.sub(f, toK) for f in L] for L in its]
 fac = [1, 1, 2, 6, 24]
 def dl(sv):
  im = []
  for L in Dk:
   acc, sk = e.el(C.from_dict({})), e.el(C.constant(1))
   for k, (G, M) in enumerate(L):
    acc = e.add(acc, e.mul(sk, e.canon(G * flint.fmpq(1, fac[k]), M))); sk = e.mul(sk, sv)
   im.append(acc)
  xi, yi, zi, wi = im
  return [e.canon(-xi[0], xi[1] + 2), e.canon(-yi[0] * q ** 2, yi[1]), e.canon(zi[0], zi[1] + 1), wi]
 e.dl = dl
 for m in (-4, -3, -2, -1):
  for eps in (1, -1):
   e.Ds[len(lets)] = e.el(C.constant(eps), -m)
   add(dl(e.Ds[len(lets)]), 'exp(%sq^%d*D)' % ('+-'[eps < 0], m), pm_D(eps, m))
 aL, qcL = 1 + X * Y + 2 * q * Z * W + q ** 2 * X * W ** 2, -Y * Z - 2 * q * W - 3 * q * X * Y * W - 3 * q ** 2 * Z * W ** 2 - q ** 3 * X * W ** 3
 for h, hn, G, sh, ms in ((1, 'a', aL, 0, (-4, -3, -2, -1)), (2, 'c', qcL, 1, (-3, -2, -1, 0))):
  for m in ms:
   for eps in (1, -1):
    e.Ds[len(lets)] = e.el(eps * G, sh - m)
    add(dl(e.Ds[len(lets)]), 'exp(%sq^%d*%s*D)' % ('+-'[eps < 0], m, hn), pm_D(eps, m, h))
 assert len(lets) == 56 and [len(L) for L in its] == [3, 5, 5, 3]
 return e, lets, names, pm, inL1

def search(e, lets, pm, inv, inL1, d, fl, FC, IC, FH, IH):
 t0, n, surv = time.time(), 0, 0
 nl = len(lets)
 w = [0] * d; w[0] = fl.start
 S = [{} for j in range(d + 1)]
 PT = [[None] * (d + 1) for c in FC]
 for c in range(2): PT[c][0] = FC[c][0]
 def get(j, i):
  if i not in S[j]:
   r = j - 1
   while r > 0 and w[r - 1] in e.Ds and w[j - 1] in e.Ds: r -= 1
   L = grp(e, lets, [inv[w[k]] for k in range(r, j)])
   S[j][i] = e.apl(L[0], get(r, i)) if r else e.apl(L[0], e.el(e.C.gens()[i]))
  return S[j][i]
 def fp(c, j):
  if PT[c][j] is None: PT[c][j] = pm[w[j - 1]](fp(c, j - 1))
  return PT[c][j]
 def bad(L):
  if any(T[2] <= 0 for T in L): UNC[0] += 1; return False
  return any(pole(T) for T in L)
 def fb(P): X, Y, Z, W = P; return bad([W, smul(X, Q(2)), smul(Z, Q(1)), smul(Y, Q(-2))])
 def fbad(c): CUR[0] = FC[c][1]; return fb(fp(c, d))
 def ibad(C, c):
  CUR[0] = C[c][1]; P = C[c][0]
  for k in range(d - 1, -1, -1): P = pm[inv[w[k]]](P)
  return bad(P)
 def fhi(c):
  CUR[0] = FH[c][1]; P = FH[c][0]
  for k in range(d): P = pm[w[k]](P)
  return fb(P)
 def hib():
  RT[0] += 1; u = UNC[0]; setcap(HI)
  r = fhi(0) or fhi(1) or ibad(IH, 0) or ibad(IH, 1)
  setcap(LO); UH[0] += UNC[0] > u; return r
 while True:
  if all(w[i] ^ 1 != w[i + 1] for i in range(d - 1)):
   if time.time() - t0 > BUDGET: return 'INCOMPLETE', n, surv
   n += 1
   u0 = UNC[0]
   if not (fbad(0) or fbad(1) or ibad(IC, 0) or ibad(IC, 1)) and not (UNC[0] > u0 and hib()):
    surv += 1
    ok = all(inL1(get(d, i)) for i in (0, 3, 2, 1))
    if ok:
     F = grp(e, lets, w)
     im = [run_word(e, F, e.el(e.C.gens()[i])) for i in range(4)]
     ok = all(e.canon(im[i][0], im[i][1] + k)[1] == 0 for i, k in ((0, -2), (1, 2), (2, -1), (3, 0)))
    if ok: return list(w), n, surv
  p = d - 1
  while True:
   w[p] += 1
   if p == 0 and w[0] >= min(fl.stop, nl): return None, n, surv
   if w[p] < nl: break
   w[p] = 0; p -= 1
  for j in range(p + 1, d + 1):
   S[j] = {}
   for c in range(2): PT[c][j] = None

def main():
 e, lets, names, pm, inL1 = build_russell()
 inv = [i ^ 1 for i in range(len(lets))]
 FC, IC = [fcurve(), fcurve()], [icurve(), icurve()]
 setcap(HI); FH, IH = [fcurve(), fcurve()], [icurve(), icurve()]; setcap(LO)
 print('# prefilter p = %d, 2+2 curves per word, precision %d, retry %d' % (PR, LO, HI))
 count = 0
 for d in DEPTHS:
  RT[0] = UH[0] = 0
  res, n, surv = search(e, lets, pm, inv, inL1, d, FIRST_LETTERS, FC, IC, FH, IH); count += n
  print('# length %d: retried %d, unresolved at retry %d, prefilter survivors %d' % (d, RT[0], UH[0], surv))
  if res == 'INCOMPLETE':
   print('T1 INCOMPLETE: length %d stopped at the %s s budget after %d of its reduced words' % (d, BUDGET, n))
   break
  if res is None:
   print('T1 FAIL-X: no word of length <= %d with first letter in %d..%d in alphabet RUSSELL-A2 (56 letters) (%d words)' % (d, FIRST_LETTERS.start, FIRST_LETTERS.stop - 1, count))
  else:
   print('T1 PASS: word %s maps C[X x A^1] onto C[A^4]' % ' '.join(names[i] for i in res))
   break
main()

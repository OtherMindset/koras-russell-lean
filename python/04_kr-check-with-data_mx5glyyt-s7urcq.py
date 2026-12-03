# kr_check: exact verifier for Long Table item koras-russell-cylinder (is X x A^1 = A^4, X = {x+x^2*y+z^2+t^3=0}?).
# Checks psi(f)=0, psi(phi(ui))=ui, phi(psi(v))=v mod (f); prints the pass line last only if all hold. Format: witness_format.
from fractions import Fraction as Fr
M = []; _AP = {}
def setfield(m):
    global M, _AP
    M = m; _AP = {}
def apow(k):
    d = len(M)
    if k < d: return {k: Fr(1)}
    for i in range(d, k + 1):
        if i not in _AP:
            q = _AP[i-1] if i > d else {d-1: Fr(1)}; r = {}
            for j, c in q.items():
                if j + 1 < d: r[j+1] = r.get(j+1, 0) + c
                else:
                    for s, m in enumerate(M): r[s] = r.get(s, 0) + c * m
            _AP[i] = r
    return _AP[k]
def red(p):
    d = len(M); o = {}
    for e, c in p.items():
        if e[-1] < d or not M: o[e] = o.get(e, 0) + c
        else:
            for j, r in apow(e[-1]).items():
                g = e[:-1] + (j,); o[g] = o.get(g, 0) + c * r
    return {e: c for e, c in o.items() if c}
def add(p, q, s=1):
    o = dict(p)
    for e, c in q.items(): o[e] = o.get(e, 0) + s * c
    return {e: c for e, c in o.items() if c}
def mul(p, q):
    o = {}
    for e, c in p.items():
        for f, g in q.items():
            h = tuple(a + b for a, b in zip(e, f)); o[h] = o.get(h, 0) + c * g
    return red(o)
def pw(p, n, L):
    r = {(0,) * L: Fr(1)}
    while n:
        if n & 1: r = mul(r, p)
        n >>= 1
        if n: p = mul(p, p)
    return r
def var(i, L): return {tuple(int(k == i) for k in range(L)): Fr(1)}
OPS = "+-*/^()"
def toks(t):
    o = []; i = 0; n = len(t)
    while i < n:
        ch = t[i]
        if ch in " \t": i += 1; continue
        j = i + 1
        if ch.isascii() and ch.isdigit():
            while j < n and t[j].isascii() and t[j].isdigit(): j += 1
            if j - i > 60: raise ValueError("number too long")
        elif ch.isascii() and (ch.isalpha() or ch == "_"):
            while j < n and t[j].isascii() and (t[j].isalnum() or t[j] == "_"): j += 1
        elif t[i:i+2] == "**": j = i + 2
        elif ch not in OPS: raise ValueError("bad character at %d" % i)
        o.append(t[i:j]); i = j
    return o
class Ps:
    def __init__(s, t, names, L):
        s.t = toks(t)
        s.i = 0; s.n = names; s.L = L
        s.v = red(s.expr())
        if s.i < len(s.t): raise ValueError("unexpected token")
    def pk(s): return s.t[s.i] if s.i < len(s.t) else None
    def nx(s):
        if s.i >= len(s.t): raise ValueError("unexpected end")
        s.i += 1; return s.t[s.i-1]
    def expr(s):
        v = s.term()
        while s.pk() in ('+', '-'):
            o = s.nx(); v = add(v, s.term(), 1 if o == '+' else -1)
        return v
    def term(s):
        v = s.un()
        while s.pk() in ('*', '/'):
            o = s.nx(); w = s.un()
            if o == '*': v = mul(v, w)
            else:
                k = list(w.items())
                if len(k) != 1 or any(k[0][0]): raise ValueError("non-constant divisor")
                v = {e: c / k[0][1] for e, c in v.items()}
        return v
    def un(s):
        if s.pk() == '-': s.nx(); return {e: -c for e, c in s.un().items()}
        if s.pk() == '+': s.nx(); return s.un()
        b = s.at()
        if s.pk() in ('^', '**'):
            s.nx(); n = s.nx()
            if not n.isdigit() or int(n) > 200: raise ValueError("bad exponent")
            b = pw(b, int(n), s.L)
        return b
    def at(s):
        k = s.nx()
        if k == '(':
            v = s.expr()
            if s.nx() != ')': raise ValueError("expected )")
            return v
        if k.isdigit(): return {(0,) * s.L: Fr(int(k))} if int(k) else {}
        if k in s.n: return var(s.n[k], s.L)
        raise ValueError("unknown token " + repr(k))
def sub(p, im, Lt):
    ca = {}; res = {}
    def P(i, e):
        if (i, e) not in ca: ca[(i, e)] = im[i] if e == 1 else mul(P(i, e - 1), im[i])
        return ca[(i, e)]
    for e, c in p.items():
        t = {(0,) * (Lt - 1) + (e[-1],): c}
        for i, k in enumerate(e[:-1]):
            if k: t = mul(t, P(i, k))
        res = add(res, t)
    return res
def rem(p, F, nx):
    if not F: return p
    m = max(e[:nx] for e in F); ld = [e for e in F if e[:nx] == m]
    if len(ld) != 1 or ld[0][-1]: raise ValueError("lead coefficient not rational")
    T = {e: -c / F[ld[0]] for e, c in F.items() if e[:nx] != m}; mem = {}
    def nf(k):
        if k not in mem:
            if any(a < b for a, b in zip(k[:nx], m)): mem[k] = {k: Fr(1)}
            else:
                o = {}
                for e, c in mul({tuple(a - b for a, b in zip(k[:nx], m)) + (k[-1],): Fr(1)}, T).items(): o = add(o, nf(e), c)
                mem[k] = o
        return mem[k]
    o = {}
    for k, c in p.items(): o = add(o, nf(k), c)
    return o
def ID(s):
    if not (s and s.isascii() and (s[0].isalpha() or s[0] == "_") and all(ch.isalnum() or ch == "_" for ch in s)): raise ValueError("bad name")
KEYS = ("mode", "field", "label", "F1", "F2", "vars1", "vars2")
def parse(text):
    d = {"phi": {}, "psi": {}}
    for ln in text.split("\n"):
        ln = ln.strip()
        if not ln or ln[0] == "#": continue
        k, _, v = ln.partition(" "); v = v.strip()
        if k in ("phi", "psi"):
            a, eq, b = v.partition("=")
            a = a.strip(); ID(a)
            if eq != "=" or a in d[k]: raise ValueError("bad %s line" % k)
            d[k][a] = b.strip()
        elif k in KEYS and k not in d: d[k] = v
        else: raise ValueError("bad key")
    return d
KRV = ["t", "x", "y", "z", "w"]; KRU = ["u1", "u2", "u3", "u4"]
KRF = "x + x^2*y + z^2 + t^3"
def run(text, mode):
    try:
        d = parse(text)
        if d.get("mode") != mode: raise ValueError("bad or wrong mode")
        setfield([]); f = d.get("field", "Q").split(None, 1); gen = None
        if f != ["Q"]:
            gen = f[0]; ID(gen)
            if len(f) != 2: raise ValueError("field")
            p = Ps(f[1], {gen: 0}, 1).v; n = max(e[0] for e in p)
            if n < 1: raise ValueError("minpoly degree")
            setfield([-p.get((j,), Fr(0)) / p[(n,)] for j in range(n)])
        if mode == "kr": v1, F1, v2, F2, lab = KRV, KRF, KRU, None, ""
        else:
            v1, F1, v2, F2 = d["vars1"].split(), d["F1"], d["vars2"].split(), d.get("F2")
            lab = d.get("label", "")
            if len(lab) > 60 or not all(ch.isascii() and (ch.isalnum() or ch in "_ .:-") for ch in lab): raise ValueError("bad label")
        for v in v1 + v2: ID(v)
        if len(set(v1)) != len(v1) or len(set(v2)) != len(v2) or gen in v1 + v2: raise ValueError("duplicate names")
        L1, L2, a1, a2 = len(v1) + 1, len(v2) + 1, len(v1), len(v2)
        n1 = {v: i for i, v in enumerate(v1)}; n2 = {v: i for i, v in enumerate(v2)}
        if gen: n1[gen] = L1 - 1; n2[gen] = L2 - 1
        P1 = Ps(F1, n1, L1).v
        P2 = {} if F2 in (None, "none") else Ps(F2, n2, L2).v
        ph, ps = d["phi"], d["psi"]
        if set(ph) != set(v2) or set(ps) != set(v1): raise ValueError("phi/psi keys")
        PH = [Ps(str(ph[v]), n1, L1).v for v in v2]
        PS = [Ps(str(ps[v]), n2, L2).v for v in v1]
        if P2 and rem(sub(P2, PH, L1), P1, a1): return False, "FAIL check 0: phi(F2) not in (F1)"
        if rem(sub(P1, PS, L2), P2, a2): return False, "FAIL check 1: psi(F1) not in (F2)"
        for i, c in enumerate(v2):
            if rem(add(sub(PH[i], PS, L2), var(i, L2), -1), P2, a2): return False, "FAIL check 2: psi(phi(%s)) != %s" % (c, c)
        for j, c in enumerate(v1):
            if rem(add(sub(PS[j], PH, L1), var(j, L1), -1), P1, a1): return False, "FAIL check 3: phi(psi(%s)) != %s" % (c, c)
        return True, lab
    except Exception as e:
        return False, "REJECTED: %s %s" % (type(e).__name__, str(e)[:80])
def _out(s): print(str(s).replace("\n", " "))
def check_kr(text):
    ok, m = run(text, "kr")
    if not ok: _out(m); return False
    print("WITNESS VALID: koras-russell-cylinder"); return True
def check_general(text):
    ok, m = run(text, "general")
    if not ok: _out(m); return False
    _out("CYLINDER ISOMORPHISM VALID: " + m); return True
def check(text):
    try: md = parse(text).get("mode")
    except Exception: md = None
    return check_kr(text) if md == "kr" else check_general(text)
def main():
    try: ds = dict(DATA)
    except NameError: ds = {}
    ok = True
    if not ds: _out("kr_check: no witness supplied (the runner supplies DATA)")
    for k, v in ds.items():
        _out("== witness " + str(k)[:40]); ok = check(v) and ok
try: SELFTEST
except NameError: main()

"""Resumable local build of the repo's Coord and Cert modules (time-boxed; rerun to continue).
Same environment and import handling as tools/build_local.sh; skips modules whose olean is already built.
Usage: python3 -I tools/build_certs.py BUDGET_SECONDS   (paths for /opt/mathlib and /opt/lean435 as in build_local.sh)"""
import json, os, re, resource, subprocess, sys, time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ML = '/opt/mathlib/.lake'
LOCAL = REPO + '/.lake-local'
PKGS = ['Cli', 'batteries', 'Qq', 'aesop', 'proofwidgets', 'importGraph', 'LeanSearchClient', 'plausible']
LEAN_PATH = ':'.join([f'{ML}/packages/{p}/.lake/build/lib/lean' for p in PKGS] +
                     [f'{ML}/build/lib/lean', '/opt/lean435/lib/lean', f'{LOCAL}/lib'])
TARGETED = {  # modules posted with `import Mathlib`: the narrow imports used for the local build
    'KorasRussell.Coord.KorasIdentities': ['Mathlib.Algebra.Field.Basic', 'Mathlib.Tactic.Ring', 'Mathlib.Tactic.FieldSimp',
                                           'Mathlib.Tactic.LinearCombination', 'Mathlib.Tactic.Linarith'],
    'KorasRussell.Coord.CertExample': ['Mathlib.Analysis.Complex.Polynomial.Basic', 'Mathlib.Algebra.MvPolynomial.PDeriv',
                                       'Mathlib.Tactic.Ring', 'Mathlib.Tactic.NormNum', 'Mathlib.Tactic.LinearCombination'],
}
RESULTS = LOCAL + '/cert_results.tsv'


def olean_exists(mod):
    return os.path.exists(f'{ML}/build/lib/lean/' + mod.replace('.', '/') + '.olean') or \
        os.path.exists('/opt/lean435/lib/lean/' + mod.replace('.', '/') + '.olean')


def main(budget):
    files = json.load(open(REPO + '/manifest.json'))['files']
    order = [f for f in files if f['module'].split('.')[1] in ('Coord', 'Cert')]
    t0 = time.time()
    os.makedirs(LOCAL + '/logs', exist_ok=True)
    done = 0
    for f in order:
        mod = f['module']
        rel = mod.replace('.', '/')
        src, out = f'{LOCAL}/src/{rel}.lean', f'{LOCAL}/lib/{rel}.olean'
        if os.path.exists(out) and os.path.getmtime(out) >= os.path.getmtime(REPO + '/' + f['path']):
            continue
        if time.time() - t0 > budget:
            print('budget reached; rerun to continue'); break
        os.makedirs(os.path.dirname(src), exist_ok=True); os.makedirs(os.path.dirname(out), exist_ok=True)
        code = open(REPO + '/' + f['path'], encoding='utf-8').read()
        if re.search(r'^import Mathlib\s*$', code, re.M):
            if mod not in TARGETED:
                print(mod, 'SKIP import Mathlib'); continue
            code = re.sub(r'^import Mathlib\s*$', '\n'.join('import ' + i for i in TARGETED[mod]), code, count=1, flags=re.M)
        open(src, 'w', encoding='utf-8').write(code)
        missing = [i for i in re.findall(r'^import (\S+)', code, re.M)
                   if not (i.startswith('KorasRussell.') and os.path.exists(f'{LOCAL}/lib/' + i.replace('.', '/') + '.olean'))
                   and not (not i.startswith('KorasRussell.') and olean_exists(i))]
        if missing:
            print(mod, 'SKIP missing', missing); continue
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        s = time.time()
        with open(f'{LOCAL}/logs/{mod}.txt', 'w') as log:
            rc = subprocess.call(['flock', LOCAL + '/lean.lock', '/opt/lean435/bin/lean', f'--root={LOCAL}/src',
                                  '-o', out, src], stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                 env=dict(os.environ, LEAN_PATH=LEAN_PATH))
        secs = time.time() - s
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        errs = sum(1 for l in open(f'{LOCAL}/logs/{mod}.txt', errors='replace') if ': error' in l)
        if rc != 0 and os.path.exists(out):
            os.remove(out)
        line = f'{mod}\t{"ok" if rc == 0 else "fail"}\trc={rc}\terrors={errs}\tsecs={secs:.1f}\tpeak_kb_max_so_far={peak}'
        print(line); open(RESULTS, 'a').write(line + '\n'); done += 1
    left = sum(1 for f in order if not os.path.exists(f'{LOCAL}/lib/' + f['module'].replace('.', '/') + '.olean'))
    print(f'compiled this run: {done}; modules without an olean: {left} of {len(order)}')


if __name__ == '__main__':
    main(float(sys.argv[1]))

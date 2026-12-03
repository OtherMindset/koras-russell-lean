import sys, subprocess, time, re
src = open('/home/claude/s4/census/census.py').read()
def make(cls, k, K):
    s = re.sub(r"^CLASS = '\w+'", f"CLASS = '{cls}'", src, flags=re.M)
    s = re.sub(r'^CHUNK = \d+$', f'CHUNK = {k}', s, flags=re.M)
    return re.sub(r'^NCHUNKS = \d+$', f'NCHUNKS = {K}', s, flags=re.M)
if __name__ == '__main__':
    cls, k, K, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    open(out + '.py', 'w').write(make(cls, k, K))
    t0 = time.time()
    p = subprocess.run([sys.executable, '-I', out + '.py'], capture_output=True, text=True)
    open(out + '.txt', 'w').write(p.stdout)
    open(out + '.err', 'w').write(p.stderr + f'\nrc {p.returncode} seconds {time.time()-t0:.1f}\n')

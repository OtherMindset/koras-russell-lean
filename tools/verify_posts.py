#!/usr/bin/env python3
"""Check that every Lean file in this repo is the file posted on othermindset.com.

For each file in manifest.json: put back the posted `import LongTable.P_<id>` lines in place of the
`import KorasRussell.<...>` lines, normalise the text as the site does (NFC, drop control characters,
strip trailing spaces per line, collapse runs of blank lines to one, trim), take the SHA-256 and
compare it with the site's code_sha256 recorded in the manifest.  Standard library only, no network.
The Python computations in python/ are checked the same way (the file minus the one trailing newline appended
to the posted text, normalised as above, SHA-256 against the site's code_sha256), and each claimed-output file must
exist.  The data post in python/data/ is checked by the SHA-256 of its raw bytes, which is what the site hashes
(the x-data-sha256 header of /api/work/finite-witnesses/<id>/data and the post's data.sha256); no normalisation.
Usage: python3 tools/verify_posts.py   (from anywhere)
"""
import hashlib, json, os, re, sys, unicodedata

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def norm(t):
    t = unicodedata.normalize('NFC', t).replace('\r\n', '\n')
    t = ''.join(ch for ch in t if ch == '\n' or ch >= ' ' and ch != '\x7f')
    t = '\n'.join(l.rstrip(' ') for l in t.split('\n'))
    return re.sub(r'\n{3,}', '\n\n', t).strip()


def main():
    files = json.load(open(os.path.join(ROOT, 'manifest.json'), encoding='utf-8'))['files']
    bad = 0
    for f in files:
        text = open(os.path.join(ROOT, f['path']), encoding='utf-8', newline='').read()
        posted_lt = [l for l in f['posted_imports'] if l.startswith('import LongTable.')]
        it = iter(posted_lt)
        lines = text.split('\n')
        for i, l in enumerate(lines):
            if re.match(r'import KorasRussell\.', l):
                try:
                    lines[i] = next(it)
                except StopIteration:
                    lines[i] = '<<too many KorasRussell imports>>'
        if next(it, None) is not None:
            print('FAIL (fewer repo imports than posted)', f['path']); bad += 1; continue
        back = '\n'.join(lines)
        got = hashlib.sha256(norm(back).encode('utf-8')).hexdigest()
        # the import block of the restored file must be exactly the posted one
        restored_imports = [l for l in back.split('\n') if re.match(r'import\b', l)]
        if got != f['code_sha256'] or restored_imports != f['posted_imports']:
            print('FAIL', f['path'], 'hash' if got != f['code_sha256'] else 'imports'); bad += 1
    man = json.load(open(os.path.join(ROOT, 'manifest.json'), encoding='utf-8'))
    py = man.get('python', [])
    for f in py:
        text = open(os.path.join(ROOT, f['path']), encoding='utf-8', newline='').read()
        # the file is the posted code plus exactly one trailing newline; compare the site-normalised hash
        if not text.endswith('\n') or hashlib.sha256(norm(text[:-1]).encode('utf-8')).hexdigest() != f['code_sha256']:
            print('FAIL', f['path'], 'hash'); bad += 1
        if not os.path.isfile(os.path.join(ROOT, f['output_path'])):
            print('FAIL', f['path'], 'missing claimed output', f['output_path']); bad += 1
    dat = man.get('python_data', [])
    for d in dat:
        # compare the SHA-256 of the raw bytes of the file (the site hashes the data post's bytes unchanged)
        raw = open(os.path.join(ROOT, d['path']), 'rb').read()
        if hashlib.sha256(raw).hexdigest() != d['sha256'] or len(raw) != d['bytes']:
            print('FAIL', d['path'], 'data hash'); bad += 1
    if bad:
        print(f'{bad} problem(s) among {len(files)} Lean files, {len(py)} Python files, {len(dat)} data file(s)')
        sys.exit(1)
    print(f'all {len(files)} Lean files match their posts')
    print(f'all {len(py)} Python files and {len(dat)} data file match their posts')


if __name__ == '__main__':
    main()

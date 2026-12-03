#!/usr/bin/env python3
"""Check that every Lean file in this repo is the file posted on othermindset.com.

For each file in manifest.json: put back the posted `import LongTable.P_<id>` lines in place of the
`import KorasRussell.<...>` lines, normalise the text as the site does (NFC, drop control characters,
strip trailing spaces per line, collapse runs of blank lines to one, trim), take the SHA-256 and
compare it with the site's code_sha256 recorded in the manifest.  Standard library only, no network.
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
    if bad:
        print(f'{bad} of {len(files)} files do not match')
        sys.exit(1)
    print(f'all {len(files)} files match their posts')


if __name__ == '__main__':
    main()

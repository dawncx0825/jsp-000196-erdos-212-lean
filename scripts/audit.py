"""Verify OAI provenance, dependency closure and statement consistency from the project root.

Optionally pass a local openai/math checkout containing the pinned commit.
"""
import hashlib, json, re, subprocess, sys
from pathlib import Path

def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

sources = json.loads(Path('scripts/sources.json').read_text())
blobs = sources['git_blobs']
assert sources['commit'] == '0a7d702ba75db81ba09de7600adeefcd637588c1'
if len(sys.argv) > 1:
    tree = subprocess.check_output(['git','-C',sys.argv[1],'ls-tree','-r',
                                    sources['commit'],'--','lean/OAI'], text=True)
    objects = {line.split('\t')[1]: line.split()[2] for line in tree.splitlines()}
    for name, pair in blobs.items():
        assert pair['source'] == objects['lean/' + name], name
assert len(blobs) == 1270
assert set(blobs) == {f.as_posix() for f in Path('OAI').glob('**/*.lean')}
for name, pair in blobs.items():
    assert pair['candidate'] == git_blob(Path(name)), name
edited = [name for name, pair in blobs.items() if pair['source'] != pair['candidate']]
deps = {}
seen, work = set(), ['Answer']
files = [f for f in Path('.').rglob('*.lean') if not {'.lake','.git'}.intersection(f.parts)]
for f in files:
    text = f.read_text()
    assert not f.is_symlink()
    assert re.search(r'^module\s*$', text, re.M), f
    assert len(text.splitlines()) <= 10000, f
    name = '.'.join(f.with_suffix('').parts)
    deps[name] = set(re.findall(r'^(?:(?:public|meta|private) )*import (?:all )?([^\s]+)',text,re.M))
while work:
    name = work.pop()
    if name in seen:
        continue
    seen.add(name)
    for d in deps[name]:
        if d.startswith(('JSP196.', 'OAI.')) or d in deps:
            work.append(d)
assert 'Question' not in seen
expected = set(Path('scripts/openai_modules.txt').read_text().splitlines())
assert expected == {n for n in seen if n.startswith('OAI.')}
assert len(expected) == len(blobs)
assert sum(n.startswith('JSP196.') for n in seen) == 15
assert deps['Question'] == {'Mathlib.Analysis.Complex.Basic'}
q = Path('Question.lean').read_text()
a = Path('Answer.lean').read_text()
assert q.split('namespace StatementReview')[1].replace('by sorry', 'JSP196.erdos_212_neg').strip() == a.split('namespace StatementReview')[1].split('#print')[0].strip()
assert len(q.encode()) <= 102400 and len(q.splitlines()) <= 1000
assert json.loads(Path('comparator.json').read_text()) == {
    'challenge_module':'Question', 'solution_module':'Answer',
    'theorem_names':['StatementReview.solve212'], 'definition_names':[],
    'permitted_axioms':['propext','Quot.sound','Classical.choice']}
print(f'{len(files)} Lean files, {len(seen)} reached from Answer, '
      f'{len(expected)} OpenAI modules, {len(edited)} compatibility edits.')
print('Challenge and Solution have the same statement. Answer is independent of Question.')

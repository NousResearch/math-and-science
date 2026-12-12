"""Print the local Lean modules reachable from the F I theorem before and after the proposed import edit."""
from pathlib import Path
import argparse
import hashlib
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('project', type=Path)
args = parser.parse_args()
modules = {'.'.join(p.relative_to(args.project/'src').with_suffix('').parts):p.read_bytes() for p in (args.project/'src').rglob('*.lean')}
name = 'Lemmas.LowestWeight'
old = b'import Lemmas.SplitFull\n'
new = b'import Lemmas.SplitDefs\n'
assert modules[name].startswith(old) or modules[name].startswith(new)

def dependencies(first_import):
    sources = dict(modules)
    sources[name] = first_import + sources[name].split(b'\n',1)[1]
    deps = {k:set(re.findall(r'^import\s+(\S+)',v.decode(),re.M)) & sources.keys() for k,v in sources.items()}
    seen = set()
    todo = ['Main']
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        todo.extend(deps[m]-seen)
    changed = {name}
    while True:
        n = changed | {m for m in seen if deps[m]&changed}
        if n == changed:
            break
        changed = n
    return seen, changed, sum(len(sources[m].splitlines()) for m in seen), hashlib.sha256(sources[name]).hexdigest()

before, _, lines_before, hash_before = dependencies(old)
after, rebuild, lines_after, hash_after = dependencies(new)
assert len(before)==241 and len(after)==153 and len(rebuild)==6 and after <= before
print(json.dumps(dict(original_modules=len(before),candidate_modules=len(after),original_source_lines=lines_before,candidate_source_lines=lines_after,original_file_sha256=hash_before,candidate_file_sha256=hash_after,recompiled=sorted(rebuild),excluded_from_main=sorted(before-after)),indent=2))

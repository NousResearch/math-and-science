"""Check the exact F I theorem names in a Lean 4.35 export provided on stdin."""
import argparse
import hashlib
import json
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('expected_sha256')
args = parser.parse_args()
prefix = 'F4Sp3Sp1InstantonComplex.'
targets = {prefix+'main_theorem', prefix+'FourSyz.part1', '_private.Lemmas.RelQuarticCover.0.'+prefix+'RelQ.val_enrich'}
names = {0: ''}
observations = {name:{'interned':False,'theorem':False} for name in sorted(targets)}
digest = hashlib.sha256()
for line in sys.stdin.buffer:
    digest.update(line)
    if line.startswith(b'{"in":'):
        record = json.loads(line)
        if 'str' in record:
            part = record['str']
            suffix = part['str']
        else:
            part = record['num']
            suffix = str(part['i'])
        parent = names[part['pre']]
        name = parent + '.' + suffix if parent else suffix
        names[record['in']] = name
        if name in targets:
            observations[name]['interned'] = True
    elif line.startswith(b'{"thm":'):
        thm = json.loads(line)['thm']
        name = names[thm['name']]
        if name in targets:
            observations[name].update(theorem=True,type_expr=thm['type'],proof_expr=thm['value'])
if digest.hexdigest() != args.expected_sha256:
    sys.exit('Export SHA-256 did not match')
print(json.dumps({'sha256':digest.hexdigest(),'theorems':observations},indent=2))

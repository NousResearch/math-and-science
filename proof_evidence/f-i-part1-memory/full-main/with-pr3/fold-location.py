"""Find the quartic helper's install and single-worker check positions for the two full F I exports."""
from pathlib import Path
import contextlib,hashlib,json,subprocess,tarfile
base=Path(__file__).resolve().parent
primitives=set('Nat.pred Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Nat.div Nat.mod'.split())
needle='_private.Lemmas.RelQuarticCover.0.F4Sp3Sp1InstantonComplex.RelQ.val_enrich'
def inspect(src,expected):
    names=[(0,'')]; h=hashlib.sha256(); fold=0;pending=0;target=None
    def name(i):
        bits=[]
        while i:
            i,k=names[i];bits.append(str(k))
        return '.'.join(reversed(bits))
    for line in src:
        h.update(line);tag=line.partition(b'":')[0][2:].decode()
        if tag=='in':
            d=json.loads(line);i=d['in'];key='str' if 'str' in d else 'num';a=d[key]
            if i!=len(names):raise SystemExit('Out-of-order name record')
            names.append((a['pre'],a['str' if key=='str' else 'i']))
        elif tag in {'def','thm','opaque','axiom','quot','inductive'}:
            if tag in {'def','thm','opaque'}:
                r=json.loads(line)[tag];s=name(r['name'])
                if tag!='def' or s not in primitives:
                    pending+=1
                    if s==needle:
                        if target:raise SystemExit('Duplicate target')
                        target={'symbol':s,'zero_based_install_fold':fold,'one_based_phase_b':pending,'type_expr_index':r['type'],'value_expr_index':r['value']}
            fold+=1
    if not target or h.hexdigest()!=expected:raise SystemExit('Missing target or incorrect export')
    return {'raw_sha256':h.hexdigest(),'fold_records':fold,'pending_phase_b':pending,'target':target}
def run():
    d={}
    with subprocess.Popen(['zstd','-qdc',str(base/'full-part1-comparison-inputs.tar.zst')],stdout=subprocess.PIPE) as cp:
        with tarfile.open(fileobj=cp.stdout,mode='r|') as tar:
            for member in tar:
                if member.name=='part1-main/solution.ndjson':
                    with tar.extractfile(member) as raw:
                        d['part1']=inspect(raw,'2071a2cafde9a399500df642e6d7e3e431fc26f14223122c25c39b206ec1b84f')
        while cp.stdout.read(1<<20):pass
        if cp.wait():raise SystemExit('Archive decoding failed')
    with subprocess.Popen(['zstd','-qdc',str(base/'combined-full-solution.ndjson.zst')],stdout=subprocess.PIPE) as cp:
        d['combined']=inspect(cp.stdout,'4c8445c46d5fe08c7befd540ab5f8df3b2abdacac17e87f747660d9f6d41a4cd')
        if cp.wait():raise SystemExit('Archive decoding failed')
    prior=d['part1']
    if prior['fold_records']!=67014 or prior['pending_phase_b']!=65920 or prior['target']['zero_based_install_fold']!=64616:
        raise SystemExit('Recovered convention does not reproduce natural original diagnostic')
    (base/'val-enrich-folds.json').write_text(json.dumps(d,indent=2)+'\n');print(d)
if __name__=='__main__':run()

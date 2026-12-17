import os,sys,hashlib,re,json,subprocess as sp,tempfile,concurrent.futures as cf
from pathlib import Path

def digest(b):return hashlib.sha256(b).hexdigest()
def require(t,msg):
 if not t:raise ValueError(msg)
def declarations(s):
 ns=[];q={}
 for i,l in enumerate(s.splitlines(),1):
  if l.startswith('namespace '):ns.append(l.split()[1])
  if l.startswith('end ') and ns and ns[-1]==l.split()[1]:ns.pop()
  m=re.match(r'^(?:theorem|lemma) ([^ (:{]+)',l)
  if m:q['.'.join(ns+[m[1]])]=i
 return q

def verify_index(M):
 sources=M['sources']; require(set(sources)==set(['NousLib.BipartitePartialTranspose','NousLib.BipartitePinchingRepair','Gap','SharpGap','Rectangles','Squares','TwoQubit','Comparison']),'module coverage')
 require(len(M['table'])==17 and len(M['results'])==11,'missing table row or result')
 for module,f in sources.items():
  s=f['source_utf8_lf']; require(digest(s.encode())==f['sha256'],module+' distributed hash'); require(f['path']==module.replace('.','/')+'.lean','path'); require(re.findall(r'^import (.+)$',s,re.M)==[f['import']],'import count')
  lines=s.splitlines(keepends=True)
  for start,end,original in reversed(f['restore_original_lines']):lines[start:end]=original
  old=''.join(lines);orig=f['original']; require(digest(old.encode())==orig['sha256_lf'] and digest(old.replace('\n','\r\n').encode())==orig['sha256_raw_crlf'],module+' original hashes')
  require(declarations(s)==f['lines'] and declarations(old)==orig['lines'],module+' source locations');require(set(f['axioms'])==set(f['lines'])==set(orig['lines']),module+' query list')
  for ax in f['axioms'].values():require(set(ax)<={'Classical.choice','propext','Quot.sound'},module+' invalid axioms')
 for item in M['results']+M['table']+M['supplement']+[M['dimension_lattice']]:
  require(len(item['evidence'])>0,'empty evidence')
  for e in item['evidence']:
   f=sources[e['module']];require(e['sha256']==f['sha256'] and e['original_sha256']==f['original']['sha256_lf'],'incorrect evidence anchor')
   for decl,line,old in e['locations']:require(f['lines'][decl]==line and f['original']['lines'][decl]==old,'declaration location')
  if 'declaration' in item:require(item['evidence'][0]['locations'][0][0].split('.')[-1]==item['declaration'] and item['evidence'][0]['module']==item['file_stem'],'table mismatch')
 require(digest(json.dumps(M['table'],sort_keys=True,ensure_ascii=False).encode())==M['table_sha256'],'table order or content')
 for part in ('replay','exact_checks'):require(digest(M[part]['python'].encode())==M[part]['sha256'],part+' hash')

def check_lean(M,tmp):
 version=sp.check_output(['lean','--version']).decode();require('version 4.36.0,' in version and M['toolchain']['lean_commit'] in version,'Lean version');print(version.strip(),flush=True)
 paths=[Path(t).resolve() for t in os.environ['LEAN_PATH'].split(os.pathsep) if t and '.lake/packages' in Path(t).as_posix()]; candidates=[p for p in paths if (p/'Mathlib.olean').is_file()];require(len(candidates)==1,'use lake env in a project depending on Mathlib')
 mathlib=candidates[0].parents[3];commit=sp.check_output(['git','-C',str(mathlib),'rev-parse','HEAD']).decode().strip();require(commit==M['toolchain']['mathlib_commit'],'Mathlib pin');print('Mathlib',commit,flush=True)
 require(not any((p/'NousLib').exists() for p in paths),'unexpected prebuilt library');env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[tmp]+paths)))
 def lean(args,inp=''):
  r=sp.run(['lean','-j4','-DwarningAsError=true']+args,input=inp.encode(),stdout=sp.PIPE,stderr=sp.STDOUT,cwd=tmp,env=env);out=r.stdout.decode();require(r.returncode==0 and not re.search(r'warning:|error:|sorryAx|Lean.ofReduceBool|Lean.trustCompiler',out),out[:2500]);return out
 def run(mod):
  f=M['sources'][mod];p=Path(f['path']);g=tmp/p;g.parent.mkdir(parents=True,exist_ok=True);g.write_bytes(f['source_utf8_lf'].encode());s=g.read_bytes();require(digest(s)==f['sha256'],'extracted file');queries='\n'+''.join('#print axioms '+k+'\n' for k in f['lines'])
  if mod.startswith('NousLib.'):
   lean(['-o',str(p.with_suffix('.olean')),str(p)]);text=lean(['--stdin'],'import '+mod+'\n'+queries)
  else:text=lean(['--stdin'],s.decode()+queries)
  matches=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text);ax={k:sorted(a.strip() for a in vals.split(',') if a.strip()) for k,vals in matches};require(len(matches)==len(ax) and ax==f['axioms'],mod+' axiom mismatch');print(mod,len(ax),'checked',flush=True)
 for mod in ['NousLib.BipartitePartialTranspose','NousLib.BipartitePinchingRepair']:run(mod)
 with cf.ThreadPoolExecutor(max_workers=2) as pool:list(pool.map(run,['Squares','Rectangles','TwoQubit','Comparison','Gap','SharpGap']))
 print(sum(len(f['lines']) for f in M['sources'].values()),'module-qualified queries passed')

if __name__=='__main__':
 path=Path(sys.argv[1]).resolve();M=json.loads(path.read_bytes());verify_index(M)
 for name,sha in M['editions_sha256'].items():require(digest((path.parent/name).read_bytes())==sha,name+' hash')
 print('Source, theorem, table and edition hashes match.',flush=True)
 if '--index-only' not in sys.argv:
  with tempfile.TemporaryDirectory(dir=path.parent) as td:check_lean(M,Path(td))

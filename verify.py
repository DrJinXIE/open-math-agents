"""Replay the proof with Lean 4.34.1 and the pinned Mathlib already on LEAN_PATH.

From the extracted directory: lake env python3 verify.py --jobs 3
The only missing dependency, Lemmata, is fetched at a fixed revision or
can be supplied as a directory containing the patched Lemmata/ tree.
"""
import argparse, concurrent.futures, graphlib, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs',type=int,default=3)
parser.add_argument('--lemmata',type=Path,help='Directory containing the patched Lemmata subdirectory')
parser.add_argument('--list',action='store_true',help='Check dependency graph and bundled file hashes only')
parser.add_argument('--replay',action='store_true',help='Run leanchecker on four key modules after compilation')
args=parser.parse_args()
meta=json.loads((root/'modules.json').read_text('utf8'))
g={k:set(v['requires']) for k,v in meta.items()}
order=list(graphlib.TopologicalSorter(g).static_order())
assert set(order)==set(meta)
build=root/'work'/'proof'
logs=root/'work'/'logs'
distributed=root/'src'
sources=root/'work'/'inputs'
notice=b'-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.\n'
digest=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
def path(k):return Path(k.replace('.','/')+'.lean')
def islem(k):return k.startswith('Lemmata.')
for k in order:
    if not islem(k):
        raw=(distributed/path(k)).read_bytes()
        checked=raw.removeprefix(notice)
        if hashlib.sha256(checked).hexdigest()!=meta[k]['sha256']:
            sys.exit('Unexpected source hash: '+k)
        if not args.list:
            f=sources/path(k)
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(checked)
print('Verified local source hashes. Total modules:',len(meta),flush=True)
if args.list:sys.exit(0)
lean=shutil.which('lean')
if not lean:sys.exit('Lean was not found. Run under lake env.')
version=subprocess.check_output([lean,'--version'],text=True)
if 'version 4.34.1,' not in version:sys.exit('Expected Lean 4.34.1, got '+version)
print(version.strip(),flush=True)
build.mkdir(parents=True,exist_ok=True)
logs.mkdir(parents=True,exist_ok=True)
if args.lemmata:
    lem=args.lemmata.resolve()
else:
    repo=root/'work'/'lemmata'
    lem=repo/'lean'
    rev='a2dd430f283febd755a6ee6932d0b0fdabfb330c'
    def git(*args):subprocess.run(['git','-c','core.autocrlf=false',*args],cwd=repo,check=True)
    if not repo.exists():
        repo.mkdir()
        git('init','-q')
        git('fetch','--depth=1','https://github.com/ZIB-IOL/lemmata.git',rev)
        git('checkout',rev,'--','lean')
        git('apply',str(root/'lemmata.patch'))
for k in order:
    if islem(k):
        if digest(lem/path(k))!=meta[k]['sha256']:
            sys.exit('Unexpected Lemmata source hash: '+k)
en=dict(os.environ)
en['LEAN_PATH']=str(build)+os.pathsep+os.environ.get('LEAN_PATH','')
# LEAN_PATH entries coming from Lake may be relative; keep the current directory fixed.
def task(m):
    base=lem if islem(m) else sources
    dst=build/path(m).with_suffix('.olean')
    dst.parent.mkdir(parents=True,exist_ok=True)
    log=logs/(m+'.txt')
    flags=[] if islem(m) else ['-DautoImplicit=false']
    local=m in ('MatrixLinked','AllLinked')
    if local:flags+=['-DrelaxedAutoImplicit=false']
    cmd=[lean,'-j','2','--tstack=131072' if local else '--tstack=65536',*flags,'-R',str(base),'-o',str(dst),str(base/path(m))]
    with log.open('wb') as f:
        p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=en)
    s=log.read_text('utf8',errors='replace')
    if p.returncode or "declaration uses 'sorry'" in s or 'sorryAx' in s:
        raise RuntimeError(m+' failed, see '+str(log)+'\n'+s[:1400])
    if local:
        print(s,flush=True)
        names=meta[m]['checked']
        for name in names:
            line="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in s:raise RuntimeError('Unexpected axiom list for '+name)
    return m
sort=graphlib.TopologicalSorter(g)
sort.prepare()
done=0
with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,args.jobs)) as pool:
    pending=set()
    while sort.is_active():
        pending.update(pool.submit(task,m) for m in sort.get_ready())
        result,pending=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in result:
            m=f.result()
            sort.done(m)
            done+=1
            if done%25==0:print(done,'/',len(g),m,flush=True)
print('Completed all Lean checks.',flush=True)
if args.replay:
    for m in ('OAI.LinearAlgebra.MatrixExponent.UpperBound',
              'OAI.LinearAlgebra.SpectralBooks.EveryField','MatrixLinked','AllLinked'):
        subprocess.run(['leanchecker','-v',m],env=en,check=True)

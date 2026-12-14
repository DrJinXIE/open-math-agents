"""Check the negation against the upstream declaration itself after verify.py."""
from pathlib import Path
import hashlib, os, subprocess, sys, shutil

root = Path(__file__).resolve().parent
os.chdir(root)
dest = root / 'work' / 'comparison'
dest.mkdir(parents=True, exist_ok=True)
en = os.environ.copy()
lean = shutil.which('lean')
if not lean or 'version 4.34.1,' not in subprocess.check_output([lean, '--version'], text=True):
    sys.exit('Use lake env python3 verify_target.py with Lean 4.34.1')
en['LEAN_PATH'] = os.pathsep.join([str(dest), str(root/'work'/'proof'), en.get('LEAN_PATH', '')])
def checked(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        sys.exit(f'Unexpected source hash for {path.name}')
    return data.decode('utf-8')

upstream = checked(root/'audit'/'upstream.txt', 'e05e17218abd6daf31de6065e13c0f4af82a01d54761199422140787bbb16731')
body = checked(root/'src'/'MatrixLinked.lean', '4c757add96c405f5414cc12689ebddbbbad47d58278d82baecd13fd657336483')
end = checked(root/'src'/'AllLinked.lean', '52764df81471cff965e36ab5d99e59d43ef7719bc9718892ee0988795fc0b5a1')
# Import the official types and definitions in place of the local copies.
# Upstream's placeholder for main occurs only in the unmodified statement file.
hdr = 'namespace OMA.S_mo_444412\n'
original_defs, question = upstream.split(hdr, 1)[1].split('theorem main : ', 1)
proposition = question.split(' := by\n  sorry', 1)[0]
block = hdr + original_defs + 'def weakStatement : Prop := ' + proposition + '\n\nend OMA.S_mo_444412'
if body.count(block) != 1:
    sys.exit('The local declarations or proposition differ from the upstream statement')
head = body.split('/- ---------- OMAStatements.S_mo_444412 ---------- -/')[0]
tail = body.split(block)[1]
assert tail.startswith('\nend\n')
modified = 'import OMAStatements.S_mo_444412\n' + head + hdr + 'def weakStatement : Prop := ' + proposition + '\nend OMA.S_mo_444412' + tail[4:]
print('The three definitions and proposition match the upstream source.', flush=True)
sources = {'OMAStatements.S_mo_444412': upstream, 'MatrixLinked': modified, 'AllLinked': end,
           'Target': (root/'Target.lean').read_text(encoding='utf-8')}
for name, contents in sources.items():
    infile = Path(name.replace('.', '/')+'.lean')
    (dest/infile).parent.mkdir(parents=True, exist_ok=True)
    (dest/infile).write_bytes(contents.encode('utf-8'))
    command = [lean, '-j', '3', '--tstack=131072', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
               '-o', str(infile.with_suffix('.olean')), str(infile)]
    print('Checking', name, flush=True)
    proc = subprocess.run(command, cwd=dest, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=en, text=True)
    out = proc.stdout
    (dest/(name+'.log')).write_text(out, encoding='utf-8')
    if proc.returncode:
        print(out[:3000]); sys.exit(proc.returncode)
    if name != 'OMAStatements.S_mo_444412' and ("declaration uses 'sorry'" in out or 'sorryAx' in out):
        sys.exit('Unexpected placeholder in ' + name)
    if name == 'Target':
        print(out.strip(), flush=True)
        for thm in ('OMA.disproof', 'Geo.arbitrarily_close'):
            if "'"+thm+"' depends on axioms: [propext, Classical.choice, Quot.sound]" not in out:
                sys.exit('Unexpected axiom report for '+thm)
for name in ('MatrixLinked', 'AllLinked', 'Target'):
    print('Replaying', name, flush=True)
    subprocess.run(['leanchecker','-v',name],cwd=dest,env=en,check=True)
print('Target comparison and kernel replay passed.', flush=True)

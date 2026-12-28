#!/usr/bin/env python3
"""Serial replay for the combined proof. See ../REPLAY.md."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

base = Path(__file__).resolve().parent
tool = (base/'lean-toolchain').read_text().strip()
out = base/'.out'
reg = base/'.reg'
noise_commit = 'fc1d8cf31119dade6875449fc20848c3ebf56053'
center_commit = 'c32ec60ea26d19b53437c354c1252acc3ceaa76b'
pins = {
    'weight': {'Half': '1f3e69609aad7d1f42cd328df912bed6da428bfb',
               'build.py': 'eaa57732a3b9ec72c405982cce3c257b225d6b1f',
               'lake-manifest.json': 'dd84d8c3f942c39ac513ee58fd4eab92232450fb'},
    'noise': {'Half': '54a93fd748f8bc81905b72de4284a278e9af673f',
              'Noise': 'f862c614058a39611c00f0ddecedb3b6f0b00c92',
              'lake-manifest.json': '9214cc1332f7b402fd51c74473e24b63ad5f8dbd'},
}
allowed = {'propext','Quot.sound','Classical.choice'}
targets = (base/'JointTargets.txt').read_text()
names = ['Joint.'+n for n in re.findall(r'^axiom (\w+) :',targets,re.M)]
extra = ['HalfspaceGap.'+n for n in ('gap','stability','near_zero','remaining')]
extra += ['Gap.'+n for n in ('room_value','gap_value','stability_value','interval_value',
    'origin_room','tree_room','scaled_mean','rounding_room','tree_value')]

def require(condition, msg):
    if not condition:
        raise SystemExit(msg)

def git(folder, *args):
    return sp.check_output(['git', *args], cwd=folder, text=True).strip()

def check(folder, kind):
    require((folder/'lean-toolchain').read_text().strip()==tool, 'toolchain mismatch')
    rev = git(folder, 'rev-parse', 'HEAD')
    if kind == 'noise':
        require(rev==noise_commit, 'unexpected noise revision')
    if kind == 'weight':
        expected=(base/'WEIGHT_REVISION').read_text().strip()
        require(expected==rev,'unexpected weight revision')
    for path, oid in pins[kind].items():
        actual = git(folder, 'rev-parse', 'HEAD:./'+path)
        require(actual == oid, f'{kind}/{path} differs from reviewed source ({actual})')
    require(not git(folder, 'status', '--porcelain', '--untracked-files=all', '--',
                    'lean-toolchain', *pins[kind]), f'{kind} input has local changes')
    print(kind, rev, 'source pins matched')
    return json.loads((folder/'lake-manifest.json').read_text())['packages']

def statements():
    require(len(names)==len(set(names))==12, 'target list changed')
    require(re.findall(r'^import (.+)$',(base/'JointStatement.lean').read_text(),re.M)
            == ['Mathlib'], 'unexpected statement dependency')
    for path in [*base.glob('*.lean'), *base.glob('[A-Z]*/*.lean')]:
        s = re.sub(r'--.*', '', path.read_text())
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx)\b',s),f'check {path}')
    require(set(names) == {'Joint.'+n for n in re.findall(r'^theorem (\w+) :',
            (base/'JointCheck.lean').read_text(),re.M)}, 'different theorem lists')
    print('Twelve targets. The independent definitions import only Mathlib.')

def limits():
    free = shutil.disk_usage(base).free
    require(free >= int(os.environ.get('MIN_FREE_KIB',0))*1024, 'low disk space')

def paths():
    pkg = Path(os.environ['LEAN_PACKAGE_DIR']).resolve()
    require((pkg/'mathlib/.lake/build/lib/lean/Mathlib.olean').exists(),'mathlib cache missing')
    return sorted(pkg.glob('*/.lake/build/lib/lean'))

def compiler():
    home = Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))
    lean = home/'toolchains'/tool.replace('/', '--').replace(':', '---')/'bin/lean'
    require(lean.is_file(),'install '+tool+' with elan')
    return lean

def compile_one(name, libs, source=None):
    limits()
    dest = out/name
    dest.parent.mkdir(parents=True,exist_ok=True)
    obj = dest.with_suffix('.olean')
    require(not obj.exists(),f'refusing to overwrite {obj}')
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str,libs)))
    cwd = reg if name.startswith('Reg') else base
    opts = ['-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3'] if cwd==reg else []
    print('Checking',name,flush=True)
    limit = '8192' if name in {'Gap/Main','Gap/NearZero','Gap/Stability','Gap/Final','JointCheck'} else '4096'
    result = sp.run([compiler(),'-j1','-M',limit,'-DElab.async=false',*opts,'-o',obj,
                     name+'.lean' if source is None else '--stdin'],cwd=cwd,env=env,
                    input=source,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    dest.with_suffix('.log').write_text(result.stdout)
    print(result.stdout,end='')
    require(result.returncode==0 and obj.is_file(),f'compilation failed: {name}')
    reports = {k:set(v.split(', ')) for k,v in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",result.stdout)}
    for k in reports:
        require(reports[k]<=allowed,f'additional axiom reported for {k}')
    expected = {'Gap/Final':extra,'JointCheck':names}.get(name,[])
    require(set(expected)<=reports.keys(),f'missing reports: {set(expected)-reports.keys()}')

def build():
    require(not out.exists(),'start with no .out directory')
    two = Path(os.environ['TWO_OUT']).resolve()
    require((two/'Half/FullBlocks.olean').exists(),'weight proof missing')
    libs = paths()
    seen = set()
    def visit(m):
        if m in seen: return
        p = (reg if m.startswith('Reg') else base)/(m+'.lean')
        s = p.read_text()
        for dep in re.findall(r'^import ([\w.]+)\s*$',s,re.M):
            if dep.split('.')[0] not in ('Lean','Mathlib','Half'):
                visit(dep.replace('.','/'))
        use_weight = m.startswith('Gap/') or m=='JointCheck'
        compile_one(m,[out]+([two] if use_weight else [])+libs)
        seen.add(m)
    start = time.monotonic()
    visit('JointStatement')
    visit('RegNoise/AssembleCompact')
    visit('Third/Probability')
    visit('Every/Mass')
    visit('JointCheck')
    print(len(seen),'modules including',sum(m.startswith('Reg') for m in seen),
          'renamed modules in %.1f seconds'%(time.monotonic()-start),flush=True)
    print('All expected axiom reports passed.')
    # Comparison environments are compiled only after the proof has closed.
    old = 'verifiedNearZero : nearZero (2/π)'
    require(targets.count(old)==1,'unexpected control source')
    compile_one('Targets',[out,*libs],targets)
    compile_one('Altered',[out,*libs],targets.replace(old,old.replace('2/π','3/π')))
    print('Comparator inputs ready.')

def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('step',choices=['statements','prepare','prove'])
    for kind in ('weight','noise','center'):
        parser.add_argument('--'+kind,type=Path,help=kind+' repository lean directory')
    args=parser.parse_args()
    statements()
    if args.step=='prepare':
        require(args.weight and args.noise and args.center,'pass --weight, --noise, --center')
        require(check(args.weight,'weight')==check(args.noise,'noise'),'dependency mismatch')
        c=args.center
        require(git(c,'rev-parse','HEAD')==center_commit,'unexpected central revision')
        for f in ['Challenge.lean','Controls.lean','LICENSE','lean-toolchain',
                  *[str(p.relative_to(base)) for p in (base/'Third').glob('*.lean')]]:
            require((base/f).read_bytes()==sp.check_output(['git','show','HEAD:./'+f],cwd=c),
                    f'central source differs: {f}')
        print('center',center_commit,'source bytes matched')
        require(not reg.exists(),'use a fresh checkout without .reg')
        sp.run([sys.executable,base/'rename.py',args.noise.resolve()],check=True,cwd=base)
    if args.step=='prove': build()

if __name__=='__main__':
    run()

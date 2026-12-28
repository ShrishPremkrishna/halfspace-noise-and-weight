#!/usr/bin/env python3
"""rename.py SOURCE : copy the part of the first noise paper that the
compact and dominant-coordinate arguments need into .reg, with module roots Half, Noise -> RegHalf, RegNoise
and namespace Halfspace -> Regular, so that it can be imported beside the 2/pi proof.
Only import names and namespace identifiers change."""
import os,re,sys
src=sys.argv[1]; dst=os.path.join(os.path.dirname(os.path.abspath(__file__)),'.reg')
imp=re.compile(r'^import (Half|Noise)\.([\w.]+)[ \t]*$',re.M)
seen=set()
def visit(m):
    if m in seen: return
    seen.add(m)
    s=open(f'{src}/{m}.lean').read()
    for r,x in imp.findall(s): visit(f"{r}/{x.replace('.','/')}")
    s=imp.sub(r'import Reg\1.\2',s)
    s=re.sub(r'\bHalfspace\b','Regular',s)
    p=f'{dst}/Reg{m}.lean'; os.makedirs(os.path.dirname(p),exist_ok=True)
    if not os.path.exists(p) or open(p).read()!=s: open(p,'w').write(s)
visit('Noise/AssembleCompact')
visit('Noise/NearWalsh')
visit('Noise/EndLoss')
visit('Half/Szarek')
print(len(seen),'modules')

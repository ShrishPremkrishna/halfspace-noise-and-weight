"""Small exact checks on the constants in the paper. No proof depends on this file."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
if not __debug__:
    sys.exit("run with assertions")
subprocess.run([sys.executable, root/'lean/replay.py', 'statements'], check=True)

# Machin, alternating series. Bound 2/pi on both sides.
def atan(n):
    a = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(20))
    return a, a + Q(1, 41*n**41)
a,b = atan(5)
c,d = atan(239)
pi,Pi = 16*a-4*d,16*b-4*c
assert Q('3.14159265358979323') < pi < Pi < Q('3.14159265358979324')
K = 2/pi
assert Q('.797')**2 < 2/Pi < K < Q('.798')**2
# Sections 2 and 3
assert (1+Q(1,4))**3 < 4 < 6
assert Q('.797')*(Q(1,12)-Q('.037')-1/(3*Q('2.75')**2)) > Q('.00169')+Q('.000001')+Q('1e-10')
assert Q('.797')*Q('1e-9') > Q('1e-10')
assert Q('.797887')-Q('.000002') == Q('.797885')
assert K < (Q('.797885')-Q('1e-10'))**2
# Sections 4 and 5
assert Q('.5267')**2 < 1-Q('.85')**2
P = Q(314159265358979,10**14)
assert K+Q('1e-16') < 2/P < Q('.63662')
for n,mu in [(4,'.726'), (6,'.72041'), (8,'.71736'), (10,'.71544'), (12,None)]:
    p = Q(comb(n,n//2), 2**n)
    assert p*p*(n+(Q(mu)**2 if mu else Q('.51'))) > K
assert Q(1, 8*14+4) < Q('.01')
# For x=t^2 >= .01, x^2/4 - 2(1+x)*10^-16 is positive and increasing.
x = Q('.01')
assert x*x/4 > 2*(1+x)*Q('1e-16') and x/2 > 2*Q('1e-16')
for t,amount in [('.70','.496'), ('.85','.61225')]:
    assert Q('.251')+Q(t)**2/2 == Q(amount)
assert Q('.251')+Q('.00002')+Q('.245')==Q('.49602')
assert Q('.49')*(1+Q('.64')*Q('.85')**2) <= Q('.85')**2
assert P < (1-Q('4e-16'))**2*pi
assert Q('.875')**2 < pi/4 and Q('.875')*Q('4e-16') == Q('3.5e-16')
assert 2*Q('1.49')*Q('1e-16') < 2*Q('3.5e-16')
# Section 6
assert 8*(5**4+1+8) == 5072
assert Q('.798')+Q('1e-10') < Q('.80')
assert Q(1,10**9)<Q(1,3000)
# Section 8. Check positivity in the Bernstein basis by exact interpolation.
# Transform [a,b] by q=(a+b*t)/(1+t) and recover the coefficients of
# (1+t)^degree P(q) from its values at 0,1,...,degree.
def panel(poly, a, b, degree, open_right=False):
    a,b=Q(a),Q(b)
    values=[(1+t)**degree * poly((a+b*t)/(1+t)) for t in range(degree+1)]
    result=[Q(0)]*(degree+1)
    term=[Q(1)]
    for k in range(degree+1):
        for j,x in enumerate(term):
            result[j]+=values[0]*x
        values=[v-u for u,v in zip(values,values[1:])]
        term=[(v-k*u)/(k+1) for u,v in zip(term+[Q(0)],[Q(0)]+term)]
    assert all(c>0 for c in result[:-1]),(a,b,result)
    assert result[-1]==0 if open_right else result[-1]>0
    assert result[-1]==poly(b)

def r_of(q):
    return 1-2*q*q

def cubic(q):
    return Q('.6366')*(1+q*q/6)

def end_poly(q):
    return Q(1,3)+Q('.736')*(q-Q(1,2))+Q('.16')*(q-Q(1,2))**2

assert Q(19,29)>K and 1-1/Q('3.00125')>Q(2,3)
assert Q('.9')**2/2==Q('.405') and 1+Q('1.9')+Q('.405')/4==Q('3.00125')
assert Q('.6366')<2/Pi<K<Q('.63663')
assert Q('.5643')**2*2>K and 3*Q('.5774')**2>1
assert Q(10,19)<Q('.53') and Q(2,3)*Q('.04')*Q('.53')<Q('.119')**2
assert Q('.119')+Q('.8')*Q('.581')==Q('.5838')
panel(lambda q:(Q('.736')+Q('.32')*(q-Q('.5')))**2*(1-q*q)-Q('.63663')**2,'.41','.5',4)
for a,b,t in [('0','.30','.5'),('.30','.41','.5'),('.41','.435','.35'),('.435','.455','.15')]:
    t=Q(t)
    upper=Q('.41') if t==Q('.5') else Q(b)
    assert 2*Q('.5774')*(1-t)*(upper-t*Q('.5643'))<=Q(2,3)*((1-t)**2-4*upper**4)
    def tangent(q):
        return t*Q('.5643')+(1-t)*Q('.5774')-q/2
    if t==Q('.5'):
        panel(lambda q:cubic(q)-q-r_of(q)*tangent(q),a,b,4)
    else:
        panel(lambda q:end_poly(q)-q*q-q*r_of(q)*tangent(q),a,b,4)
panel(lambda q:6*(1-4*q**4)*(end_poly(q)-q*q)-r_of(q)*((1-4*q**4)**2+12*q**6),'.455','.5',10,True)
panel(lambda q:r_of(q)*(Q('.725')+Q('.10125')*r_of(q)**2)-(1-2*q*cubic(q)),'.2','.5',6)
panel(lambda q:cubic(q)-q-r_of(q)*(Q('.5838')-Q('.53')*q),'0','.2',3)
print('Eight dominant-coordinate polynomial checks passed.')

# Concordance coverage of the labels, including all numbered displays.
tex = '\n'.join(f.read_text() for f in sorted((root/'paper').glob('*.tex')))
labels = re.findall(r'\\label\{([^}]+)\}',tex)
assert len(labels)==len(set(labels))
assert set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}',tex)) <= set(labels)
assert not re.search(r'\bnew\b',tex,re.I)
claims = (root/'claims.md').read_text()
for lab in labels:
    if not lab.startswith('sec:'):
        assert '['+lab+']' in claims, lab
print('Exact arithmetic, references and concordance labels passed.')

# Section 7. Exact rational margins, independent of the proof.
assert 2*Q(1,8)+Q(3,4)==1
assert Q(37,50)**2/33 >= Q(1,64)
assert Q(1,16)*Q(1,8)*Q(1,64)/2 == Q(1,16384)
assert 64*16384**2 == 17179869184
assert 3*17179869184 == 51539607552
assert Q(4,5)/2 > Q(1,3)+Q(1,51539607552)
assert Q(2,5)*(Q(1,10**8)-Q(7,10**9)) >= Q(1,10**9)
assert Q(2,3)**2 >= Q(2,5) and Q(3,4)**2 <= Q(3,5)
assert 800+Q(2,3)*356 <= 1200
assert (5+172)*3 < 19000*(Q(3,4)-Q(18,25))
assert Q(2,3)**5>=Q(1,8) and (1200+100*268)*8==224000
assert 132000+224000 <= 360000
assert 360000+Q(5,2)*11000 <= 400000
assert 10000+2*400000+1280000 <= 2100000
assert 10002*2100000+1200+2*1000000+3200000 <= 22000000000
assert 3*10002==30006 and 3*22000000000==66000000000
radius=Q(1,10**22)
assert Q(2,3)**2 <= Q(1,2)-radius < Q(1,2)+radius <= Q(18,25)**2
assert (1-30006*radius)/51539607552 - 66000000000*radius >= Q(1,10**11)
assert Q(1,10**43)**4 == Q(1,10**172)
assert '10^{-22}' in tex and '51\\,539\\,607\\,552' in tex
readme=(root/'README.md').read_text()
assert all(s in readme for s in ('10^{-22}', '51539607552', '10^{-11}'))
weight_pin=(root/'lean/WEIGHT_REVISION').read_text().strip()
assert re.fullmatch('[a-f0-9]{40}',weight_pin)
assert all('halfspace-two-over-pi/tree/'+weight_pin in text for text in (readme,claims,(root/'REPLAY.md').read_text()))
assert '27 December 2026' in tex and 'WEIGHT_REVISION' in tex
assert all(pin in text for pin in ['c32ec60ea26d19b53437c354c1252acc3ceaa76b',
    'fc1d8cf31119dade6875449fc20848c3ebf56053'] for text in (readme,tex,claims))
refs=set(re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}',tex))
assert {key for r in refs for key in r.split(',')} == set(re.findall(r'\\bibitem\{([^}]+)\}',tex))

prefix={'E':'Regular.Noise.Every','H':'Halfspace','T':'Halfspace.Two','G':'Gap.Halfspace.Two','J':'Gap.Halfspace.Two.Test'}
rows=[line.split('|') for line in claims.splitlines() if line.startswith('| ') and not line.startswith('| Relation')]
decls=set()
for row in rows:
    assert len(row)==6 and row[1].strip() in {'Equal','Weaker','Cited'},row
    for name in re.findall(r'\x60([^\x60]+)\x60',row[3]):
        if '.' not in name or name.startswith('Halfspace.Noise.'): continue
        ns,tail=name.split('.',1)
        decls.add(prefix.get(ns,ns)+'.'+tail)
private={'threshold','target','lower'+"'",'pair_cmp'}
for key in private:
    decls.remove('Gap.Halfspace.Two.Test.'+key)
    assert 'private lemma '+key+' ' in (root/'lean/Gap/Stable.lean').read_text()
assert set(re.findall(r'^axiom (\w+)',(root/'lean/JointTargets.txt').read_text(),re.M)) == {
    n.split('.')[1] for n in decls if n.startswith('Joint.verified')}
print(len(rows),'audit rows,',len(decls),'distinct public proof references and four private lemmas.')
if sys.argv[1:]==['--lean']:
    import os
    sys.path.insert(0,str(root/'lean'))
    from replay import compiler, out, paths
    imports=[out,Path(os.environ['TWO_OUT']).resolve(),*paths()]
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,imports)))
    source='import JointCheck\n' + ''.join('#check '+n+'\n' for n in sorted(decls))
    result=subprocess.run([compiler(),'-j1','-M','8192','-DElab.async=false','--stdin'],
        env=env,cwd=root/'lean',text=True,input=source,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/'references.log').write_text(result.stdout)
    if result.returncode:
        print('\n'.join(l for l in result.stdout.splitlines() if 'error' in l))
        sys.exit(result.returncode)
    print('Lean resolved every indexed public declaration in the combined import.')
elif sys.argv[1:]:
    sys.exit('usage: python3 check.py [--lean]')

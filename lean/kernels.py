#!/usr/bin/env python3
"""Export the proof, check it with two kernels and test the comparator."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile
from contextlib import nullcontext
from replay import allowed, compiler, extra, limits, names, out, paths, require

folder = out/'kernels'
proof, spec, altered = [folder/(x+'.ndjson') for x in ('proof','spec','altered')]
receipt = folder/'verified.json'
roots = names + extra + ['Near.gap_deriv_bound','Near.strict_surplus','Near.regular_lower',
                         'Near.near_unit','Near.near_affine','Third.gaussian',
                         'Third.stability_parity','Gap.stab_ge','Gap.arcsin_le','Gap.lift_ge']

def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(2**20),b''):
            h.update(block)
    return h.hexdigest()

def export(module, path=None, pipe=None):
    """Check format-3 name records so even a truncated export cannot pass silently."""
    is_proof = module=='JointCheck'
    kind = 'thm' if is_proof else 'axiom'
    wanted = roots if is_proof else names
    prefix = {'.'.join(s.split('.')[:i]) for s in wanted for i in range(1,len(s.split('.'))+1)}
    strings, found = {0:''}, set()
    tag = ('{"'+kind+'":').encode()
    search = [out]+([Path(os.environ['TWO_OUT']).resolve()] if is_proof else [])+paths()
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,search)),LEAN_NUM_THREADS='1')
    h = hashlib.sha256()
    total = count = checkpoint = 0
    with (path.open('xb') if path else nullcontext(pipe)) as dest, tempfile.TemporaryFile() as err:
        with sp.Popen(['leanexport',module,'--',*wanted],env=env,stdout=sp.PIPE,stderr=err) as p:
            try:
                for line in p.stdout:
                    if total>=checkpoint:
                        limits()
                        checkpoint=total+4*2**20
                    h.update(line)
                    count+=1
                    total+=len(line)
                    if dest: dest.write(line)
                    if line.startswith(b'{"in":') and b'"str":' in line:
                        rec=json.loads(line)
                        field=rec['str']
                        if field['pre'] in strings:
                            parent=strings[field['pre']]
                            name=(parent+'.' if parent else '')+field['str']
                            if name in prefix: strings[rec['in']]=name
                    elif line.startswith(tag):
                        name=strings.get(json.loads(line)[kind]['name'])
                        if name in wanted: found.add(name)
                code=p.wait()
            finally:
                if p.poll() is None: p.kill()
        err.seek(0)
        error=err.read(4000)
        require(code==0 and not error,error or 'export failed')
    require(found==set(wanted),f'missing {kind} roots: {set(wanted)-found}')
    data=dict(module=module,roots=wanted,sha256=h.hexdigest(),lines=count,bytes=total)
    print(json.dumps(data),flush=True)
    if path: path.with_suffix('.json').write_text(json.dumps(data))
    return data

def checked(path,expected):
    entry=json.loads(path.with_suffix('.json').read_text())
    require(entry['roots']==expected and entry['sha256']==sha(path),'stale or damaged '+str(path))
    return entry['sha256']

def compare(bad):
    hashes=[checked(spec,names),checked(proof,roots)]
    args=['con-leche','--jobs=1','--progress=300s']
    if bad:
        require(json.loads(receipt.read_text())==hashes,'run verified comparison first')
        require(checked(altered,names)!=hashes[0],'control did not change')
        args+=['--trusted','--compare',altered,proof]
    else:
        args+=['--verified','--compare',spec,proof]
    log=folder/('reject.log' if bad else 'compare.log')
    with log.open('w') as f:
        code=sp.call(args,stdout=f,stderr=sp.STDOUT)
    result=log.read_text()
    print(result,'exit',code,flush=True)
    if bad:
        require(code==1 and 'axiom Joint.verifiedNearZero is not justified' in result
                and 'another type' in result,'expected rejection of the altered statement')
    else:
        require(code==0 and '(--verified)' in result,'verification failed')
        for n in names:
            require('axiom '+n+' justified by the solution' in result,'missing match for '+n)
        receipt.write_text(json.dumps(hashes))

def nanoda(stream):
    cfg=folder/'nanoda.json'
    cfg.write_text(json.dumps(dict(use_stdin=True,permitted_axioms=sorted(allowed),
        unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
        print_success_message=True,pp_to_stdout=True,pp_declars=names,
        num_threads=1,stack_size_bytes=268435456)))
    log=folder/'nanoda.log'
    with log.open('w') as f:
        cmd=['nanoda_bin',cfg]
        if stream:
            with sp.Popen(cmd,stdin=sp.PIPE,stdout=f,stderr=sp.STDOUT) as p:
                try:
                    data=export('JointCheck',pipe=p.stdin)
                    p.stdin.close()
                    code=p.wait()
                finally:
                    if p.poll() is None: p.kill()
            digest=data['sha256']
        else:
            digest=checked(proof,roots)
            with proof.open('rb') as src:
                code=sp.call(cmd,stdin=src,stdout=f,stderr=sp.STDOUT)
    result=log.read_text()
    print(result,'exit',code,flush=True)
    require(code==0 and re.search(r'Checked [1-9][0-9]* declarations with no errors',result),
            'nanoda verification failed')
    (folder/'nanoda.sha256').write_text(digest)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['export','measure','nanoda','stream','compare','reject'])
    step=parser.parse_args().action
    os.environ['PATH']=str(compiler().parent)+os.pathsep+os.environ['PATH']
    folder.mkdir(exist_ok=True)
    limits()
    if step=='export':
        export('Targets',spec)
        export('Altered',altered)
        info=export('JointCheck',proof)
        previous=folder/'nanoda.sha256'
        if previous.exists():
            require(previous.read_text()==info['sha256'],'stream and file differ')
    elif step=='measure':
        export('JointCheck')
    elif step in ('nanoda','stream'):
        nanoda(step=='stream')
    else:
        compare(step=='reject')
    print('Passed:',step)

if __name__=='__main__':
    main()

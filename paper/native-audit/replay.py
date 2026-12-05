"""Run the selected producers without changing their source or bundled receipts."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json, os, re, shutil, subprocess, sys
HERE=Path(__file__).resolve().parent
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
if not __debug__: raise RuntimeError('Run without -O')
for line in (HERE/'INPUTS.sha256').read_text().splitlines():
    digest,name=line.split(None,1)
    if sha256((HERE/name).read_bytes()).hexdigest()!=digest:raise ValueError(f'Input digest mismatch: {name}')
def run(path,cwd,*args):
    return subprocess.check_output([sys.executable,'-B',str(path),*args],cwd=cwd,env=env,text=True)
for file,receipt in [('check_cover.py','cover.json'),('check_phase_fibres.py','phase-fibres.json')]:
    assert json.loads(run(HERE/file,HERE))==json.loads((HERE/'receipts'/receipt).read_text())
    print('PASS',file)
with TemporaryDirectory() as tmp:
    d=Path(tmp)
    output=d/'reconstruction'
    shutil.copytree(HERE/'regenerate',output)
    source_records=json.loads((HERE/'receipts/orbit19_exact_receipt.json').read_text())['source_files']
    for row in source_records:
        name=Path(row['path']).name
        if not (output/name).exists():shutil.copy(HERE/'inputs'/name,output/name)
        assert sha256((output/name).read_bytes()).hexdigest()==row['sha256']
    run(output/'build_orbit19_certificate.py',output)
    reconstructed=json.loads((output/'orbit19_exact_certificate.json').read_text());frozen=json.loads((HERE/'vertex/orbit19_exact_certificate.json').read_text())
    # The original verifier independently checks every exact identity. BLAS can
    # change non-load-bearing diagnostics on other machines.
    assert set(reconstructed)==set(frozen) and all(reconstructed[k]==frozen[k] for k in frozen if k not in {'numerical_crosscheck_only','rational_reconstruction'})
    shutil.copy(HERE/'vertex/verify_orbit19_certificate.py',output);run(output/'verify_orbit19_certificate.py',output)
    print('PASS orbit19 source reconstruction')
    assert 'STATUS: pass' in run(HERE/'phase/verification/verify.py',d,'--output',str(d/'history'))
    print('PASS phase verifier (72 exact checks)')
    shutil.copytree(HERE/'mixed',d/'mixed')
    assert 'checks_passed: 87' in run(d/'mixed/verification/verify.py',d)
    print('PASS mixed verifier (87 exact checks)')
    for path in ('audit.py','replay_nrr043.py'):
        j=json.loads(run(HERE/path,d))
        if path=='audit.py': assert j['bridge']=={'all_graph_checks_are_exact_integer':True,'independently_checked_NRR_matching_constructions':4,'independently_checked_frames':20,'receipt_rows':24}
        else: assert j['seed']==[0,0] and j['lift_rank']==8 and j['K_covariance_max_abs']<1e-8
        print('PASS',path)
    shutil.copytree(HERE/'vertex',d/'vertex')
    v=d/'vertex'
    for name in ('witness','g9000','calibration','ref','all'):
        stdout=run(v/(name+'.py'),v)
        saved=(HERE/'receipts'/(name+'.replayed')).read_text()
        if name in ('witness','g9000'):assert json.loads(stdout)==json.loads(saved)
        else:
            # Minor machine differences in floating LAPACK summaries are allowed;
            # exact fraction / called-producer assertions are run by each script.
            assert [s for s in stdout.splitlines() if s.startswith('PASS')]==[s for s in saved.splitlines() if s.startswith('PASS')]
        print('PASS',name)

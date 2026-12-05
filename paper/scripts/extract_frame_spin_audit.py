#!/usr/bin/env python3
"""Extract paper-specific audit from the repo's fresh full-spine output.

python extract_frame_spin_audit.py /path/to/thalion
python extract_frame_spin_audit.py /path/to/thalion --check paper-proof-receipt.json
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

def extract(root):
    p = root/'artifacts/json/thalion_lean_spine_001.json'
    full = json.loads(p.read_bytes())
    if not full['audit_pass'] or not full['fresh_build']:
        raise ValueError("fresh full audit required")
    pref='Thalion.FrameSpinObservation.'
    audit=full['axiom_audit']
    files=['lean/Thalion/FrameSpinObservation.lean','lean/Thalion/FrameSpinNative.lean']
    records={}
    for path in files:
        raw=(root/path).read_bytes()
        if sha256(raw).hexdigest()!=full['source_hashes'][path]:
            raise ValueError(f"source differs from audited bytes: {path}")
        for name in re.findall(r'^theorem\s+([a-zA-Z0-9_]+)',raw.decode(),re.M):
            scope = 'Spatial.' if path.endswith('Native.lean') else 'Path.' if name=='reverse_transport' else ''
            fq=pref+scope+name
            decl=next(d for d in audit['declarations'] if d['name']==fq)
            if not decl['is_theorem'] or not set(decl['axioms'])<=set(audit['allowed_axioms']):
                raise ValueError(fq)
            records[fq]={'source':path,'type':audit['frame_spin_theorem_types'][fq],
                         'transitive_axioms':decl['axioms']}
    return {'artifact_id':'frame_spin_observation_001','base_commit':'5221a4a656649c868d88b5ea14e1c1c17fc3f162',
            'fresh_kernel_build': True, 'toolchain':full['lean_toolchain'], 'allowed_axioms':audit['allowed_axioms'],
            'full_audit_sha256':sha256(p.read_bytes()).hexdigest(),
            'full_spine_theorems':full['explicit_source_theorem_count'],
            'full_spine_audited_safe_declarations':full['audited_safe_declaration_count'],
            'new_source_theorem_count':len(records), 'theorems':records,
            'sha256':{s:full['source_hashes'][s] for s in [*files,'lean/Thalion.lean','lean/AxiomAudit.lean',
                'lean/Thalion/G9000Geometry.lean','lean/Thalion/G9000OrbitData.lean','lean/Thalion/G9000Clock.lean',
                'lean/Thalion/AlternatingClock.lean','lean/Thalion/Distinction.lean',
                'verification/data/g9000/orbit19_exact_certificate.json']}}
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path)
    parser.add_argument('--check',type=Path)
    args=parser.parse_args()
    buf=json.dumps(extract(args.root),sort_keys=True,indent=2)+'\n'
    if args.check:
        if args.check.read_bytes()!=buf.encode():
            raise SystemExit("Focused proof receipt differs.")
        print("Focused proof receipt matches.")
    else:
        print(buf,end='')

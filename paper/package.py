"""Check the TeX source graph and produce a deterministic Overleaf ZIP. No rendering."""
import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root=Path(__file__).resolve().parent
manifest="MANIFEST.sha256"

def files():
    fs={}
    for p in sorted(root.rglob('*')):
        rel=p.relative_to(root)
        if any(d.startswith(".") or d=="__pycache__" for d in rel.parts): continue
        if p.is_symlink(): raise ValueError("nonportable symlink "+str(rel))
        if p.is_dir(): continue
        if p.suffix in (".pdf",".pyc",".olean",".zip",".aux",".out",".blg",".bbl",".toc",".xdv"):
            raise ValueError("unexpected generated asset "+str(rel))
        fs[rel.as_posix()]=p
    return fs

def source_check(fs):
    for f in ('main.tex','refs.bib','HANDOFF.md','CLAIM-LEDGER.md','SOURCE-INVENTORY.md','run_demo.py','README.md'):
        assert f in fs,f
    seen=set(); cite=set(); labs=[]; refs=set(); graphics=set()
    def source(path):
        if path in seen: return
        assert path in fs,path
        seen.add(path)
        s='\n'.join(re.split(r'(?<!\\)%',line,1)[0] for line in fs[path].read_text().splitlines())
        for d in re.findall(r'\\input\s*\{([^{}]+)\}',s):
            if d=='glyphtounicode':continue
            source(d if d.endswith('.tex') else d+'.tex')
        for d in re.findall(r'\\includegraphics(?:\[[^\]]+\])?\{([^{}]+)\}',s):
            assert d in fs,d
            graphics.add(d)
        for c in re.findall(r'\\cite[a-zA-Z]*(?:\[[^\]]*\])*\{([^{}]+)\}',s):
            cite.update(x.strip() for x in c.split(','))
        labs.extend(re.findall(r'\\label\{([^{}]+)\}',s))
        refs.update(re.findall(r'\\(?:eqref|ref|pageref)\{([^{}]+)\}',s))
    source('main.tex')
    assert not refs-set(labs),refs-set(labs)
    assert len(labs)==len(set(labs)),labs
    bibs=re.findall(r'^@\w+\{([^,]+),',fs['refs.bib'].read_text(),re.M)
    assert len(bibs)==len(set(bibs)) and cite==set(bibs),(cite-set(bibs),set(bibs)-cite)
    sections={k for k in fs if k.endswith('.tex') and k.startswith(('sections/','appendices/','frontmatter/','figures/'))}
    assert not sections-seen,sections-seen
    return {'reachable_tex_files':len(seen),'citation_keys':len(cite),'labels':len(labs),'graphics':sorted(graphics)}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',action='store_true')
    ap.add_argument('--output',type=Path)
    ap.add_argument('--refresh-manifest',action='store_true')
    a=ap.parse_args()
    if not __debug__:raise RuntimeError("Use normal Python with assertions enabled.")
    fs=files(); res=source_check(fs)
    expected=''.join(f'{sha256(p.read_bytes()).hexdigest()}  {f}\n' for f,p in sorted(fs.items()) if f!=manifest)
    mp=root/manifest
    if a.refresh_manifest:mp.write_text(expected)
    assert mp.read_text()==expected,'manifest differs'
    fs=files()
    if a.output:
        dst=a.output.expanduser().resolve()
        if dst.is_relative_to(root):raise ValueError("write ZIP outside project root")
        dst.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(dst,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
            for name,path in fs.items():
                zi=ZipInfo(name,(2026,12,5,0,0,0)); zi.create_system=3
                zi.external_attr=((0o100755 if name.endswith('.sh') else 0o100644)<<16)
                z.writestr(zi,path.read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
        with ZipFile(dst) as z:
            assert z.testzip() is None and set(z.namelist())==set(fs)
            for name,path in fs.items():
                assert not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts
                assert z.read(name)==path.read_bytes()
        res['zip_sha256']=sha256(dst.read_bytes()).hexdigest()
    res.update(files=len(fs),status='passed')
    print(json.dumps(res,indent=2))
if __name__=='__main__': main()

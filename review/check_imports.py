"""Verify and replay the four pinned experiments with no private Git checkout."""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
for name,record in json.loads((here.parent/'paper/evidence/timing-source-digests.json').read_text())['sources'].items():
    if 'argv' not in record: continue
    with tempfile.TemporaryDirectory() as tmp:
        for path,expected in record['files'].items():
            data=(here/'upstream'/name/path).read_bytes()
            if hashlib.sha256(data).hexdigest()!=expected['sha256']:raise ValueError(path)
            p=Path(tmp)/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
        cmd=[sys.executable,*record['argv'][1:]]
        result=subprocess.run(cmd,cwd=tmp,text=True,capture_output=True,check=True)
        if result.stdout!=record['stdout']:raise ValueError(name+' replay differs')
        print(name,result.stdout.strip(),flush=True)

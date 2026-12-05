#!/usr/bin/env python3
"""Replay the original four authenticated producers in an isolated temp directory.

Usage: python3 demo/replay_timing_sources.py /path/to/thalion [--manifest PATH]
The clone must contain the four named commits. No checkout or network writes.
"""
import argparse,hashlib,json,subprocess,sys,tempfile
from pathlib import Path
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('repository',type=Path)
    a.add_argument('--manifest',type=Path,default=Path(__file__).resolve().parents[1]/'evidence/timing-source-digests.json')
    args=a.parse_args()
    for key,entry in json.loads(args.manifest.read_text())['sources'].items():
        if 'argv' not in entry: continue
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)
            for path,expected in entry['files'].items():
                content=subprocess.check_output(['git','-C',str(args.repository.resolve()),'show',entry['pinned_commit']+':'+path])
                assert hashlib.sha256(content).hexdigest()==expected['sha256'],path
                dst=root/path
                dst.parent.mkdir(parents=True,exist_ok=True)
                dst.write_bytes(content)
            result=subprocess.run([sys.executable,*entry['argv'][1:]],cwd=root,check=True,capture_output=True,text=True)
            assert result.stdout==entry['stdout'],key
            print(result.stdout,end='')
if __name__=='__main__':
    main()

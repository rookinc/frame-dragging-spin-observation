"""Reproduce the paper's examples without generating a PDF or sampling counts."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent

def execute(args):
    proc = subprocess.run([sys.executable, *map(str,args)], cwd=HERE, check=True,
                          stdout=subprocess.PIPE, text=True,
                          env={**os.environ,"PYTHONDONTWRITEBYTECODE":"1","MPLBACKEND":"Agg"})
    return proc.stdout

def same(name,args,receipt):
    assert json.loads(execute(args)) == json.loads((HERE/receipt).read_text()), name
    print("PASS",name,flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full",action="store_true",help="Also run all native producers and exact analyzer contracts.")
    a=ap.parse_args()
    if not __debug__: raise SystemExit("Run with Python assertions enabled.")
    same("finite encoders and transcript laws",["replay/observation.py"],"audit/observation-receipt.json")
    same("routed receivers, fixed write delays, drift and clock",["demo/timing_demo.py"],"evidence/timing-trials.json")
    same("all native G60 endpoint and character fibers",["native-audit/check_phase_fibres.py"],"native-audit/receipts/phase-fibres.json")
    same("1,800 native spatial positions",["scripts/replay_spatial_phase.py","product-replay/inputs/orbit19.json"],"receipts/spatial-phase-replay.json")
    print(execute(["product-replay/replay.py","--check"]).strip(),flush=True)
    print(execute(["product-replay/crosscheck.py"]).strip(),flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        print(execute(["scripts/coherent_reference.py","--out",tmp]).strip(),flush=True)
        assert json.loads((Path(tmp)/"data/coherent_exact.json").read_text())==json.loads((HERE/"data/coherent_exact.json").read_text())
    same("Kerr delay collision (rounded SI example)",["scripts/check_physical.py"],"data/physical-example.json")
    same("independent counterchecks including actual conference matrix",["scripts/independent_review.py","data/analyzer_witnesses.json.gz"],"receipts/review-results.json")
    print(execute(["independent/check_observation.py","."]).strip(),flush=True)
    if a.full:
        print(execute(["native-audit/replay.py"]).strip(),flush=True)
        same("finite analyzer and actor intertwiners",["scripts/analyzer_replay.py"],"data/analyzer_results.json")
    print("No random draws. The frequency laws are exact predictions. The screen curve and SI example are illustrative.")
if __name__=="__main__": main()

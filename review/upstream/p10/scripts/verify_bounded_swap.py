"""Compare a finite schedule enumeration with the bounded-swap classifier."""

import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
RECEIPT = ROOT / "artifacts/json/bounded_swap_certificate_001.json"
FLAGS = tuple(product((False, True), repeat=4))


def flipped(r):
    return r[2:] + r[:2]


def schedules(G, eps, D):
    strict, ties = set(), set()
    for x in range(D + eps + 2):
        for y in range(max(0, x - eps), x + eps + 1):
            for g in (0, *range(G, D + G + 2)):
                A = {(x + a <= D, y + g + a <= D) for a in range(D + 2)}
                B = {(x + g + b <= D, y + b <= D) for b in range(D + 2)}
                for (i, k), (j, l) in product(A, B):
                    (strict if g else ties).add((i, j, k, l))
    return strict, ties


def inverse(G, eps, D, r):
    i, j, k, l = r
    if G:
        x, y = (G+1)*int(not i and k), (G+1)*int(j and not l)
    else:
        x = int((not i and k) or (not j and l))
        y = int((i and not k) or (j and not l))

    def port(u, v, left, right):
        lower = max(0, 0 if left else D+1-u, 0 if right else D+1-v)
        return (u+lower <= D) == left and (v+lower <= D) == right

    return abs(x-y) <= eps and port(x,y+G,i,k) and port(x+G,y,j,l)


def oracle():
    rows = []
    for G, eps, D in product(range(1,4), range(5), range(7)):
        strict, ties = schedules(G,eps,D)
        for r in FLAGS:
            row = [r in strict, flipped(r) in strict, r in ties]
            expect = [inverse(G,eps,D,r), inverse(G,eps,D,flipped(r)), inverse(0,eps,D,r)]
            if row != expect:
                raise ValueError((G,eps,D,r,row,expect))
            rows.append(row)
    return rows


DEMO = """
import Lean
import Thalion.BoundedSwap
open Thalion.BoundedSwap
def outcomes : List (List Bool) := Id.run do
  let mut rows := #[]
  for g in [1,2,3] do
    for e in List.range 5 do
      for d in List.range 7 do
        for i in [false,true] do
          for j in [false,true] do
            for k in [false,true] do
              for l in [false,true] do
                let r := ((i,j),(k,l))
                rows := rows.push [decide (test g e d r), decide (test g e d (flip r)), decide (tieTest e d r)]
  return rows.toList
#eval IO.println (Lean.toJson outcomes).compress
"""


def check_lean(rows):
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"BoundedDemo.lean"
        path.write_text(DEMO)
        result = subprocess.check_output(["lake","env","lean",str(path)],cwd=ROOT/"lean")
        if json.loads(result) != rows:
            raise ValueError("Lean classifier differs from schedule enumeration")


def receipt(rows):
    return json.dumps({
        "artifact_id":"bounded_swap_certificate_001",
        "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "lean_sha256":sha256((ROOT/"lean/Thalion/BoundedSwap.lean").read_bytes()).hexdigest(),
        "cases":len(rows), "gap_floor":[1,3], "epsilon":[0,4], "deadline":[0,6],
        "flag_patterns":16, "row_order":["plus earlier","minus earlier","tie"],
        "outcomes_sha256":sha256(json.dumps(rows).encode()).hexdigest()
    },sort_keys=True,indent=2)+"\n"


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--check",action="store_true")
    p.add_argument("--lean",action="store_true",help="compare with built Lean module")
    args=p.parse_args()
    rows=oracle()
    if args.lean:
        check_lean(rows)
    data=receipt(rows)
    if args.check:
        if RECEIPT.read_bytes() != data.encode():
            raise SystemExit("Receipt mismatch")
    else:
        RECEIPT.write_bytes(data.encode())
    print("PASS bounded swap",len(rows),"receipt classifications")

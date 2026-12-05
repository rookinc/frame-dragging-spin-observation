#!/usr/bin/env python3
"""Compute the spatial phase from the pinned signed incidence certificate.

Usage: python replay_spatial_phase.py orbit19_exact_certificate.json
The row-origin rule is an apparatus convention. No statistical sampling.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import json

EXPECTED = "f95e81ebfe404b30bcba3c5be7b47d058795577d9dbdc1f035c582cae8ca8b92"

def require(ok, why):
    if not ok:
        raise ValueError(why)

def result(path):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == EXPECTED, "incidence input checksum")
    data = json.loads(raw)
    cols = list(zip(*data["B1"]))
    require(len(cols) == 120 and len(data["B1"]) == 60, "incidence dimensions")
    require(all(c.count(-1) == c.count(1) == 1 for c in cols), "edge endpoints")
    edges = [(c.index(-1), c.index(1)) for c in cols]
    def permutation(k):
        targets = data["actions"]["edge_target"][k]
        signs = data["actions"]["edge_sign"][k]
        require(sorted(targets) == list(range(120)) and len(signs)==120 and set(signs)<= {-1,1}, "signed action")
        image = {}
        for (j, sign), src in zip(zip(targets, signs), edges):
            for x,y in zip(src, edges[j][::sign]):
                require(image.setdefault(x,y) == y, "incidence equivariance")
        require(sorted(image.values()) == list(range(60)), "vertex permutation")
        return tuple(image[i] for i in range(60))
    a, c = permutation(326), permutation(65)
    reps = sorted(i for i in range(60) if i<a[i])
    require(len(reps) == 30, "first-root representatives")
    def canon(u,v):
        if u > a[u]:
            u,v = a[u],a[v]
        return 60*reps.index(u)+v
    P = range(1800)
    T = [canon(c[j%60], reps[j//60]) for j in P]
    deck = [canon(c[reps[j//60]], c[j%60]) for j in P]
    cycles, phase = [], {}
    for p in P:
        if p in phase:
            continue
        cycle=[p,T[p],T[T[p]],T[T[T[p]]]]
        require(p == min(cycle) and T[cycle[-1]] == p and len(set(cycle)) == 4
                and all(q not in phase for q in cycle), "free four-cycle, canonical origin")
        cycles.append(cycle)
        phase.update((q,k) for k,q in enumerate(cycle))
    require(all(T[T[p]]==deck[p] and phase[T[p]]==(phase[p]+1)%4 and
                phase[deck[p]]==(phase[p]+2)%4 for p in P), "transport or deck mismatch")
    fiber_sizes={}
    for p in P:
        fiber_sizes.setdefault(min(p, deck[p]),set()).add(phase[p])
    require(len(fiber_sizes)==900 and all(len(v)==2 for v in fiber_sizes.values()),"deck quotient")
    supplement = lambda p:(phase[p]>>1)
    codes = {(min(p,deck[p]),supplement(p)):phase[p] for p in P}
    require(len(codes)==1800 and all(codes[min(p,deck[p]),supplement(p)]==phase[p] for p in P),
            "one-bit completion")
    # This orientation bit compares two physical chart labels without using the target phase.
    held = lambda p: int(p < deck[p])
    reconstruct = lambda row, bit: row if bit else deck[row]
    require(all(reconstruct(min(p,deck[p]), held(p))==p for p in P),"row comparison decoder")
    return {"row_comparison_encoder":"1 exactly when row(p)<row(Bp), computed without phase",
            "decoder":"If bit=1 take the smaller row stored in the receipt. Otherwise take its deck mate.",
            "incidence_sha256":EXPECTED,"source_deck_a_index":326,"source_twist_c_index":65,
            "readout":"phase labels are exponents of i. Origin is least row-major index in each cycle.",
            "spatial_pairs":1800, "four_cycles":len(cycles),"edge_equations_checked":1800,
            "deck_quotient_fibers":len(fiber_sizes),"phases_per_deck_fiber":2,
            "sufficient_supplement":"bit 1 of the two-bit exponent, given access to the labelled pair",
            "first_orbit_rows":cycles[0],"first_orbit_coordinate_pairs":[divmod(p,60) for p in cycles[0]],
            "first_orbit_phases":[phase[p] for p in cycles[0]],"first_quotient_collision":[0,deck[0]],
            "phase_table_uint8_sha256":sha256(bytes(phase[p] for p in P)).hexdigest()}

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("incidence_certificate",type=Path)
    args=parser.parse_args()
    print(json.dumps(result(args.incidence_certificate),indent=2,sort_keys=True))

"""Replay two runs with repeated arrivals, fixed port delays and a common deadline.

Use exact rational seconds and both initial wirings. The decoder sees just
the ordered pair of flag pairs and the initial wiring. The harness compares
the decision with the original arrival times, using an event chronology
independent of the shifted-window test. A conflicting pair of votes indicates
that the observations violate the model. Equal flags yield an abstention.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

CHECKER = Path(__file__).resolve()
ROOT = CHECKER.parents[1]
RECEIPT = ROOT / "artifacts/json/swapped_ports_certificate_001.json"
EPS = Q(1, 2**80)
ARRIVALS = (Q(0), Q(1, 3), Q(1, 3) + EPS, Q(1), Q(2))
DELAYS = (Q(0), Q(1, 3), Q(1), Q(2))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sign(p, m):
    return (p > m) - (p < m)


def flags(p, m, a, b, deadline, swapped):
    for value in p, m, a, b, deadline:
        require(type(value) in (int, Q) and value >= 0, "expected nonnegative exact times")
    require(isinstance(swapped, bool), "expected Boolean wiring")
    first, second = (m, p) if swapped else (p, m)
    events = sorted(((first + a, 0), (second + b, 1)))
    registered = [False, False]
    for time, port in events:
        if time > deadline:
            break
        registered[port] = True
    return tuple(registered)


def receipt_pair(p, m, a, b, deadline, swapped=False):
    return (flags(p, m, a, b, deadline, swapped),
            flags(p, m, a, b, deadline, not swapped))


def decode(receipt, swapped=False):
    """Compare each physical port across runs and abstain if neither changes."""
    original, switched = receipt[::-1] if swapped else receipt
    votes = set()
    for plus, minus in ((original[0], switched[0]), (switched[1], original[1])):
        if plus != minus:
            votes.add(-1 if plus else 1)
    require(len(votes) <= 1, "inconsistent port votes")
    return next(iter(votes)) if votes else None


def windows(p, m, a, b, deadline):
    return tuple(min(p, m) + lag <= deadline < max(p, m) + lag for lag in (a, b))


def trial(p, m, a, b, deadline, swapped=False, observe=receipt_pair, read=decode):
    got = observe(p, m, a, b, deadline, swapped)
    eligible = windows(p, m, a, b, deadline)
    require(tuple(x != y for x, y in zip(*got)) == eligible, "window mismatch")
    direction = sign(p, m)
    require(read(got, swapped) == (direction if any(eligible) else None), "decoded sign mismatch")
    reversed_times = observe(m, p, a, b, deadline, swapped)
    require(reversed_times == got[::-1], "swapped times mismatch")
    require((reversed_times == got) == (not any(eligible)), "collision criterion mismatch")
    require(observe(m, p, a, b, deadline, not swapped) == got, "unknown wiring mismatch")
    # The union is its envelope with a possible internal gap removed.
    low, high = min(p, m), max(p, m)
    fast, slow = min(a, b), max(a, b)
    gap = high + fast <= deadline < low + slow
    inside = low + fast <= deadline < high + slow
    require(any(eligible) == (inside and not gap), "union geometry mismatch")
    return got, eligible


def sample_deadlines(p, m, a, b):
    boundaries = sorted({Q(0), p+a, p+b, m+a, m+b})
    return boundaries + [(l + r)/2 for l, r in zip(boundaries, boundaries[1:])] + [boundaries[-1]+EPS]


def encode(receipt):
    return "/".join("".join(str(int(bit)) for bit in run) for run in receipt)


def census():
    hist, ports = Counter(), Counter()
    support = defaultdict(set)
    for p, m, a, b in product(ARRIVALS, ARRIVALS, DELAYS, DELAYS):
        for deadline, swapped in product(sample_deadlines(p, m, a, b), (False, True)):
            got, w = trial(p, m, a, b, deadline, swapped)
            if not swapped:
                support[encode(got)].add(sign(p, m))
            hist["cases"] += 1
            hist["distinct_delays"] += a != b
            hist["ties"] += p == m
            hist["strict_order_collisions"] += p != m and not any(w)
            hist["decoded"] += any(w)
            hist["internal_gap"] += (p != m and max(p,m)+min(a,b) <= deadline < min(p,m)+max(a,b))
            ports["".join(str(int(v)) for v in w)] += 1
    require(len(support) == 14, "missing feasible receipts")
    for key, signs in support.items():
        first, second = key.split("/")
        require(signs == {-1, 0, 1} if first == second else signs in ({-1}, {1}),
                "unexpected receipt fibre")
    return dict(counts=dict(hist), informative_ports_AB=dict(ports),
                signs_by_receipt_when_first_plus_on_A={k:sorted(v) for k,v in support.items()},
                arrival_seconds=list(map(str, ARRIVALS)), port_delay_seconds=list(map(str, DELAYS)),
                deadline_sampling="zero, every registration boundary, interval midpoints, and beyond the last")


def summary(p, m, a, b, deadline, swapped=False):
    got, informative = trial(p, m, a, b, deadline, swapped)
    return dict(arrivals=list(map(str, (p,m))), delays=list(map(str, (a,b))), deadline=str(deadline),
                first_plus_port="B" if swapped else "A", receipt=encode(got),
                informative_ports=list(informative), true_sign=sign(p,m), decoded=decode(got,swapped))


def drift_witnesses():
    # Two stable reads with positive arrival difference. Varying the arrivals
    # or delays can give the same ordered reads while plus arrives first in
    # both runs. In each world port A receives plus first, then minus.
    worlds = {
        "stable": ((2,1,1,3), (2,1,1,3)),
        "port_A_delay_drifts": ((1,2,2,3), (1,2,0,3)),
        "arrivals_drift": ((3,4,1,3), (0,1,1,3)),
    }
    result = {}
    for key, runs in worlds.items():
        got = tuple(flags(*g, 2, swapped) for g, swapped in zip(runs,(False,True)))
        actual = [sign(v[0], v[1]) for v in runs]
        require(actual == ([1,1] if key == "stable" else [-1,-1]), "drift order mismatch")
        require(encode(got) == "00/10", "drift collision mismatch")
        result[key] = dict(runs_plus_minus_lagA_lagB=runs, deadline=2, receipt=encode(got),
                           actual_signs=actual, fixed_port_model_read=decode(got))
    return result


def receipt():
    return dict(artifact_id="swapped_ports_certificate_001", checks_passed=True,
                checker_sha256=sha256(CHECKER.read_bytes()).hexdigest(),
                target="sign of plus arrival time minus minus arrival time",
                readout="ordered port flags from two runs with known initial wiring",
                condition="min(p,m)+lag <= D < max(p,m)+lag for some physical port lag",
                census=census(),
                within_run_reversal=[summary(1,2,2,0,d) for d in range(5)],
                unknown_initial_wiring=[summary(1,2,2,0,1),summary(2,1,2,0,1,True)],
                drift_controls=drift_witnesses(), physical_propagation_model_tested=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = receipt()
    encoded = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    if args.check:
        require(RECEIPT.read_bytes() == encoded, "swapped-port receipt mismatch")
    else:
        RECEIPT.write_bytes(encoded)
    counts = result['census']['counts']
    print(f"PASS swapped ports, {counts['cases']} rational cases, {counts['decoded']} decoded, "
          f"{counts['strict_order_collisions']} opposite-order collisions, {counts['ties']} ties")


if __name__ == "__main__":
    main()

"""Exact rational examples and finite truth tables for the single terminal pulse read.

The clock, port alignment, two sticky flags and deadline are explicit inputs.
Times are illustrative, nonnegative seconds on a common scale. The time grid
is a finite replay. Enumeration of binary calibration codes and binary sign
decoders on the one-hit flags is exhaustive. See the Lean proofs for the
quantified statements. No propagation model is assumed.
"""

import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import lcm
from pathlib import Path

CHECKER = Path(__file__).resolve()
ROOT = CHECKER.parents[1]
RECEIPT = ROOT / "artifacts/json/pulse_calibration_certificate_001.json"

BITS = (False, True)
SIGNS = (-1, 1)
# Include arrival at zero, different denominators, and a pair separated by
# less than binary64 spacing. All calculations, including comparisons, are exact.
EPS = Q(1, 2**80)
TIMES = (Q(0), EPS, Q(1, 10**9), Q(1, 10**6), Q(1, 10**3), Q(1, 8),
         Q(1, 3), Q(1, 2), Q(1, 2) + EPS, Q(3, 4), Q(1), Q(2))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def flags(swap, plus, minus, deadline):
    """One sticky flag per distinguishable port. Include a hit exactly at the deadline."""
    require(isinstance(swap, bool), "expected Boolean alignment")
    for t in (plus, minus, deadline):
        require(type(t) in (int, Q) and t >= 0, "expected nonnegative rational seconds")
    hits = (plus <= deadline, minus <= deadline)
    return hits[::-1] if swap else hits


def read(swap, pair):
    """Return the strict sign, or None outside the one-hit promise."""
    first, second = pair
    if first == second:
        return None
    return -1 if first ^ swap else 1


def sign(plus, minus):
    delta = plus - minus
    return (delta > 0) - (delta < 0)


def trial(plus, minus, deadline, swap, register=flags, decode=read):
    low, high = sorted((plus, minus))
    count = 0 if deadline < low else 1 if deadline < high else 2
    # Independent chronology: stamp each arriving event in sorted time order.
    # A tie at the deadline must register both events in this terminal snapshot.
    events = sorted(((plus, int(swap)), (minus, int(not swap))))
    seen = [False, False]
    for t, port in events:
        if t > deadline:
            break
        seen[port] = True
    pair = register(swap, plus, minus, deadline)
    require(pair == tuple(seen), "chronology mismatch")
    require(sum(pair) == count, "deadline count mismatch")
    require((count == 1) == (low <= deadline < high), "window mismatch")
    require(plus != minus or count != 1, "tie admitted into window")
    actual = sign(plus, minus)
    require(decode(swap, pair) == (actual if count == 1 else None), "calibrated sign mismatch")
    # Convert these rational seconds to nonnegative integer ticks on one
    # common grid, retaining both the equalities and the strict inequalities.
    scale = lcm(plus.denominator, minus.denominator, deadline.denominator)
    p, m, d = (int(t * scale) for t in (plus, minus, deadline))
    require(register(swap, p, m, d) == pair and sign(p, m) == actual, "tick conversion mismatch")
    return count, actual, pair


def grid():
    hist = Counter()
    tie_cases = inclusive = exclusive = total = 0
    for plus, minus in product(TIMES, repeat=2):
        low, high = sorted((plus, minus))
        deadlines = sorted(set(TIMES) | {low / 2, (low + high) / 2, high + EPS})
        for deadline, swap in product(deadlines, BITS):
            count, _, pair = trial(plus, minus, deadline, swap)
            require(flags(not swap, minus, plus, deadline) == pair, "joint swap mismatch")
            if count != 1:
                require(flags(swap, minus, plus, deadline) == pair, "outside-window collision mismatch")
            hist[count] += 1
            total += 1
            tie_cases += plus == minus
            inclusive += low < high and deadline == low
            exclusive += low < high and deadline == high
    return dict(arrival_seconds=list(map(str, TIMES)), cases=total, count_histogram=dict(hist),
                tie_cases=tie_cases, distinct_early_boundary_cases=inclusive,
                distinct_late_boundary_cases=exclusive)


def encoder_census():
    # Exhaust all four one-hit truth rows at a common deadline.
    rows = []
    d = Q(1, 2)
    for p, m in [(d, d + EPS), (d + EPS, d)]:
        for swap in BITS:
            count, s, pair = trial(p, m, d, swap)
            require(count == 1, "expected one arrival")
            rows.append((swap, s, pair[0]))

    results = []
    for code in product(BITS, repeat=2):
        # On the one-hit domain the second flag is the complement of the first.
        # Decoder arguments are encoded alignment and first flag. Four possible
        # arguments give 16 deterministic strict-sign decoders. For count only,
        # count is fixed at one, leaving four functions of encoded alignment.
        good = [table for table in product(SIGNS, repeat=4)
                if all(table[2 * code[swap] + first] == s for swap, s, first in rows)]
        count_good = [table for table in product(SIGNS, repeat=2)
                      if all(table[code[swap]] == s for swap, s, _ in rows)]
        require(len(good) == int(code[0] != code[1]), "encoder criterion mismatch")
        require(not count_good, "count-only decoder succeeded")
        results.append(dict(code_for_unswapped_and_swapped=list(code),
                            valid_port_decoders=len(good), valid_count_decoders=len(count_good),
                            port_sign_table=list(good[0]) if good else None))
    known = []
    for orientation in BITS:
        good = [table for table in product(SIGNS, repeat=2)
                if all(table[first] == s for swap, s, first in rows if swap == orientation)]
        require(len(good) == 1, "known alignment decoder mismatch")
        known.append(list(good[0]))
    return dict(encoder_results=results, port_decoders_per_encoder=16, count_decoders_per_encoder=4,
                port_table_index="2 * encoded_alignment + first_port_flag",
                known_alignment_tables_unswapped_then_swapped=known)


def example(swap, p, m, deadline):
    count, actual, pair = trial(p, m, deadline, swap)
    return dict(swap=swap, plus_seconds=str(p), minus_seconds=str(m), deadline_seconds=str(deadline),
                terminal_flags=list(pair), count=count, sign=actual, calibrated_read=read(swap, pair))


def witnesses():
    p, m = Q(1, 8), Q(3, 8)
    d = Q(1, 4)
    a = example(False, p, m, d)
    b = example(True, m, p, d)
    c = example(False, m, p, d)
    require(a['terminal_flags'] == b['terminal_flags'] and a['sign'] == -b['sign'],
            "unknown orientation witness failed")
    require(a['count'] == c['count'] and a['swap'] == c['swap'] and a['sign'] == -c['sign'],
            "count-only witness failed")
    cases = dict(unknown_alignment_same_port_flags=[a, b], count_only_same_known_alignment=[a, c],
                 early_boundary=example(False, p, m, p), late_boundary=example(False, p, m, m),
                 simultaneous_at_deadline=example(False, d, d, d))
    for key, deadline in [('before_both', p / 2), ('after_both', m + p)]:
        left, right = example(False, p, m, deadline), example(False, m, p, deadline)
        require(left['terminal_flags'] == right['terminal_flags'] and left['sign'] == -right['sign'],
                "fixed alignment witness failed")
        cases[key] = [left, right]
    return cases


def receipt():
    return dict(artifact_id="pulse_calibration_certificate_001", checks_passed=True,
                checker_sha256=sha256(CHECKER.read_bytes()).hexdigest(),
                convention="sign of plus registration time minus minus registration time",
                calibration="single codeword depending only on port alignment",
                window="min(plus,minus) <= deadline < max(plus,minus)",
                samples=grid(), one_hit_truth_table=encoder_census(), witnesses=witnesses(),
                physical_propagation_model_tested=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = receipt()
    encoded = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    if args.check:
        require(RECEIPT.read_bytes() == encoded, "pulse receipt mismatch")
    else:
        RECEIPT.write_bytes(encoded)
    print(f"PASS pulse calibration, {result['samples']['cases']} rational cases, "
          "4 binary encoders, 2 admit port decoding, 0 admit count-only decoding")


if __name__ == "__main__":
    main()

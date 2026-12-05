"""Replay elapsed residue recovery and common endpoint collisions on native G9000.

Reconstruct the required vertex actions by matching signed incidence rows.
The existing orbit replay uses the complementary method of matching edge
endpoints. The basic counter has no spatial input.
A second construction uses the alternating color and a counter modulo ten. The harness uses vertex
indices solely to enumerate the native transport and exhibit collisions.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "verification/data/g9000/orbit19_exact_certificate.json"
EXPECTED = "f95e81ebfe404b30bcba3c5be7b47d058795577d9dbdc1f035c582cae8ca8b92"
RECEIPT = ROOT / "artifacts/json/g9000_elapsed_certificate_001.json"
PERIOD = 20
SIZE = 9000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def vertex_action(data, g):
    rows = {tuple(row): v for v, row in enumerate(data["B1"])}
    require(len(rows) == 60 and all(len(r) == 120 for r in rows), "incidence rows")
    targets = data["actions"]["edge_target"][g]
    signs = data["actions"]["edge_sign"][g]
    require(sorted(targets) == list(range(120)), "edge permutation")
    require(len(signs) == 120 and set(signs) <= {-1, 1}, "edge signs")
    answer = []
    for row in data["B1"]:
        image = [0] * 120
        for i, value in enumerate(row):
            image[targets[i]] = value * signs[i]
        require(tuple(image) in rows, "vertex image missing")
        answer.append(rows[tuple(image)])
    require(sorted(answer) == list(range(60)), "vertex permutation")
    return answer


def transport(data):
    a, c = vertex_action(data, 326), vertex_action(data, 65)

    def canon(x, y):
        return min((x, y), (a[x], a[y]))

    pairs = sorted({canon(x, y) for x in range(60) for y in range(60)})
    count = len(pairs)
    require(count == 1800, "diagonal quotient size")
    ix = {pair: i for i, pair in enumerate(pairs)}
    forward, deck = [], []
    for k in range(5):
        for x, y in pairs:
            forward.append(((k + 1) % 5) * count + ix[canon(c[y], x)])
            deck.append(k * count + ix[canon(c[x], c[y])])
    # Classify by reachability under three generators. The previous replay
    # enumerates all 240 group actions, providing a separate orbit check.
    generators = [vertex_action(data, g) for g in (1, 2, 8)]
    labels = [None] * count
    num_orbits = 0
    for i in range(count):
        if labels[i] is not None:
            continue
        queue = [i]
        labels[i] = num_orbits
        while queue:
            x, y = pairs[queue.pop()]
            for g in generators:
                j = ix[canon(g[x], g[y])]
                if labels[j] is None:
                    labels[j] = num_orbits
                    queue.append(j)
                require(labels[j] == num_orbits, "inconsistent orbit")
        num_orbits += 1
    require(num_orbits == 18, "orbit count mismatch")
    colors = [int(labels[i] > labels[forward[i] % count]) for i in range(count)] * 5
    return forward, deck, colors


def advance(memory):
    return (memory + 1) % PERIOD


def expected_carry(remainder, terminal_color):
    bit = 0
    for back in range(1, remainder + 1):
        bit ^= terminal_color ^ (back % 2)
    return bit


def decode_carry(remainder, bit, terminal_color):
    return remainder + 10 * (bit ^ expected_carry(remainder, terminal_color))


def census(forward, deck, colors, update=advance):
    require(sorted(forward) == list(range(SIZE)), "transport permutation")
    require(sorted(deck) == list(range(SIZE)), "deck permutation")
    starts = [[None] * PERIOD for _ in forward]
    for start in range(SIZE):
        require(colors[deck[start]] == colors[start], "deck color mismatch")
        require(colors[forward[start]] == 1 - colors[start], "alternation mismatch")
        endpoint, memory, bit, remainder = start, 0, 0, 0
        for residue in range(PERIOD):
            require(memory == residue, "counter mismatch")
            require(decode_carry(remainder, bit, colors[endpoint]) == residue,
                    "carried decoder mismatch")
            require(starts[endpoint][residue] is None, "duplicated predecessor")
            starts[endpoint][residue] = start
            if residue == 10:
                require(endpoint == deck[start], "half-return mismatch")
            bit ^= colors[endpoint]
            remainder = (remainder + 1) % 10
            endpoint, memory = forward[endpoint], update(memory)
        require(endpoint == start and memory == bit == remainder == 0, "wrap mismatch")

    digest = sha256()
    for row in starts:
        require(None not in row and len(set(row)) == PERIOD, "missing distinct starts")
        # The residue-n start maps in one step to the residue-(n-1) start.
        for i, v in enumerate(row):
            require(forward[v] == row[(i - 1) % PERIOD], "inverse path mismatch")
            digest.update(v.to_bytes(2, "big"))
    return dict(
        native_vertices=SIZE, period=PERIOD, cycles=SIZE // PERIOD,
        tested_residues=list(range(PERIOD)), counter_decodes=SIZE * PERIOD,
        carry_and_remainder_decodes=SIZE * PERIOD,
        wraps_checked=SIZE, endpoints_with_all_residues=SIZE,
        required_answers_per_exact_endpoint=PERIOD,
        counter_states=PERIOD, fixed_width_bits=(PERIOD - 1).bit_length(),
        initialization=0, update="increment modulo 20 per native step",
        readout="memory only",
        witness_terminal_vertex=0, witness_starts_by_residue=starts[0],
        predecessor_by_endpoint_then_residue_uint16be_sha256=digest.hexdigest(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    raw = SOURCE.read_bytes()
    require(sha256(raw).hexdigest() == EXPECTED, "source SHA-256 mismatch")
    receipt = census(*transport(json.loads(raw)))
    checker = Path(__file__).resolve()
    receipt.update(artifact_id="g9000_elapsed_certificate_001", checks_passed=True,
                   extraction="signed_incidence_rows",
                   sha256={str(SOURCE.relative_to(ROOT)): EXPECTED,
                           str(checker.relative_to(ROOT)): sha256(checker.read_bytes()).hexdigest()})
    encoded = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode()
    if args.check:
        require(RECEIPT.read_bytes() == encoded, "elapsed receipt mismatch")
    else:
        RECEIPT.write_bytes(encoded)
    print("PASS G9000 elapsed, 180000 decodes per detector, 9000 endpoints with all 20 residues, 9000 wraps")


if __name__ == "__main__":
    main()

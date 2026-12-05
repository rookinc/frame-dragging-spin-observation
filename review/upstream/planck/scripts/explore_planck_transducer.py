"""Replay the existing Thalion transducer and expose its calibration boundary.

The authenticated G9000 signed-incidence transport supplies each departure
color. Its existing XOR carry induces the actual finite.r transition. The
actual finite.xor_couple writes that carry into a ready receiver, giving an
exact joint readout. No new transition or native coupling matrix is supplied.

Rational duration labels are attached after execution as declared external
calibrations. They do not select a physical tick, derive Planck units, or
establish a spectrum of physical lengths or durations.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import verify_g9000_elapsed as native
from thalion import finite

RECEIPT = ROOT / "artifacts/json/planck_transducer_001.json"
SCALES = (Fraction(1, 2), Fraction(1), Fraction(2))
SAMPLE_STEPS = (0, 1, 2, 3, 4, 5, 10, 15, 20)
require = native.require


def coupled_readout(sender: finite.State) -> tuple[finite.State, tuple[int, int]]:
    """Return the actual receiver and the ordered (receiver, sender) readouts."""
    after_sender, receiver = finite.xor_couple(sender, finite.State(0, 0))
    require(after_sender == sender, "coupling changed sender")
    require(receiver.t == 0, "coupling changed receiver retained bit")
    response = (finite.observe(receiver), finite.observe(after_sender))
    require(response[0] == sender.t, "ready receiver did not read retained bit")
    require(finite.restore(response[1], response[0]) == sender,
            "joint readout did not reconstruct sender")
    return receiver, response


def terminal_record(endpoint, sender, receiver, remainder, memory):
    """Only retained terminal data; no elapsed count or scale is supplied."""
    return dict(native_endpoint=endpoint, sender=list(sender.as_tuple()),
                receiver=list(receiver.as_tuple()),
                residue_mod10=remainder, elapsed_mod20=memory)


def sample(n, endpoint, sender, receiver, response, remainder, memory):
    return dict(
        elapsed_steps_external_harness=n,
        terminal=terminal_record(endpoint, sender, receiver, remainder, memory),
        joint_readout_receiver_then_sender=list(response),
        reconstructed_phase=2 * response[0] + response[1],
        external_duration_labels={str(scale): str(n * scale) for scale in SCALES},
    )


def census(forward, deck, colors):
    require(native.PERIOD == 20 and native.SIZE == 9000, "unexpected native bounds")
    require(sorted(forward) == list(range(native.SIZE)), "transport permutation")
    require(sorted(deck) == list(range(native.SIZE)), "deck permutation")
    require(len(colors) == native.SIZE and set(colors) == {0, 1}, "color inventory")
    digest = sha256()
    rows, observations, updates, aliases = [], 0, 0, 0
    for start in range(native.SIZE):
        require(colors[deck[start]] == colors[start], "deck color mismatch")
        require(colors[forward[start]] == 1 - colors[start], "color does not alternate")
        endpoint, bit, remainder, memory = start, 0, 0, 0
        local = finite.State(colors[start], 0)
        initial_terminal = None
        for n in range(native.PERIOD + 1):
            sender = finite.State(colors[endpoint], bit)
            require(sender == local, "native color/carry differs from finite.r")
            require(memory == n % native.PERIOD, "elapsed counter mismatch")
            require(native.decode_carry(remainder, bit, colors[endpoint]) == memory,
                    "existing carry decoder mismatch")
            receiver, response = coupled_readout(sender)
            phase = 2 * response[0] + response[1]
            require(phase == sender.phase, "joint phase reconstruction mismatch")
            require(phase == (colors[start] + n) % 4, "phase step law mismatch")
            terminal = terminal_record(endpoint, sender, receiver, remainder, memory)
            if n == 0:
                initial_terminal = terminal
            if n == 10:
                require(endpoint == deck[start], "native half return mismatch")
            if n == native.PERIOD:
                require(terminal == initial_terminal, "zero/twenty terminal alias failed")
                aliases += 1
            # A fixed binary row encoding binds every enumerated readout.
            digest.update(struct.pack(
                ">HBHBBBBBB", start, n, endpoint, sender.v, sender.t,
                finite.observe(receiver), remainder, memory, phase))
            observations += 1
            if start == 0 and n in SAMPLE_STEPS:
                rows.append(sample(n, endpoint, sender, receiver, response, remainder, memory))
            if n < native.PERIOD:
                # These are precisely the updates in the imported native replay.
                bit ^= colors[endpoint]
                remainder = (remainder + 1) % 10
                endpoint, memory = forward[endpoint], native.advance(memory)
                local = finite.r(local)
                updates += 1

    require(observations == 189000 and updates == 180000 and aliases == 9000,
            "bounded census totals mismatch")
    by_step = {row["elapsed_steps_external_harness"]: row for row in rows}
    require(colors[0] == 0, "declared sample start has a different initial color")
    # On this explicitly bounded window, phase is the absolute step count.
    for n in range(4):
        row = by_step[n]
        require(row["reconstructed_phase"] == n, "four-count sample reconstruction")
        require(row["joint_readout_receiver_then_sender"] == [n // 2, n % 2],
                "four-count quotient/remainder interpretation")
    left, right = by_step[2], by_step[3]
    require(left["joint_readout_receiver_then_sender"][0] ==
            right["joint_readout_receiver_then_sender"][0] == 1,
            "receiver-only collision missing")
    require(left["joint_readout_receiver_then_sender"] !=
            right["joint_readout_receiver_then_sender"], "joint receipt did not separate")
    require(by_step[0]["terminal"] == by_step[20]["terminal"],
            "sample terminal alias missing")
    require(len(set(by_step[3]["external_duration_labels"].values())) == len(SCALES),
            "external scale labels should differ on a nonzero run")

    return dict(
        counts=dict(native_starts=native.SIZE, durations_per_start=21,
                    native_digit_comparisons=observations,
                    joint_readout_reconstructions=observations,
                    elapsed_counter_decodes=observations,
                    carry_and_remainder_decodes=observations,
                    native_and_finite_transitions=updates,
                    zero_vs_twenty_aliases=aliases,
                    sample_rows=len(rows),
                    sample_external_rational_labels=len(rows) * len(SCALES)),
        bounds=dict(elapsed_steps_inclusive=[0, 20], native_period=20,
                    phase_modulus=4, initialized_elapsed_modulus=20),
        replay_sha256=digest.hexdigest(),
        replay_row_encoding=("start:u16be, elapsed_steps:u8, native_endpoint:u16be, "
                             "visible:u8, retained:u8, receiver_visible:u8, "
                             "residue_mod10:u8, elapsed_mod20:u8, phase:u8"),
        sample_start=0, samples=rows,
        receiver_only_collision=dict(
            declared_coordinate="elapsed_steps / 2 in a declared reference unit",
            valid_count_window=[0, 3], elapsed_steps=[2, 3], exact_coordinates=["1", "3/2"],
            sender_states=[left["terminal"]["sender"], right["terminal"]["sender"]],
            receiver_visible=[1, 1],
            joint_readouts=[left["joint_readout_receiver_then_sender"],
                            right["joint_readout_receiver_then_sender"]],
            reconstruction="elapsed_steps = 2 * receiver_visible + sender_visible",
            limitation="Outside this window the local readout reconstructs phase modulo four."),
        zero_vs_twenty_alias=dict(
            elapsed_steps=[0, 20], identical_terminal=by_step[0]["terminal"],
            conclusion="This finite terminal receipt does not recover absolute elapsed steps."),
        external_scale_labels=dict(
            step_durations=[dict(numerator=s.numerator, denominator=s.denominator) for s in SCALES],
            unit="one declared reference time unit; no physical value is assigned",
            computation="exact Fraction(elapsed_steps) * step_duration",
            supplied_to_native_transition=False, supplied_to_native_readout=False,
            labels_attached_after_execution=True,
            three_step_labels=by_step[3]["external_duration_labels"],
            conclusion="Different external scale labels leave the native receipt unchanged."),
    )


def receipt():
    raw = native.SOURCE.read_bytes()
    actual = sha256(raw).hexdigest()
    require(actual == native.EXPECTED, "native input SHA-256 mismatch")
    paths = (native.SOURCE, Path(native.__file__).resolve(),
             ROOT / "thalion/__init__.py", Path(finite.__file__).resolve(),
             Path(__file__).resolve())
    source_hashes = {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                     for path in paths}
    result = census(*native.transport(json.loads(raw)))
    require(all(sha256((ROOT / name).read_bytes()).hexdigest() == value
                for name, value in source_hashes.items()), "source changed during replay")
    result.update(
        artifact_id="planck_transducer_001", schema_version=1, checks_passed=True,
        source_hashes=source_hashes,
        authenticated_input=dict(path=str(native.SOURCE.relative_to(ROOT)),
                                 expected_sha256=native.EXPECTED, actual_sha256=actual),
        apparatus=dict(
            native_transport="scripts.verify_g9000_elapsed.transport",
            local_transition="thalion.finite.r",
            coupling="thalion.finite.xor_couple",
            observer="thalion.finite.observe",
            joint_decoder="thalion.finite.restore(sender_visible, receiver_visible)",
            receiver_initial_state=[0, 0], carried_bit_initial=0,
            receiver_sampling="A fresh ready receiver at each sampled terminal read.",
            elapsed_counter_initial=0, remainder_counter_initial=0,
            native_digit_projection="(current native color, carried bit)",
            carrier_update="retained XOR departure native color",
            elapsed_update="scripts.verify_g9000_elapsed.advance",
            finite_receiver_scope="The declared XOR encounter; no native matrix identification."),
        scope=dict(
            native_incidence_transport_replayed=True,
            native_coupling_matrices_replayed=False,
            physical_planck_calibration_derived=False,
            physical_quantization_derived=False,
            floating_point_used=False,
            new_transducer_rule_introduced=False,
            interpretation=("Exact bounded replay of existing transport, registration and "
                            "readout. External rational labels are apparatus conventions; "
                            "they supply no physical length, tick, energy or gravity law.")),
    )
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="replay and compare the deterministic committed receipt")
    args = parser.parse_args()
    try:
        result = receipt()
        encoded = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
        if args.check:
            require(RECEIPT.read_bytes() == encoded, "Planck transducer receipt mismatch")
        else:
            RECEIPT.write_bytes(encoded)
        print("PASS existing transducer: 189000 native digit/readout checks, "
              "9000 zero/twenty aliases, exact rational labels 1/2, 1, 2.")
        print("Native incidence transport replay only; no native coupling-matrix "
              "replay or physical Planck calibration.")
        return 0
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"Planck transducer replay failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

# Recovering arrival order by swapping the ports

**Compare each physical port with itself across the two runs.** When
one of its two flags is set and the other is clear, the direction that
set it arrived earlier. The write delay on that port is the same in
both runs. The other port may have a very different delay. The decoder
needs no timestamps or numerical delay values.

## What is repeated and what is swapped

Measure time from the same trigger in each trial. The plus and minus
pulses arrive at times $p$ and $m$ relative to that trigger, repeated
across both runs. Let $a$ and $b$ be the nonnegative write delays of
ports A and B. Each pulse pays the delay of the physical port that
receives it. With known initial routing, the two schedules are

| Run | Port A registers at | Port B registers at |
|---|---|---|
| 1 | $p+a$ | $m+b$ |
| 2 | $m+a$ | $p+b$ |

Reset both latches between runs. Read both persistent port flags once
per run at the same elapsed deadline $D$. A flag is set when the
corresponding registration time is at most $D$. Keep the first receipt
to compare with the second. The four flags and the routing convention
are the entire input to the decoder. Its output is the sign of
$p-m$ when the strict order is determined. A negative sign means plus
arrived first. Each trial has one terminal read and no intermediate
measurement. The setup requires a reproducible source or two identical
inputs. Swapping the assignment must leave the pre-write arrival times
unchanged.

## Exact condition for the true strict order

Write $e=\min(p,m)$ and $l=\max(p,m)$. With distinct arrivals and
both assignments of the two times to the directions possible, there
is a decoder correct for both assignments exactly when

$$
D\in [e+a,l+a)\ \cup\ [e+b,l+b).
$$

Equivalently, **the two ordered port records must differ**. This
criterion can be checked directly from the reads. On A, a change
from set to clear means $p+a\le D<m+a$, hence $p<m$. A change from
clear to set gives $m<p$. On B the directions in the two runs are
reversed, so the interpretation of each change is reversed. If both
ports change, they identify the same earlier direction. One fixed
decoder works for every useful deadline and every pair of delays.

If neither port changes, exchanging $p$ and $m$ exchanges the two
run records. Since these records are equal, all four flags stay the
same. The two worlds need opposite answers. This collision holds
even with the delay values and the unordered pair of arrivals supplied.
It proves necessity for **any** algorithm using the stated input.
The proof also works for fixed monotone maps from arrival time to
registration time on each port. The interval endpoints in that case
are the respective images of the two arrivals.

## When two single-hit reads still fail

Take $p=1$, $m=2$, $a=2$, $b=0$ in ticks. Plus arrives first in
both runs. In run 1 its delayed write at A finishes at 3, after
minus has already registered at B at 2. In run 2 plus registers
at B at 1 and minus registers at A at 4.

| Deadline | Run 1 flags (A,B) | Run 2 flags (A,B) | Inference |
|---|---|---|---|
| 1 | `00` | `01` | B registered plus only. Plus arrived first. |
| 2 | `01` | `01` | Neither port changed. Both orders fit. |
| 3 | `11` | `01` | A registered plus only. Plus arrived first. |
| 4 | `11` | `11` | Both writes finished in both runs. Both orders fit. |

The useful intervals are $[1,2)$ and $[3,4)$. At tick 2 **each run
has exactly one hit**, yet the pair gives no order. At tick 3 the
first run has both hits and the second has one. Comparing A between
runs settles the question. The [single-run window](PULSE_CALIBRATION.md)
and the two-run window apply to different comparisons.

## How the delay difference affects the choice of deadline

Sort the two delays as $u\le v$. Each useful interval has width
$g=l-e$. For strict arrivals the intervals overlap when $v-u<g$,
touch when $v-u=g$, and leave a gap when $v-u>g$. In the last case
the gap is $[l+u,e+v)$. The faster port has registered both
directions across the two runs and the slower port has registered
neither. The union has total width $g+\min(v-u,g)$. The tick proofs
give a disjoint partition and the sum of its widths.

The decoder can **recognize** a successful choice from the flags.
Guaranteeing such a choice before the runs is a separate problem.
Every strict pair permits some useful deadline at fixed additive
delays, with earliest choice $e+u$. With unbounded unknown delays,
for any proposed $D$ there are unequal delays such that both ports
are still blank in both runs at $D$. The theorem supplies no estimate
of the delays and makes no promise that a chosen clock can sample
a very narrow interval.

## Which calibration survives the swap?

The decoder has to know the direction assigned to each port in each
run. For a controlled schedule with plus routed to A first, the
schedule supplies this information. There is no additional bit to
record per run. Knowing only that the ports were exchanged leaves
two possible initial routings. Reverse the arrival order and the
initial routing together. The entire ordered pair of reads stays
the same, even in a useful window. One bit identifying the plus port
in run 1 resolves the ambiguity and can be reused when the same
schedule is repeated. It carries no numerical timing information.

The flags must identify the physical ports. Suppose the readout
instead reports only two counts and the delay assignment is unknown.
Swapping the delays between ports and reversing the arrival order
leaves both counts unchanged. Each of these two possible apparatuses
has fixed delays across its own runs. A decoder that sees only the
counts must give the same output for both apparatuses. This
obstruction assumes both assignments of delays are possible.

## Ties and failures of repeatability

A tie leaves both shifted intervals empty, and the strict decoder
abstains. Equal reads alone generally leave the order unresolved.
For the full three-way comparison with **known port maps and deadline**,
Lean gives an exact additional case. A tie is identifiable when the
pair of threshold results for its arrival time occurs at exactly one
time in the admitted time domain. For example, on nonnegative
integer ticks with $a=1$, $b=0$, $D=1$, the receipt `01,01` forces
both arrivals to be at tick 1. The same receipt in the earlier example
with different delays and deadline fits both strict orders. The
decoder for strict order uses no such apparatus-specific information.

Three counterexamples test the assumptions. In each case two worlds
have opposite strict orders, consistent within each world, and the
same two terminal reads.

| Change between runs | What fails |
|---|---|
| The write delay follows the direction through the swap | Each port now applies a different delay in the second run. |
| Both write delays shift by a common offset | The difference between port delays stays fixed, while each port crosses a different threshold in the second run. |
| Both arrival times shift by a common offset relative to the trigger | The arrival order and separation repeat, while the effective deadline relative to the pulses changes. |

A common translation of both port delays in **both** runs, accompanied
by the same translation of the deadline, preserves the flags. The
examples show why the relative timing of the two trials matters.
A timestamp-free read still requires a reproducible trigger and
deadline. The proofs stipulate two reliable, persistent flags and a
swap that preserves pre-write arrival times. Switching apparatus
that changes the optical paths or detector response requires its
own model. The recovery theorem concerns the sign of the arrival
difference. It gives no magnitude or physical attribution to frame
dragging.

## Theorems and reproducibility

| Lean module | Selected results |
|---|---|
| [SwapWindow](../lean/Thalion/SwapWindow.lean) | `useful_iff_window`, `sign_of_change`, `nat_window`, `counts_obstruction` |
| [SwapRecovery](../lean/Thalion/SwapRecovery.lean) | `decode_iff_window`, `signDetermined`, `reversed_eq_iff`, `lagRecovery_iff`, `identifiable_iff`, `tieIdentifiable_iff` |
| [SwapGeometry](../lean/Thalion/SwapGeometry.lean) | `useful_iff_outer`, `no_gap_iff`, `overlap_iff`, `total_width`, `unbounded_delays` |
| [SwapCalibration](../lean/Thalion/SwapCalibration.lean) | `wiring_collision`, `knownRouting`, `strictPairRecovery_iff`, `fixedDelayBudget`, `reusable` |
| [SwapExamples](../lean/Thalion/SwapExamples.lean) | `onlyUsefulDeadlines`, `blindCollision`, `isolatedTie`, `directionDelayCollision`, `commonDriftCollision`, `shiftedArrivalCollision` |

The [independent replay](../artifacts/json/swapped_ports_certificate_001.json)
evaluates 6,260 rational cases including both initial routings,
ties, interval endpoints and gaps. The [Lean demo](../lean/SwapDemo.lean)
evaluates the decoder on 5,144 tick inputs for comparison with a Python
oracle. The [full receipt](../artifacts/json/thalion_lean_spine_001.json)
contains the theorem types, source hashes and transitive axiom audit.
The general results use proofs checked by the Lean kernel.

```bash
python scripts/verify_swapped_ports.py --check
python -m unittest discover -s tests -v
python scripts/verify_lean.py --check
```

On the existing Termux setup, run `bash scripts/check_swapped_ports_termux.sh`.
The focused helper tests a fresh archive of the current commit in
Debian PRoot with Lean 4.16.0.

## Bounded common drift

The [bounded drift extension](BOUNDED_SWAP.md) allows the two arrivals to shift together between runs and proves the exact conditions for sign recovery.

# A single deadline read of two counter-propagating pulses

A fixed detector has two physical ports, A and B. Each sets a persistent
flag when its pulse registers. The observer inspects the flags once, at
deadline $D$ on the detector's own clock. The terminal record contains
no timestamps or order of earlier writes. The target is the sign of
$\Delta=t_+-t_-$, where $t_+$ and $t_-$ are the registration times of
the two **named directions**. A negative sign means the plus pulse
registered first. A wiring convention assigns directions to ports.

**One bit of directional calibration is necessary and sufficient** when
both wirings and both strict orders are possible, the terminal record
identifies which port fired, and exactly one pulse has registered. The
bit identifies the port assigned to plus. It is a property of the
detector and can be retained once for every trial with the same wiring.

## The deadline window

Let $e=\min(t_+,t_-)$ and $l=\max(t_+,t_-)$. Timely registration
includes equality with the deadline. The two flags have the following
behavior.

| Deadline | Set flags | What the terminal read allows |
|---|---|---|
| $D<e$ | Neither | Both orders give the same flags. |
| $e\le D<l$ | Exactly one | Its port identifies the earlier direction given the calibration. |
| $l\le D$ | Both | Both orders give the same flags. |

The middle interval is empty for a tie. At a tie, both flags turn on at
once. An observer separately given the equal-time promise knows the sign
is zero. A read of two equal flags by itself cannot certify a tie. The
same flags can occur for strict times outside the window.

The logical window theorem assumes only the stated order laws. The
executable tests use decidable comparisons. For integer ticks, the
admissible deadlines are the $|t_+-t_-|$ consecutive ticks starting at
$e$. No positive gap is assumed for the general theorem. A physical
clock must be able to sample inside the interval to observe one hit.
Choosing a deadline in advance that is guaranteed to work requires
some information about when the registrations will occur. The two-flag
decoder checks the window from the terminal flags themselves and
abstains if both flags agree. Under a supplied one-hit promise the
single flag for A already tells which port fired.

## A collision at the same deadline

Set $D=1/4$ second. Each row below gives a possible assignment of
direction and wiring. These exact times are illustrative inputs.

| $t_+$ | $t_-$ | Port assigned to plus | Flags at $(A,B)$ | Sign of $\Delta$ |
|---|---|---|---|---|
| $1/8$ s | $3/8$ s | A | `(1,0)` | Negative |
| $3/8$ s | $1/8$ s | B | `(1,0)` | Positive |
| $3/8$ s | $1/8$ s | A | `(0,1)` | Positive |

The first two rows prove the calibration lower bound. The physical
receipt and deadline coincide. Even knowing the unordered pair of
times leaves two opposite answers. Any calibration that gives both
wirings the same codeword preserves this collision. The two wirings
describe possible fixed configurations of the apparatus. The proof
does not require changing its wiring during a trial.

The first and third rows keep the wiring fixed and reverse the order.
The count is one in both cases. Even supplying the entire wiring leaves
a count-only decoder with identical inputs. The physical record needs
to preserve the distinction between `(1,0)` and `(0,1)`.

## The exact recovery criterion

Take any two distinct times and allow both assignments to directions.
Let $C$ encode the wiring alone and $P$ summarize the terminal flags.
For summaries with decidable equality, the Lean theorem
`PulseObstruction.strictPairRecovery_iff` says that a single decoder
can return the correct sign for **both orders at both wirings** exactly
when all three conditions hold.

1. The deadline satisfies $e\le D<l$.
2. $P(1,0)\ne P(0,1)$.
3. $C(\mathrm{normal})\ne C(\mathrm{swapped})$.

For the full port flags the second condition is automatic. For a
calibration alphabet of $N$ states this leaves the exact budget
$N\ge 2$, or $k\ge 1$ for $k$ binary digits. This counts the
directional information required in addition to the terminal port
measurement. The lower bound uses two possible wirings. If the wiring
is specified in advance, the decoder can encode its convention in its
design and needs zero additional calibration storage. For general
calibration data, `recoversAt_iff_split` gives the criterion in terms
of a decoder for the wiring without assuming decidable equality of
the codewords.

## Using one reference across trials

At setup, store the port assigned to the plus direction. This bit can
come from a known wiring specification or a separate reference pulse
sent in the known plus direction. In a trial with one hit, compare the
terminal active port with the stored port. A match means plus was
earlier, so the sign is negative. A mismatch means minus was earlier,
so the sign is positive. No trial needs a read before its deadline.
If calibration involves a separate setup measurement, that measurement
is an explicit resource.

Exchanging the labels A and B in both the reference and the terminal
record preserves the comparison. One stored reference works for an
arbitrary family of in-window trials with fixed wiring. Without
calibration, two such trials can still be compared for agreement of
their signs. If the wiring can drift independently of the setup,
the old reference and a terminal hit no longer suffice for absolute
sign recovery. The drift theorem exhibits opposite answers for
identical inputs to the decoder.

## What a timing comparison measures

Let $a_+,a_-$ denote optical arrival times and $r_+,r_-$ the separate
write delays. The instrument observes the ordering of
$t_+=a_++r_+$ and $t_-=a_-+r_-$. The measured difference equals
$(a_+-a_-)+(r_+-r_-)$. A common delay shifts the window and preserves
the sign. In a checked example, the plus and minus pulses arrive at
ticks 1 and 2. The plus write takes two ticks and the minus write is
immediate. At tick 2 only minus has registered. Thus the reported
registration order reverses the optical arrival order. Calibrating
direction alone leaves this uncertainty about optical propagation.

For two signals in the [one-AU deadline model](AU_SIGNAL_CUTOFF.md)
with simultaneous emission, equal transit times and equal write
delays, the registration times coincide.
A nonempty window requires a split. The
[gravitomagnetic time delay for a closed loop](https://arxiv.org/abs/gr-qc/0210015)
motivates a comparison of opposite directions. Here the times are
inputs to the theorem. Deriving their separation from a metric or
attributing it to a rotating source requires an independent physical
model and control of the instrument. No GR field equation, numerical
frame-dragging prediction or identification with the native G60 flux
is assumed in the proof.

The model specifies two successful finite registrations and persistent
flags. Timestamps, a latch that remembers the first arrival even after
both arrive, a lost pulse, a prior promise about the sign or a separate
directional channel would change the available information. The lower
bound applies to the specified terminal read and orientation-only
calibration. The window theorem places no restriction on which
mechanism caused the two times to differ.

## Lean proof map

| Module | Selected results |
|---|---|
| [PulseWindow](../lean/Thalion/PulseWindow.lean) | `exact_interval`, `one_iff_window`, `tie_empty`, `first_endpoint`, `last_endpoint`, `window_ticks`, `shift_sign`, `latency_reversal` |
| [PulseCalibration](../lean/Thalion/PulseCalibration.lean) | `receipt_flip`, `decode_iff_window`, `knownOrientation`, `recoversAt_iff_split`, `stateBudget_of_window`, `bitBudget_of_window`, `bitBudget` |
| [PulseObstruction](../lean/Thalion/PulseObstruction.lean) | `strictPairRecovery_iff`, `pairRecovery_iff`, `outside_window_impossible`, `outside_tie_collision`, `count_impossible`, `summaryDecode_correct` |
| [PulseReference](../lean/Thalion/PulseReference.lean) | `reusableAt`, `relabel`, `relativeOrder`, `stable_iff`, `drift_obstruction` |

## Reproduce the checks

The [independent replay](../artifacts/json/pulse_calibration_certificate_001.json)
tests 4,198 exact rational schedules with wiring assignments, including
both endpoints, ties and subsecond gaps. It enumerates all four
binary calibration encoders and every binary sign decoder on the
one-hit input. Both injective encoders work with the port read. No
encoder works with the count. The [Lean demo](../lean/PulseDemo.lean)
evaluates the flags and decoder on 2,662 inputs, checked against
a Python oracle. This execution is
separate from the kernel proofs. The [full receipt](../artifacts/json/thalion_lean_spine_001.json)
records the source hashes, theorem types and axiom dependencies.

```bash
python scripts/verify_pulse_calibration.py --check
python -m unittest discover -s tests -v
python scripts/verify_lean.py --check
```

With the existing Debian PRoot and ARM64 Lean 4.16.0 installation,
run `bash scripts/check_pulse_calibration_termux.sh` from Termux.
It checks a fresh archive of the current commit and prints the main
theorem statements and their axiom dependencies.

## Recovering the order before the write delays

The [two-run port swap](SWAPPED_PORTS.md) routes each direction through
each physical port once. It gives an exact condition under which
fixed port delays allow the true arrival order to be determined.

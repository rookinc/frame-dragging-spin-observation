# Swapping ports with bounded common drift

The detector reads two persistent port flags at the same elapsed deadline
in each run. Plus goes to A first and B second. Minus takes the other
port. Both arrival times in the second run shift by the same signed
amount $s$, with $|s|\le\varepsilon$. This preserves the arrival gap
and its sign. Flags are reset between runs. Each port has a fixed
nonnegative write delay, unknown to the decoder. The two delays can
differ arbitrarily. The full classifier ranges over all fixed delay
pairs, including equal delays. It uses the known routing, deadline
and drift bound. It receives no timestamps, shift measurement or
write-delay values. The formal time domain is nonnegative integer
ticks on a common grid. The drift can have either sign.

## What the receipt alone establishes

With positive drift tolerance and ties admitted, there are exactly two
receipts certifying a strict order. Read flags in physical port order
(A,B) and keep the run order.

| Run 1 | Run 2 | Certified arrival order |
|---|---|---|
| `10` | `01` | Plus first |
| `01` | `10` | Minus first |

For the first row, let $p,m$ be the first-run plus and minus arrival
times. At A the flags imply $p<m+s$. At B they imply $p+s<m$.
Thus $m-p>|s|$. Each comparison uses the same physical delay twice,
and the two comparisons constrain opposite signs of the shift.
The second row has the reversed inequalities. The proof of necessity
considers all compatible orders, including ties. This is the theorem
`unrestricted` with at least one tick of allowed drift. If the drift
bound is zero, the [repeatable-run theorem](SWAPPED_PORTS.md) applies.

The two-pattern rule also has a direct necessity argument if the
observer is told the delays are unequal but neither value is given.
For a realized strict order with unchanged flags, exchanging the runs
and reversing the directional order preserves the receipt. If both
ports change in the same sense, reversing directions and exchanging
the delays preserves the receipt. If just one port changes, a tie
can reproduce it. Place the tied arrivals at 0 in the run where the
changing port fires and at 1 in the other run, and give that port
delay $D$. The unchanged port can have delay $D+1$ for two blanks
or zero for two hits. In the latter case $D\ge1$ since a strict
history has a later arrival registering there in one run. These
constructions keep delays unequal. This argument concerns attribution
of a strict sign on a realized receipt.

## If the experiment guarantees a positive minimum gap

Let $G>0$ be a public lower bound for the arrival gap in **every**
admissible history, excluding ties. The original changed-port rule
is uniformly sound on informative reads **if and only if**
$\varepsilon\le G$. At equality the drift can hide a transition
but cannot reverse one. If neither flag changes, reversing directions
and exchanging the two runs preserves the observations and negates
the shift. The drift bound still holds, and both orders remain possible.
The arrival gap of the actual run alone supplies no public promise
about competing histories.

For any $0<g<\varepsilon$, choose $D=g$ and port delays $0,g+1$.
In one world the first arrivals $(p,m)$ are $(g,2g)$, in the other
they are $(g,0)$. Shift both arrivals by $+\varepsilon$ in both
worlds. The two receipts are `10 → 00` in both worlds. At the smallest
integer violation, $g=1$ and $\varepsilon=2$, the second arrivals are
$(3,4)$ and $(3,2)$. The true orders are opposite. The obstruction
persists even if the shift, delays and absolute gap are disclosed.
The theorem `sharp` checks the parameterized collision, and
`margin_iff` uses it for the converse.

Below the uniform margin, particular reads can still certify a strict
sign. For an exact test with any public $G>0$, `certificate_iff`
checks which of the two orders can generate the four flags. Use $G=1$
for all strict pairs on the integer grid. For a candidate plus-first
order there is a canonical witness with gap $G$. Take the earlier
time $x$ in run 1 to be $G+1$ if A changes from clear to set, and
zero otherwise. Take the earlier time $y$ in run 2 to be $G+1$ if B
changes from set to clear, and zero otherwise. Test $|x-y|\le\varepsilon$.
For each port check whether one nonnegative delay produces its two flags
from those arrivals. Two blanks are always possible. Two hits require
both arrivals at or before $D$. A single hit requires its arrival
to be timely and strictly earlier than the blank's arrival at that
port. Reverse the run records to test minus first. Exactly one feasible
order certifies its sign. `fits_iff` proves completeness of the canonical
test over unbounded times and delays. `tie_iff` supplies a separate
tie test, and `certain_iff` includes all three signs.

## Choosing a deadline before observing the drift

Suppose plus is earlier, first arriving at $x$, with gap $g$.
Write $a,b$ for the delays of A and B. In run 2 the earlier instant
$y$ ranges from $L=\max(0,x-\varepsilon)$ to $H=x+\varepsilon$.
With ties admitted as competitors and positive drift tolerance, a
deadline guarantees a plus-first certificate for **every** allowed
shift exactly when

$$
\max(x+a,H+b)\le D<\min(L+g+a,x+g+b).
$$

This follows by requiring the two plus writes to finish and both minus
writes to remain pending, including at the extreme shifts. An empty
interval means no such deadline. Exchange the ports for minus first.
The schedule parameters enter this planning test. The receipt classifier
can recognize a decisive outcome without knowing them.

Under the public margin $g\ge G\ge\varepsilon$ one changed port suffices.
For a realized $y$ the useful deadlines are
$[x+a,y+g+a)\cup[y+b,x+g+b)$. For a guarantee over all shifts,
`robustDeadline` checks the smallest $y$ at which B could fail.
If $x+g+b\le D$, set $z=L$. Otherwise set
$z=\max(L,D+1-b)$ with subtraction truncated at zero. The deadline
works for every shift exactly when $z>H$ or $x+a\le D<z+g+a$.
The first alternative means B always works. In the second A works
whenever B fails. Setting $\varepsilon=0$ gives the original union.

## Check the proof

[BoundedSwap.lean](../lean/Thalion/BoundedSwap.lean) contains the
kernel proofs. The [finite replay](../artifacts/json/bounded_swap_certificate_001.json)
compares forward schedules to the inverse tests for all 16 receipts,
gap floors 1 through 3, drift bounds 0 through 4 and deadlines 0
through 6. The optional Lean comparison executes the same cases.
The finite replay supplements the unbounded proofs.

```bash
python scripts/verify_lean.py --check
python scripts/verify_bounded_swap.py --check --lean
python -m unittest discover -s tests -v
# Existing Termux setup
bash scripts/check_bounded_swap_termux.sh
```

The tick unit may be chosen to represent rational schedule parameters.
The finite classifier uses integer successors and assumes that grid
for the alternative histories too. No physical jitter bound, continuous
time classifier or frame-dragging measurement is inferred. Independent
shifts for the two directions and drift of the port delays fall outside
the model.

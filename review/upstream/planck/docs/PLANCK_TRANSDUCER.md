# Exploring Planck measurement through the registered transducer

This experiment uses the existing native G9000 transport, the existing carried-bit clock, and the existing two-unit XOR encounter. Its result is an exact statement about an instrument interface: a whole-number output can discard a fractional distinction, while a completed joint receipt retains it.

The unit is initially symbolic. Assigning that unit a physical Planck length or Planck time is an additional calibration. No physical distance below the Planck length, physical clock below the Planck time, or physical quantization law is demonstrated here.

## 1. The actual chain of operations

The native replay reconstructs the G9000 successor F and alternating color c from the authenticated signed incidence certificate. A carried bit b is updated using the departure color:

$$
(s,b)\longmapsto(Fs,\ b\mathbin{\mathrm{xor}}c(s)).
$$

Since c(Fs) is the complement of c(s), the projected pair

$$
(v,t)=(c(s),b)
$$

updates by the existing Thalion turn:

$$
r(v,t)=(v\mathbin{\mathrm{xor}}1,\ t\mathbin{\mathrm{xor}}v).
$$

The existing Lean theorem **AlternatingClock.digits_run** proves this correspondence for every duration, given the alternating-color law. The existing G9000 clock supplies that law for its declared native transport. This experiment also checks the correspondence directly against the pinned incidence data.

Starting at phase 00, the projected cycle is 00, 10, 01, 11, then 00 again. Its encoded value is v + 2t. It records phase modulo four. For a general starting phase, the phase after n steps is the initial phase plus n, modulo four; the initial phase cannot be silently discarded.

The existing local observation reads v. To read t, the experiment uses the actual declared joint encounter with a ready receiver B = 00:

$$
K(A,B)=(A,\ (v_B\mathbin{\mathrm{xor}}t_A,t_B)).
$$

The receiver then visibly reports t_A. This is the previously declared coupling with access to the retained bit. Each terminal test uses a prepared ready receiver; no hidden local operation or alternative observer is substituted.

Relevant implementations are [finite.py](../thalion/finite.py), [Encounter.lean](../lean/Thalion/Encounter.lean), [AlternatingClock.lean](../lean/Thalion/AlternatingClock.lean), and [verify_g9000_elapsed.py](../scripts/verify_g9000_elapsed.py).

## 2. A whole-number detector with an exact fractional distinction

Declare, for this experiment, that two model events represent one symbolic unit U. On the prepared first-cycle window 0 <= n < 4, the encoded measurement coordinate is n/2. This is a rational encoding by integers, not natural-number floor division.

Let Q be the receiver's visible bit after coupling, interpreted as a natural number. Let R be the sender's visible bit, also interpreted as a natural number. Then

$$
Q=\lfloor n/2\rfloor,\qquad R=n\bmod2,\qquad n=2Q+R.
$$

| Events n | Sender (v,t) | Receiver read Q | Retained joint read R | Coordinate in U |
|---:|---|---:|---:|---|
| 0 | 00 | 0 | 0 | 0 |
| 1 | 10 | 0 | 1 | 1/2 |
| 2 | 01 | 1 | 0 | 1 |
| 3 | 11 | 1 | 1 | 3/2 |

The two-event and three-event experiments produce the same receiver-only observation, Q = 1. Their joint observations are (1,0) and (1,1). Thus

$$
\frac{L}{U}=Q+\frac R2
$$

is recovered exactly from the joint receipt on the admitted window. It is a whole number precisely when R = 0.

This is an operational use of the transducer's retained distinction. Integer output does not establish that the quantity encoded at its input was a whole number. It establishes a whole-number result only when the residual condition is supplied or proved.

For n >= 4, the two-bit endpoint alone reconstructs n modulo four. The all-duration law is

$$
2Q+R=n\bmod4.
$$

Consequently the first-cycle quotient Q must not be presented as an unbounded event counter. At n = 4 the local receipt returns to 00.

## 3. What the native replay checks

The replay examines all 9,000 native starting states at durations 0 through 20 inclusive: **189,000 terminal observations**. It compares native color and carried bit with repeated calls to the existing finite turn, and checks the explicit receiver coupling and completed receipt. An initialized elapsed register is updated through the existing modulo-twenty clock API.

For native start zero, selected rows are:

| Events | Native endpoint | Thalion state | Ready receiver read | Elapsed register |
|---:|---:|---|---:|---:|
| 0 | 0 | 00 | 0 | 0 |
| 1 | 2280 | 10 | 0 | 1 |
| 2 | 4088 | 01 | 1 | 2 |
| 3 | 5408 | 11 | 1 | 3 |
| 4 | 7200 | 00 | 0 | 4 |
| 5 | 480 | 10 | 0 | 5 |
| 10 | 488 | 01 | 1 | 10 |
| 15 | 8 | 11 | 1 | 15 |
| 20 | 0 | 00 | 0 | 0 |

At twenty events, the native endpoint and these finite registers all return to their initial values. They do not distinguish zero elapsed events from twenty. An absolute elapsed counter needs a duration bound, a wrap record, or additional storage.

The incidence replay concerns the native spatial transport. The XOR encounter remains the declared finite coupling; native four-flux coupling matrices are not replayed by this experiment.

The deterministic [replay receipt](../artifacts/json/planck_transducer_001.json) records the exact input and implementation hashes, checks, and examples. Run:

    python scripts/explore_planck_transducer.py --check

Omitting the check option regenerates the receipt.

## 4. External calibration is information too

The current native transition and readout do not contain a duration, length, energy, or Planck-unit calibration parameter. Attach an explicit positive rational label alpha for the duration of one model step in a chosen reference time unit. A run of n steps is then assigned duration n alpha.

| External duration per model step | Three-step duration | Native three-step run |
|---|---|---|
| 1/2 reference unit | 3/2 reference units | Same |
| 1 reference unit | 3 reference units | Same |
| 2 reference units | 6 reference units | Same |

These are alternative calibration assignments. They do not represent three durations measured by the native model. The replay keeps every transition and native receipt identical across these assignments and computes the labels with exact rational arithmetic.

The factorization obstruction is precise. If an observation ignores a calibration parameter, but the requested dimensional value changes with that parameter, the value is not constant on the observation's fibers. The repository's observation theorem then prevents a decoder from recovering that value from the observation alone.

The new Lean module instantiates this obstruction using two positive natural calibrations, 1 and 2, on the same nonzero run. The rational labels in the replay illustrate a wider encoding family; the formal obstruction does not claim a real-number or empirical calibration theorem.

Calling the reference unit a Planck unit supplies a name. Establishing that physical assignment requires a relation to a calibrated reference or a separately justified physical law. The existing frame and port calibrations supply orientation and routing distinctions; their types do not supply SI or Planck scale.

## 5. A concrete candidate connection to Planck's action constant

The existing formal flux-square encoding assigns the four states the integer coordinate pairs (1,0), (0,1), (-1,0), and (0,-1). Write these as the Gaussian integers

$$
z\in\{1,i,-1,-i\}.
$$

The existing turn acts as z -> iz, and the reflection acts by complex conjugation. From the prepared phase origin, z_n = i^n. This is an exact representation of the transducer using integer pairs.

Quantum path amplitudes carry an action-dependent phase, as in [Feynman's original formulation](https://authors.library.caltech.edu/records/9h858-5hv71). A specific physical bridge to investigate would identify the held-reference transducer phase with a measurable relative action phase:

$$
z_n=\exp(i\Delta S_n/\hbar).
$$

Under that additional correspondence, the exact implication is

$$
\Delta S_n\equiv\frac{n h}{4}\pmod h,\qquad h=2\pi\hbar.
$$

This is a candidate action readout modulo h. A common global quantum phase is unobservable; the bridge must involve a specified coherent comparison, with other phase contributions accounted for. The formal flux encoding alone supplies neither that quantum state nor its measurement law.

Endpoint phase does not establish exactly h/4 action per event. It leaves an arbitrary integer multiple of h undetermined. Assigning one additional h to each four-event circuit needs a separate lift or history law. The sign above follows the existing counterclockwise turn convention.

This gives a concrete Planck question for the transducer: can an admitted physical encounter establish that relative-phase correspondence and retain the action branch? The result would concern action first. Converting it to a characteristic length still needs further physical relations.

## 6. What a physical Planck calibration would have to connect

The conventional Planck scales combine causal speed c, quantum action scale hbar, and gravitational coupling G:

$$
\ell_P=\sqrt{\frac{\hbar G}{c^3}},\qquad
t_P=\frac{\ell_P}{c},\qquad
E_P=\sqrt{\frac{\hbar c^5}{G}}.
$$

These are unit definitions. Their expressions do not impose an integer spectrum for lengths, durations, or energies. The CODATA tables give their SI values and uncertainties; G remains measured, so the SI conversions of the Planck length and time carry uncertainty. See [CODATA 2022, published 2025](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf), Table XXXIII.

Here is a conditional algebraic target for a future physical interpretation of one specified process. Suppose its matched characteristic length, duration, and energy satisfy

$$
\ell_0/\tau_0=c,\qquad
E_0\tau_0=a\hbar,\qquad
\frac{GE_0}{c^4\ell_0}=b,
$$

where a and b are independently specified positive dimensionless factors. Then

$$
\ell_0=\sqrt{a/b}\,\ell_P,\qquad
\tau_0=\sqrt{a/b}\,t_P,\qquad
E_0=\sqrt{ab}\,E_P.
$$

The first two relations alone remain unchanged under

$$
(\ell_0,\tau_0,E_0)\longmapsto
(s\ell_0,s\tau_0,E_0/s),\qquad s>0.
$$

Thus they do not select an absolute length. The gravitational condition can select it only when b is independently fixed. Merely defining a and b from the unknown quantities reexpresses the unknown scale.

The matching of physical quantities is another premise. If the gravitating energy is chi times the energy in the dynamical relation, and the gravitational localization radius is rho times the step length, the result becomes

$$
\ell_0^2=\frac{\chi a}{\rho b}\,\ell_P^2.
$$

The transducer does not currently supply a, b, chi, or rho as physical measurements. Its preserved quadratic form is an algebraic invariant; an energy interpretation needs an explicit physical assignment.

An energy-time product also does not by itself supply a registered clock tick. For example, the Margolus-Levitin orthogonalization bound uses mean energy above the ground state under a specified quantum evolution. It is an inequality, not a claim that every operation lasts one Planck time. That dynamical energy cannot silently be identified with gravitating energy. See [Margolus and Levitin, The maximum speed of dynamical evolution](https://arxiv.org/abs/quant-ph/9710043).

These characteristic-scale equations are mathematical deductions written here for research planning. They are not new native laws, and they are not part of the new Lean proof.

## 7. Formal and experimental evidence

[PlanckTransducer.lean](../lean/Thalion/PlanckTransducer.lean) uses the existing turn, iteration, encoding, receiver coupling, and observation-factorization machinery. It proves the all-duration modulo-four readout, first-cycle quotient and remainder reconstruction, the two/three-step receiver collision, the zero-remainder criterion, endpoint wrap ambiguity, and the external-calibration factorization obstruction.

The full proof audit records all 22 new theorem signatures and 32 safe declarations in this namespace. Their only transitive logical axioms are propext and Quot.sound. The complete spine now has 1,159 explicit source theorems and 3,111 audited safe declarations. Run:

    python scripts/verify_lean.py --check

The replay is an exact finite computation; the Lean statements supply their separately specified general mathematical claims. Neither substitutes for physical calibration.

The resulting instrument contract is concrete: keep the model event count or phase, the residual distinction, the admitted duration window or wrap record, and the physical calibration as explicitly accessible parts of the apparatus. Whole-number measurement is then a property to prove for that contract, while exact arithmetic remains available throughout.

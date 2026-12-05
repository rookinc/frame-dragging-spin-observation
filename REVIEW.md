# How to scrutinize the argument

Read the [complete manuscript](presentation/ARGUMENT.md), including the proofs, counterexamples, physical models, appendices and bibliography. For the original notation and equation numbers, upload the [verified source archive](dist/frame-dragging-spin-observation-overleaf.zip) to Overleaf. The [claim ledger](paper/CLAIM-LEDGER.md) records which results are imported, newly proved, computed, or conditional.

## Six places to try to break it

| Claim under test | What to check | What a failure would change |
|---|---|---|
| A requested answer can be decoded exactly when it is constant on observation fibers. | Inspect the [theorem and proof](paper/sections/observation.tex). Vary calibration while holding the entire observed transcript fixed. For one-shot stochastic recovery compare positive supports, including all interventions. | A pair of admissible inputs with the same receipt and different answers disproves a proposed decoder. Its existence does not refute the factorization theorem. |
| With fixed start, each G60 endpoint occurs with every primitive character value. | [Read the short permutation verifier](paper/native-audit/check_phase_fibres.py). It checks 57,600 group products and 14,400 start–end–phase cells. A second [coset calculation](paper/independent/check_phase_cosets.py) uses the zero-phase kernel. | A missing cell, multiplicity other than one, or failed character product invalidates the bijection. The claim applies to 240 admitted actors. It does not identify the whole walk. |
| An actual marked flux plane gives the four-phase norm table. | Check the [factor vectors, sign choices and response](paper/product-replay/witness.json), [independent rational implementation](paper/product-replay/crosscheck.py), and [argument](paper/sections/product.tex). Both factors must be fixed separately for the stronger witness. | Matching only the norm or the dimension cannot establish the generator identities. The two proposed complex extensions agree on the real table but differ under an independently implemented quarter-phase bias. |
| A controlled swap certifies arrival order under the stated margin. | [Replay the original protocols](review/check_imports.py), including the equality case and the collision above the margin. Keep physical-port delays fixed under the routing intervention. | A changed-port receipt compatible with both strict orders at the promised margin would defeat the certification theorem. A deadline that yields no change is already allowed. |
| The analyzer norm, joint law and native maps have distinct contracts. | [Read the analyzer argument](paper/sections/analyzers.tex) and [recompute it](paper/scripts/analyzer_replay.py). Freeze Bob's setting and vary Alice's. Inspect which actors preserve the selected tensor sector and the rank of the constrained intertwiner. | A remote setting in a readout defeats that local implementation. A state attaining a norm gives no preparation or sampling law. |
| One signed clock delay does not identify source angular momentum when apparatus rotation can vary. | Inspect the [guided Kerr calculation and zero-spin collision](paper/sections/physical.tex). Compare proper times while holding the published mass and radius fixed. | Additional observations of apparatus motion can separate the histories. A failure of the prescribed geometry limits its physical application. |

## Run the checks from the public checkout

Use Python 3.11 or later with NumPy, SciPy and SymPy. For the proof builds use Lean 4.16.0. These commands use the data in this repository.

```bash
(cd dist && sha256sum -c frame-dragging-spin-observation-overleaf.zip.sha256)
(cd paper && python3 package.py --check && python3 run_demo.py --full)
python3 review/check_imports.py
(cd review/lean && lake build)
bash paper/proofs/verify-portable.sh
```

The [import replay](review/replay-receipt.txt) checks the historical producers' exact input digests and output. The [public Lean build](review/lean-build.txt) checks the additional dependency set for the timing, clock and calibration results. The [portable audit](paper/receipts/portable-lean-check.txt) checks the extension's allowed logical axioms. The [full upstream spine receipt](artifacts/json/thalion_lean_spine_001.json) records a broader historical build; the unrelated upstream project is outside this public snapshot.

## Boundaries and corrections

The published data establish finite correspondences and obstructions. A physical source coupling, coherent comparison instrument and operationally justified preparation remain open. The missing Program 03 Audit 021 input prevented a fresh aggregate Audit 022 replay. The [source inventory](paper/SOURCE-INVENTORY.md) identifies that dependency and distinguishes archived evidence from independent replay. Some historical sources require separate access.

For a correction, [open an issue](https://github.com/rookinc/frame-dragging-spin-observation/issues). Identify the commit, the claim, the admissible inputs, and the actual readout. For a computational discrepancy include the smallest reproducer you have, the command, software version, expected output and observed output. A disputed physical premise can be reported independently of an arithmetic or Lean failure.

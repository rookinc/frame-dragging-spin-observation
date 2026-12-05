# Frame Dragging, Spin, and the Conditions of Observation

Reserved Zenodo DOI: [10.5281/zenodo.24868800](https://doi.org/10.5281/zenodo.24868800).

Upload **frame-dragging-spin-observation-overleaf.zip** as a new Overleaf project. Its main file is **main.tex** at the archive root. Use pdfLaTeX and BibTeX. The numerical tools and Lean are used only for reproducing research results. They are not required for typesetting.

The [handoff](HANDOFF.md) states the strongest result, the obstruction and the next proposed test. Use the [claim ledger](CLAIM-LEDGER.md), [source inventory](SOURCE-INVENTORY.md) and [adversarial review](audit/adversarial-review.md) to audit individual claims. The manuscript follows the December 5 CoRI quantitative paper's author block, imprint, territory, working-paper status and numeric bibliography. The historical specification is preserved at its cited revision.

## Run the demonstrator

With Python 3.11 or later and NumPy, SciPy and SymPy installed, run these commands from the extracted archive root. The optional PNG regeneration also uses Matplotlib.

```bash
python3 run_demo.py
python3 run_demo.py --full
python3 scripts/coherent_reference.py --plot --out /tmp/thalean-screen
```

The first command checks the deterministic and stochastic examples, registered timing, native endpoint fibers, spatial and product witnesses, quadratures, and the analytic gravity example's numerical evaluation. The full run also executes the original native replays and exact analyzer/rank tests. There is no sampling or random seed, no fitted coupling, and no network access is needed by these scripts. Optical CSV values and the SI example are floating-point evaluations of printed formulas. See the [native replay instructions](native-audit/REPRODUCE.md) for the numerical rank check's tolerance. The exact analyzer checks reconstruct the conference matrix, probability table, gauges, original local-response census and exceptional actor contracts from the included data.

## Recheck the proofs

The standalone checker includes the pinned source dependency subset, both extension modules and five corollaries. Install the official Lean 4.16.0 toolchain and ensure its `lake` executable is on the search path.

```bash
bash proofs/verify-portable.sh
```

For the original repository-wide check on the delivered revision run the following commands from the **repository** root. For an existing clone, fetch and select the dedicated branch `codex/frame-dragging-spin-observation` first.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/verify_lean.py --check
python3 paper/frame-dragging-spin-observation/scripts/extract_frame_spin_audit.py . \
  --check paper/frame-dragging-spin-observation/receipts/frame-spin-proof-receipt.json
python3 paper/frame-dragging-spin-observation/demo/replay_timing_sources.py .
```

The timing verifier needs the four pinned commits available locally. The finite-machine test suite passed 82 tests during this work. The full receipt lives under `artifacts/json/thalion_lean_spine_001.json` in the repository. The focused theorem and axiom receipt is included here. Python integer checks, analytic arguments and model assumptions are not counted as Lean declarations.

## Package checks

Run `python3 package.py --check` from the extracted archive root. It verifies paths, citation keys, local manuscript inputs and manifest hashes. Run `python3 package.py --output /tmp/frame-dragging-spin-observation-overleaf.zip` to create a deterministic archive from the same files. The upload contains no PDF. The TeX and bibliography were checked locally without creating a PDF. Overleaf rendering and visual page inspection were not performed.

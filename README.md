# Frame Dragging, Spin, and the Conditions of Observation

Reserved Zenodo DOI: [10.5281/zenodo.24868800](https://doi.org/10.5281/zenodo.24868800).

**Transport, Registered History, and Observable Correlations in the Thalion**  
Scott Allen Cave · Center of Recursive Inquiry (CoRI) · December 5, 2026

**[Read the complete argument on GitHub](presentation/ARGUMENT.md)** · **[Review the claims and run the checks](REVIEW.md)**

[Download the Overleaf ZIP](dist/frame-dragging-spin-observation-overleaf.zip) · [Read the research handoff](paper/HANDOFF.md) · [Inspect the claim ledger](paper/CLAIM-LEDGER.md)

The paper proves when a native phase is recoverable from registered history, constructs a reference-sensitive comparison on an actual finite flux plane, and identifies two physical extensions that agree on the real data and differ under a calibrated phase bias.

The [manuscript](paper/main.tex), [source inventory](paper/SOURCE-INVENTORY.md), [audit](paper/audit/adversarial-review.md), [Lean proofs](paper/proofs), and offline demonstrator are included. To reproduce the results from this public checkout, enter the paper directory and follow its [instructions](paper/README.md).

```sh
cd paper
python3 package.py --check
python3 run_demo.py --full
bash proofs/verify-portable.sh
```

The portable Lean checks run on Lean 4.16.0. The full upstream proof receipts are in [artifacts/json](artifacts/json). Commands in the paper README for the original repository-wide test suite refer to the upstream Thalion checkout. This public repository contains the paper-specific project and its replay inputs.

The original research package came from Thalion revision `ce2347919d21931c3fa74c9d5588cec1a5b3efb1`. Its [SHA-256 checksum](dist/frame-dragging-spin-observation-overleaf.zip.sha256) can be verified from the dist directory.

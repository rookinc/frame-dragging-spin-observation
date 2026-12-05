#!/usr/bin/env python3
"""Replay the archived NRR-043 source with pinned native actions."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

INPUTS = Path(__file__).resolve().parent / "inputs"


def main():
    bundle = json.loads((INPUTS / "g60_native_generator_input_bundle_001.v1.json").read_text())
    a, b = [np.array([bundle[f"relabeled_involution_{label}_current_labels"][str(i)]
                      for i in range(60)]) for label in ("a", "b")]
    deck = {"a": a, "b": b, "ab": a[b]}
    with np.load(INPUTS / "native_g60_signed_cochain_actions_005.npz") as data:
        permutations = data["vertex_target"]
    rows = []
    for i, g in enumerate(permutations):
        mapping = {label: next(name for name, target in deck.items()
                               if np.array_equal(g[d], target[g])) for label, d in deck.items()}
        rows.append({"automorphism_index": i, "permutation": g.tolist(), "deck_action": mapping})

    with TemporaryDirectory(prefix="trc-grav-nrr-") as scratch:
        root = Path(scratch)
        native = root / "native.json"
        cache = root / "cache.json"
        native.write_text(json.dumps({"deck": {k: d.tolist() for k, d in deck.items()}}))
        cache.write_text(json.dumps({"measurements": {"automorphism_rows": rows}}))
        data = root / "artifacts" / "npy"
        data.mkdir(parents=True)
        face_geom = "native_g60_four_flux_face_geometry_017.npz"
        (data / face_geom).symlink_to(INPUTS / face_geom)
        subprocess.run([sys.executable, "-B", str(INPUTS / "nrr043_spatial_quarter_turn_intertwiner.py"),
                        "--root", str(root), "--native", str(native), "--cache", str(cache)], check=True)


if __name__ == "__main__":
    main()

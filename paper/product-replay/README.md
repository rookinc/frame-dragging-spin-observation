# Four native address preparations

Run `python3 product-replay/replay.py --check` from the package root (Python and NumPy). Run without the flag to regenerate `witness.json`. All five upstream inputs and all four flux coordinate vectors are included. `sha256sum -c INPUTS.sha256` from this folder checks the complete replay set.

The script first tests the tensor criterion in increasing cache-index order, with signs (++,+−,−+,−−), and stops at the first nonzero output. A separate literal-factor test covers the four identity sectors to resolve the historical claim about two individually fixed factors. No other group candidate is tried. Neither check optimizes the physical readout or interprets a sign as an experimental observation.

## Producer and inputs

| Vendored path | Unchanged source and selection |
|---|---|
| inputs/audit173.json | `xi_native_v4_d8_gamma16_expansion_173.v1.json`, Audit 173 v1.0, named by A10 section 8. Its status is `theorem_candidate_pass`. This replay uses its selected marking and the named cache hash. Library record `libfile_a47faccc2c1c8191bceda2b9e233bb28`. |
| inputs/cache.json | `rookinc/order-4-dodecahedral-residue`, commit `e1bf21ca3ab700f69432852436f092442f8b46bd`, `artifacts/json/native_g60_automorphism_deck_cache.v1.json`. Cache SHA matches Audit 173's dependency. |
| inputs/signed-actions.npz | CMB-DATUM-008 package, `inputs/signed-actions.npz`, unchanged upstream `rookinc/native-g60-hodge-mechanics`, `artifacts/npy/native_g60_signed_cochain_actions_005.npz` at `4769486d7785c21530716d89e253f966f1dc5ab9`. Signed NPZ is loaded with pickle disabled. The stored floating tolerance is unused. |
| inputs/provenance.json | CMB-DATUM-008 `inputs/provenance.json`, source-to-package crosswalk. |
| inputs/orbit19.json | A2 companion `four_flux_scaling_certificate.zip`, `orbit19_exact_certificate.json`, digest f95e81ebfe404b30bcba3c5be7b47d058795577d9dbdc1f035c582cae8ca8b92. It identifies upstream `rookinc/native-g60-hodge-mechanics` at `36d83d8a3a6a74a46a9f9a4bbd5c17d204d1e0c1` and source artifact paths/digests in its header. |
| witness.json | New integer replay on the above files. All listed vector entries are native oriented-edge coordinates, in order 0 to 119. A common positive denominator applies to each printed integer array. R means left action; all inputs and outputs retain zero coordinates. |

The full group classification, all claims of historical Audit 173, and an autonomous physical preparation are outside this replay. Literal deck 326 is explicitly checked to fix the images of the three relevant projectors. All sign and projection arithmetic uses Python arbitrary-size integers. Small indices, signed permutations and incidence array comparisons use machine integers with entries of magnitude at most 479. All observational statements refer to the two supplied readout references. Finiteness and a Lie-group notation do not establish a physical spin operation.

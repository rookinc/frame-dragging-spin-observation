# Proof crosswalk

Lean 4.16.0, official release commit 128a1e6b0a82. No external Lake packages. The base is rookinc/thalion at 5221a4a656649c868d88b5ea14e1c1c17fc3f162. The namespace prefix for the two new files is Thalion.FrameSpinObservation.

| Result | Lean theorem | Contract and boundary |
|---|---|---|
| Reversed path transport | Path.reverse_transport | Typed generators with explicit two-sided inverses. No differentiable connection is presupposed. |
| Reversal and involutions | reversal_iff, involution_readout | Pointwise square test before readout. An arbitrary readout can erase a state difference. |
| Test a family of edge intertwiners | reference_edge_iff | Chosen root paths in both systems, one root map, two-sided inverse laws. |
| Square obstruction | square_constraint, involution_to_quarter_zero | Image lies in the target square's fixed set. For the integer plane quarter-turn that set is zero. |
| Supplemental alphabets | supplemental_iff_embeddings | For every observation fiber its attainable answer set embeds into K iff some free encoder X to K admits a decoder. Finite maximum of fiber answer counts follows by elementary counting, including maximum zero for empty source if empty alphabets are allowed. Classical choice can select witnesses. |
| Transcript identification | transcript_recovery_iff, equal_law_obstruction, equal_event_mass | Exact zero-error recovery on positive supports iff any common transcript has the same target. Event sums use integer masses with a common denominator. Support can also be represented by indicator weights. Distinct laws can overlap. |
| Registered machine comparison | turn_intertwines, reflection_intertwines, registered_reversal | State order (0,0),(1,0),(0,1),(1,1) corresponds to 1,i,-1,-i. The four-state model's j is real-linear conjugation. |
| Decorated G9000 | g9000_intertwines | Native five-frame F, fixed alternating color from G9000Clock, retained departure-color XOR bit. |
| Bare spatial comparison | Spatial.spatial_turn, Spatial.spatial_intertwines, Spatial.deck_phase, Spatial.deck_phase_changes | Twisted native pair exchange T and fixed least-index origin in each four-cycle. This chart is computable given the full labelled pair. It is not a spin transport. |
| Sharp deck-readout loss | Spatial.no_deck_invariant_read, Spatial.deck_bit, Spatial.one_bit_for_deck_pairs | Any B-invariant observation loses the phase sign. If its fibers are exactly the deck pairs, a single high phase bit is necessary and sufficient with an unrestricted encoder. |
| Ideal reference responses | signed_reference_identity, quarter_invariant, real_reference_collision, axial_reference_noninjective, two_axial_references, off_axis_reference | Exact two-coordinate Gaussian integer witnesses. Two references suffice under the axial restriction, one off-axis reference 1+2i suffices when admitted. Neither construction addresses one-shot tomography. |

## Source actors

The certificate input is verification/data/g9000/orbit19_exact_certificate.json, SHA-256 f95e81ebfe404b30bcba3c5be7b47d058795577d9dbdc1f035c582cae8ca8b92. Base scripts/verify_g9000_orbits.py rebuilds vertex actions from signed edge incidence, regenerates the embedded tables, and checks their bytes. The new standalone replay takes the same JSON, reconstructs permutations 326 and 65, independently enumerates all 1,800 row indices, and enumerates all 900 deck fibers. The SHA-256 of the 1,800-byte phase exponent table is 3956394794672fe0df3f7e78ccdebab95019532927e153425c3d09048915fdd0.

Use the receipt's exact source hashes and theorem types for verification. A complete transcript may include any registered settings, interventions, ordered outcome sequences, and apparatus metadata. No sampling independence enters the support theorem. Bounds for all phases and physical source laws remain outside the Lean signature.

The supplementary paper module SpatialPhaseCorollaries.lean is checked separately against the compiled extension. Its five exported theorems, common_lifted_endpoints, lifted_loop, projected_two_steps, rank_bit_flips and row_bit_suffices, have individual transitive axiom reports in spatial-corollaries-audit.txt. A vertex scalar potential gives trivial holonomy on closed lifted paths. The quotient two-step loop closes only after forgetting the deck difference.

A second encoder sets one bit by comparing row(p) with row(Bp), which never evaluates the target phase. With the smaller row in the deck-quotient receipt, take that row when the bit is one and its deck mate otherwise. The standalone replay checks this decoder at all 1,800 labelled points.

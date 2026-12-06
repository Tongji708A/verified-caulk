# Verified Caulk in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-caulk/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-caulk/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Caulk: Lookup Arguments in Sublinear Time* by Arantxa Zapico, Vitalik Buterin, Dmitry Khovratovich, Mary Maller, Anca Nitulescu, and Mark Simkin (ACM CCS 2022, pp. 2431–2446 / [IACR ePrint 2022/621](https://eprint.iacr.org/2022/621)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Caulk** (43 machine-checked declarations across 4 modules, kernel trust level 0):

- **Subtable Vanishing Polynomials (`SubtableVanishing.lean`)**: Formalizes `Z_I(X) = ∏_{i ∈ I} (X - ω_i)` over `[CommRing R]`, proving exact vanishing at every selected root `ω_i` (`i ∈ I`) and preservation under subset inclusion.
- **Position-Hiding Coset Blinding (`PositionHidingCoset.lean`)**: Formalizes Caulk's multiplicative scalar blinding `(X - a ω_i) = a (a⁻¹ X - ω_i)` for unit `a`, proving `∏_{i < m} (X - a ω_i) = a^m ∏_{i < m} (a⁻¹ X - ω_i)` so blinded roots conceal table positions while preserving quotient divisibility.
- **Subtable Quotient Linkability (`SubtableQuotientLink.lean`)**: Proves that `C(X) - C_I(X) = Z_I(X) H_1(X)` forces exact pointwise equality `C(ω_i) = C_I(ω_i)` at every selected table position `i ∈ I`, decoupling online prover work from full table size `N`.
- **Iterated Squaring Root-of-Unity Check (`UnityCheckSoundness.lean`)**: Formalizes Caulk's `log_2 N`-step squaring recurrence `p_{k+1} = p_k^2` enforcing `u_i^{2^ν} = 1` (`u_i ∈ ℍ`), proving inductive exponentiation `p_ν = u_i^{2^ν}` and multi-challenge linear batching soundness.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Subtable vanishing polynomial `Z_I(X)` root annihilation and sublinear degree invariants | `vanishEval_empty`, `vanishEval_insert`, `vanishEval_singleton`, `vanishEval_pair`, `vanishEval_eq_zero_of_mem`, `vanishEval_insert_eq_zero`, `vanishEval_eq_of_agree`, `vanishEval_translate`, `vanishEval_disjoint_union`, `vanishEval_subset_dvd`, `vanishEval_of_subset_ne_zero`, `caulk_sublinear_size_margin`, `caulk_sublinear_quadratic_gap` | [`SubtableVanishing.lean`](VerifiedCaulk/SubtableVanishing.lean) |
| Multiplicative coset blinding `Z_blind(X) = a^m Z_I(a^{-1} X)` for position-hiding linkability | `blindedVanish_empty`, `blindedVanish_singleton`, `blinded_linear_factor`, `blinded_linear_factor_at_scaled`, `blinded_vanish_pullout`, `blindedVanish_pullout`, `blinded_root_characterization`, `blindedVanish_at_blinded_node`, `zero_blinder_degeneracy_witness`, `zero_blinder_of_eq_zero`, `zero_blinder_independent_of_embedding`, `blinded_vanish_unscale`, `blinded_vanish_pullout_singleton`, `blinder_inv_comm` | [`PositionHidingCoset.lean`](VerifiedCaulk/PositionHidingCoset.lean) |
| Algebraic quotient identity `C(X) - C_I(X) = Z_I(X) H_1(X)` and subtable evaluation agreement | `subtableVanish_eq_zero_of_mem`, `quotient_forces_subtable_agreement`, `blinded_query_hits_selected_root`, `blinded_subtable_lookup_agreement`, `kzg_quotient_linear_hom`, `duplicate_query_dedup_sound` | [`SubtableQuotientLink.lean`](VerifiedCaulk/SubtableQuotientLink.lean) |
| Iterated-squaring `u_i^{2^ν} = 1` root-of-unity enforcement and linear batching extraction | `iterSq_zero`, `iterSq_succ`, `iterSq_eq_pow_two_pow`, `iterSq_of_recurrence`, `unity_recurrence_forces_root_of_unity`, `iterSq_prod_succ`, `blinded_ratio_cancel_root_of_unity`, `blinded_unity_difference_zero`, `blinded_chain_matches_base`, `two_challenge_batch_zero_extract` | [`UnityCheckSoundness.lean`](VerifiedCaulk/UnityCheckSoundness.lean) |

Total machine-checked declarations audited: **43** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Specification Nuances Found & Formalization Refinements

During mechanization, subtle specification details in pen-and-paper arguments were surfaced and formally tightened:

1. **Non-zero blinding invertibility (`PositionHidingCoset.lean`)**: If a malicious prover sets the coset blinding factor `a = 0`, `∏ (X - a ω_i)` collapses trivially to `X^m` regardless of table positions; our formalization makes the explicit unit witness `a * a_inv = 1` (`a ≠ 0` enforced in Caulk's `Σ`-protocol) a structural precondition of blinded root recovery.
2. **Multiplicity collapse under duplicate indices (`SubtableVanishing.lean`, `SubtableQuotientLink.lean`)**: Our formalization highlights that `Z_I(X) = ∏_{i ∈ S} (X - ω_i)` over the deduplicated active set `S` suffices for pointwise `C(ω_i) = C_I(ω_i)` agreement even when the lookup vector queries the same table entry multiple times.

## Scope

This repository mechanizes the subtable vanishing algebra, multiplicative coset blinding, quotient evaluation agreement, and `2^ν`-squaring root-of-unity constraints of Caulk. Bilinear q-SDH / AGM KZG knowledge assumptions and precomputed SRS Toeplitz FFT complexity remain outside this formalization.

## Axiom Audit

[`VerifiedCaulk/Audit/Axioms.lean`](VerifiedCaulk/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCaulk/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_caulk,
  author       = {Xu, Hao},
  title        = {{Verified Caulk}: A {Lean~4} Formalization of Position-Hiding Coset Blinding, Subtable Vanishing Quotients, and Unity-Root Checks for {Caulk}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-caulk}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Caulk: Lookup Arguments in Sublinear Time* by Arantxa Zapico, Vitalik Buterin, Dmitry Khovratovich, Mary Maller, Anca Nitulescu, and Mark Simkin (ACM CCS 2022, pp. 2431–2446 / [IACR ePrint 2022/621](https://eprint.iacr.org/2022/621)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

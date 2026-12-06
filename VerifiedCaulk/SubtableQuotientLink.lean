/-
Subtable quotient linkability for Caulk lookup arguments.

Zapico, Buterin, Khovratovich, Maller, Nitulescu, Simkin.
Caulk: Lookup Arguments in Sublinear Time. ACM CCS 2022, IACR ePrint 2022/621.

A committed column `C` and its subtable commitment `C_I` are tied by the
quotient witness `H1` against the subtable vanishing polynomial
`Z_I(X) = ∏ j ∈ S, (X - ω j)`:
`C(X) - C_I(X) = Z_I(X) * H1(X)`.
Every selected root is then a point of agreement. A blinded lookup
`u = a * ω(idx)` unwinds by the inverse blinding scalar, a linear
combination of KZG opening quotients is again an opening quotient, and two
lookup queries that land on one active root agree there while `Z_I` still
carries that root only once.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedCaulk.SubtableQuotientLink

variable {ι R : Type*} [CommRing R]

/-- Evaluation of the subtable vanishing polynomial `Z_I` at a scalar `x`. -/
def subtableVanish (S : Finset ι) (ω : ι → R) (x : R) : R :=
  ∏ j ∈ S, (x - ω j)

theorem subtableVanish_eq_zero_of_mem [DecidableEq ι] (S : Finset ι) (ω : ι → R)
    {i : ι} (hi : i ∈ S) : subtableVanish S ω (ω i) = 0 := by
  rw [subtableVanish, ← Finset.prod_erase_mul S (fun j => ω i - ω j) hi,
    sub_self (ω i), mul_zero]

/-- The quotient link `C - C_I = Z_I * H1` forces agreement at every selected node. -/
theorem quotient_forces_subtable_agreement [DecidableEq ι] (S : Finset ι) (ω : ι → R)
    (C C_I H1 : R → R)
    (hlink : ∀ x, C x - C_I x = (∏ j ∈ S, (x - ω j)) * H1 x) {i : ι}
    (hi : i ∈ S) : C (ω i) = C_I (ω i) := by
  rw [← sub_eq_zero, hlink (ω i)]
  change subtableVanish S ω (ω i) * H1 (ω i) = 0
  rw [subtableVanish_eq_zero_of_mem S ω hi, zero_mul]

/-- Inverse blinding sends a query `u j = a * ω (idx j)` back to the active root. -/
theorem blinded_query_hits_selected_root {κ : Type*} (ω : ι → R) (idx : κ → ι)
    (u : κ → R) {a a_inv : R} (hinv : a * a_inv = 1)
    (hu : ∀ j, u j = a * ω (idx j)) (j : κ) :
    a_inv * u j = ω (idx j) := by
  rw [hu j, ← mul_assoc, mul_comm a_inv a, hinv, one_mul]

/-- Blinded lookups agree with the table value at the selected subtable node. -/
theorem blinded_subtable_lookup_agreement {κ : Type*} [DecidableEq ι]
    (S : Finset ι) (ω : ι → R)
    (C C_I H1 : R → R) (idx : κ → ι) (u : κ → R) {a a_inv : R}
    (hlink : ∀ x, C x - C_I x = (∏ j ∈ S, (x - ω j)) * H1 x)
    (hinv : a * a_inv = 1) (hu : ∀ j, u j = a * ω (idx j))
    (hidx : ∀ j, idx j ∈ S) (j : κ) :
    C_I (a_inv * u j) = C (ω (idx j)) := by
  have hagree : C (ω (idx j)) = C_I (ω (idx j)) :=
    quotient_forces_subtable_agreement S ω C C_I H1 hlink (hidx j)
  rw [blinded_query_hits_selected_root ω idx u hinv hu j]
  exact hagree.symm

/-- KZG opening quotients are homomorphic for affine combinations at one point. -/
theorem kzg_quotient_linear_hom (P1 P2 Q1 Q2 : R → R) (x z v1 v2 α : R)
    (h1 : P1 x - v1 = (x - z) * Q1 x)
    (h2 : P2 x - v2 = (x - z) * Q2 x) :
    (P1 x + α * P2 x) - (v1 + α * v2) =
      (x - z) * (Q1 x + α * Q2 x) := by
  calc
    (P1 x + α * P2 x) - (v1 + α * v2)
        = (P1 x - v1) + α * (P2 x - v2) := by ring
    _ = (x - z) * Q1 x + α * ((x - z) * Q2 x) := by rw [h1, h2]
    _ = (x - z) * (Q1 x + α * Q2 x) := by ring

/-- Two distinct queries sharing one active root agree with `C` there, and the
image of those queries inside `S` is a singleton, so `Z_S` is not given a
repeated factor. -/
theorem duplicate_query_dedup_sound {κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (ω : ι → R) (C C_I H1 : R → R) (idx : κ → ι) (j1 j2 : κ)
    (hlink : ∀ x, C x - C_I x = (∏ k ∈ S, (x - ω k)) * H1 x)
    (hne : j1 ≠ j2) (hsame : idx j1 = idx j2) (hmem : idx j1 ∈ S) :
    C_I (ω (idx j1)) = C (ω (idx j1)) ∧
      C_I (ω (idx j2)) = C (ω (idx j1)) ∧
      ({j1, j2} : Finset κ).card = 2 ∧
      (({j1, j2} : Finset κ).image idx).card = 1 := by
  have hagree1 : C (ω (idx j1)) = C_I (ω (idx j1)) :=
    quotient_forces_subtable_agreement S ω C C_I H1 hlink hmem
  have hmem2 : idx j2 ∈ S := by
    rw [← hsame]
    exact hmem
  have hagree2 : C (ω (idx j2)) = C_I (ω (idx j2)) :=
    quotient_forces_subtable_agreement S ω C C_I H1 hlink hmem2
  have hcard : ({j1, j2} : Finset κ).card = 2 := Finset.card_pair hne
  have himage : ({j1, j2} : Finset κ).image idx = {idx j1} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases hj with rfl | rfl
      · rfl
      · exact hsame.symm
    · intro ht
      subst ht
      exact ⟨j1, Or.inl rfl, rfl⟩
  have hcardImg : (({j1, j2} : Finset κ).image idx).card = 1 := by
    rw [himage]
    exact Finset.card_singleton (idx j1)
  refine ⟨hagree1.symm, ?_, hcard, hcardImg⟩
  rw [hsame]
  exact hagree2.symm

end VerifiedCaulk.SubtableQuotientLink

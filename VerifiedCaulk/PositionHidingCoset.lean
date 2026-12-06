/-
Position-hiding multiplicative coset blinding for Caulk lookup arguments.

Zapico, Buterin, Khovratovich, Maller, Nitulescu, Simkin.
Caulk: Lookup Arguments in Sublinear Time. ACM CCS 2022, IACR ePrint 2022/621.

Given a subtable `S` and an embedding `ω` of table positions, Caulk blinds the
roots by a secret unit `a` and publishes the evaluations of
`Z_blind(X) = ∏ i ∈ S, (X - a * ω i)`.
The identity `Z_{a·I}(X) = a ^ m * Z_I(a⁻¹ * X)` lets a verifier link the
blinded vanishing polynomial to the public table without learning `S`.
The scalar `a` must be a unit: the zero blinder erases every table root.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Card

open Finset BigOperators

namespace VerifiedCaulk.PositionHidingCoset

variable {ι R : Type*} [CommRing R]

/-- Evaluation at `x` of the blinded vanishing polynomial `∏ (X - a * ω i)`. -/
def blindedVanish (S : Finset ι) (ω : ι → R) (a x : R) : R :=
  ∏ i ∈ S, (x - a * ω i)

theorem blindedVanish_empty (ω : ι → R) (a x : R) :
    blindedVanish (∅ : Finset ι) ω a x = 1 := by
  simp [blindedVanish]

theorem blindedVanish_singleton [DecidableEq ι] (ω : ι → R) (a x : R) (j : ι) :
    blindedVanish ({j} : Finset ι) ω a x = x - a * ω j := by
  simp [blindedVanish]

/-- One blinded linear factor factors through the inverse blinder. -/
theorem blinded_linear_factor {a a_inv x : R} (ωi : R) (h : a * a_inv = 1) :
    x - a * ωi = a * (a_inv * x - ωi) := by
  calc
    x - a * ωi = (a * a_inv) * x - a * ωi := by rw [h, one_mul]
    _ = a * (a_inv * x) - a * ωi := by rw [mul_assoc]
    _ = a * (a_inv * x - ωi) := by rw [mul_sub]

/-- Scaling the test point by `a` recovers the same factor on the right. -/
theorem blinded_linear_factor_at_scaled {a a_inv ωi : R} (h : a * a_inv = 1) :
    a * ωi - a * ωi = a * (a_inv * (a * ωi) - ωi) :=
  blinded_linear_factor ωi h

/-- `Z_{a·I}(X) = a ^ m * Z_I(a⁻¹ * X)`, the position-hiding link. -/
theorem blinded_vanish_pullout (S : Finset ι) (ω : ι → R) (x a a_inv : R)
    (h : a * a_inv = 1) :
    (∏ i ∈ S, (x - a * ω i)) = a ^ S.card * ∏ i ∈ S, (a_inv * x - ω i) := by
  have hfac : ∀ i ∈ S, x - a * ω i = a * (a_inv * x - ω i) :=
    fun i _ => blinded_linear_factor (ω i) h
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]

theorem blindedVanish_pullout (S : Finset ι) (ω : ι → R) (x a a_inv : R)
    (h : a * a_inv = 1) :
    blindedVanish S ω a x = a ^ S.card * ∏ i ∈ S, (a_inv * x - ω i) := by
  simpa only [blindedVanish] using blinded_vanish_pullout S ω x a a_inv h

/-- Each blinded subtable node is a root of the blinded vanishing product. -/
theorem blinded_root_characterization (S : Finset ι) (ω : ι → R) (a : R) {i : ι}
    (hi : i ∈ S) :
    (∏ j ∈ S, (a * ω i - a * ω j)) = 0 := by
  classical
  rw [← Finset.mul_prod_erase S (fun j => a * ω i - a * ω j) hi, sub_self, zero_mul]

theorem blindedVanish_at_blinded_node (S : Finset ι) (ω : ι → R) (a : R) {i : ι}
    (hi : i ∈ S) :
    blindedVanish S ω a (a * ω i) = 0 := by
  simpa only [blindedVanish] using blinded_root_characterization S ω a hi

/-- A zero blinder deletes every table root, leaving a pure power of `x`. -/
theorem zero_blinder_degeneracy_witness (S : Finset ι) (ω : ι → R) (x : R) :
    (∏ i ∈ S, (x - (0 : R) * ω i)) = x ^ S.card := by
  have hfac : ∀ i ∈ S, x - (0 : R) * ω i = x := by
    intro i _
    rw [zero_mul, sub_zero]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const]

theorem zero_blinder_of_eq_zero (S : Finset ι) (ω : ι → R) (x a : R) (ha : a = 0) :
    (∏ i ∈ S, (x - a * ω i)) = x ^ S.card := by
  subst ha
  exact zero_blinder_degeneracy_witness S ω x

/-- Two different embeddings give the same product once the blinder is zero. -/
theorem zero_blinder_independent_of_embedding (S : Finset ι) (ω ω' : ι → R) (x : R) :
    (∏ i ∈ S, (x - (0 : R) * ω i)) = ∏ i ∈ S, (x - (0 : R) * ω' i) := by
  rw [zero_blinder_degeneracy_witness S ω x, zero_blinder_degeneracy_witness S ω' x]

/-- Multiplying the blinded product by `a_inv ^ m` restores the shifted table. -/
theorem blinded_vanish_unscale (S : Finset ι) (ω : ι → R) (x a a_inv : R)
    (h : a * a_inv = 1) :
    a_inv ^ S.card * ∏ i ∈ S, (x - a * ω i) =
      ∏ i ∈ S, (a_inv * x - ω i) := by
  rw [blinded_vanish_pullout S ω x a a_inv h, ← mul_assoc]
  have hpow : a_inv ^ S.card * a ^ S.card = 1 := by
    rw [← mul_pow, mul_comm a_inv a, h, one_pow]
  rw [hpow, one_mul]

/-- On a singleton the pullout is exactly the linear factor times `a`. -/
theorem blinded_vanish_pullout_singleton [DecidableEq ι] (ω : ι → R) (x a a_inv : R)
    (j : ι) (h : a * a_inv = 1) :
    x - a * ω j = a ^ ({j} : Finset ι).card * (a_inv * x - ω j) := by
  have hcard : ({j} : Finset ι).card = 1 := Finset.card_singleton j
  rw [hcard, pow_one]
  exact blinded_linear_factor (ω j) h

/-- The unit equation rearranges to `a_inv * a = 1` in a commutative ring. -/
theorem blinder_inv_comm {a a_inv : R} (h : a * a_inv = 1) : a_inv * a = 1 := by
  rw [mul_comm]
  exact h

end VerifiedCaulk.PositionHidingCoset

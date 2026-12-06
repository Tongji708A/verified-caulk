/-
Subtable vanishing polynomials for Caulk lookup arguments.

Zapico, Buterin, Khovratovich, Maller, Nitulescu, Simkin.
Caulk: Lookup Arguments in Sublinear Time. ACM CCS 2022, IACR ePrint 2022/621.

A subtable is a subset `S` of a domain indexed by `ι`, embedded into the
scalar ring by `ω`. The vanishing evaluation at `x` is `∏ i ∈ S, (x - ω i)`.
Caulk's prover touches a subtable of size `m` inside a table of size `N`
in the regime `m ^ 2 < N` (illustratively `N = 2 ^ 20`, `m = 64`).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Prod

open Finset BigOperators

namespace VerifiedCaulk.SubtableVanishing

variable {ι R : Type*} [CommRing R]

/-- Evaluation at `x` of the vanishing polynomial of the subtable domain `S`. -/
def vanishEval (S : Finset ι) (ω : ι → R) (x : R) : R :=
  ∏ i ∈ S, (x - ω i)

theorem vanishEval_empty (ω : ι → R) (x : R) :
    vanishEval (∅ : Finset ι) ω x = 1 := by
  simp [vanishEval]

theorem vanishEval_insert [DecidableEq ι] (S : Finset ι) (ω : ι → R) (x : R) {j : ι}
    (hj : j ∉ S) :
    vanishEval (insert j S) ω x = (x - ω j) * vanishEval S ω x := by
  simp [vanishEval, Finset.prod_insert hj]

theorem vanishEval_singleton [DecidableEq ι] (ω : ι → R) (x : R) (j : ι) :
    vanishEval ({j} : Finset ι) ω x = x - ω j := by
  simp [vanishEval]

theorem vanishEval_pair [DecidableEq ι] (ω : ι → R) (x : R) {i j : ι} (hij : i ≠ j) :
    vanishEval ({i, j} : Finset ι) ω x = (x - ω i) * (x - ω j) := by
  have hj : j ∉ ({i} : Finset ι) := by
    simpa [Finset.mem_singleton] using hij.symm
  rw [show ({i, j} : Finset ι) = insert j {i} by
    ext k
    simp [Finset.mem_insert, Finset.mem_singleton, or_comm]]
  rw [vanishEval_insert _ _ _ hj, vanishEval_singleton]
  exact mul_comm _ _

/-- The vanishing evaluation is zero at every embedded subtable node. -/
theorem vanishEval_eq_zero_of_mem (S : Finset ι) (ω : ι → R) {i : ι} (hi : i ∈ S) :
    vanishEval S ω (ω i) = 0 := by
  simpa only [vanishEval] using Finset.prod_eq_zero hi (sub_self _)

theorem vanishEval_insert_eq_zero [DecidableEq ι] (S : Finset ι) (ω : ι → R) {j : ι}
    (hj : j ∉ S) : vanishEval (insert j S) ω (ω j) = 0 := by
  rw [vanishEval_insert S ω (ω j) hj, sub_self, zero_mul]

theorem vanishEval_eq_of_agree {S : Finset ι} {ω ω' : ι → R} (x : R)
    (h : ∀ i ∈ S, ω i = ω' i) : vanishEval S ω x = vanishEval S ω' x := by
  simp only [vanishEval]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [h i hi]

/-- Translating every root and the test point by the same scalar does nothing. -/
theorem vanishEval_translate (S : Finset ι) (ω : ι → R) (x c : R) :
    vanishEval S (fun i => ω i + c) (x + c) = vanishEval S ω x := by
  simp only [vanishEval]
  refine Finset.prod_congr rfl ?_
  intro i _
  exact add_sub_add_right_eq_sub x (ω i) c

theorem vanishEval_disjoint_union [DecidableEq ι] {S T : Finset ι} (h : Disjoint S T)
    (ω : ι → R) (x : R) :
    vanishEval (S ∪ T) ω x = vanishEval S ω x * vanishEval T ω x := by
  simpa only [vanishEval] using Finset.prod_union h

/-- On a larger domain the vanishing evaluation factors as the product of the
subtable factor and the factor of the complement `S2 \ S1`. -/
theorem vanishEval_subset_dvd [DecidableEq ι] {S1 S2 : Finset ι} (hsub : S1 ⊆ S2)
    (ω : ι → R) (x : R) :
    ∃ q_val : R, vanishEval S2 ω x = vanishEval S1 ω x * q_val := by
  refine ⟨vanishEval (S2 \ S1) ω x, ?_⟩
  have hunion : (S2 \ S1) ∪ S1 = S2 := Finset.sdiff_union_of_subset hsub
  have hsdiff :
      vanishEval (S2 \ S1) ω x * vanishEval S1 ω x = vanishEval S2 ω x := by
    simpa only [vanishEval] using Finset.prod_sdiff hsub
  rw [← hunion]
  rw [← hunion] at hsdiff
  rw [mul_comm] at hsdiff
  exact hsdiff.symm

theorem vanishEval_of_subset_ne_zero [DecidableEq ι] {S1 S2 : Finset ι} {ω : ι → R}
    {x : R} (hsub : S1 ⊆ S2) (hx : vanishEval S2 ω x ≠ 0) :
    vanishEval S1 ω x ≠ 0 := by
  intro hzero
  obtain ⟨q_val, hq⟩ := vanishEval_subset_dvd hsub ω x
  rw [hzero, zero_mul] at hq
  exact hx hq

/-- Caulk's sublinear regime: a subtable of size `64` inside a table of size `2 ^ 20`
satisfies both `m < N` and `m ^ 2 < N`. -/
theorem caulk_sublinear_size_margin :
    let N : ℕ := 2 ^ 20
    let m : ℕ := 64
    m < N ∧ m ^ 2 < N := by
  decide

/-- Concrete gap `N - m ^ 2` for the same Caulk parameters. -/
theorem caulk_sublinear_quadratic_gap :
    2 ^ 20 - 64 ^ 2 = 1044480 := by
  decide

end VerifiedCaulk.SubtableVanishing

/-
Soundness of Caulk's iterated-squaring root-of-unity check.

Zapico, Buterin, Khovratovich, Maller, Nitulescu, Simkin.
Caulk: Lookup Arguments in Sublinear Time. ACM CCS 2022, IACR ePrint 2022/621.

The verifier asks the prover to send the squaring chain
`u, u^2, u^4, …, u^{2^ν}` and accepts the unity claim when the last
value is `1`. Blinding by a root of unity `ω` with `ω^{2^ν} = 1`
preserves the powered blind factor, which is the scalar form of the
identity `u(X)^N - a^N = Z_m(X) · H_2(X)`. Two distinct challenges
then separate a linear batch.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedCaulk.UnityCheckSoundness

variable {R : Type*} [CommRing R]

/-- `ν`-fold squaring, starting at the claimed root. -/
def iterSq : ℕ → R → R
  | 0, u => u
  | k + 1, u => (iterSq k u) ^ 2

theorem iterSq_zero (u : R) : iterSq 0 u = u := rfl

theorem iterSq_succ (k : ℕ) (u : R) : iterSq (k + 1) u = (iterSq k u) ^ 2 := rfl

/-- Each squaring step doubles the exponent: `iterSq ν u = u ^ (2 ^ ν)`. -/
theorem iterSq_eq_pow_two_pow : ∀ ν (u : R), iterSq ν u = u ^ (2 ^ ν) := by
  intro ν u
  induction ν with
  | zero =>
    simp [iterSq]
  | succ k ih =>
    rw [iterSq, ih, ← pow_mul, ← pow_succ]

/-- A squaring transcript agrees with `iterSq` up to the checked length. -/
theorem iterSq_of_recurrence (p : ℕ → R) (u : R) (ν : ℕ)
    (h0 : p 0 = u) (hstep : ∀ k < ν, p (k + 1) = (p k) ^ 2) :
    ∀ k ≤ ν, p k = iterSq k u := by
  intro k hk
  induction k with
  | zero =>
    simpa [iterSq] using h0
  | succ k ih =>
    have hk_lt : k < ν := Nat.lt_of_succ_le hk
    rw [hstep k hk_lt, ih (Nat.le_of_lt hk_lt), iterSq]

/-- If the squaring chain starts at `u` and ends at `1`, then `u` is a
`2^ν`-th root of unity. -/
theorem unity_recurrence_forces_root_of_unity (p : ℕ → R) (u : R) (ν : ℕ)
    (h0 : p 0 = u) (hstep : ∀ k < ν, p (k + 1) = (p k) ^ 2) (hν : p ν = 1) :
    u ^ (2 ^ ν) = 1 := by
  have hag : p ν = iterSq ν u := iterSq_of_recurrence p u ν h0 hstep ν le_rfl
  rw [← iterSq_eq_pow_two_pow, ← hag, hν]

/-- The product of one extra squaring along a finite index set. -/
theorem iterSq_prod_succ (s : Finset ℕ) (u : R) :
    (∏ k ∈ s, iterSq (k + 1) u) = ∏ k ∈ s, (iterSq k u) ^ 2 := by
  refine Finset.prod_congr rfl ?_
  intro k _
  rfl

/-- Blinding by a `2^ν`-th root of unity does not change the powered value.
This is the scalar case of `u(X)^N - a^N = Z_m(X) · H_2(X)`. -/
theorem blinded_ratio_cancel_root_of_unity (a ω : R) (ν : ℕ)
    (hω : ω ^ (2 ^ ν) = 1) :
    (a * ω) ^ (2 ^ ν) = a ^ (2 ^ ν) := by
  rw [mul_pow, hω, mul_one]

theorem blinded_unity_difference_zero (a ω : R) (N : ℕ) (hω : ω ^ N = 1) :
    (a * ω) ^ N - a ^ N = 0 := by
  rw [mul_pow, hω, mul_one, sub_self]

theorem blinded_chain_matches_base (a ω : R) (ν : ℕ) (hω : ω ^ (2 ^ ν) = 1) :
    iterSq ν (a * ω) = iterSq ν a := by
  rw [iterSq_eq_pow_two_pow, iterSq_eq_pow_two_pow,
    blinded_ratio_cancel_root_of_unity a ω ν hω]

/-- Two independent linear combinations with an invertible challenge gap
force both batched coefficients to vanish. -/
theorem two_challenge_batch_zero_extract (c0 c1 γ1 γ2 inv : R)
    (h1 : c0 + γ1 * c1 = 0) (h2 : c0 + γ2 * c1 = 0)
    (hinv : inv * (γ1 - γ2) = 1) :
    c1 = 0 ∧ c0 = 0 := by
  have hdiff : (γ1 - γ2) * c1 = 0 := by
    have hs : (c0 + γ1 * c1) - (c0 + γ2 * c1) = 0 := by
      rw [h1, h2, sub_self]
    convert hs using 1
    ring
  have hc1 : c1 = 0 := by
    have hscale : c1 = inv * ((γ1 - γ2) * c1) := by
      rw [← mul_assoc, hinv, one_mul]
    rw [hscale, hdiff, mul_zero]
  refine ⟨hc1, ?_⟩
  rw [hc1, mul_zero, add_zero] at h1
  exact h1

end VerifiedCaulk.UnityCheckSoundness

import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast
/-!
# Explicit finite forward-shift certificates

The empty counter column has two real entries, while every other column shifts
into its own distinct row. These finite rectangular-matrix identities also allow
parameter endpoints. They assert neither a Poisson probability-law construction
nor a representation or lower bound for arbitrary adaptive query algorithms.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- Explicit finite shift, with a two-row empty-counter column. -/
noncomputable def poissonForwardShift (N : ℕ) (s : ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 1)) ℂ :=
  fun i j =>
    if j.val = 0 then
      if i.val = 0 then (s : ℂ)
      else if i.val = 1 then (Real.sqrt (1 - s ^ 2) : ℂ)
      else 0
    else if i.val = j.val + 1 then 1 else 0

/-- The rank-one matrix selecting the empty counter. -/
def emptyCounterProjector (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

private theorem shift_nonzero_column (N : ℕ) (s : ℝ)
    {j : Fin (N + 1)} (hj : j.val ≠ 0) (i : Fin (N + 2)) :
    poissonForwardShift N s i j = if i = j.succ then 1 else 0 := by
  simp [poissonForwardShift, hj, Fin.ext_iff]

private theorem shift_gram_nonzero_left (N : ℕ) (s t : ℝ)
    {j : Fin (N + 1)} (hj : j.val ≠ 0) (k : Fin (N + 1)) :
    ((poissonForwardShift N s).conjTranspose * poissonForwardShift N t) j k =
      poissonForwardShift N t j.succ k := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [shift_nonzero_column N s hj]
  simp

private theorem shift_gram_nonzero_right (N : ℕ) (s t : ℝ)
    (j : Fin (N + 1)) {k : Fin (N + 1)} (hk : k.val ≠ 0) :
    ((poissonForwardShift N s).conjTranspose * poissonForwardShift N t) j k =
      star (poissonForwardShift N s k.succ j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [shift_nonzero_column N t hk]
  simp

private theorem shift_gram_empty (N : ℕ) (s t : ℝ) :
    ((poissonForwardShift N s).conjTranspose * poissonForwardShift N t) 0 0 =
      (s : ℂ) * (t : ℂ) +
        (Real.sqrt (1 - s ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail (i : Fin N) :
      star (poissonForwardShift N s i.succ.succ 0) *
        poissonForwardShift N t i.succ.succ 0 = 0 := by
    have h0 : i.val + 1 + 1 ≠ 0 := by omega
    have h1 : i.val + 1 + 1 ≠ 1 := by omega
    simp [poissonForwardShift, h0, h1]
  simp only [htail, Finset.sum_const_zero, add_zero]
  simp [poissonForwardShift]

/-- Complete column Gram formula, before imposing any parameter promise. -/
private theorem shift_gram_entry (N : ℕ) (s t : ℝ)
    (j k : Fin (N + 1)) :
    ((poissonForwardShift N s).conjTranspose * poissonForwardShift N t) j k =
      if j.val = 0 ∧ k.val = 0 then
        (s : ℂ) * (t : ℂ) +
          (Real.sqrt (1 - s ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)
      else if j = k then 1 else 0 := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      have hk0 : k = 0 := Fin.ext hk
      subst j
      subst k
      simpa using shift_gram_empty N s t
    · rw [shift_gram_nonzero_right N s t j hk]
      have h0 : k.val + 1 ≠ 0 := by omega
      have h1 : k.val + 1 ≠ 1 := by omega
      have hjk : j ≠ k := by
        intro h
        exact hk (h ▸ hj)
      simp [poissonForwardShift, hj, hk, h0, h1, hjk]
  · rw [shift_gram_nonzero_left N s t hj k]
    by_cases hk : k.val = 0
    · have h0 : j.val + 1 ≠ 0 := by omega
      have h1 : j.val + 1 ≠ 1 := by omega
      have hjk : j ≠ k := by
        intro h
        exact hj (h.symm ▸ hk)
      simp [poissonForwardShift, hj, hk, h0, h1, hjk]
    · simp [poissonForwardShift, hj, hk, Fin.ext_iff]

/-- All columns are orthonormal, including at the two parameter endpoints. -/
theorem poissonForwardShift_isometry (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    (poissonForwardShift N s).conjTranspose * poissonForwardShift N s =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
  have hn : 0 ≤ 1 - s ^ 2 := by
    rcases abs_le.mp hs with ⟨hs0, hs1⟩
    nlinarith
  have hsqrt : (Real.sqrt (1 - s ^ 2) : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hn
  ext j k
  rw [shift_gram_entry]
  by_cases h : j.val = 0 ∧ k.val = 0
  · have hjk : j = k := Fin.ext (h.1.trans h.2.symm)
    simp only [if_pos h, Matrix.one_apply, if_pos hjk]
    calc
      (s : ℂ) * (s : ℂ) +
          (Real.sqrt (1 - s ^ 2) : ℂ) * (Real.sqrt (1 - s ^ 2) : ℂ) =
        (s : ℂ) ^ 2 + (Real.sqrt (1 - s ^ 2) : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hsqrt]; ring
  · simp only [if_neg h, Matrix.one_apply]

/-- Opposite signs differ only on the empty-counter column. -/
theorem poissonForwardShift_cross
    (N : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (poissonForwardShift N (-ρ)).conjTranspose * poissonForwardShift N ρ =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        (2 * (ρ : ℂ) ^ 2) • emptyCounterProjector N := by
  have hn : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hsqrt : (Real.sqrt (1 - ρ ^ 2) : ℂ) ^ 2 = 1 - (ρ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hn
  ext j k
  rw [shift_gram_entry]
  by_cases h : j.val = 0 ∧ k.val = 0
  · have hjk : j = k := Fin.ext (h.1.trans h.2.symm)
    simp only [if_pos h, Matrix.sub_apply, Matrix.one_apply, if_pos hjk,
      Matrix.smul_apply, emptyCounterProjector, smul_eq_mul, mul_one,
      Complex.ofReal_neg, neg_sq]
    calc
      -(ρ : ℂ) * (ρ : ℂ) +
          (Real.sqrt (1 - ρ ^ 2) : ℂ) * (Real.sqrt (1 - ρ ^ 2) : ℂ) =
        -(ρ : ℂ) ^ 2 + (Real.sqrt (1 - ρ ^ 2) : ℂ) ^ 2 := by ring
      _ = 1 - 2 * (ρ : ℂ) ^ 2 := by rw [hsqrt]; ring
  · simp only [if_neg h, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      emptyCounterProjector, smul_zero, sub_zero]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

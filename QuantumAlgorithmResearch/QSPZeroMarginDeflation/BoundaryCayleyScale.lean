module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyWords
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySquare
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEndpoint
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The actual finite numerator and denominator give the positive scale of
exactly the old algebraic complement of the original input. No approximate
sqrt correctness theorem is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The numerator read by the finite sqrt program is positive after recognition. -/
theorem boundary_cayley_sqrt_numerator_pos (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b) :
    0 < boundaryCayleySqrtNumerator p := by
  obtain ⟨_, _, ht⟩ := boundary_cayley_recognize_success p b hs
  have hA := ht.1
  change 0 < (boundaryCayleyDefect p).c4.toNat
  omega

/-- Every factor of the actual finite sqrt denominator is positive. -/
theorem boundary_cayley_sqrt_denominator_pos (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b) :
    0 < boundaryCayleySqrtDenominator p b := by
  obtain ⟨hD, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hu : 0 < b.u := by
    rw [hb]
    exact boundary_cayley_candidate_u_pos _ ht
  have hS : 0 < boundaryCayleyOriginSq b := by
    rw [hb]
    exact boundary_cayley_candidate_originSq_pos _ ht
  have hUn : 0 < b.u.toNat := by omega
  have hSn : 0 < (boundaryCayleyOriginSq b).toNat := by omega
  unfold boundaryCayleySqrtDenominator
  positivity

/-- The actual n/d differs from the old squared scale by exactly S squared. -/
theorem boundary_cayley_sqrt_ratio (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b) :
    ((boundaryCayleySqrtNumerator p : ℝ) / (boundaryCayleySqrtDenominator p b : ℝ)) *
      (boundaryCayleyOriginSq b : ℝ) ^ 2 = boundaryCayleyScaleSq p b := by
  obtain ⟨hD, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hu : 0 < b.u := by
    rw [hb]
    exact boundary_cayley_candidate_u_pos _ ht
  have hS : 0 < boundaryCayleyOriginSq b := by
    rw [hb]
    exact boundary_cayley_candidate_originSq_pos _ ht
  have hAr : (((boundaryCayleyDefect p).c4.toNat : ℕ) : ℝ) =
      ((boundaryCayleyDefect p).c4 : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt ht.1))
  have hUr : ((b.u.toNat : ℕ) : ℝ) = (b.u : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hu))
  have hSr : (((boundaryCayleyOriginSq b).toNat : ℕ) : ℝ) =
      (boundaryCayleyOriginSq b : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hS))
  have hDr : (p.denominator : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hU0 : (b.u : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  have hS0 : (boundaryCayleyOriginSq b : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
  simp only [boundaryCayleySqrtNumerator, boundaryCayleySqrtDenominator,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hAr, hUr, hSr, boundaryCayleyScaleSq]
  field_simp [hDr, hU0, hS0]

/-- Positive square roots select the same phase after restoring the factor S. -/
theorem boundary_cayley_sqrt_scale (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b) :
    Real.sqrt ((boundaryCayleySqrtNumerator p : ℝ) /
      (boundaryCayleySqrtDenominator p b : ℝ)) * (boundaryCayleyOriginSq b : ℝ) =
        Real.sqrt (boundaryCayleyScaleSq p b) := by
  have hn : 0 < (boundaryCayleySqrtNumerator p : ℝ) := by
    exact_mod_cast boundary_cayley_sqrt_numerator_pos p b hs
  have hd : 0 < (boundaryCayleySqrtDenominator p b : ℝ) := by
    exact_mod_cast boundary_cayley_sqrt_denominator_pos p b hs
  obtain ⟨_, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hS : 0 < (boundaryCayleyOriginSq b : ℝ) := by
    have h := boundary_cayley_candidate_originSq_pos (boundaryCayleyDefect p) ht
    rw [← hb] at h
    exact_mod_cast h
  have he :
      (Real.sqrt ((boundaryCayleySqrtNumerator p : ℝ) /
        (boundaryCayleySqrtDenominator p b : ℝ)) * (boundaryCayleyOriginSq b : ℝ)) ^ 2 =
      (Real.sqrt (boundaryCayleyScaleSq p b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hn hd)),
      Real.sq_sqrt (le_of_lt (boundary_cayley_scale_pos p b hs))]
    exact boundary_cayley_sqrt_ratio p b hs
  exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hS.le) (Real.sqrt_nonneg _)).mp he

/-- Complete local finite G3: actual positive n/d scales the actual integer
word polynomial to the original exact algebraic complement. -/
theorem boundary_cayley_scale_certificate :
    ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
      boundaryCayleyRecognize p = some b →
        0 < boundaryCayleySqrtNumerator p ∧
        0 < boundaryCayleySqrtDenominator p b ∧
        C (Real.sqrt ((boundaryCayleySqrtNumerator p : ℝ) /
          (boundaryCayleySqrtDenominator p b : ℝ)) : ℂ) * boundaryCayleyWordPolynomial b =
            boundaryCayleyComplement p b := by
  intro p b hs
  refine ⟨boundary_cayley_sqrt_numerator_pos p b hs,
    boundary_cayley_sqrt_denominator_pos p b hs, ?_⟩
  obtain ⟨_, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hS : 0 < boundaryCayleyOriginSq b := by
    rw [hb]
    exact boundary_cayley_candidate_originSq_pos _ ht
  have he :
      (Real.sqrt ((boundaryCayleySqrtNumerator p : ℝ) /
        (boundaryCayleySqrtDenominator p b : ℝ)) : ℂ) * (boundaryCayleyOriginSq b : ℂ) =
          (Real.sqrt (boundaryCayleyScaleSq p b) : ℂ) := by
    exact_mod_cast boundary_cayley_sqrt_scale p b hs
  rw [boundary_cayley_words_eq_normalized b hS, ← mul_assoc, ← C_mul, he]
  rfl

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

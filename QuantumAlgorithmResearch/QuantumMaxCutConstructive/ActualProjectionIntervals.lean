import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianProjection
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalDirectionIntervals
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGramFactor
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Actual finite projections supply their own interval preconditions

The table decoder never rejects and every midpoint lies in its rational
truncation interval. Thus every tape, including a bad coupling sample, has
a bounded rational projection. The executed fallback supplies the lower
norm bound. These facts feed the actual two-bracket interval computation;
interval accuracy is not an input certificate.

The matrix-factor consumer obtains its column bound from the actual rational
polynomial. Integer matching optimality, graph-input optimization, output
gate synthesis and total machine costs remain separate obligations.
-/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionIntervals

open GaussianPairModel WholeGraphMatchingEnergy MatchingRelaxationRounding
open ActualGaussianProjection RationalGaussianDensity GaussianTableDiscrepancy
open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling RationalDirectionIntervals RationalGramFactor

/-- A rational bound computed from the public dimension and truncation. -/
def projectionRange (n : ℕ) (T : ℚ) : ℚ := 4 * n * T

/-- The actual pair interval uses the same rational projections as the
fallback and exact unit preparation target. -/
def projectionInterval (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (xi : ℚ) (s : ℕ) (u v : Fin n) : ℚ × ℚ :=
  directionInterval (rationalProjection T N K hN b Bhat bits u)
    (rationalProjection T N K hN b Bhat bits v) (projectionRange n T) xi s

theorem sampleRows_mem_Icc (T : ℚ) (hT : 0 ≤ T) (N K : ℕ) (hN : 0 < N)
    (n b : ℕ) (bits : Reg (3 * n * b)) (a : Fin 3) (i : Fin n) :
    -T ≤ sampleRows T N K hN n b bits a i ∧
      sampleRows T N K hN n b bits a i ≤ T := by
  let block := (CommonGaussianBitCoupling.flattenBitsEquiv n b).symm bits a i
  cases hj : (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b block).1 with
  | none => exact (tableCDF_no_rejection T N K hN b block hj).elim
  | some j =>
    change -T ≤ sampleMidpoint T N K hN b block ∧ sampleMidpoint T N K hN b block ≤ T
    simpa only [sampleMidpoint, hj, Option.map_some, Option.getD_some] using
      midpoint_mem_Icc T hT j

noncomputable section

/-- Every sampled row has a Euclidean bound on every complete tape. -/
theorem sampleRowsReal_norm_le (T : ℚ) (hT : 0 ≤ T) (N K : ℕ) (hN : 0 < N)
    (n b : ℕ) (bits : Reg (3 * n * b)) (a : Fin 3) :
    ‖sampleRowsReal T N K hN n b bits a‖ ≤ Real.sqrt (n : ℝ) * (T : ℝ) := by
  apply norm_le_sqrt_card_mul _ (T : ℝ) (by exact_mod_cast hT)
  intro i
  have h := sampleRows_mem_Icc T hT N K hN n b bits a i
  change |(sampleRows T N K hN n b bits a i : ℝ)| ≤ (T : ℝ)
  apply abs_le.mpr
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- A column bound gives a uniform projection bound, independently of bin
agreement, the ideal Gaussian or the fallback outcome. -/
theorem projectedVector_norm_le_range
    (T : ℚ) (hT : 0 ≤ T) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (bits : Reg (3 * n * b)) (v : Fin n) :
    ‖projectedVector T N K hN b Bhat bits v‖ ≤ (projectionRange n T : ℝ) := by
  have hTR : (0 : ℝ) ≤ T := by exact_mod_cast hT
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith
  have hsqrt3 : Real.sqrt (3 : ℝ) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hc (a : Fin 3) :
      |projectedVector T N K hN b Bhat bits v a| ≤ 2 * Real.sqrt (n : ℝ) * (T : ℝ) := by
    rw [projectedVector_eq_gramRowEval]
    change |⟪rationalGramCol Bhat v, sampleRowsReal T N K hN n b bits a⟫| ≤ _
    calc
      _ ≤ ‖rationalGramCol Bhat v‖ * ‖sampleRowsReal T N K hN n b bits a‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ 2 * (Real.sqrt (n : ℝ) * (T : ℝ)) :=
        mul_le_mul (hcol v) (sampleRowsReal_norm_le T hT N K hN n b bits a)
          (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hp := norm_le_sqrt_card_mul (projectedVector T N K hN b Bhat bits v)
    (2 * Real.sqrt (n : ℝ) * (T : ℝ)) (by positivity) hc
  norm_num only [Nat.cast_ofNat] at hp
  have hm := mul_le_mul_of_nonneg_right hsqrt3
    (show 0 ≤ 2 * Real.sqrt (n : ℝ) * (T : ℝ) by positivity)
  have hm' := mul_le_mul_of_nonneg_right hsqrtn (show 0 ≤ 4 * (T : ℝ) by positivity)
  simp only [projectionRange, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  nlinarith

/-- The lower bound is read from the executed boolean branch; the upper
bound is derived from the actual table and matrix columns. -/
theorem projectionNormSq_bounds
    (T rho : ℚ) (hT : 0 ≤ T) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (bits : Reg (3 * n * b)) (hfallback : fallbackNeeded T N K hN b Bhat bits rho = false)
    (v : Fin n) :
    rho ^ 2 / 4 ≤ projectionNormSq T N K hN b Bhat bits v ∧
      projectionNormSq T N K hN b Bhat bits v ≤ (projectionRange n T) ^ 2 := by
  constructor
  · have hnot := decide_eq_false_iff_not.mp hfallback
    exact le_of_not_gt (fun hv => hnot ⟨v, hv⟩)
  · have h := projectedVector_norm_le_range T hT N K hN b hn Bhat hcol bits v
    have hR : (0 : ℝ) ≤ (projectionRange n T : ℝ) := by
      simp only [projectionRange, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      positivity
    have hs := (sq_le_sq₀ (norm_nonneg _) hR).2 h
    rw [projectedVector_norm_sq] at hs
    exact_mod_cast hs

/-- Actual interval soundness with both norm-square premises discharged. -/
theorem projectionInterval_sound
    (T rho xi : ℚ) (hT : 0 < T) (hrho : 0 < rho) (hxi : 0 < xi)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (bits : Reg (3 * n * b)) (s : ℕ)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ xi * rho / 8)
    (hfallback : fallbackNeeded T N K hN b Bhat bits rho = false) (u v : Fin n) :
    ((projectionInterval T N K hN b Bhat bits xi s u v).1 : ℝ) ≤
        blochInner (projectedBloch T N K hN b Bhat bits u)
          (projectedBloch T N K hN b Bhat bits v) ∧
      blochInner (projectedBloch T N K hN b Bhat bits u)
          (projectedBloch T N K hN b Bhat bits v) ≤
        ((projectionInterval T N K hN b Bhat bits xi s u v).2 : ℝ) ∧
      (projectionInterval T N K hN b Bhat bits xi s u v).2 -
        (projectionInterval T N K hN b Bhat bits xi s u v).1 ≤ xi := by
  have hR : 0 < projectionRange n T := by
    unfold projectionRange
    have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hu := projectionNormSq_bounds T rho hT.le N K hN b hn Bhat hcol bits hfallback u
  have hv := projectionNormSq_bounds T rho hT.le N K hN b hn Bhat hcol bits hfallback v
  have h := directionInterval_sound
    (rationalProjection T N K hN b Bhat bits u) (rationalProjection T N K hN b Bhat bits v)
    rho (projectionRange n T) xi s hrho hR hxi hu.1 hu.2 hv.1 hv.2 hprecision
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- The actual rational factor has bounded columns under its original
precision thresholds. No factor-error certificate is supplied. -/
theorem rationalFactor_col_norm {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ)
    (beta kappa : ℚ) (L k : ℕ) (hn : 2 ≤ n)
    (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ))) (v : Fin n) :
    ‖rationalGramCol (rationalFactor Cq L k) v‖ ≤ 2 := by
  have h := rationalFactor_column_error Cq beta kappa L k hn hbeta hbeta1 hkappa hkappa1
    hC hdiag hfloor hL hk v
  change ‖rationalGramCol (rationalFactor Cq L k) v -
    relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v‖ ≤ (kappa : ℝ) at h
  have hunit := relaxationGramVec_norm hC
    (fun v => by simp [Matrix.map_apply, hdiag]) v
  have ht := norm_add_le (rationalGramCol (rationalFactor Cq L k) v -
    relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v)
    (relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v)
  rw [sub_add_cancel, hunit] at ht
  have hkR : (kappa : ℝ) ≤ 1 := by exact_mod_cast hkappa1
  linarith

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionIntervals

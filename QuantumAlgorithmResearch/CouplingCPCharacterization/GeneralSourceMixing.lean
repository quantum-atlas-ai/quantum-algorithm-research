import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPairSurvival
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalTraceDistance
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive

/-! Classical survival of the original coupling bounds convergence of its
same stationary-ratio quantum lift. The stationary diagonal is only a proof
intermediary; no preparation or physical implementation is assumed here. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SourceMixing

set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators Classical ComplexOrder

variable {n : ℕ} {S : CouplingSource (Fin n)} (π : StationaryLaw S)

theorem iterate_posSemidef (hCP : CompletelyPositive (weightedMap S π))
    (t : ℕ) (A : Operator n) (hA : A.PosSemidef) :
    (((weightedLift S π)^[t]) A).PosSemidef := by
  induction t with
  | zero => exact hA
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact hCP.positive ih

theorem iterate_sub (t : ℕ) (A B : Operator n) :
    ((weightedLift S π)^[t]) (A-B) =
      ((weightedLift S π)^[t]) A-((weightedLift S π)^[t]) B := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    change weightedMap S π (((weightedLift S π)^[t]) (A-B)) = _
    rw [ih, map_sub]
    rfl

theorem iterate_smul (t : ℕ) (z : ℂ) (A : Operator n) :
    ((weightedLift S π)^[t]) (z • A) = z • ((weightedLift S π)^[t]) A := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    change weightedMap S π (((weightedLift S π)^[t]) (z • A)) = _
    rw [ih, map_smul]
    rfl

/-- Every density lies below the stationary diagonal scaled by an explicit
reciprocal minimum-mass bound. -/
theorem density_domination (ρ : Operator n) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1) (c : ℝ) (hmass : ∀ x, 1 ≤ c*π.prob x) :
    ((c : ℂ) • SourcePair.diagonal π-ρ).PosSemidef := by
  have hd : ((c : ℂ) • SourcePair.diagonal π-1).PosSemidef := by
    rw [SourcePair.diagonal, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro x
    change (0 : ℂ) ≤ (c : ℂ)*(π.prob x : ℂ)-1
    exact_mod_cast sub_nonneg.mpr (hmass x)
  simpa only [sub_add_sub_cancel] using
    hd.add (FixedAngle.density_one_sub_general ρ hρ htr)

theorem density_power_domination (hCP : CompletelyPositive (weightedMap S π))
    (t : ℕ) (ρ : Operator n) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (c : ℝ) (hmass : ∀ x, 1 ≤ c*π.prob x) :
    ((c : ℂ) • ((weightedLift S π)^[t]) (SourcePair.diagonal π)-
      ((weightedLift S π)^[t]) ρ).PosSemidef := by
  have h := iterate_posSemidef π hCP t _ (density_domination π ρ hρ htr c hmass)
  rwa [iterate_sub, iterate_smul] at h

theorem target_complement_posSemidef : (1-sourceTarget π).PosSemidef :=
  FixedAngle.density_one_sub_general _ (sourceTarget_posSemidef π) (sourceTarget_trace π)

private theorem complement_trace (A : Operator n) :
    Matrix.trace ((1-sourceTarget π)*A) =
      Matrix.trace A-Matrix.trace (sourceTarget π*A) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]

/-- The quantum leakage follows from the actual classical pair observable,
not from an assumed quantum mixing estimate. -/
theorem density_leakage_le_survival (hCP : CompletelyPositive (weightedMap S π))
    (t : ℕ) (ρ : Operator n) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (c : ℝ) (hmass : ∀ x, 1 ≤ c*π.prob x) :
    1-(Matrix.trace (sourceTarget π*((weightedLift S π)^[t]) ρ)).re ≤
      c*(∑ x, ∑ y, π.prob x*π.prob y*SourcePair.survival S t x y) := by
  have h := (target_complement_posSemidef π).trace_mul_nonneg
    (density_power_domination π hCP t ρ hρ htr c hmass)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    complement_trace, complement_trace, SourcePair.iterate_trace,
    SourcePair.iterate_trace, SourcePair.diagonal_trace, htr,
    SourcePair.target_overlap] at h
  have hr := (Complex.nonneg_iff.mp h).1
  simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at hr
  linarith

private theorem target_sandwich (A : Operator n) :
    sourceTarget π*A*sourceTarget π =
      Matrix.trace (sourceTarget π*A) • sourceTarget π := by
  let ψ := sourceAmplitude π
  change Matrix.vecMulVec ψ (star ψ)*A*Matrix.vecMulVec ψ (star ψ) =
    Matrix.trace (Matrix.vecMulVec ψ (star ψ)*A) • Matrix.vecMulVec ψ (star ψ)
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm]
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Reuse the existing finite pure-target trace-distance theorem. -/
theorem target_trace_distance_le_leakage (A : Operator n)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (A-sourceTarget π)/2 ≤
      Real.sqrt (1-(Matrix.trace (sourceTarget π*A)).re) :=
  FixedAngle.numbered_pure_distance_general A (sourceTarget π) ⟨hA,htr⟩
    ⟨sourceTarget_posSemidef π,sourceTarget_trace π⟩
    (sourceTarget_idempotent π) (target_sandwich π A)

/-- Arbitrary initial densities converge whenever the same coupling's
classical survival vanishes at the stated rate. -/
theorem density_trace_distance (hCP : CompletelyPositive (weightedMap S π))
    (t : ℕ) (ρ : Operator n) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (c : ℝ) (_hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c*π.prob x) :
    Matrix.traceNorm (((weightedLift S π)^[t]) ρ-sourceTarget π)/2 ≤
      Real.sqrt (c*(∑ x, ∑ y, π.prob x*π.prob y*SourcePair.survival S t x y)) := by
  have hp := iterate_posSemidef π hCP t ρ hρ
  have ht := (SourcePair.iterate_trace π t ρ).trans htr
  exact (target_trace_distance_le_leakage π _ hp ht).trans
    (Real.sqrt_le_sqrt (density_leakage_le_survival π hCP t ρ hρ htr c hmass))

/-- A uniform classical survival ceiling controls the same quantum density
evolution, with its explicit minimum-mass cost. -/
theorem density_trace_distance_uniform (hCP : CompletelyPositive (weightedMap S π))
    (t : ℕ) (ρ : Operator n) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (c : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c*π.prob x)
    (u : ℝ) (hsurv : ∀ x y, SourcePair.survival S t x y ≤ u) :
    Matrix.traceNorm (((weightedLift S π)^[t]) ρ-sourceTarget π)/2 ≤ Real.sqrt (c*u) := by
  have hs : (∑ x, ∑ y, π.prob x*π.prob y*SourcePair.survival S t x y) ≤ u := by
    calc
      _ ≤ ∑ x, ∑ y, π.prob x*π.prob y*u := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hsurv x y)
          (mul_nonneg (π.positive x).le (π.positive y).le)
      _ = u := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, π.normalized, one_mul]
  exact (density_trace_distance π hCP t ρ hρ htr c hc hmass).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs hc))

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SourceMixing

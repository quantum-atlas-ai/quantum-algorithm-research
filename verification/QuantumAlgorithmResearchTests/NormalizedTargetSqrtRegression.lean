module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetSqrt
import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetLCHS
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetSqrtRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The supplied three-operation LCU word on an arbitrary reference-entangled
input has a uniform success floor and normalized-target error bound at
square-root unitary precision. -/
theorem lcu_sqrt_budget_on_actual_readout {n r : ℕ} [Nonempty (Fin n)]
    (P Q : Operator n) (a ω ν t : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (ha : 0 < a) (haω : a < ω) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2)
    (hα : 0 < coefficientMass
      (rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)))
    (G S : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Fin 3 × Fin n) ℂ)
    (hS : S ∈ Matrix.unitaryGroup (Fin 3 × Fin n) ℂ)
    (X Y : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hX1 : Matrix.trace X = 1) (hY1 : Matrix.trace Y = 1)
    (η ξ : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η)
    (hgate : ‖Gᴴ * S * G - coefficientLCUUnitary
      (rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν))
      (rescaledUnitaries P Q) (0 : Fin 3)‖ ≤ ξ) :
    let c := Real.cos (ν * t)
    let s := Real.sin (ν * t) / ν
    let weights := rescaledCoefficients a ω c s
    let α := coefficientMass weights
    let U := Gᴴ * S * G
    let hU := (Matrix.unitaryGroup (Fin 3 × Fin n) ℂ).mul_mem
      ((Matrix.unitaryGroup (Fin 3 × Fin n) ℂ).mul_mem (adjoint_unitary hG) hS) hG
    let K := ((α⁻¹ : ℝ) : ℂ) • rescaledStep P Q a ω c s
    let A := ChannelAmplification ((readoutInstrument U hU 0).branch 0) r X
    let B := ChannelAmplification (conjBranch K) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    let successFloor := 1 / (α * sharpGramRadius (a * s)) ^ 2
    successFloor ≤ q ∧
      (ξ ^ 2 + η / 2 < successFloor →
        (Real.sqrt (successFloor - η / 2) - ξ) ^ 2 ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
          ξ / Real.sqrt (successFloor - η / 2) + η / (2 * successFloor)) := by
  intro c s weights α U hU K A B p q successFloor
  let V := coefficientLCUUnitary weights (rescaledUnitaries P Q) (0 : Fin 3)
  have hV : V ∈ Matrix.unitaryGroup (Fin 3 × Fin n) ℂ :=
    coefficientLCUUnitary_unitary weights (rescaledUnitaries P Q) 0 hα
      (rescaled_lcu_terms_unitary P Q hP hQ)
  obtain ⟨_, _, _, _, _, hq, _, _, _⟩ := structured_readout_target_precision P Q a ω ν t
    hPh hQh hP hQ hPP hQQ hPQ ha haω hν hsq hα Y Y hY hY hY1 hY1 0 (by simp)
  have hq' : successFloor ≤ q := hq
  obtain ⟨hCorner, _, _, _⟩ := rescaled_readout_corner_and_counts P Q a ω c s hP hQ hα
  change readoutKraus V 0 0 = K at hCorner
  have hVbranch : (readoutInstrument V hV 0).branch 0 = conjBranch K := by
    change conjBranch (readoutKraus V 0 0) = conjBranch K
    rw [hCorner]
  have h := common_readout_sqrt_precision U V hU hV 0 X Y hX hY hX1 hY1 η ξ hprep hgate
  rw [hVbranch] at h
  obtain ⟨hmass, _, herror⟩ := h
  refine ⟨hq', ?_⟩
  intro hgap
  have hξ : 0 ≤ ξ := (norm_nonneg _).trans hgate
  have hη : 0 ≤ η := (Matrix.traceNorm_nonneg _).trans hprep
  have hSuccessFloor : 0 < successFloor := by nlinarith only [sq_nonneg ξ, hη, hgap]
  have hRootGap : ξ < Real.sqrt (successFloor - η / 2) := by
    apply Real.lt_sqrt_of_sq_lt
    linarith only [hgap]
  have hRootPos : 0 < Real.sqrt (successFloor - η / 2) := hξ.trans_lt hRootGap
  have hRootLe : Real.sqrt (successFloor - η / 2) ≤ Real.sqrt (q - η / 2) :=
    Real.sqrt_le_sqrt (sub_le_sub_right hq' _)
  obtain ⟨hp, hnorm⟩ := herror (hRootGap.trans_le hRootLe)
  have hFloor : Real.sqrt (successFloor - η / 2) - ξ ≤
      max 0 (Real.sqrt (max 0 (q - η / 2)) - ξ) :=
    ((sub_le_sub_right (hRootLe.trans (Real.sqrt_le_sqrt (le_max_right 0 _))) _).trans
      (le_max_right 0 _))
  refine ⟨(pow_le_pow_left₀ (sub_nonneg.mpr hRootGap.le) hFloor 2).trans hmass, hp, ?_⟩
  exact hnorm.trans (add_le_add
    (div_le_div_of_nonneg_left hξ hRootPos hRootLe)
    (div_le_div_of_nonneg_left hη (mul_pos (by norm_num) hSuccessFloor)
      (mul_le_mul_of_nonneg_left hq' (by norm_num))))

/-- On the same trace-one joint input, an exactly dark ideal readout has
zero raw output and the implemented readout leaks at most the square of
its workspace operator-norm error. -/
theorem dark_readout_has_quadratic_leakage {r m n : ℕ}
    (U V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) (a : Fin m)
    (X : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hX1 : Matrix.trace X = 1)
    (ξ : ℝ) (hgate : ‖U - V‖ ≤ ξ) :
    let A := ChannelAmplification ((readoutInstrument U hU a).branch a) r X
    let B := ChannelAmplification ((readoutInstrument V hV a).branch a) r X
    (Matrix.trace B).re = 0 → B = 0 ∧ (Matrix.trace A).re ≤ ξ ^ 2 := by
  intro A B hzero
  obtain ⟨_, hz, _⟩ := common_readout_sqrt_precision U V hU hV a
    X X hX hX hX1 hX1 0 ξ (by simp) hgate
  obtain ⟨hB, _, _, hMass⟩ := hz hzero
  exact ⟨hB, by simpa only [zero_div, Real.sqrt_zero, zero_add] using hMass⟩

end Qatlib.Tests.NormalizedTargetSqrtRegression

module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetReadout
import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetLCHS

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetReadoutRegression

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

/-- The actual prepared and selected unitary word, followed by zero readout,
is compared with the structured exponential on a supplied joint input.
The normalized error uses the same branch whose mass is bounded below. -/
theorem finite_precision_lcu_readout {n r : ℕ} [Nonempty (Fin n)]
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
    let A := ChannelAmplification ((readoutInstrument U hU 0).branch 0) r X
    let K := ((α⁻¹ : ℝ) : ℂ) • rescaledStep P Q a ω c s
    let B := ChannelAmplification (conjBranch K) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    let b := η / 2 + ξ
    let floor := 1 / (α * sharpGramRadius (a * s)) ^ 2
    floor ≤ q ∧ p ≤ 1 ∧ Matrix.traceNorm (A - B) + |p - q| ≤ 2 * b ∧ |p - q| ≤ b ∧
      (b < floor → floor - b ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ b / floor) := by
  intro c s weights α U hU A K B p q b floor
  let V := coefficientLCUUnitary weights (rescaledUnitaries P Q) (0 : Fin 3)
  have hV := coefficientLCUUnitary_unitary weights (rescaledUnitaries P Q) 0 hα
    (rescaled_lcu_terms_unitary P Q hP hQ)
  have hExact := structured_readout_target_precision P Q a ω ν t
    hPh hQh hP hQ hPP hQQ hPQ ha haω hν hsq hα Y Y hY hY hY1 hY1 0 (by simp)
  obtain ⟨_, _, _, _, _, hq, _, _, _⟩ := hExact
  have hq' : floor ≤ q := hq
  obtain ⟨hCorner, _, _, _⟩ := rescaled_readout_corner_and_counts P Q a ω c s hP hQ hα
  change readoutKraus V 0 0 = K at hCorner
  have hVbranch : (readoutInstrument V hV 0).branch 0 = conjBranch K := by
    change conjBranch (readoutKraus V 0 0) = conjBranch K
    rw [hCorner]
  have hPrec := common_readout_target_precision U V hU hV 0 0
    X Y hX hY hX1 hY1 η ξ hprep hgate
  rw [hVbranch] at hPrec
  obtain ⟨hupper, hjoint, hmass, _, herror⟩ := hPrec
  refine ⟨hq', hupper, hjoint, hmass, ?_⟩
  intro hgap
  have hGap : b < q := hgap.trans_le hq'
  obtain ⟨hp, hp0, hnorm⟩ := herror hGap
  have hb : 0 ≤ b := (abs_nonneg (p - q)).trans hmass
  have hpFloor : floor - b ≤ p := (sub_le_sub_right hq' b).trans hp
  have hFloorPos : 0 < floor := hb.trans_lt hgap
  refine ⟨hpFloor, hp0, hnorm.trans ?_⟩
  exact div_le_div_of_nonneg_left hb hFloorPos (hq'.trans (le_max_right p q))

end Qatlib.Tests.NormalizedTargetReadoutRegression

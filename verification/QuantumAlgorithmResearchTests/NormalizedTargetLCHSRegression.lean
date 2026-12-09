module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetLCHS

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetLCHSRegression

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped ComplexOrder

/-- The literal zero-readout branch on the supplied joint density has the
same mass floor as the scaled physical target, with the circuit macro
counts and a transported accuracy guarantee on that same branch. -/
theorem actual_lcu_readout_on_joint_input {n r : ℕ} [Nonempty (Fin n)]
    (P Q : Operator n) (a ω ν t : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (ha : 0 < a) (haω : a < ω) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2)
    (hα : 0 < coefficientMass
      (rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)))
    (X Y : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let weights := rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let α := coefficientMass weights
    let U := coefficientLCUUnitary weights (rescaledUnitaries P Q) (0 : Fin 3)
    let I := readoutInstrument U
      (coefficientLCUUnitary_unitary weights (rescaledUnitaries P Q) 0 hα
        (rescaled_lcu_terms_unitary P Q hP hQ)) 0
    let K := ((α⁻¹ : ℝ) : ℂ) •
      rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let A := ChannelAmplification (I.branch 0) r X
    let B := ChannelAmplification (conjBranch K) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    let floor := 1 / (α * sharpGramRadius (a * (Real.sin (ν * t) / ν))) ^ 2
    (∀ ψ : QState (Fin 3 × Fin n),
      Run (select (phaseAbsorbed weights (rescaledUnitaries P Q)))
        (scaledLCUCircuit (I := Fin n) weights 0) ψ = ApplyGate U ψ) ∧
      QueryCount (scaledLCUCircuit (I := Fin n) weights 0) = 1 ∧
      GateCount (scaledLCUCircuit (I := Fin n) weights 0) = 2 ∧
      (Real.exp (-a * t) : ℂ) • ((α : ℂ) • K) = (Real.exp (-a * t) : ℂ) •
        rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν) ∧
      floor ≤ p ∧ floor ≤ q ∧ p ≤ 1 ∧ |p - q| ≤ η / 2 ∧
      (η / 2 < floor →
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2) / max p q) := by
  intro weights α U I K A B p q floor
  obtain ⟨hRun, hSelect, hPrep, hTarget, hp, hq, hupper, hmass, herror⟩ :=
    structured_readout_target_precision P Q a ω ν t
      hPh hQh hP hQ hPP hQQ hPQ ha haω hν hsq hα X Y hX hY htrX htrY η hprep
  exact ⟨hRun, hSelect, hPrep, hTarget, hp, hq, hupper, hmass, fun hgap => herror (hgap.trans_le hq)⟩

end Qatlib.Tests.NormalizedTargetLCHSRegression

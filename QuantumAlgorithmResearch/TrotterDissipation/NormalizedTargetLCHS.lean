module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetReadout
public import Qatlib.Concepts.LcuPostselect.ScaledLCU.ApproximateCoefficientLCU
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
public import Qatlib.Concepts.MbqcFlow.FlowDecision.QuantumGibbs
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
import Qatlib.Concepts.BlockEncoding.StateBlockEncoding.FiberBridge
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target precision of the actual three-term LCU readout

The zero ancilla outcome selects the Kraus corner of the three-term
PREPARE–SELECT–PREPARE-adjoint unitary. No input preparation oracle is used.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

/-- The given identity and generator unitaries are the three terms
selected by the physical coefficient LCU. -/
public theorem rescaled_lcu_terms_unitary {n : ℕ} (P Q : Operator n)
    (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∀ j, rescaledUnitaries P Q j ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  intro j
  fin_cases j
  · simp [rescaledUnitaries]
  · simpa [rescaledUnitaries] using hP
  · simpa [rescaledUnitaries] using hQ

/-- The actual three selected terms sum to the Public affine propagator. -/
private theorem rescaled_lcu_weighted_sum {n : ℕ} (P Q : Operator n) (a ω c s : ℝ) :
    (∑ j : Fin 3, rescaledCoefficients a ω c s j • rescaledUnitaries P Q j) =
      rescaledStep P Q a ω c s := by
  simp [rescaledCoefficients, rescaledUnitaries, Fin.sum_univ_succ,
    rescaledStep, shiftedGenerator, smul_add, smul_smul, mul_comm, mul_left_comm] <;>
    ext i j <;> simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]

/-- The zero readout Kraus matrix is the scaled step encoded by the actual
three-term LCU, whose circuit uses one SELECT and two preparation operations. -/
public theorem rescaled_readout_corner_and_counts {n : ℕ}
    (P Q : Operator n) (a ω c s : ℝ)
    (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hα : 0 < coefficientMass (rescaledCoefficients a ω c s)) :
    let weights := rescaledCoefficients a ω c s
    let U := coefficientLCUUnitary weights (rescaledUnitaries P Q) (0 : Fin 3)
    readoutKraus U 0 0 = (((coefficientMass weights)⁻¹ : ℝ) : ℂ) •
        rescaledStep P Q a ω c s ∧
      QueryCount (scaledLCUCircuit (I := Fin n) weights 0) = 1 ∧
      GateCount (scaledLCUCircuit (I := Fin n) weights 0) = 2 ∧
      (∀ ψ : QState (Fin 3 × Fin n),
        Run (select (phaseAbsorbed weights (rescaledUnitaries P Q)))
          (scaledLCUCircuit (I := Fin n) weights 0) ψ = ApplyGate U ψ) := by
  let weights := rescaledCoefficients a ω c s
  let U := coefficientLCUUnitary weights (rescaledUnitaries P Q) (0 : Fin 3)
  have hEnc := coefficientLCUUnitary_blockEncoding weights (rescaledUnitaries P Q)
    0 hα (rescaled_lcu_terms_unitary P Q hP hQ)
  rw [rescaled_lcu_weighted_sum P Q a ω c s] at hEnc
  have hFrame : prepareLift (I := Fin n) (Ket (0 : Fin 3)) =
      encodingFiber (I := Fin n) (0 : Fin 3) := by
    ext ⟨j, i⟩ k
    by_cases hi : i = k <;> simp [prepareLift, encodingFiber, Qatlib.Foundations.PureStateMath.Ket, hi]
  rw [hFrame] at hEnc
  have hBlock := (isBlockEncoding_iff_blockEncoding U 0
    (rescaledStep P Q a ω c s) (coefficientMass weights)).mpr hEnc
  exact ⟨hBlock.2.2, rfl, rfl,
    fun ψ => (scaled_lcu_run_and_cost 0 weights (rescaledUnitaries P Q) ψ).1⟩

/-- The actual structured LCU zero readout implements the scaled physical closed form.
The same execution has macro counts, a reference-uniform success floor, and
the joint preparation-error bound relative to the scaled target. -/
public theorem structured_readout_target_precision {n r : ℕ} [Nonempty (Fin n)]
    (P Q : Operator n) (a ω ν t : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (_ha : 0 < a) (_haω : a < ω) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2)
    (hα : 0 < coefficientMass
      (rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)))
    (X Y : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let c := Real.cos (ν * t)
    let s := Real.sin (ν * t) / ν
    let weights := rescaledCoefficients a ω c s
    let α := coefficientMass weights
    let U := coefficientLCUUnitary weights (rescaledUnitaries P Q) (0 : Fin 3)
    let I := readoutInstrument U
      (coefficientLCUUnitary_unitary weights (rescaledUnitaries P Q) 0 hα
        (rescaled_lcu_terms_unitary P Q hP hQ)) 0
    let F := rescaledStep P Q a ω c s
    let K := ((α⁻¹ : ℝ) : ℂ) • F
    let A := ChannelAmplification (I.branch 0) r X
    let B := ChannelAmplification (conjBranch K) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    let floor := 1 / (α * sharpGramRadius (a * s)) ^ 2
    (∀ ψ : QState (Fin 3 × Fin n),
      Run (select (phaseAbsorbed weights (rescaledUnitaries P Q)))
        (scaledLCUCircuit (I := Fin n) weights 0) ψ = ApplyGate U ψ) ∧
      QueryCount (scaledLCUCircuit (I := Fin n) weights 0) = 1 ∧
      GateCount (scaledLCUCircuit (I := Fin n) weights 0) = 2 ∧
      (Real.exp (-a * t) : ℂ) • ((α : ℂ) • K) = (Real.exp (-a * t) : ℂ) • F ∧
      floor ≤ p ∧ floor ≤ q ∧ p ≤ 1 ∧ |p - q| ≤ η / 2 ∧
      (η / 2 < q →
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2) / max p q) := by
  intro c s weights α U I F K A B p q floor
  obtain ⟨hK, hQuery, hGate, hRun⟩ := rescaled_readout_corner_and_counts P Q a ω c s hP hQ hα
  change readoutKraus U 0 0 = K at hK
  have hBranch : I.branch 0 = conjBranch K := by
    change conjBranch (readoutKraus U 0 0) = conjBranch K
    rw [hK]
  have hScale : (α : ℂ) • K = F := by
    change (α : ℂ) • (((α⁻¹ : ℝ) : ℂ) • F) = F
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne', Complex.ofReal_one, one_smul]
  have hPhysical : (Real.exp (-a * t) : ℂ) • ((α : ℂ) • K) =
      (Real.exp (-a * t) : ℂ) • F := congrArg (fun A : Operator n => (Real.exp (-a * t) : ℂ) • A) hScale
  have hcurve : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 := by
    change Real.cos (ν * t) ^ 2 + (ω ^ 2 - a ^ 2) * (Real.sin (ν * t) / ν) ^ 2 = 1
    rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hleft : rescaledStep P Q a ω c (-s) * F = 1 :=
    (rescaledStep_inverse P Q a ω c s hPP hQQ hPQ hcurve).1
  have hinv : F⁻¹ * F = 1 := by
    rw [Matrix.inv_eq_left_inv hleft]
    exact hleft
  let L := (α : ℂ) • F⁻¹
  have hLK : L * K = 1 := by
    change ((α : ℂ) • F⁻¹) * (((α⁻¹ : ℝ) : ℂ) • F) = 1
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hα.ne', Complex.ofReal_one, one_smul, hinv]
  let R := sharpGramRadius (a * s)
  have hNegCurve : c ^ 2 + (ω * (-s)) ^ 2 - (a * (-s)) ^ 2 = 1 := by
    calc
      _ = c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 := by ring
      _ = 1 := hcurve
  have hNeg := sharp_gram_operator_norm P Q c (ω * (-s)) (a * (-s))
    hPh hQh hPP hQQ hPQ hNegCurve
  rw [rescaledStep_physical_coefficients] at hNeg
  have hRad : sharpGramRadius (a * (-s)) = R := by
    change sharpGramRadius (a * (-s)) = sharpGramRadius (a * s)
    simp [sharpGramRadius, mul_neg]
  have hnorm : ‖F⁻¹‖ ≤ R := by
    rw [Matrix.inv_eq_left_inv hleft]
    simpa only [hRad] using hNeg
  have hR : 0 < R :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (abs_nonneg _)
  have hL : ‖L‖ ≤ α * R := by
    change ‖(α : ℂ) • F⁻¹‖ ≤ α * R
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    exact mul_le_mul_of_nonneg_left hnorm hα.le
  have hp : floor ≤ p := by
    change 1 / (α * R) ^ 2 ≤ (Matrix.trace (ChannelAmplification (I.branch 0) r X)).re
    rw [hBranch]
    exact conjugation_mass_lower_of_left_inverse K L (α * R) (mul_pos hα hR) hL hLK X hX htrX
  have hq : floor ≤ q :=
    conjugation_mass_lower_of_left_inverse K L (α * R) (mul_pos hα hR) hL hLK Y hY htrY
  have htrace : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
  have hraw : Matrix.traceNorm
      (ChannelAmplification (I.branch 0) r Y - ChannelAmplification (conjBranch K) r Y) ≤ 0 := by
    rw [hBranch, sub_self]
    simp
  have hprec := normalized_target_precision (I.branch 0) (conjBranch K) (I.cp 0) (I.tni 0)
    (completelyPositive_conjBranch K) X Y hX hY htrace η 0 hprep hraw
  refine ⟨hRun, hQuery, hGate, hPhysical, hp, hq, ?_, ?_, ?_⟩
  · simpa only [htrX, Complex.one_re] using hprec.1
  · simpa only [add_zero] using hprec.2.1
  · intro hgap
    have hg : η / 2 + 0 < q := by simpa only [add_zero] using hgap
    simpa only [add_zero] using (hprec.2.2.2 hg).2.2

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

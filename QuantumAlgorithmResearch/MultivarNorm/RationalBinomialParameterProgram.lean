module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialParameterArithmetic
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNormProgram
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Complete scalar-parameter preparation in the original target producer

The supplied coupling removes the last rational normalization inside the program
wrapper. Scalar-packet interiors and the machine-cost model remain explicit residuals.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem width_payload (q : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ≤ binomialRatPayload q := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight binomialRatPayload
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem cap_mono {a b : ℕ} (h : a ≤ b) :
    binomialParameterOpGateCap a ≤ binomialParameterOpGateCap b := by
  unfold binomialParameterOpGateCap Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap
  gcongr

/-- All three scalar packets receive the values and coupling from the same charged run. -/
theorem binomial_target_parameters_computed (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketParametersComputed d z τ η
    r.1 = (binomialTargetPacketNormComputed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketNormComputed d z τ η).2 ∧
    r.2.1 ≤ binomialParameterOpGateCap (1454+492*binomialTargetInputBits d z τ η) := by
  let L := binomialTargetInputBits d z τ η
  let C := binomialSourcePreprocessed τ
  let N := C.1.2
  let D := binomialComplexUpperComputed d N
  let Z := binomialComplexUpperComputed z N
  have hd1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hd2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hC := binomial_source_preprocessed τ
  have hsrc := binomial_source_height_bits d z τ η
  have hn : N.size ≤ 16+4*L := by
    dsimp only [N,C]
    rw [hC.2.1]
    exact hsrc.2.1
  have he : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight C.1.1).size ≤ 5+2*L := by
    dsimp only [C]
    rw [hC.1]
    exact hsrc.1
  have hD := binomial_complex_upper_computed d N
  have hZ := binomial_complex_upper_computed z N
  have dw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D.1.1).size ≤ 108+36*L := by
    have h := hD.2.2.1
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D.1.1).size ≤ _ at h
    omega
  have zw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z.1.1).size ≤ 108+36*L := by
    have h := hZ.2.2.1
    change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z.1.1).size ≤ _ at h
    omega
  have hv := binomial_parameters_computed d z D.1.1 Z.1.1 C.1.1 N
  have hg : (binomialParametersComputed d z D.1.1 Z.1.1 C.1.1 N).2.1 ≤
      binomialParameterOpGateCap (1454+492*L) :=
    hv.2.2.2.trans (cap_mono (by omega))
  dsimp only [D,Z,N,C] at hv hg
  dsimp only [binomialTargetPacketParametersComputed,binomialTargetPacketNormComputed]
  generalize hCe : binomialSourcePreprocessed τ = source at hv hg ⊢
  generalize hMe : binomialPrecisionPreprocessed η = precision
  generalize hDe : binomialComplexUpperComputed d source.1.2 = upperD at hv hg ⊢
  generalize hZe : binomialComplexUpperComputed z source.1.2 = upperZ at hv hg ⊢
  generalize hVe : binomialParametersComputed d z upperD.1.1 upperZ.1.1 source.1.1 source.1.2 = v at hv hg ⊢
  refine ⟨?_,?_,?_⟩
  · simp only [hv.1,binomialParameterReference,binomialProgramFromParameters,binomialProgramAtGrid]
  · simp only [hv.1,hv.2.1,binomialParameterReference,binomialProgramFromParameters,binomialProgramAtGrid]
  · exact hg

/-- Add the actual parameter bill without discarding any older component. -/
theorem binomial_target_parameters_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let r := binomialTargetPacketParametersComputed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2 ≤
      binomialParameterTotalGateCap (binomialTargetInputBits d z τ η) := by
  have hp := binomial_target_parameters_computed d z τ η
  have hn := binomial_target_norm_computed_work d z τ η hτ hc
  dsimp only
  rw [hp.2.1]
  have h := Nat.add_le_add hp.2.2 hn
  simpa only [binomialParameterTotalGateCap,Nat.add_assoc] using h

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The actual parameter-computed record retains the original oracle model and accuracy contract. -/
theorem binomial_parameters_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketParametersComputed d z τ η
    let L := binomialTargetInputBits d z τ η
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2 ≤
      binomialParameterTotalGateCap L ∧ r.2.1 ≤ binomialParameterOpGateCap (1454+492*L) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have h := binomial_target_parameters_computed d z τ η
  refine ⟨binomial_target_parameters_work d z τ η hτ hc,h.2.2,?_⟩
  rw [h.1]
  obtain ⟨_,_,rest⟩ := binomial_norm_computed_target_resources d z τ η hτ hc hη S A U hU hs
  exact rest

end QuantumAlgorithmResearch.MultivarNorm

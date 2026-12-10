module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarAssembly
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeEmittedWord
public import Qatlib.Concepts.QspSimulation.Achievability.OraclePerturbation

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding.BlockEncoding
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing

/-! # Actual original-query execution of the produced auxiliary approximation -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- Five macro occurrences amplify only D's error; grade gates and the raw oracle stay exact. -/
theorem binomial_coordinate_macro_error (t : ℚ) (u : ℚ × ℚ)
    (D D' : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (hD : D ∈ Matrix.unitaryGroup QuadraticWorkspace ℂ)
    (hD' : D' ∈ Matrix.unitaryGroup QuadraticWorkspace ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : ‖D'-D‖ ≤ δ)
    (S : Type) [Fintype S] [DecidableEq S]
    (O : Matrix (QuadraticWorkspace × S) (QuadraticWorkspace × S) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (QuadraticWorkspace × S) ℂ) :
    let cs := binomialCoordinateWord (S := S) t (rationalBinomialComplex u) D' 1
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    ‖evaluate O cs-evaluate O (binomialCoordinateWord (S := S) t (rationalBinomialComplex u) D 1)‖ ≤ 5*δ := by
  let body := binomialCoordinateStep (S := S) t (rationalBinomialComplex u) 1 ++
    binomialCoordinateStep (S := S) t (rationalBinomialComplex u) 0 ++ [.forward]
  have hg (s : Fin 2) : binomialGradeGate (t : ℝ) (rationalBinomialComplex u) s ⊗ₖ
      (1 : Matrix S S ℂ) ∈ Matrix.unitaryGroup (QuadraticWorkspace × S) ℂ := by
    apply Qatlib.Foundations.PureStateMath.tensorGate_unitary
    · rw [← (binomial_grade_emit t u s).1]
      exact binomial_grade_emitted_unitary t u s
    · exact (Matrix.unitaryGroup S ℂ).one_mem
  have hb : WellFormedAdjointCircuit body := by simp [body,binomialCoordinateStep,hg]
  have hw (M : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
      (hM : M ∈ Matrix.unitaryGroup QuadraticWorkspace ℂ) :
      WellFormedAdjointCircuit (oneQuerySignalWord (S := S) M 1) := by
    simp only [oneQuerySignalWord,Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff,Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil,and_true]
    exact ⟨Qatlib.Foundations.PureStateMath.tensorGate_unitary hM (Matrix.unitaryGroup S ℂ).one_mem,
      Qatlib.Foundations.PureStateMath.tensorGate_unitary (Matrix.unitaryGroup QuadraticWorkspace ℂ).one_mem
        (Matrix.unitaryGroup S ℂ).one_mem⟩
  let V (M : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) := evaluate O (oneQuerySignalWord (S := S) M 1)
  have hv (M : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) : V M = (M ⊗ₖ (1 : Matrix S S ℂ))*O := by
    simp [V,oneQuerySignalWord,evaluate,instructionMatrix]
  have htensor : ‖D' ⊗ₖ (1 : Matrix S S ℂ)-D ⊗ₖ (1 : Matrix S S ℂ)‖ ≤ δ := by
    have hx : D' ⊗ₖ (1 : Matrix S S ℂ)-D ⊗ₖ (1 : Matrix S S ℂ) = (D'-D) ⊗ₖ (1 : Matrix S S ℂ) := by
      ext ⟨i,s⟩ ⟨j,r⟩
      simp [Matrix.kroneckerMap_apply,sub_mul]
    rw [hx]
    exact (Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_kronecker_le _ _).trans ((mul_le_mul_of_nonneg_left
      Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le (norm_nonneg _)).trans (by simpa only [mul_one] using he))
  have hV : ‖V D'-V D‖ ≤ δ := by
    rw [hv,hv]
    have hprod := contractive_product_error (D' ⊗ₖ (1 : Matrix S S ℂ)) O
      (D ⊗ₖ (1 : Matrix S S ℂ)) O
      (unitary_norm_le_one (Qatlib.Foundations.PureStateMath.tensorGate_unitary hD' (Matrix.unitaryGroup S ℂ).one_mem))
      (unitary_norm_le_one hO)
    exact hprod.trans (by simpa only [sub_self,norm_zero,zero_add] using htensor)
  have herror := evaluate_operator_error_le_queries body (V D) (V D') δ hb
    ((hw D hD).evaluate_unitary hO) ((hw D' hD').evaluate_unitary hO) hδ hV
  refine ⟨feedback_expand_wellFormed _ _ (hw D' hD') hb,?_,?_,?_⟩
  · simp [binomialCoordinateWord,binomialCoordinateStep,feedbackExpandWord,
      oneQuerySignalWord,Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit,adjointInstruction,adjointQueryCount]
  · simp [binomialCoordinateWord,binomialCoordinateStep,feedbackExpandWord,
      oneQuerySignalWord,Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit,adjointInstruction,adjointGateCount]
  · unfold binomialCoordinateWord
    rw [feedback_expand_evaluate,feedback_expand_evaluate]
    simpa [body,adjointQueryCount,binomialCoordinateStep] using herror

/-- G81: the actual finite scalar producer reaches the original signal and Born consumer. -/
theorem binomial_approx_filter (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) (ht : 0 ≤ t) (hη : 0 < η)
    (hu : ‖rationalBinomialComplex u‖ ≤ 1) (hd : (t : ℝ)^2+‖rationalBinomialComplex d‖ ≤ 1)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A) :
    let cs := binomialCoordinateWord (S := S) t (rationalBinomialComplex u) (binomialApproxNumericalGate t d u η) 1
    let W := evaluate (quadraticRaw U) cs
    let E := quadraticExternal (S := S)
    let Q := reenteredQuadraticTarget (rationalBinomialComplex d) (2*(t : ℂ)^2*rationalBinomialComplex u) A
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q W E E 1 (20*(η : ℝ)) ∧
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState S, Qatlib.Foundations.PureStateMath.Normalized ψ →
      |postselectionProbability W E E ψ-‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖^2| ≤
        (20*(η : ℝ))*(2*‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖+20*(η : ℝ)) := by
  have htR : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨hD',heD⟩ := binomial_approx_numerical_gate t d u η ht hη hu hd
  have hD := (binomial_numerical_gate (t : ℝ) (rationalBinomialComplex d)
    (rationalBinomialComplex u) htR hu hd).1
  obtain ⟨he,_,_,_⟩ := binomial_coordinate_circuit (t : ℝ) (rationalBinomialComplex d)
    (rationalBinomialComplex u) htR hu hd S A U hU hs
  simp only [Complex.ofReal_ratCast] at he
  have hraw : quadraticRaw U ∈ Matrix.unitaryGroup (QuadraticWorkspace × S) ℂ :=
    oneQuerySignalRaw_unitary (packing_memory_raw_unitary hU)
  obtain ⟨hw,hq,hg,herr⟩ := binomial_coordinate_macro_error t u
    (binomialNumericalGate (t : ℝ) (rationalBinomialComplex d) (rationalBinomialComplex u))
    (binomialApproxNumericalGate t d u η) hD hD' (4*(η : ℝ)) (by positivity) heD S (quadraticRaw U) hraw
  have h20 : 5*(4*(η : ℝ))=20*(η : ℝ) := by ring
  rw [h20] at herr
  let cs := binomialCoordinateWord (S := S) t (rationalBinomialComplex u) (binomialApproxNumericalGate t d u η) 1
  let Q := reenteredQuadraticTarget (rationalBinomialComplex d) (2*(t : ℂ)^2*rationalBinomialComplex u) A
  have hb : BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
    refine ⟨hw.evaluate_unitary hraw,he.left_isometry,he.right_isometry,by norm_num,by positivity,?_⟩
    dsimp only [Q]
    rw [one_smul, ← he.encoded, norm_sub_rev]
    exact (compress_sub_norm_le he.left_isometry he.right_isometry _ _).trans herr
  refine ⟨hw,hq,hg,hb,?_⟩
  intro ψ hψ
  simpa only [one_pow,one_mul] using (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.BlockEncoding.postselection_probability_error hb) hψ

/-- Compact Gaussian-rational targets now feed the produced approximate numerical gate. -/
theorem rational_binomial_approximate_circuit (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A) :
    let β := rationalBinomialComplexScale d z τ
    let t := rationalBinomialComplexAmplitude d z τ
    let u := rationalBinomialComplexInternal d z τ
    let nd : ℚ × ℚ := (d.1/β,d.2/β)
    let cs := binomialCoordinateWord (S := S) t (rationalBinomialComplex u)
      (binomialApproxNumericalGate t nd u η) 1
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((β : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  obtain ⟨_,ht,hu,hd,he⟩ := rational_binomial_complex_parameters d z τ hτ hc
  have hdEq : rationalBinomialComplex (d.1/rationalBinomialComplexScale d z τ,
      d.2/rationalBinomialComplexScale d z τ) =
      rationalBinomialComplex d/(rationalBinomialComplexScale d z τ : ℂ) := by
    unfold rationalBinomialComplex
    push_cast
    ring
  have h := binomial_approx_filter (rationalBinomialComplexAmplitude d z τ)
    (d.1/rationalBinomialComplexScale d z τ,d.2/rationalBinomialComplexScale d z τ)
    (rationalBinomialComplexInternal d z τ) η ht hη hu (by rw [hdEq]; exact hd) S A U hU hs
  rw [hdEq,he,reentered_target_div] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end QuantumAlgorithmResearch.MultivarNorm

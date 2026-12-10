module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNumericalGate
public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticCertificate
public import QuantumAlgorithmResearch.MultivarNorm.JointPolynomialCircuit
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexCertificate
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialCertificate

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding

/-! # The original query word with computed algebraic D and identity P

The small scalar-root completion is actually used, not discarded in favor of
an existential choice. All numerical gates still act on auxiliary registers.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- The existing feedback proof consumes the explicit gate's complete macro actions. -/
theorem binomial_constructed_circuit (t : ℝ) (d u : ℂ) (ht : 0 ≤ t)
    (hu : ‖u‖ ≤ 1) (hd : t^2+‖d‖ ≤ 1)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A) :
    let cs := reenteredQuadraticWord (S := S) t u (binomialNumericalGate t d u) 1
    let E := quadraticExternal (S := S)
    ProjectedUnitaryEncoding (reenteredQuadraticTarget d (2*(t : ℂ)^2*u) A)
      (evaluate (quadraticRaw U) cs) E E ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 := by
  let K := packingTransfer (reenteredQuadraticA u) (reenteredQuadraticH t u []) (reenteredQuadraticC t) d
  obtain ⟨hD,hrow,hfixed⟩ := binomial_numerical_gate t d u ht hu hd
  have hJ := binomial_work_isometry
  have hS : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry binomialSavedFrame :=
    packing_memory_saved_isometry quadraticFrame quadratic_frame_isometry
  have hJS : binomialWorkFrameᴴ * binomialSavedFrame = 0 :=
    packing_memory_work_saved quadraticFrame quadraticFrame
  have hm (T : Type) [Fintype T] [DecidableEq T]
      (V : Matrix (PackingMemoryAux QuadraticAux (Fin 3) × T)
        (PackingMemoryAux QuadraticAux (Fin 3) × T) ℂ)
      (hV : V ∈ Matrix.unitaryGroup _ ℂ)
      (hid : (binomialSavedFrame ⊗ₖ (1 : Matrix T T ℂ))ᴴ * V *
        (binomialSavedFrame ⊗ₖ (1 : Matrix T T ℂ)) = 1) :=
    one_query_signal binomialWorkFrame binomialWorkFrame binomialWorkFrame
      binomialSavedFrame binomialSavedFrame binomialSavedFrame K
      1 (binomialNumericalGate t d u) hJ (by simp) hD (by simp) (by simp)
      hfixed hrow V hV
      (one_query_signal_identity_transport V binomialSavedFrame binomialSavedFrame hV hS hS hid)
  have hc := packing_polynomial_circuit_of_macro (Fin 3) (Fin 3) Bool
    (PackingMemoryAux QuadraticAux (Fin 3)) (reenteredQuadraticA u) (reenteredQuadraticC t) d
    quadraticF (reenteredQuadraticH t u) (reenteredQuadraticPoly d (2*(t : ℂ)^2*u)) 2
    binomialWorkFrame binomialWorkFrame binomialWorkFrame
    binomialSavedFrame binomialSavedFrame binomialSavedFrame
    (reentered_recurrence t u) (reentered_truncation t u) (by simp [reenteredQuadraticPoly])
    (reentered_coefficients t d u) hJ hJ hJ hS hS hS hJS hJS hJS
    (binomialNumericalGate t d u) 1 hm
  obtain ⟨_,_,_,_,_,_,_,hbanks⟩ := packing_memory_banks (Fin 3) (Fin 3) Bool QuadraticAux
    quadraticFrame quadraticFrame quadraticF quadratic_frame_isometry quadratic_frame_isometry
  obtain ⟨hV,hwork,hsaved,_,_⟩ := hbanks S A U hU hs
  simpa [reentered_evaluation, reenteredQuadraticWord, quadraticRaw,
    quadraticExternal, binomialWorkFrame, binomialSavedFrame] using
      hc S A (packingMemoryRaw (Unit ⊕ Fin 3) U) hV hwork hsaved

/-- G73: the full physical filter has explicit D and P, including its kernel branch. -/
theorem binomial_constructed_filter : ∀ (t : ℝ) (d u : ℂ),
  0 ≤ t → ‖u‖ ≤ 1 → t^2+‖d‖ ≤ 1 →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := reenteredQuadraticWord (S := S) t u (binomialNumericalGate t d u) 1
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := reenteredQuadraticTarget d (2*(t : ℂ)^2*u) A
  ProjectedUnitaryEncoding Q (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = Q *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖^2 ∧
    postselectionOutput (evaluate V cs) E E ψ = Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (Q *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈ Set.Icc (0 : ℝ) 1) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := by
  intro t d u ht hu hd S _ _ A U hU hs
  obtain ⟨he,hw,hq,hg⟩ := binomial_constructed_circuit t d u ht hu hd S A U hU hs
  refine ⟨he,hw,hq,hg,by decide,?_⟩
  intro ψ
  let q := reenteredQuadraticPoly d (2*(t : ℂ)^2*u)
  have hep : ProjectedUnitaryEncoding (ncPolyEval A q)
      (evaluate (quadraticRaw U) (reenteredQuadraticWord t u (binomialNumericalGate t d u) 1))
      quadraticExternal quadraticExternal := by simpa only [q, reentered_evaluation] using he
  have hp := polynomial_word_postselection (quadraticRaw U)
    (reenteredQuadraticWord t u (binomialNumericalGate t d u) 1) quadraticExternal A q ψ hep
  have hprob := polynomial_word_probability (quadraticRaw U)
    (reenteredQuadraticWord t u (binomialNumericalGate t d u) 1) quadraticExternal A q ψ hep
  have hker := polynomial_word_kernel (quadraticRaw U)
    (reenteredQuadraticWord t u (binomialNumericalGate t d u) 1) quadraticExternal A q ψ hep
  have hout := And.intro hp.1 (And.intro hp.2.1 (And.intro hp.2.2 (And.intro hprob hker)))
  simpa only [q, reentered_evaluation] using hout

/-- Finite Gaussian-rational inputs now determine D/P by scalar formulas.
Only their exact mathematical interpretation uses real square roots. -/
theorem rational_binomial_computed_circuit (d z : ℚ × ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A) :
    let β := rationalBinomialComplexScale d z τ
    let t := (rationalBinomialComplexAmplitude d z τ : ℝ)
    let u := rationalBinomialComplex (rationalBinomialComplexInternal d z τ)
    let D := binomialNumericalGate t (rationalBinomialComplex d / (β : ℂ)) u
    let cs := rationalBinomialComplexWord (S := S) d z τ D 1
    let Q := (β : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    ProjectedUnitaryEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 := by
  obtain ⟨_,ht,hu,hd,he⟩ := rational_binomial_complex_parameters d z τ hτ hc
  have htr : (0 : ℝ) ≤ rationalBinomialComplexAmplitude d z τ := by exact_mod_cast ht
  have h := binomial_constructed_circuit (rationalBinomialComplexAmplitude d z τ)
    (rationalBinomialComplex d / (rationalBinomialComplexScale d z τ : ℂ))
    (rationalBinomialComplex (rationalBinomialComplexInternal d z τ)) htr hu hd S A U hU hs
  simp only [Complex.ofReal_ratCast] at h
  rw [he, reentered_target_div] at h
  exact h

end QuantumAlgorithmResearch.MultivarNorm

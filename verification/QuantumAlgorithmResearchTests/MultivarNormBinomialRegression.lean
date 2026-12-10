import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialFilter
import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialNorm
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Complete contracts, complex physical execution, zero boundaries and optimality. -/
namespace Tests.MultivarNormBinomial
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : ∀ (d z : ℂ), 0 < quadraticBinomialScale d z →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := quadraticBinomialWord (S := S) d z D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (quadraticBinomialScale d z : ℂ)⁻¹ • reenteredQuadraticTarget d z A
  ProjectedUnitaryEncoding Q (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = Q *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ = Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (Q *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := quadratic_binomial_filter

example : ∀ (d z : ℂ),
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
    ‖packingJointBlock quadraticF A‖ ≤ 1 →
      ‖reenteredQuadraticTarget d z A‖ ≤ quadraticBinomialScale d z) ∧
  ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF (quadraticBinomialTuple d z) ∧
    ‖reenteredQuadraticTarget d z (quadraticBinomialTuple d z)‖ = quadraticBinomialScale d z :=
  quadratic_binomial_joint_norm

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_binomial_filter
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_binomial_joint_norm
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_binomial_normalization_floor

-- The lower bound is about normalization of arbitrary unitary compressions, not query counts.
example (a : ℝ) (ha : 0 < a) (W : Matrix (Fin 3) (Fin 3) ℂ)
    (L R : Matrix (Fin 3) (Fin 2) ℂ) (h : ProjectedUnitaryEncoding
      ((a : ℂ)⁻¹ • reenteredQuadraticTarget 0 1 (quadraticBinomialTuple 0 1)) W L R) :
    1/2 ≤ a := by simpa [quadraticBinomialScale] using quadratic_binomial_normalization_floor 0 1 a ha W L R h

-- A genuinely complex constant: generated sqrt amplitude, unchanged raw oracle and two Born masses.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF (quadraticBinomialTuple Complex.I 2) ∧
    let cs := quadraticBinomialWord (S := Fin 2) Complex.I 2 D P
    let E := quadraticExternal (S := Fin 2)
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionVector (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) =
      Complex.I • Pi.single 0 1 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 1 ∧
    postselectionOutput (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) =
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (Complex.I • Pi.single 0 1) ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 1 1) = 1/4 := by
  have hB : quadraticBinomialScale Complex.I 2 = 2 := by norm_num [quadraticBinomialScale]
  obtain ⟨D,P,h⟩ := quadratic_binomial_filter Complex.I 2 (by rw [hB]; norm_num)
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction (quadraticBinomialTuple Complex.I 2)
    (quadratic_binomial_tuple_contraction Complex.I 2)
  obtain ⟨_,hw,hq,hg,_,hb⟩ := h (Fin 2) (quadraticBinomialTuple Complex.I 2) U hU hs
  simp only [hB, Complex.ofReal_ofNat] at hb
  have hv0 : ((2 : ℂ)⁻¹ • reenteredQuadraticTarget Complex.I 2
      (quadraticBinomialTuple Complex.I 2)) *ᵥ Pi.single 0 1 = Complex.I • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticBinomialTuple,
      quadraticUnitPhase, quadraticSharpTuple, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_succ, Pi.single_apply]; ring
  have hv1 : ((2 : ℂ)⁻¹ • reenteredQuadraticTarget Complex.I 2
      (quadraticBinomialTuple Complex.I 2)) *ᵥ Pi.single 1 1 = (Complex.I/2) • Pi.single 1 1 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticBinomialTuple,
      quadraticUnitPhase, quadraticSharpTuple, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_succ, Pi.single_apply]; ring
  refine ⟨D,P,U,hU,hs,hw,hq,hg,(hb (Pi.single 0 1)).1.trans hv0,?_,?_,?_⟩
  · rw [(hb (Pi.single 0 1)).2.1, hv0]
    norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Pi.single_apply]
  · rw [(hb (Pi.single 0 1)).2.2.1, hv0]
  · rw [(hb (Pi.single 1 1)).2.1, hv1]
    norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Pi.single_apply]

example : quadraticBinomialAmplitude 0 1 = 1 := by
  norm_num [quadraticBinomialAmplitude, quadraticBinomialScale]
example : quadraticBinomialAmplitude Complex.I 0 = 0 := by
  simp [quadraticBinomialAmplitude]
example : quadraticBinomialScale 0 0 = 0 := by simp [quadraticBinomialScale]
example (d z : ℂ) : ‖quadraticUnitPhase d * star (quadraticUnitPhase z)‖ = 1 := by
  simp [quadratic_unit_phase_norm]

-- The excluded B=0 input is covered by the zero certificate, with no fictitious success.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2),
      let cs := reenteredQuadraticWord (S := Fin 2) 0 0 D P
      let E := quadraticExternal (S := Fin 2)
      postselectionProbability (evaluate (quadraticRaw U) cs) E E ψ = 0 ∧
      postselectionOutput (evaluate (quadraticRaw U) cs) E E ψ = none := by
  obtain ⟨D,P,h⟩ := reentered_quadratic_filter 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,_,_,_,_,hb⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  refine ⟨D,P,U,hU,?_⟩
  intro ψ
  exact (hb ψ).2.2.2.2 (by simp [reenteredQuadraticTarget])

-- Empty signals retain the executed word's query and numerical-gate costs.
example : ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
    adjointQueryCount (quadraticBinomialWord (S := Fin 0) 0 1 D P) = 5 ∧
    adjointGateCount (quadraticBinomialWord (S := Fin 0) 0 1 D P) = 16 := by
  obtain ⟨D,P,h⟩ := quadratic_binomial_filter 0 1 (by norm_num [quadraticBinomialScale])
  have hs : (quadraticFrame.kronecker (1 : Matrix (Fin 0) (Fin 0) ℂ))ᴴ *
      (1 : Matrix (QuadraticAux × Fin 0) (QuadraticAux × Fin 0) ℂ) *
      quadraticFrame.kronecker (1 : Matrix (Fin 0) (Fin 0) ℂ) =
      packingJointBlock quadraticF (fun _ : Bool => (0 : Matrix (Fin 0) (Fin 0) ℂ)) := by
    ext ⟨i,s⟩ j
    exact Fin.elim0 s
  obtain ⟨_,_,hq,hg,_,_⟩ := h (Fin 0) (fun _ => 0) 1 (by simp) hs
  exact ⟨D,P,hq,hg⟩

end Tests.MultivarNormBinomial

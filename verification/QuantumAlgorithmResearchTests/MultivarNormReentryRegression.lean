import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticFilter
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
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

/-! Weighted-corner access, complete G44, and a physical sharp-normalization test. -/
namespace Tests.MultivarNormReentry
open Matrix QuantumAlgorithmResearch.MultivarNorm

example : ∀ (t : ℝ) (d u : ℂ), 0 ≤ t → ‖u‖ ≤ 1 → t^2 + ‖d‖ ≤ 1 →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := reenteredQuadraticWord (S := S) t u D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := reenteredQuadraticTarget d (2*(t : ℂ)^2*u) A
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
      postselectionOutput (evaluate V cs) E E ψ = none) := reentered_quadratic_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.reentered_quadratic_filter

-- The same sharp input that cost success mass 1/4 under G41 now succeeds with mass 1.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF quadraticSharpTuple ∧
    let cs := reenteredQuadraticWord (S := Fin 2) 1 1 D P
    let E := quadraticExternal (S := Fin 2)
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionVector (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = Pi.single 0 1 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 1 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 1 1) = 0 ∧
    postselectionOutput (evaluate (quadraticRaw U) cs) E E (Pi.single 1 1) = none := by
  obtain ⟨D,P,h⟩ := reentered_quadratic_filter 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,hw,hq,hg,_,hb⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  have hv0 : reenteredQuadraticTarget 0 (2*(1 : ℂ)^2*1) quadraticSharpTuple *ᵥ
      Pi.single 0 1 = Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  have hv1 : reenteredQuadraticTarget 0 (2*(1 : ℂ)^2*1) quadraticSharpTuple *ᵥ
      Pi.single 1 1 = 0 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  refine ⟨D,P,U,hU,hs,hw,hq,hg,?_,?_,?_⟩
  · simpa using (hb (Pi.single 0 1)).1.trans hv0
  · rw [(hb (Pi.single 0 1)).2.1]
    norm_num at hv0 ⊢
    rw [hv0]
    norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Pi.single_apply]
  · exact (hb (Pi.single 1 1)).2.2.2.2 (by simpa using hv1)

-- There is no caller-supplied H and the new response really visits port zero.
example : reenteredQuadraticH 1 1 [true] 0 = 2 := by norm_num [reenteredQuadraticH]
example (w : List Bool) : reenteredQuadraticH 1 1 (false :: true :: w) = 0 := by
  exact reentered_truncation 1 1 _ (by simp)

end Tests.MultivarNormReentry

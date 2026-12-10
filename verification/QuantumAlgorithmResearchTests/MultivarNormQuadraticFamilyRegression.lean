import QuantumAlgorithmResearch.MultivarNorm.QuadraticScaledFilter
import QuantumAlgorithmResearch.MultivarNorm.QuadraticRaw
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

/-! Executable rational data, soundness, signed physical execution and rejection limits. -/
namespace Tests.MultivarNormQuadraticFamily
open Matrix QuantumAlgorithmResearch.MultivarNorm

-- G38 retains every source, completion, cost and output quantifier.
example : ∀ (d xy yx : ℚ), quadraticCertificateCheck d xy yx = true →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := quadraticFamilyWord (S := S) xy yx D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  ProjectedUnitaryEncoding (quadraticFamilyTarget d xy yx A) (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = quadraticFamilyTarget d xy yx A *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (quadraticFamilyTarget d xy yx A *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ =
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (quadraticFamilyTarget d xy yx A *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    (quadraticFamilyTarget d xy yx A *ᵥ ψ = 0 →
      postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := quadratic_family_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_family_filter
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_family_transfer_bound

-- These #evals execute rational arithmetic, not noncomputable complex matrices.
#eval quadraticCertificateCheck (1/4) (1/32) (1/16)
#eval quadraticCertificateCheck (1/4) (-1/32) (1/16)
#eval quadraticCertificateCheck 1 0 0
#eval quadraticFamilyARat (-1/32) (1/16) 2 2
#eval quadraticFamilyHRat (-1/32) (1/16) [true] 2
example : quadraticCertificateCheck (1/4) (1/32) (1/16) = true := by norm_num [quadraticCertificateCheck]
example : quadraticCertificateCheck (1/4) (-1/32) (1/16) = true := by norm_num [quadraticCertificateCheck]
example : quadraticCertificateCheck 0 0 0 = true := by norm_num [quadraticCertificateCheck]
example : quadraticCertificateCheck 1 0 0 = false := by norm_num [quadraticCertificateCheck]
example : quadraticFamilyARat (-1/32) (1/16) 2 2 = -1/2 := by
  norm_num [quadraticFamilyARat, Matrix.cons_val_two]
example : quadraticFamilyHRat (-1/32) (1/16) [true] 2 = -1/8 := by
  norm_num [quadraticFamilyHRat, Matrix.cons_val_two]
example (xy yx : ℚ) (j k : Bool) (w : List Bool) :
    quadraticFamilyHRat xy yx (j :: k :: w) = 0 := by cases j <;> rfl

-- Rejection is demonstrably not a lower bound: the rejected constant 1 has a zero-query encoding.
example : quadraticCertificateCheck 1 0 0 = false ∧
    ProjectedUnitaryEncoding (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (evaluate (1 : Matrix (Fin 2) (Fin 2) ℂ) []) 1 1 ∧
    adjointQueryCount ([] : List (AdjointStep (Fin 2))) = 0 := by
  refine ⟨by norm_num [quadraticCertificateCheck], ?_, rfl⟩
  refine ⟨by simp [evaluate], by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry], by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry], ?_⟩
  simp [compress, evaluate]

-- A generated signed certificate changes the actual raw-oracle Born mass.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF quadraticTuple ∧
    let cs := quadraticFamilyWord (S := Fin 2) (-1/32) (1/16) D P
    let E := quadraticExternal (S := Fin 2)
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) =
      16129/262144 := by
  obtain ⟨D,P,h⟩ := quadratic_family_filter (1/4) (-1/32) (1/16) (by norm_num [quadraticCertificateCheck])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_exists
  obtain ⟨_,hw,hq,hg,_,hb⟩ := h (Fin 2) quadraticTuple U hU hs
  refine ⟨D,P,U,hU,hs,hw,hq,hg,?_⟩
  have hv : quadraticFamilyTarget (1/4) (-1/32) (1/16) quadraticTuple *ᵥ Pi.single 0 1 =
      (127/512 : ℂ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [quadraticFamilyTarget, quadraticTuple, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  rw [(hb (Pi.single 0 1)).2.1, hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply]

-- Zero coefficients are accepted, but the actual branch has no successful output.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2),
      let cs := quadraticFamilyWord (S := Fin 2) 0 0 D P
      let E := quadraticExternal (S := Fin 2)
      postselectionProbability (evaluate (quadraticRaw U) cs) E E ψ = 0 ∧
      postselectionOutput (evaluate (quadraticRaw U) cs) E E ψ = none := by
  obtain ⟨D,P,h⟩ := quadratic_family_filter 0 0 0 (by norm_num [quadraticCertificateCheck])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_exists
  obtain ⟨_,_,_,_,_,hb⟩ := h (Fin 2) quadraticTuple U hU hs
  refine ⟨D,P,U,hU,?_⟩
  intro ψ
  exact (hb ψ).2.2.2.2 (by simp [quadraticFamilyTarget])

-- G39 retains the explicit scale and the complete same-word consumer.
example : ∀ (d xy yx : ℚ),
  let β := quadraticScale d xy yx
  0 < β ∧ quadraticCertificateCheck (d/β) (xy/β) (yx/β) = true ∧
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := quadraticFamilyWord (S := S) (xy/β) (yx/β) D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (β : ℂ)⁻¹ • quadraticFamilyTarget d xy yx A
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
      postselectionOutput (evaluate V cs) E E ψ = none) := quadratic_scaled_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_scaled_filter
#eval quadraticScale 1 1 2
#eval quadraticCertificateCheck (1 / quadraticScale 1 1 2)
  (1 / quadraticScale 1 1 2) (2 / quadraticScale 1 1 2)
example : quadraticScale 0 0 0 = 2 := by norm_num [quadraticScale]
example : quadraticScale 1 1 2 = 68 := by norm_num [quadraticScale]
example (d xy yx : ℚ) :
    quadraticCertificateCheck (d / quadraticScale d xy yx)
      (xy / quadraticScale d xy yx) (yx / quadraticScale d xy yx) = true :=
  quadratic_scaled_check d xy yx

-- The arbitrary-coefficient constructor actually consumes the original noncommuting oracle.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := quadraticFamilyWord (S := Fin 2) (1/68) (2/68) D P
    let E := quadraticExternal (S := Fin 2)
    adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 1/4096 := by
  obtain ⟨_,_,D,P,h⟩ := quadratic_scaled_filter 1 1 2
  have hs : quadraticScale 1 1 2 = 68 := by norm_num [quadraticScale]
  simp only [hs] at h
  obtain ⟨U,hU,hspec⟩ := quadratic_raw_exists
  obtain ⟨_,_,hq,hg,_,hb⟩ := h (Fin 2) quadraticTuple U hU hspec
  refine ⟨D,P,U,hU,hq,hg,?_⟩
  have hv : ((68 : ℂ)⁻¹ • quadraticFamilyTarget 1 1 2 quadraticTuple) *ᵥ Pi.single 0 1 =
      (1/64 : ℂ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [quadraticFamilyTarget, quadraticTuple, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  simp only [Rat.cast_ofNat] at hb
  rw [(hb (Pi.single 0 1)).2.1, hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply]

end Tests.MultivarNormQuadraticFamily

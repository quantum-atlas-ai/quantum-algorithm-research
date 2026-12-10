import QuantumAlgorithmResearch.MultivarNorm.AdaptiveQuadraticFilter
import QuantumAlgorithmResearch.MultivarNorm.QuadraticGuardBarrier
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

/-! Frozen types, fixed-guard obstruction, and genuine new original-oracle consumers. -/
namespace Tests.MultivarNormAdaptiveQuadratic
open Matrix QuantumAlgorithmResearch.MultivarNorm

example : ∀ (d β : ℚ), 0 < β →
    (quadraticCertificateCheck (d/β) 0 0 = true ↔ 8*d^2 ≤ 7*β^2) :=
  quadratic_fixed_guard_threshold

example : ∀ (t d u v : ℚ), adaptiveQuadraticCheck t d u v = true →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := adaptiveQuadraticWord (S := S) t u v D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := quadraticFamilyTarget d (t^2*v) (2*t^2*u) A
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
      postselectionOutput (evaluate V cs) E E ψ = none) := adaptive_quadratic_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_fixed_guard_threshold
#print axioms QuantumAlgorithmResearch.MultivarNorm.adaptive_quadratic_filter

#eval adaptiveQuadraticCheck (1/8) (15/16) (-1) 1
#eval quadraticCertificateCheck (15/16) (1/64) (-1/32)
example : adaptiveQuadraticCheck (1/8) (15/16) (-1) 1 = true := by
  norm_num [adaptiveQuadraticCheck]
example : quadraticCertificateCheck (15/16) (1/64) (-1/32) = false := by
  norm_num [quadraticCertificateCheck]
example : adaptiveQuadraticCheck 0 1 0 0 = true := by norm_num [adaptiveQuadraticCheck]
example : adaptiveQuadraticCheck (-1/8) 0 0 0 = false := by norm_num [adaptiveQuadraticCheck]

-- Even an optimized scale constrained by the old checker cannot meet this tolerance.
example (β : ℚ) (hp : 0 < β) (hb : β ≤ 17/16) :
    quadraticCertificateCheck (1/β) 0 0 = false := by
  cases he : quadraticCertificateCheck (1/β) 0 0 with
  | false => rfl
  | true =>
    have h := (quadratic_fixed_guard_threshold 1 β hp).mp he
    have hs := (sq_le_sq₀ (le_of_lt hp) (by norm_num : (0 : ℚ) ≤ 17/16)).2 hb
    norm_num at h hs
    nlinarith

-- A target rejected by the old guard now has a genuine compatible original-U execution.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF quadraticTuple ∧
    let cs := adaptiveQuadraticWord (S := Fin 2) (1/8) (-1) 1 D P
    let E := quadraticExternal (S := Fin 2)
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) =
      923521/1048576 := by
  obtain ⟨D,P,h⟩ := adaptive_quadratic_filter (1/8) (15/16) (-1) 1 (by norm_num [adaptiveQuadraticCheck])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_exists
  obtain ⟨_,hw,hq,hg,_,hb⟩ := h (Fin 2) quadraticTuple U hU hs
  refine ⟨D,P,U,hU,hs,hw,hq,hg,?_⟩
  have hv : quadraticFamilyTarget (15/16) ((1/8)^2*1) (2*(1/8)^2*(-1)) quadraticTuple *ᵥ
      Pi.single 0 1 = (961/1024 : ℂ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [quadraticFamilyTarget, quadraticTuple, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  rw [(hb (Pi.single 0 1)).2.1, hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply]

-- Exact constant one loses no normalization, even though this word still charges five queries.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
      let cs := adaptiveQuadraticWord (S := Fin 2) 0 0 0 D P
      let E := quadraticExternal (S := Fin 2)
      postselectionProbability (evaluate (quadraticRaw U) cs) E E ψ = 1 := by
  obtain ⟨D,P,h⟩ := adaptive_quadratic_filter 0 1 0 0 (by norm_num [adaptiveQuadraticCheck])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_exists
  obtain ⟨_,_,_,_,_,hb⟩ := h (Fin 2) quadraticTuple U hU hs
  refine ⟨D,P,U,hU,?_⟩
  intro ψ hψ
  dsimp only
  rw [(hb ψ).2.1]
  simp [quadraticFamilyTarget,
    (Qatlib.Concepts.BlockEncoding.Postselection.normalized_iff_stateVector_norm ψ).mp hψ]

end Tests.MultivarNormAdaptiveQuadratic

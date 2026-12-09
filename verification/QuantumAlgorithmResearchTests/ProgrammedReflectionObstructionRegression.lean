import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProgrammedReflectionObstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.ProgrammedReflectionObstructionRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder
variable {I P S F : Type*} [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  [Fintype F] [DecidableEq F]

-- Independently bind the complete frozen type: harmless_program_gram
example (V : Matrix (I × (S ⊕ F)) (I × P) ℂ)
    (hV : Vᴴ * V = 1) (A B : Matrix I I ℂ)
    (q₁ q₂ : Qatlib.Foundations.PureStateMath.QState P) (v₁ v₂ : Qatlib.Foundations.PureStateMath.QState S) (w₁ w₂ : Qatlib.Foundations.PureStateMath.QState F)
    (hleft : HarmlessProgramRealizes V A q₁ v₁ w₁)
    (hright : HarmlessProgramRealizes V B q₂ v₂ w₂) :
    Qatlib.Foundations.PureStateMath.Inner q₁ q₂ • (1 : Matrix I I ℂ) =
      Qatlib.Foundations.PureStateMath.Inner v₁ v₂ • (Aᴴ * B) + Qatlib.Foundations.PureStateMath.Inner w₁ w₂ • (1 : Matrix I I ℂ) := by
  exact harmless_program_gram V hV A B q₁ q₂ v₁ v₂ w₁ w₂ hleft hright

-- Independently bind the complete frozen type: harmless_program_success_orthogonal
example (V : Matrix (I × (S ⊕ F)) (I × P) ℂ)
    (hV : Vᴴ * V = 1) (A B : Matrix I I ℂ)
    (q₁ q₂ : Qatlib.Foundations.PureStateMath.QState P) (v₁ v₂ : Qatlib.Foundations.PureStateMath.QState S) (w₁ w₂ : Qatlib.Foundations.PureStateMath.QState F)
    (hleft : HarmlessProgramRealizes V A q₁ v₁ w₁)
    (hright : HarmlessProgramRealizes V B q₂ v₂ w₂)
    (hnonscalar : ¬ ∃ c : ℂ, Aᴴ * B = c • (1 : Matrix I I ℂ)) :
    Qatlib.Foundations.PureStateMath.Inner v₁ v₂ = 0 := by
  exact harmless_program_success_orthogonal V hV A B q₁ q₂ v₁ v₂ w₁ w₂ hleft hright hnonscalar

-- Independently bind the complete frozen type: harmless_program_target_card_le
example {J : Type*} [Fintype J]
    (V : Matrix (I × (S ⊕ F)) (I × P) ℂ) (hV : Vᴴ * V = 1)
    (A : J → Matrix I I ℂ) (q : J → Qatlib.Foundations.PureStateMath.QState P)
    (v : J → Qatlib.Foundations.PureStateMath.QState S) (w : J → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ j, HarmlessProgramRealizes V (A j) (q j) (v j) (w j))
    (hpositive : ∀ j, 0 < branchMass (v j))
    (hnonscalar : ∀ i j, i ≠ j →
      ¬ ∃ c : ℂ, (A i)ᴴ * A j = c • (1 : Matrix I I ℂ)) :
    Fintype.card J ≤ Fintype.card S := by
  exact harmless_program_target_card_le V hV A q v w hspec hpositive hnonscalar

-- Independently bind the complete frozen type: programPhase_norm
example (t : ℕ) : ‖programPhase t‖ = 1 := by
  exact programPhase_norm t

-- Independently bind the complete frozen type: programPhase_injective
example : Function.Injective programPhase := by
  exact programPhase_injective

-- Independently bind the complete frozen type: programOracle_unitary
example (t : ℕ) :
    programOracle t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  exact programOracle_unitary t

-- Independently bind the complete frozen type: programOracle_amplitude
example (t : ℕ) :
    poissonBlockAmplitude programTargetProjector (Qatlib.Foundations.PureStateMath.Ket 0) (programOracle t) = 3/5 := by
  exact programOracle_amplitude t

-- Independently bind the complete frozen type: programReflection_unitary
example (t : ℕ) :
    programReflection t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  exact programReflection_unitary t

-- Independently bind the complete frozen type: programReflections_nonscalar
example (t u : ℕ) (hne : t ≠ u) :
    ¬ ∃ c : ℂ, (programReflection t)ᴴ * programReflection u = c • (1 : Operator 2) := by
  exact programReflections_nonscalar t u hne

-- Independently bind the complete frozen type: program_only_harmless_failure_impossible
example
    {P S F : Type*} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
    [Fintype F] [DecidableEq F]
    (V : Matrix (Fin 2 × (S ⊕ F)) (Fin 2 × P) ℂ) (hV : Vᴴ * V = 1)
    (q : ℕ → Qatlib.Foundations.PureStateMath.QState P) (v : ℕ → Qatlib.Foundations.PureStateMath.QState S) (w : ℕ → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ t, HarmlessProgramRealizes V (programReflection t) (q t) (v t) (w t))
    (hpositive : ∀ t, 0 < branchMass (v t)) : False := by
  exact program_only_harmless_failure_impossible V hV q v w hspec hpositive

-- Actual distinct phases, rather than an assumed abstract target family.
example : programPhase 0 = -1 ∧ programPhase 1 = Complex.I := by
  norm_num [programPhase]
  apply (div_eq_iff (by norm_num [Complex.ext_iff])).2
  ring_nf
  norm_num
  ring

example : programPhase 7 ≠ programPhase 19 := by
  exact fun h => (by decide : (7:ℕ) ≠ 19) (programPhase_injective h)

example : programOracle 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    programOracle 19 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    poissonBlockAmplitude programTargetProjector (Qatlib.Foundations.PureStateMath.Ket 0) (programOracle 0) = 3/5 ∧
    poissonBlockAmplitude programTargetProjector (Qatlib.Foundations.PureStateMath.Ket 0) (programOracle 19) = 3/5 :=
  ⟨programOracle_unitary 0, programOracle_unitary 19,
    programOracle_amplitude 0, programOracle_amplitude 19⟩

example : IsOrthogonalProjector programTargetProjector ∧
    programTargetProjector ≠ 0 ∧ programTargetProjector ≠ 1 := by
  constructor
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [programTargetProjector, Matrix.mul_apply, Fin.sum_univ_succ]
  · constructor
    · intro h
      have hh := congrFun (congrFun h 0) 0
      norm_num [programTargetProjector] at hh
    · intro h
      have hh := congrFun (congrFun h 1) 1
      norm_num [programTargetProjector] at hh

-- One-dimensional success garbage cannot support even these two reflections.
example {P F : Type*} [Fintype P] [DecidableEq P] [Fintype F] [DecidableEq F]
    (V : Matrix (Fin 2 × (Fin 1 ⊕ F)) (Fin 2 × P) ℂ) (hV : Vᴴ * V = 1)
    (q : Fin 2 → Qatlib.Foundations.PureStateMath.QState P) (v : Fin 2 → Qatlib.Foundations.PureStateMath.QState (Fin 1)) (w : Fin 2 → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ t, HarmlessProgramRealizes V (programReflection t.val) (q t) (v t) (w t))
    (hp : ∀ t, 0 < branchMass (v t)) : False := by
  have h := harmless_program_target_card_le V hV (fun t : Fin 2 => programReflection t.val)
    q v w hspec hp (by
      intro i j hij
      exact programReflections_nonscalar i.val j.val (fun h => hij (Fin.ext h)))
  norm_num at h

private def flagIdentity : Matrix (Fin 2 × (Fin 1 ⊕ Fin 1)) (Fin 2 × (Fin 1 ⊕ Fin 1)) ℂ := 1

-- A valid processor for two scalar-equivalent target matrices. Distinct matrices
-- alone cannot replace the nonscalar relative-target hypothesis.
example (b : Bool) : HarmlessProgramRealizes flagIdentity
    (if b then -(1 : Operator 2) else 1) (Qatlib.Foundations.PureStateMath.Ket (Sum.inl 0))
    (if b then -(Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)) else Qatlib.Foundations.PureStateMath.Ket 0) (0 : Qatlib.Foundations.PureStateMath.QState (Fin 1)) := by
  intro x
  rw [show flagIdentity = 1 from rfl, Matrix.one_mulVec]
  funext r
  rcases r with ⟨i, flag⟩
  cases flag <;> cases b <;> fin_cases i <;>
    simp [TensorState, harmlessProgramOutput, ApplyGate, Qatlib.Foundations.PureStateMath.Ket,
      Matrix.neg_mulVec, Matrix.one_mulVec] <;>
    try (split_ifs <;> simp_all)

example : flagIdentityᴴ * flagIdentity = 1 := by simp [flagIdentity]

example (b : Bool) : 0 < branchMass (if b then -(Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)) else Qatlib.Foundations.PureStateMath.Ket 0) := by
  cases b <;> norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_one]

-- Zero success and complete harmless failure can implement the full specification;
-- the positive-success assumption is essential to the impossibility result.
example (t : ℕ) : HarmlessProgramRealizes flagIdentity (programReflection t)
    (Qatlib.Foundations.PureStateMath.Ket (Sum.inr 0)) (0 : Qatlib.Foundations.PureStateMath.QState (Fin 1)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)) := by
  intro x
  rw [show flagIdentity = 1 from rfl, Matrix.one_mulVec]
  funext r
  rcases r with ⟨i, flag⟩
  cases flag <;> simp [TensorState, harmlessProgramOutput, Qatlib.Foundations.PureStateMath.Ket]

#print axioms harmless_program_gram
#print axioms harmless_program_target_card_le
#print axioms program_only_harmless_failure_impossible
end Qatlib.Tests.ProgrammedReflectionObstructionRegression

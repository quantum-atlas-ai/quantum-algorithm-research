import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProgramCapacityObstruction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedEnvironment
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.ProgramCapacityObstructionRegression
open Qatlib Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder
variable {I P S F : Type*} [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  [Fintype F] [DecidableEq F]

-- Complete frozen type: harmless_program_programs_linearIndependent
example {J : Type*} [Fintype J]
    (V : Matrix (I × (S ⊕ F)) (I × P) ℂ) (hV : Vᴴ * V = 1)
    (A : J → Matrix I I ℂ) (q : J → Qatlib.Foundations.PureStateMath.QState P)
    (v : J → Qatlib.Foundations.PureStateMath.QState S) (w : J → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ j, HarmlessProgramRealizes V (A j) (q j) (v j) (w j))
    (hpositive : ∀ j, 0 < branchMass (v j))
    (hnonzero : ∀ j, A j ≠ 0)
    (hnonscalar : ∀ i j, i ≠ j →
      ¬ ∃ c : ℂ, (A i)ᴴ * A j = c • (1 : Matrix I I ℂ)) :
    LinearIndependent ℂ q :=
  harmless_program_programs_linearIndependent V hV A q v w hspec hpositive hnonzero hnonscalar

-- Complete frozen type: harmless_program_program_card_le
example {J : Type*} [Fintype J]
    (V : Matrix (I × (S ⊕ F)) (I × P) ℂ) (hV : Vᴴ * V = 1)
    (A : J → Matrix I I ℂ) (q : J → Qatlib.Foundations.PureStateMath.QState P)
    (v : J → Qatlib.Foundations.PureStateMath.QState S) (w : J → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ j, HarmlessProgramRealizes V (A j) (q j) (v j) (w j))
    (hpositive : ∀ j, 0 < branchMass (v j))
    (hnonzero : ∀ j, A j ≠ 0)
    (hnonscalar : ∀ i j, i ≠ j →
      ¬ ∃ c : ℂ, (A i)ᴴ * A j = c • (1 : Matrix I I ℂ)) :
    Fintype.card J ≤ Fintype.card P :=
  harmless_program_program_card_le V hV A q v w hspec hpositive hnonzero hnonscalar

-- Complete frozen type: program_reflection_program_card_le
example {n : ℕ}
    (V : Matrix (Fin 2 × (S ⊕ F)) (Fin 2 × P) ℂ) (hV : Vᴴ * V = 1)
    (q : Fin n → Qatlib.Foundations.PureStateMath.QState P) (v : Fin n → Qatlib.Foundations.PureStateMath.QState S) (w : Fin n → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ t, HarmlessProgramRealizes V (programReflection t.val) (q t) (v t) (w t))
    (hpositive : ∀ t, 0 < branchMass (v t)) :
    n ≤ Fintype.card P :=
  program_reflection_program_card_le V hV q v w hspec hpositive

-- The old garbage bound allows two targets in dimension three. The new bound
-- rules them out with one-dimensional program storage, independently of F.
example {F : Type*} [Fintype F] [DecidableEq F]
    (V : Matrix (Fin 2 × (Fin 3 ⊕ F)) (Fin 2 × Fin 1) ℂ) (hV : Vᴴ * V = 1)
    (q : Fin 2 → Qatlib.Foundations.PureStateMath.QState (Fin 1)) (v : Fin 2 → Qatlib.Foundations.PureStateMath.QState (Fin 3)) (w : Fin 2 → Qatlib.Foundations.PureStateMath.QState F)
    (hspec : ∀ t, HarmlessProgramRealizes V (programReflection t.val) (q t) (v t) (w t))
    (hp : ∀ t, 0 < branchMass (v t)) : False := by
  have h := program_reflection_program_card_le V hV q v w hspec hp
  norm_num at h

private def zeroTargetV : Matrix (Fin 1 × (Fin 1 ⊕ Fin 0)) (Fin 1 × Fin 0) ℂ := 0

-- All general premises except nonzero targets can hold with one target and no
-- program space. Positive garbage is not actual success when the target is zero.
example : zeroTargetVᴴ * zeroTargetV = 1 ∧
    (∀ _j : Fin 1, HarmlessProgramRealizes zeroTargetV (0 : Operator 1)
      (0 : Qatlib.Foundations.PureStateMath.QState (Fin 0)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)) (0 : Qatlib.Foundations.PureStateMath.QState (Fin 0))) ∧
    (∀ _j : Fin 1, 0 < branchMass (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1))) ∧
    (∀ i j : Fin 1, i ≠ j →
      ¬ ∃ c : ℂ, (0 : Operator 1)ᴴ * 0 = c • (1 : Operator 1)) ∧
    ¬ Fintype.card (Fin 1) ≤ Fintype.card (Fin 0) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · ext r c
    exact Fin.elim0 r.2
  · intro j x
    funext r
    rcases r with ⟨i,flag⟩
    cases flag with
    | inl s => simp [zeroTargetV, harmlessProgramOutput, ApplyGate]
    | inr f => exact Fin.elim0 f
  · intro j
    norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_one]
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim

example : ¬ Qatlib.Foundations.PureStateMath.Normalized (0 : Qatlib.Foundations.PureStateMath.QState (Fin 0)) := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized]

-- Unitarity alone does not imply a nonzero target on an empty data space.
example : (0 : Operator 0) = 1 ∧
    (0 : Operator 0) ∈ Matrix.unitaryGroup (Fin 0) ℂ := by
  have h : (0 : Operator 0) = 1 := by ext i; exact Fin.elim0 i
  exact ⟨h, h ▸ (Matrix.unitaryGroup (Fin 0) ℂ).one_mem⟩

-- A physical finite family can have nonorthogonal programs. The target matrices
-- here are fixed known gates of this sanity processor, not extra unknown access.
private noncomputable def sanityTarget (f : Fin 2 ⊕ Fin 1) : Operator 2 :=
  Sum.elim (fun j => programReflection j.val) (fun _ => 1) f

private noncomputable def sanityV :
    Matrix (Fin 2 × (Fin 2 ⊕ Fin 1)) (Fin 2 × (Fin 2 ⊕ Fin 1)) ℂ :=
  hiddenTableOracle sanityTarget

private noncomputable def sanityQ (j : Fin 2) : Qatlib.Foundations.PureStateMath.QState (Fin 2 ⊕ Fin 1) :=
  Sum.elim (fun k => if k = j then (3/5:ℂ) else 0) (fun _ => (4/5:ℂ))

private theorem sanity_isometry : sanityVᴴ * sanityV = 1 := by
  have hu : sanityV ∈ Matrix.unitaryGroup (Fin 2 × (Fin 2 ⊕ Fin 1)) ℂ := by
    apply hiddenTableOracle_unitary
    intro f
    cases f with
    | inl j => exact programReflection_unitary j.val
    | inr k => exact (Matrix.unitaryGroup (Fin 2) ℂ).one_mem
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hu

example (j : Fin 2) : Qatlib.Foundations.PureStateMath.Normalized (sanityQ j) := by
  fin_cases j <;> norm_num [Qatlib.Foundations.PureStateMath.Normalized, sanityQ, Fintype.sum_sum_type, Fin.sum_univ_succ]

example : Qatlib.Foundations.PureStateMath.Inner (sanityQ 0) (sanityQ 1) = (16/25:ℂ) := by
  norm_num [inner_apply, sanityQ, Fintype.sum_sum_type, Fin.sum_univ_succ,
    map_ofNat, map_div₀]

private theorem sanity_realizes (j : Fin 2) : HarmlessProgramRealizes sanityV (programReflection j.val)
    (sanityQ j) ((3/5:ℂ) • Qatlib.Foundations.PureStateMath.Ket j) (fun _ : Fin 1 => (4/5:ℂ)) := by
  intro x
  funext r
  rcases r with ⟨i,f⟩
  have he : (sanityV *ᵥ TensorState x (sanityQ j)) (i,f) =
      (ApplyGate (sanityTarget f) x) i * sanityQ j f := by
    simp [sanityV, hiddenTableOracle, TensorState, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, ApplyGate, ite_mul]
    ring
  rw [he]
  cases f with
  | inl k =>
    by_cases h : k = j
    · subst k
      simp [harmlessProgramOutput, sanityTarget, sanityQ, Qatlib.Foundations.PureStateMath.Ket, mul_comm]
    · simp [harmlessProgramOutput, sanityQ, Qatlib.Foundations.PureStateMath.Ket, h]
  | inr k => simp [harmlessProgramOutput, sanityTarget, sanityQ, ApplyGate]

private theorem sanity_masses (j : Fin 2) :
    branchMass ((3/5:ℂ) • Qatlib.Foundations.PureStateMath.Ket j) = 9/25 ∧
    branchMass (fun _ : Fin 1 => (4/5:ℂ)) = 16/25 := by
  fin_cases j <;> norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ]

-- Consume the new theorem on this actual nonorthogonal physical program family.
example : LinearIndependent ℂ sanityQ := by
  apply harmless_program_programs_linearIndependent sanityV sanity_isometry
    (fun j : Fin 2 => programReflection j.val) sanityQ
    (fun j => (3/5:ℂ) • Qatlib.Foundations.PureStateMath.Ket j) (fun _ => fun _ : Fin 1 => (4/5:ℂ))
    sanity_realizes
  · intro j
    rw [(sanity_masses j).1]
    norm_num
  · intro j hzero
    have hu := programReflection_unitary j.val
    rw [Matrix.mem_unitaryGroup_iff', hzero, star_zero, zero_mul] at hu
    have hh := congrFun (congrFun hu 0) 0
    norm_num at hh
  · intro i j hij
    exact programReflections_nonscalar i.val j.val (fun h => hij (Fin.ext h))

#print axioms harmless_program_programs_linearIndependent
#print axioms harmless_program_program_card_le
#print axioms program_reflection_program_card_le
end Qatlib.Tests.ProgramCapacityObstructionRegression

import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedMultiReflection
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Regression tests for multi-reflection sequences on the shared allocation -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedMultiReflectionRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

#check (sharedOuterReflectionSeqWord : ℕ → ℕ → ℕ → List (List ℚ) → List FiniteGateCode)
#check (sharedOuterReflectionSeqBill : ℕ → ℕ → ℕ → List (List ℚ) → ℕ)
#check (sharedOuterReflectionMaxBill : ℕ → ℕ → ℕ)

#check (sharedFlagControlledReflectionSeqMatrix :
  (s r q : ℕ) → List (List ℚ) → Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)

#check (sharedFlagControlledFrameMatrix :
  (s r q : ℕ) → List ℚ →
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool)
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool) ℂ)

#check (sharedFlagControlledReflection_intertwine :
  ∀ (s r q : ℕ) (v : List ℚ),
    sharedFlagControlledReflectionMatrix s r q v * sharedFlagFrame s r q =
      sharedFlagFrame s r q * sharedFlagControlledFrameMatrix s r q v)

#check (sharedFlagControlledReflectionSeq_error :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ), 0 < q →
    ∀ (vs : List (List ℚ)),
      (∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) →
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) -
          sharedFlagControlledReflectionSeqMatrix s r q vs) * sharedFlagFrame s r q) ⊗ₖ
            (1 : Matrix R R ℂ)‖ ≤
        (vs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))))

#check (rationalBlockDirections : (r : ℕ) → List (Vector ℚ (2 ^ r)) → List (List ℚ))

#check (sharedRationalDirections_error :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ), 0 < q →
    ∀ (dirs : List (Vector ℚ (2 ^ r))),
      (∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ‖((finiteCodeWordMatrix (sharedWidth s r q)
            (sharedOuterReflectionSeqWord s r q (rationalBlockDirections r dirs)) -
          sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs)) *
            sharedFlagFrame s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        (dirs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))))

#check (sharedRationalDirections_endpoint :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ), 0 < q →
    ∀ (dirs : List (Vector ℚ (2 ^ r))),
      (∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      let vs := rationalBlockDirections r dirs
      finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      sharedFlagControlledReflectionSeqMatrix s r q vs ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q)
        (sharedOuterReflectionSeqWord s r q vs)) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q)
        (sharedOuterReflectionSeqWord s r q vs)) =
        sharedOuterReflectionSeqBill s r q vs ∧
      sharedOuterReflectionSeqBill s r q vs ≤
        dirs.length * sharedOuterReflectionMaxBill r q ∧
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) -
          sharedFlagControlledReflectionSeqMatrix s r q vs) * sharedFlagFrame s r q) ⊗ₖ
            (1 : Matrix R R ℂ)‖ ≤
        (dirs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))))

/-- Concrete 0-reflection sequence on `r = 1`. -/
theorem zero_reflection_example {R : Type*} [Fintype R] [DecidableEq R]
    (s q : ℕ) (hq : 0 < q) :
    sharedOuterReflectionSeqWord s 1 q [] = [] ∧
    sharedOuterReflectionSeqBill s 1 q [] = 0 ∧
    sharedFlagControlledReflectionSeqMatrix s 1 q [] = 1 ∧
    ‖((finiteCodeWordMatrix (sharedWidth s 1 q) (sharedOuterReflectionSeqWord s 1 q []) -
        sharedFlagControlledReflectionSeqMatrix s 1 q []) * sharedFlagFrame s 1 q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ = 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h := sharedFlagControlledReflectionSeq_error (R := R) s 1 q hq [] (by simp)
  apply le_antisymm _ (norm_nonneg _)
  simpa using h

/-- Concrete 1-reflection sequence on `r = 1` with `v = [1, 1]`. -/
theorem one_reflection_example {R : Type*} [Fintype R] [DecidableEq R]
    (s q : ℕ) (hq : 0 < q) :
    let vs : List (List ℚ) := [[1, 1]]
    finiteWordLegal (sharedWidth s 1 q) (sharedOuterReflectionSeqWord s 1 q vs) = true ∧
    sharedFlagControlledReflectionSeqMatrix s 1 q vs ∈
      Matrix.unitaryGroup (Reg (sharedWidth s 1 q)) ℂ ∧
    ‖((finiteCodeWordMatrix (sharedWidth s 1 q) (sharedOuterReflectionSeqWord s 1 q vs) -
        sharedFlagControlledReflectionSeqMatrix s 1 q vs) * sharedFlagFrame s 1 q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤
      (1 : ℝ) * (4 * (((2 ^ 1 - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
  dsimp only
  have hvs : ∀ v ∈ ([[1, 1]] : List (List ℚ)), v.length ≤ 2 ^ 1 ∧ ∃ x ∈ v, x ≠ 0 := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ⟨by decide, 1, by simp, by decide⟩
  exact ⟨sharedOuterReflectionSeq_legal s 1 q [[1, 1]],
    sharedFlagControlledReflectionSeq_unitary s 1 q [[1, 1]] hvs,
    by simpa using sharedFlagControlledReflectionSeq_error (R := R) s 1 q hq [[1, 1]] hvs⟩

/-- Concrete 2-reflection sequence on `r = 1` from two `Vector ℚ 2`
directions `#v[1, 0]` and `#v[3/5, 4/5]`. -/
theorem two_reflection_rational_example {R : Type*} [Fintype R] [DecidableEq R]
    (s q : ℕ) (hq : 0 < q) :
    let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
    let dirs : List (Vector ℚ (2 ^ 1)) := [d₁, d₂]
    let vs := rationalBlockDirections 1 dirs
    finiteWordLegal (sharedWidth s 1 q) (sharedOuterReflectionSeqWord s 1 q vs) = true ∧
    sharedFlagControlledReflectionSeqMatrix s 1 q vs ∈
      Matrix.unitaryGroup (Reg (sharedWidth s 1 q)) ℂ ∧
    GateCount (finiteCodeCircuit (sharedWidth s 1 q)
      (sharedOuterReflectionSeqWord s 1 q vs)) =
      sharedOuterReflectionSeqBill s 1 q vs ∧
    ‖((finiteCodeWordMatrix (sharedWidth s 1 q) (sharedOuterReflectionSeqWord s 1 q vs) -
        sharedFlagControlledReflectionSeqMatrix s 1 q vs) * sharedFlagFrame s 1 q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤
      (2 : ℝ) * (4 * (((2 ^ 1 - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
  dsimp only
  let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
  let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
  have hd : ∀ d ∈ ([d₁, d₂] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ 1), (d.get j) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl
    · change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, (d₁.get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [d₁, Vector.get]
    · change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, (d₂.get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [d₂, Vector.get]
  have hend := sharedRationalDirections_endpoint (R := R) s 1 q hq [d₁, d₂] hd
  exact ⟨hend.1, hend.2.2.1, hend.2.2.2.2.1, by simpa using hend.2.2.2.2.2.2⟩

#print axioms sharedOuterReflectionSeqWord
#print axioms sharedOuterReflectionSeqBill
#print axioms sharedFlagControlledReflectionSeqMatrix
#print axioms sharedFlagControlledReflection_intertwine
#print axioms sharedFlagControlledFrameMatrix_isometry
#print axioms sharedFlagControlledReflectionSeq_error
#print axioms rationalBlockDirections
#print axioms sharedRationalDirections_error
#print axioms sharedRationalDirections_endpoint
#print axioms zero_reflection_example
#print axioms one_reflection_example
#print axioms two_reflection_rational_example

end QuantumAlgorithmResearchTests.CouplingCPSharedMultiReflectionRegression

import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalBlockEndpoint
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Regression tests for compiled rational completion blocks on the shared register -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalBlockRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

#check (rationalBlockDirection : (r : ℕ) → Vector ℚ (2 ^ r) → List ℚ)

#check (rationalBlockDirection_length :
  ∀ (r : ℕ) (d : Vector ℚ (2 ^ r)), (rationalBlockDirection r d).length = 2 ^ r)

#check (rationalBlockDirection_getElem :
  ∀ (r : ℕ) (d : Vector ℚ (2 ^ r)) (j : Fin (2 ^ r)),
    (rationalBlockDirection r d)[j.val]'(by rw [rationalBlockDirection_length]; exact j.isLt) =
      d.get j)

#check (directionNormSq_rationalBlockDirection :
  ∀ (r : ℕ) (d : Vector ℚ (2 ^ r)),
    directionNormSq (rationalBlockDirection r d) = ∑ j : Fin (2 ^ r), (d.get j) ^ 2)

#check (rationalBlockDirection_norm_pos :
  ∀ (r : ℕ) (d : Vector ℚ (2 ^ r)),
    (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2 →
    0 < directionNormSq (rationalBlockDirection r d))

#check (sharedDirectionReflection_rationalBlockDirection_basis_eq_referenceHouseholder :
  ∀ (s r q : ℕ) (d : Vector ℚ (2 ^ r)),
    (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2 →
    ∀ (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
      ApplyGate (sharedDirectionReflectionMatrix s r q (rationalBlockDirection r d))
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val)) =
        ∑ k : Fin (2 ^ r),
          ((referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) k j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val k.val))

#check (sharedFlagControlledReflection_rationalBlockDirection_basis_false :
  ∀ (s r q : ℕ) (d : Vector ℚ (2 ^ r)) (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
    ApplyGate (sharedFlagControlledReflectionMatrix s r q (rationalBlockDirection r d))
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false))

#check (sharedFlagControlledReflection_rationalBlockDirection_basis_true :
  ∀ (s r q : ℕ) (d : Vector ℚ (2 ^ r)),
    (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2 →
    ∀ (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
      ApplyGate (sharedFlagControlledReflectionMatrix s r q (rationalBlockDirection r d))
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) true)) =
        ∑ k : Fin (2 ^ r),
          ((referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) k j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true))

#check (sharedFlagControlledReflectionSeq_basis_false :
  ∀ (s r q : ℕ) (vs : List (List ℚ)) (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
    ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false))

#check (sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true_aux :
  ∀ (s r q : ℕ) (dirs : List (Vector ℚ (2 ^ r))),
    (∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
    ∀ (U : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
      ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs))
        (∑ k : Fin (2 ^ r),
          ((U k j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true)) =
        ∑ k : Fin (2 ^ r),
          ((emittedProduct dirs U k j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true))

#check (sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true :
  ∀ (s r q : ℕ) (dirs : List (Vector ℚ (2 ^ r))),
    (∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
    ∀ (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
      ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs))
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) true)) =
        ∑ k : Fin (2 ^ r),
          ((emittedProduct dirs 1 k j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true))

#check (sharedCompiledBlock_endpoint :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (x : Fin n) (s q : ℕ), 0 < q →
        let r := T.registerBits
        ∃ checked : CheckedCompletion (2 ^ r),
          let vs := rationalBlockDirections r checked.block.directions
          compileCheckedBlock T k x = some checked ∧
          compileBlock T x = some checked.block ∧
          replay (2 * T.classicalBits) checked.block.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) =
            some checked.highTable ∧
          checked.bound = completionCertificate T x checked.block checked.highTable ∧
          0 ≤ checked.bound ∧
          checked.bound ≤ 1 / ((2 ^ (k + 3) : ℕ) : ℚ) ∧
          checked.block.directions.length ≤ 2 * n ∧
          (∀ v, v ∈ checked.block.directions → (1 / 2 : ℚ) ≤ ∑ j, (v.get j) ^ 2) ∧
          (emittedProduct checked.block.directions 1)ᵀ *
            emittedProduct checked.block.directions 1 = 1 ∧
          (∀ a, 0 < P a x → ∀ aD : Fin (2 ^ r), aD.val = a.val → ∀ j,
            ((2 ^ r : ℕ) : ℝ) *
              |emittedProduct checked.block.directions 1 j aD -
                idealVector T.compression (P a x) (2 ^ r) (finProdFinEquiv (a, x)) j| ≤
              (checked.bound : ℝ)) ∧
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
            (2 * n) * sharedOuterReflectionMaxBill r q ∧
          ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) -
              sharedFlagControlledReflectionSeqMatrix s r q vs) *
                sharedFlagFrame s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
            ((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) ∧
          (∀ (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
            ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs)
              (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val)
                (sharedOuterFlag s r q) false)) =
              Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val)
                (sharedOuterFlag s r q) false)) ∧
          (∀ (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
            ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs)
              (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val)
                (sharedOuterFlag s r q) true)) =
              ∑ m : Fin (2 ^ r),
                ((emittedProduct checked.block.directions 1 m j : ℝ) : ℂ) •
                  Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val m.val)
                    (sharedOuterFlag s r q) true)))

/-- Literal definitional check on `rationalBlockDirection` and `directionNormSq`. -/
theorem rationalBlockDirection_literal_example :
    let d : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    rationalBlockDirection 1 d = [1, 0] ∧
    rationalBlockDirections 1 [d] = [[1, 0]] ∧
    directionNormSq (rationalBlockDirection 1 d) = 1 :=
  ⟨rfl, rfl, by norm_num [directionNormSq, directionMass]⟩

/-- Concrete single-direction basis action on `r = 1` for both `outerFlag = false`
and `outerFlag = true`. -/
theorem single_direction_basis_example (s q : ℕ) (a : Fin (2 ^ s)) (j : Fin (2 ^ 1)) :
    let d : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    ApplyGate (sharedFlagControlledReflectionMatrix s 1 q (rationalBlockDirection 1 d))
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val j.val) (sharedOuterFlag s 1 q) false)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val j.val) (sharedOuterFlag s 1 q) false) ∧
    ApplyGate (sharedFlagControlledReflectionMatrix s 1 q (rationalBlockDirection 1 d))
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val j.val) (sharedOuterFlag s 1 q) true)) =
      ∑ k : Fin (2 ^ 1),
        ((referenceHouseholder (fun i : Fin (2 ^ 1) => (d.get i : ℝ)) k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val k.val) (sharedOuterFlag s 1 q) true) := by
  dsimp only
  let d : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
  have hd : (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d, Vector.get]
  exact ⟨sharedFlagControlledReflection_rationalBlockDirection_basis_false s 1 q d a j,
    sharedFlagControlledReflection_rationalBlockDirection_basis_true s 1 q d hd a j⟩

/-- Concrete two-direction `emittedProduct` basis action on `r = 1`. -/
theorem two_direction_emittedProduct_example (s q : ℕ) (a : Fin (2 ^ s)) (j : Fin (2 ^ 1)) :
    let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
    let dirs : List (Vector ℚ (2 ^ 1)) := [d₁, d₂]
    let vs := rationalBlockDirections 1 dirs
    ApplyGate (sharedFlagControlledReflectionSeqMatrix s 1 q vs)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val j.val) (sharedOuterFlag s 1 q) false)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val j.val) (sharedOuterFlag s 1 q) false) ∧
    ApplyGate (sharedFlagControlledReflectionSeqMatrix s 1 q vs)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val j.val) (sharedOuterFlag s 1 q) true)) =
      ∑ k : Fin (2 ^ 1),
        ((emittedProduct dirs 1 k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q a.val k.val) (sharedOuterFlag s 1 q) true) := by
  dsimp only
  let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
  let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
  have hd : ∀ d ∈ ([d₁, d₂] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl
    · change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₁.get i) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [d₁, Vector.get]
    · change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₂.get i) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [d₂, Vector.get]
  exact ⟨sharedFlagControlledReflectionSeq_basis_false s 1 q _ a j,
    sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true s 1 q [d₁, d₂] hd a j⟩

#print axioms rationalBlockDirection
#print axioms rationalBlockDirection_length
#print axioms rationalBlockDirection_getElem
#print axioms directionNormSq_rationalBlockDirection
#print axioms rationalBlockDirection_norm_pos
#print axioms sharedDirectionReflection_rationalBlockDirection_basis_eq_referenceHouseholder
#print axioms sharedFlagControlledReflection_rationalBlockDirection_basis_false
#print axioms sharedFlagControlledReflection_rationalBlockDirection_basis_true
#print axioms sharedFlagControlledReflectionSeq_basis_false
#print axioms sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true_aux
#print axioms sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
#print axioms sharedCompiledBlock_endpoint
#print axioms rationalBlockDirection_literal_example
#print axioms single_direction_basis_example
#print axioms two_direction_emittedProduct_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalBlockRegression

import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStateBank
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Regression tests for concatenated multi-state rational block bank and sector-by-sector Gram/orthogonality endpoint -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStateBankRegression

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

#check (sharedMultiStateBankWord :
  (s r q : ℕ) → List (ℕ × List (List ℚ)) → List FiniteGateCode)

#check (sharedMultiStateBankBill :
  (s r q : ℕ) → List (ℕ × List (List ℚ)) → ℕ)

#check (sharedMultiStateBankIdealMatrix :
  (s r q : ℕ) → List (ℕ × List (List ℚ)) →
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)

#check (compiledMultiStateBankSpecs :
  ∀ {n : ℕ} (r : ℕ),
    (Fin n → CheckedCompletion (2 ^ r)) → List (Fin n) → List (ℕ × List (List ℚ)))

#check (sharedMultiStateBankWord_legal :
  ∀ (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      finiteWordLegal (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) = true)

#check (sharedMultiStateBankWord_unitary :
  ∀ (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ)

#check (sharedMultiStateBankIdealMatrix_unitary :
  ∀ (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      (∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) →
      sharedMultiStateBankIdealMatrix s r q blocks ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ)

#check (sharedMultiStateBankWord_queries :
  ∀ (s r q : ℕ) (blocks : List (ℕ × List (List ℚ))),
    QueryCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedMultiStateBankWord s r q blocks)) = 0)

#check (sharedMultiStateBankBill_eq :
  ∀ (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      GateCount (finiteCodeCircuit (sharedWidth s r q)
        (sharedMultiStateBankWord s r q blocks)) =
        sharedMultiStateBankBill s r q blocks)

#check (sharedMultiStateBankWord_bill_le :
  ∀ (s r q m : ℕ) (blocks : List (ℕ × List (List ℚ))),
    (∀ p ∈ blocks, p.2.length ≤ m) →
    (∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r) →
    sharedMultiStateBankBill s r q blocks ≤
      blocks.length * (2 * (32 * s + 1) + m * sharedOuterReflectionMaxBill r q))

#check (sharedStateSelectedFrameMatrix :
  (s r q x_val : ℕ) → List ℚ →
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q))
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ℂ)

#check (sharedStateSelectedSeqFrameMatrix :
  (s r q x_val : ℕ) → List (List ℚ) →
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q))
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ℂ)

#check (sharedStateSelectedBlockIdealMatrix_intertwine :
  ∀ (s r q x_val : ℕ), s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (vs : List (List ℚ)),
      sharedStateSelectedBlockIdealMatrix s r q x_val vs * sharedFreshColumns s r q =
        sharedFreshColumns s r q * sharedStateSelectedSeqFrameMatrix s r q x_val vs)

#check (sharedStateSelectedSeqFrameMatrix_isometry :
  ∀ (s r q x_val : ℕ), s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (vs : List (List ℚ)),
      (∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) →
      (sharedStateSelectedSeqFrameMatrix s r q x_val vs)ᴴ *
        sharedStateSelectedSeqFrameMatrix s r q x_val vs = 1)

#check (sharedMultiStateBank_error_of_bound :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ),
    s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      (∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) →
      ∀ (ε : ℝ), 0 ≤ ε →
        (∀ p ∈ blocks,
          ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q p.1 p.2) -
              sharedStateSelectedBlockIdealMatrix s r q p.1 p.2) *
                sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ ε) →
        ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) -
            sharedMultiStateBankIdealMatrix s r q blocks) *
              sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
          (blocks.length : ℝ) * ε)

#check (sharedMultiStateBank_error :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q m : ℕ),
    0 < q → s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      (∀ p ∈ blocks, p.2.length ≤ m) →
      (∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) →
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) -
          sharedMultiStateBankIdealMatrix s r q blocks) *
            sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        (blocks.length : ℝ) *
          ((m : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))))))

#check (sharedStateSelectedBlockIdealMatrix_applyGate_of_ne :
  ∀ {s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (x_val : ℕ), x_val < 2 ^ s →
      ∀ (vs : List (List ℚ)) (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        o.val ≠ x_val →
        ApplyGate
          (sharedStateSelectedBlockIdealMatrix s r q x_val vs)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val))

#check (sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne :
  ∀ {s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      (∀ p ∈ blocks, p.1 < 2 ^ s) →
      ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        (∀ p ∈ blocks, o.val ≠ p.1) →
        ApplyGate
          (sharedMultiStateBankIdealMatrix s r q blocks)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val))

#check (sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup :
  ∀ {s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      (blocks.map Prod.fst).Nodup →
      (∀ p ∈ blocks, p.1 < 2 ^ s) →
      ∀ (x_val : ℕ) (dirs : List (Vector ℚ (2 ^ r))),
        (∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
        (x_val, rationalBlockDirections r dirs) ∈ blocks →
        ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
          o.val = x_val →
          ApplyGate
            (sharedMultiStateBankIdealMatrix s r q blocks)
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
            ∑ j : Fin (2 ^ r),
              ((emittedProduct dirs (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val))

#check (sharedMultiStateBank_orthogonal_of_ne :
  ∀ (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (blocks : List (ℕ × List (List ℚ))),
      (∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) →
      ∀ (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)),
        o₁ ≠ o₂ →
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (sharedMultiStateBankIdealMatrix s r q blocks)
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
          (ApplyGate (sharedMultiStateBankIdealMatrix s r q blocks)
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0 ∧
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q)
            (sharedMultiStateBankWord s r q blocks))
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q)
            (sharedMultiStateBankWord s r q blocks))
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0)

#check (sharedCompiledMultiStateBank_endpoint :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (s q : ℕ),
        sharedBlockSelectorBits n T.registerBits k ≤ q →
        s - 1 ≤ sharedReflectWorkCount T.registerBits q →
        ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
          (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
          ∀ (xs : List (Fin n)), xs.Nodup → (∀ x ∈ xs, x.val < 2 ^ s) →
            let r := T.registerBits
            let blocks := compiledMultiStateBankSpecs r checked xs
            let w := sharedMultiStateBankWord s r q blocks
            let U := sharedMultiStateBankIdealMatrix s r q blocks
            finiteWordLegal (sharedWidth s r q) w = true ∧
            finiteCodeWordMatrix (sharedWidth s r q) w ∈
              Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
            U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
            QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
            GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
              xs.length * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
            ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
                (1 : Matrix R R ℂ)‖ ≤ (xs.length : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) ∧
            (∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
              (∀ x ∈ xs, o.val ≠ x.val) →
              ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
                Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) ∧
            (∀ (x : Fin n), x ∈ xs → ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
              o.val = x.val →
              ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
                ∑ j : Fin (2 ^ r),
                  ((emittedProduct (checked x).block.directions
                    (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                    Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)) ∧
            (∀ (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)),
              o₁ ≠ o₂ →
              Qatlib.Foundations.PureStateMath.Inner
                (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
                (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0 ∧
              Qatlib.Foundations.PureStateMath.Inner
                (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
                  (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
                (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
                  (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0))

/-- Concrete 2-block multi-state bank example on `s = 2, r = 1` (4 outer states `0, 1, 2, 3`):
- Block 0 targets `x = 0` with `d₀ = [1, 0]`
- Block 1 targets `x = 1` with `d₁ = [3/5, 4/5]`
Verifies that the concatenated bank prepares `emittedProduct [d₀] 1` on `o₀ = 0`,
prepares `emittedProduct [d₁] 1` on `o₁ = 1`, fixes unselected `o₂ = 2`,
and preserves exact orthogonality between `o₀` and `o₁` for both ideal and executed unitaries. -/
theorem multistate_bank_two_active_and_one_inactive_example
    (q : ℕ) (hs : 2 - 1 ≤ sharedReflectWorkCount 1 q) (j₀ : Fin (2 ^ 1)) :
    let d₀ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    let d₁ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
    let blocks : List (ℕ × List (List ℚ)) :=
      [(0, rationalBlockDirections 1 [d₀]), (1, rationalBlockDirections 1 [d₁])]
    let o₀ : Fin (2 ^ 2) := ⟨0, by decide⟩
    let o₁ : Fin (2 ^ 2) := ⟨1, by decide⟩
    let o₂ : Fin (2 ^ 2) := ⟨2, by decide⟩
    ApplyGate (sharedMultiStateBankIdealMatrix 2 1 q blocks)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₀.val j₀.val)) =
      ∑ j : Fin (2 ^ 1),
        ((emittedProduct [d₀] (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₀.val j.val) ∧
    ApplyGate (sharedMultiStateBankIdealMatrix 2 1 q blocks)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₁.val j₀.val)) =
      ∑ j : Fin (2 ^ 1),
        ((emittedProduct [d₁] (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₁.val j.val) ∧
    ApplyGate (sharedMultiStateBankIdealMatrix 2 1 q blocks)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₂.val j₀.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₂.val j₀.val) ∧
    Qatlib.Foundations.PureStateMath.Inner
      (ApplyGate (finiteCodeWordMatrix (sharedWidth 2 1 q)
        (sharedMultiStateBankWord 2 1 q blocks))
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₀.val j₀.val)))
      (ApplyGate (finiteCodeWordMatrix (sharedWidth 2 1 q)
        (sharedMultiStateBankWord 2 1 q blocks))
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₁.val j₀.val))) = 0 := by
  dsimp only
  let d₀ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
  let d₁ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
  let blocks : List (ℕ × List (List ℚ)) :=
    [(0, rationalBlockDirections 1 [d₀]), (1, rationalBlockDirections 1 [d₁])]
  have hd₀ : ∀ d ∈ ([d₀] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_singleton] at hd_mem
    subst hd_mem
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₀.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d₀, Vector.get]
  have hd₁ : ∀ d ∈ ([d₁] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_singleton] at hd_mem
    subst hd_mem
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₁.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d₁, Vector.get]
  have hs2 : 2 - 2 ≤ sharedReflectWorkCount 1 q := Nat.zero_le _
  have hnodup : (blocks.map Prod.fst).Nodup := by decide
  have hbounds : ∀ p ∈ blocks, p.1 < 2 ^ 2 := by
    intro p hp
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have hvalid : ∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ 1 ∧ ∃ x ∈ v, x ≠ 0 := by
    intro p hp
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact rationalBlockDirections_valid 1 [d₀] hd₀
    · exact rationalBlockDirections_valid 1 [d₁] hd₁
  have hact₀ := sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup hs blocks hnodup hbounds
    0 [d₀] hd₀ (by simp [blocks]) ⟨0, by decide⟩ j₀ rfl
  have hact₁ := sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup hs blocks hnodup hbounds
    1 [d₁] hd₁ (by simp [blocks]) ⟨1, by decide⟩ j₀ rfl
  have hinact₂ :
      ApplyGate (sharedMultiStateBankIdealMatrix 2 1 q blocks)
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q (⟨2, by decide⟩ : Fin (2 ^ 2)).val j₀.val)) =
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q (⟨2, by decide⟩ : Fin (2 ^ 2)).val j₀.val) := by
    apply sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne hs blocks hbounds
      ⟨2, by decide⟩ j₀
    intro p hp
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have horth := (sharedMultiStateBank_orthogonal_of_ne 2 1 q hs2 blocks hvalid
    ⟨0, by decide⟩ ⟨1, by decide⟩ j₀ j₀ (by decide)).2
  exact ⟨hact₀, hact₁, hinact₂, horth⟩

#print axioms sharedMultiStateBankWord
#print axioms sharedMultiStateBankBill
#print axioms sharedMultiStateBankIdealMatrix
#print axioms compiledMultiStateBankSpecs
#print axioms sharedMultiStateBankWord_legal
#print axioms sharedMultiStateBankWord_unitary
#print axioms sharedMultiStateBankIdealMatrix_unitary
#print axioms sharedMultiStateBankWord_queries
#print axioms sharedMultiStateBankWord_length
#print axioms sharedMultiStateBankBill_eq
#print axioms sharedMultiStateBankWord_bill_le
#print axioms sharedStateSelectedFrameMatrix
#print axioms sharedStateSelectedSeqFrameMatrix
#print axioms sharedStateSelectedBlockIdealMatrix_intertwine
#print axioms sharedStateSelectedSeqFrameMatrix_isometry
#print axioms sharedMultiStateBank_error_of_bound
#print axioms sharedMultiStateBank_error
#print axioms sharedStateSelectedBlockIdealMatrix_applyGate_of_ne
#print axioms sharedStateSelectedBlockIdealMatrix_applyGate_superposition_of_ne
#print axioms sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne
#print axioms sharedMultiStateBankIdealMatrix_applyGate_superposition_of_forall_ne
#print axioms sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup
#print axioms inner_applyGate_unitary
#print axioms inner_sharedRegister_of_ne
#print axioms sharedMultiStateBank_orthogonal_of_ne
#print axioms sharedCompiledMultiStateBank_endpoint
#print axioms multistate_bank_two_active_and_one_inactive_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStateBankRegression

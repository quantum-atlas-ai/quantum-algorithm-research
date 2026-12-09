import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalFullBankSynthesis
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Regression tests for full-space multi-state rational bank synthesis and simultaneous $n \times n$ Gram recovery -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalFullBankRegression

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

#check (allStatesBankSpecs :
  ∀ {n : ℕ} (r : ℕ),
    (Fin n → CheckedCompletion (2 ^ r)) → List (ℕ × List (List ℚ)))

#check (allStatesBankWord :
  ∀ {n : ℕ}, ℕ → (r : ℕ) → ℕ →
    (Fin n → CheckedCompletion (2 ^ r)) → List FiniteGateCode)

#check (allStatesBankIdealMatrix :
  ∀ {n : ℕ} (s r q : ℕ),
    (Fin n → CheckedCompletion (2 ^ r)) →
      Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)

#check (allStatesBankSpecs_length :
  ∀ {n : ℕ} (r : ℕ) (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
    (allStatesBankSpecs r dirsOf).length = n)

#check (allStatesBankSpecs_nodup :
  ∀ {n : ℕ} (r : ℕ) (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
    ((allStatesBankSpecs r dirsOf).map Prod.fst).Nodup)

#check (mem_allStatesBankSpecs :
  ∀ {n : ℕ} (r : ℕ) (dirsOf : Fin n → CheckedCompletion (2 ^ r)) (x : Fin n),
    (x.val, rationalBlockDirections r (dirsOf x).block.directions) ∈
      allStatesBankSpecs r dirsOf)

#check (allStatesBankWord_legal :
  ∀ {n : ℕ} (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      finiteWordLegal (sharedWidth s r q) (allStatesBankWord s r q dirsOf) = true)

#check (allStatesBankWord_unitary :
  ∀ {n : ℕ} (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      finiteCodeWordMatrix (sharedWidth s r q) (allStatesBankWord s r q dirsOf) ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ)

#check (allStatesBankIdealMatrix_unitary :
  ∀ {n : ℕ} (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      allStatesBankIdealMatrix s r q dirsOf ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ)

#check (allStatesBankWord_queries :
  ∀ {n : ℕ} (s r q : ℕ) (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
    QueryCount (finiteCodeCircuit (sharedWidth s r q)
      (allStatesBankWord s r q dirsOf)) = 0)

#check (allStatesBankIdealMatrix_column_selected :
  ∀ {n s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q → n ≤ 2 ^ s →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (o : Fin (2 ^ s)) (ho : o.val < n) (j₀ : Fin (2 ^ r)),
        ApplyGate
          (allStatesBankIdealMatrix s r q dirsOf)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          ∑ j : Fin (2 ^ r),
            ((emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions
              (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
              Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val))

#check (allStatesBankIdealMatrix_column_unselected :
  ∀ {n s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q → n ≤ 2 ^ s →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r))
      (o : Fin (2 ^ s)), n ≤ o.val → ∀ (j₀ : Fin (2 ^ r)),
        ApplyGate
          (allStatesBankIdealMatrix s r q dirsOf)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val))

#check (allStatesBankIdealMatrix_column_dichotomy :
  ∀ {n s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q → n ≤ 2 ^ s →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        ApplyGate
          (allStatesBankIdealMatrix s r q dirsOf)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          if ho : o.val < n then
            ∑ j : Fin (2 ^ r),
              ((emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions
                (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
          else
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val))

#check (sharedSectorSystemFrame :
  (s r q o : ℕ) → Matrix (Reg (sharedWidth s r q)) (Fin (2 ^ r)) ℂ)

#check (sharedSectorSystemState :
  (s r q o : ℕ) → (Fin (2 ^ r) → ℂ) → Qatlib.Foundations.PureStateMath.QState (Reg (sharedWidth s r q)))

#check (sharedSectorSystemState_superposition :
  ∀ (s r q o : ℕ) (ψ : Fin (2 ^ r) → ℂ),
    sharedSectorSystemState s r q o ψ =
      ∑ j : Fin (2 ^ r), ψ j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o j.val))

#check (sharedSectorSystemFrame_isometry :
  ∀ (s r q : ℕ) (o : Fin (2 ^ s)),
    (sharedSectorSystemFrame s r q o.val)ᴴ * sharedSectorSystemFrame s r q o.val = 1)

#check (sharedSectorSystemFrame_orthogonal_of_ne :
  ∀ (s r q : ℕ) (o₁ o₂ : Fin (2 ^ s)), o₁ ≠ o₂ →
    (sharedSectorSystemFrame s r q o₁.val)ᴴ * sharedSectorSystemFrame s r q o₂.val = 0)

#check (allStatesBankIdealMatrix_sector_cross_inner :
  ∀ {n : ℕ} (s r q : ℕ), s - 2 ≤ sharedReflectWorkCount r q →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (o₁ o₂ : Fin (2 ^ s)), o₁ ≠ o₂ → ∀ (ψ₁ ψ₂ : Fin (2 ^ r) → ℂ),
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (allStatesBankIdealMatrix s r q dirsOf)
            (sharedSectorSystemState s r q o₁.val ψ₁))
          (ApplyGate (allStatesBankIdealMatrix s r q dirsOf)
            (sharedSectorSystemState s r q o₂.val ψ₂)) = 0 ∧
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q)
            (allStatesBankWord s r q dirsOf))
            (sharedSectorSystemState s r q o₁.val ψ₁))
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q)
            (allStatesBankWord s r q dirsOf))
            (sharedSectorSystemState s r q o₂.val ψ₂)) = 0)

#check (sharedFullBankRotationSlots : (n r : ℕ) → ℕ)

#check (sharedFullBankSelectorBits : (n r k : ℕ) → ℕ)

#check (sharedFullBank_slot_error_budget :
  ∀ (n r k q : ℕ), sharedFullBankSelectorBits n r k ≤ q →
    (n : ℝ) * (((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))))) ≤
      1 / (2 : ℝ) ^ (k + 2))

#check (allStatesCompiledBank_endpoint :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (s q : ℕ),
        sharedFullBankSelectorBits n T.registerBits k ≤ q →
        s - 1 ≤ sharedReflectWorkCount T.registerBits q →
        n ≤ 2 ^ s →
        ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
          (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
          let r := T.registerBits
          let w := allStatesBankWord s r q checked
          let U := allStatesBankIdealMatrix s r q checked
          finiteWordLegal (sharedWidth s r q) w = true ∧
          finiteCodeWordMatrix (sharedWidth s r q) w ∈
            Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
          U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
          QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
          GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
            n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
          ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
              (1 : Matrix R R ℂ)‖ ≤ 1 / (2 : ℝ) ^ (k + 2) ∧
          (∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
            ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
              if ho : o.val < n then
                ∑ j : Fin (2 ^ r),
                  ((emittedProduct (checked ⟨o.val, ho⟩).block.directions
                    (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                    Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
              else
                Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) ∧
          (∀ (o₁ o₂ : Fin (2 ^ s)), o₁ ≠ o₂ → ∀ (ψ₁ ψ₂ : Fin (2 ^ r) → ℂ),
            Qatlib.Foundations.PureStateMath.Inner
              (ApplyGate U (sharedSectorSystemState s r q o₁.val ψ₁))
              (ApplyGate U (sharedSectorSystemState s r q o₂.val ψ₂)) = 0 ∧
            Qatlib.Foundations.PureStateMath.Inner
              (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
                (sharedSectorSystemState s r q o₁.val ψ₁))
              (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
                (sharedSectorSystemState s r q o₂.val ψ₂)) = 0) ∧
          (∀ (x y a b : Fin n), 0 < P a x → 0 < P b y →
            ∀ (aD bD : Fin (2 ^ r)), aD.val = a.val → bD.val = b.val →
              |(∑ j : Fin (2 ^ r),
                  emittedProduct (checked x).block.directions
                    (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j aD *
                    emittedProduct (checked y).block.directions
                      (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j bD) -
                S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
                1 / (2 : ℝ) ^ (k + 2)))

/-- Concrete 2-state full bank (`n = 2, r = 1, s = 2`) with 2 active outer sectors (`0, 1`)
and 2 padding outer sectors (`2, 3`). -/
def exampleDirsOf : Fin 2 → CheckedCompletion (2 ^ 1)
  | ⟨0, _⟩ => ⟨⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, [#v[(1 : ℚ), 0]]⟩, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, 0⟩
  | ⟨1, _⟩ => ⟨⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, [#v[(3 / 5 : ℚ), 4 / 5]]⟩, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, 0⟩

/-- Concrete regression test for `allStatesBankIdealMatrix_column_dichotomy`,
`sharedSectorSystemFrame_isometry`, and `allStatesBankIdealMatrix_sector_cross_inner`
on `n = 2, r = 1, s = 2`. -/
theorem full_bank_n2_r1_s2_dichotomy_and_orthogonality_example
    (q : ℕ) (hs : 2 - 1 ≤ sharedReflectWorkCount 1 q)
    (j₀ : Fin (2 ^ 1)) (ψ₀ ψ₁ : Fin (2 ^ 1) → ℂ) :
    let o₀ : Fin (2 ^ 2) := ⟨0, by decide⟩
    let o₁ : Fin (2 ^ 2) := ⟨1, by decide⟩
    let o₂ : Fin (2 ^ 2) := ⟨2, by decide⟩
    let o₃ : Fin (2 ^ 2) := ⟨3, by decide⟩
    ApplyGate (allStatesBankIdealMatrix 2 1 q exampleDirsOf)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₀.val j₀.val)) =
      ∑ j : Fin (2 ^ 1),
        ((emittedProduct [#v[(1 : ℚ), 0]]
          (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₀.val j.val) ∧
    ApplyGate (allStatesBankIdealMatrix 2 1 q exampleDirsOf)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₁.val j₀.val)) =
      ∑ j : Fin (2 ^ 1),
        ((emittedProduct [#v[(3 / 5 : ℚ), 4 / 5]]
          (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₁.val j.val) ∧
    ApplyGate (allStatesBankIdealMatrix 2 1 q exampleDirsOf)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₂.val j₀.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₂.val j₀.val) ∧
    ApplyGate (allStatesBankIdealMatrix 2 1 q exampleDirsOf)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₃.val j₀.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister 2 1 q o₃.val j₀.val) ∧
    (sharedSectorSystemFrame 2 1 q o₀.val)ᴴ * sharedSectorSystemFrame 2 1 q o₀.val = 1 ∧
    Qatlib.Foundations.PureStateMath.Inner
      (ApplyGate (finiteCodeWordMatrix (sharedWidth 2 1 q)
        (allStatesBankWord 2 1 q exampleDirsOf))
        (sharedSectorSystemState 2 1 q o₀.val ψ₀))
      (ApplyGate (finiteCodeWordMatrix (sharedWidth 2 1 q)
        (allStatesBankWord 2 1 q exampleDirsOf))
        (sharedSectorSystemState 2 1 q o₁.val ψ₁)) = 0 := by
  dsimp only
  have hdirs : ∀ x : Fin 2, ∀ d ∈ (exampleDirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ 1), (d.get j) ^ 2 := by
    intro x d hd
    fin_cases x
    · simp only [exampleDirsOf, List.mem_singleton] at hd
      subst hd
      change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, ((#v[(1 : ℚ), 0] : Vector ℚ 2).get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [Vector.get]
    · simp only [exampleDirsOf, List.mem_singleton] at hd
      subst hd
      change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, ((#v[(3 / 5 : ℚ), 4 / 5] : Vector ℚ 2).get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [Vector.get]
  have hs2 : 2 - 2 ≤ sharedReflectWorkCount 1 q := Nat.zero_le _
  have hn : 2 ≤ 2 ^ 2 := by decide
  have h0 := allStatesBankIdealMatrix_column_selected hs hn exampleDirsOf hdirs
    ⟨0, by decide⟩ (by decide) j₀
  have h1 := allStatesBankIdealMatrix_column_selected hs hn exampleDirsOf hdirs
    ⟨1, by decide⟩ (by decide) j₀
  have h2 := allStatesBankIdealMatrix_column_unselected hs hn exampleDirsOf
    ⟨2, by decide⟩ (by decide) j₀
  have h3 := allStatesBankIdealMatrix_column_unselected hs hn exampleDirsOf
    ⟨3, by decide⟩ (by decide) j₀
  have hiso := sharedSectorSystemFrame_isometry 2 1 q ⟨0, by decide⟩
  have horth := (allStatesBankIdealMatrix_sector_cross_inner 2 1 q hs2 exampleDirsOf hdirs
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ψ₀ ψ₁).2
  exact ⟨h0, h1, h2, h3, hiso, horth⟩

#print axioms allStatesBankSpecs
#print axioms allStatesBankWord
#print axioms allStatesBankIdealMatrix
#print axioms allStatesBankSpecs_length
#print axioms allStatesBankSpecs_nodup
#print axioms mem_allStatesBankSpecs
#print axioms allStatesBankWord_legal
#print axioms allStatesBankWord_unitary
#print axioms allStatesBankIdealMatrix_unitary
#print axioms allStatesBankWord_queries
#print axioms allStatesBankIdealMatrix_column_selected
#print axioms allStatesBankIdealMatrix_column_unselected
#print axioms allStatesBankIdealMatrix_column_dichotomy
#print axioms sharedSectorSystemFrame
#print axioms sharedSectorSystemState
#print axioms sharedSectorSystemState_superposition
#print axioms sharedSectorSystemFrame_isometry
#print axioms sharedSectorSystemFrame_orthogonal_of_ne
#print axioms inner_sharedSectorSystemState_of_ne
#print axioms allStatesBankIdealMatrix_sector_cross_inner
#print axioms sharedFullBankRotationSlots
#print axioms sharedFullBankSelectorBits
#print axioms sharedFullBankSelectorBits_pos
#print axioms sharedBlockSelectorBits_le_sharedFullBankSelectorBits
#print axioms sharedFullBank_slot_error_budget
#print axioms allStatesCompiledBank_endpoint
#print axioms full_bank_n2_r1_s2_dichotomy_and_orthogonality_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalFullBankRegression

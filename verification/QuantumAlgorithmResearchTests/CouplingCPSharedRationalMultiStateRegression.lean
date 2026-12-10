import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStateEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Regression tests for state-selected shared block wrapper and multi-state compilation endpoint -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStateRegression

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

#check (sharedOuterSystem : (s r q : ℕ) → List (Fin (sharedWidth s r q)))

#check (sharedOuterSystem_length :
  ∀ (s r q : ℕ), (sharedOuterSystem s r q).length = s)

#check (sharedOuterSystem_pattern_nodup :
  ∀ (s r q : ℕ),
    (sharedOuterFlag s r q ::
      (sharedOuterSystem s r q ++ sharedReflectWork s r q)).Nodup)

#check (patternMatches_sharedOuterSystem_sharedRegister :
  ∀ (s r q a x_val j : ℕ), a < 2 ^ s → x_val < 2 ^ s →
    patternMatches (sharedOuterSystem s r q) x_val (sharedRegister s r q a j) =
      decide (a = x_val))

#check (sharedStateSelectedBlockWord :
  (s r q x_val : ℕ) → List (List ℚ) → List FiniteGateCode)

#check (sharedStateSelectedBlockIdealMatrix :
  (s r q x_val : ℕ) → List (List ℚ) →
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)

#check (sharedStateSelectedBlockIdealMatrix_column_endpoint :
  ∀ {s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (dirs : List (Vector ℚ (2 ^ r))),
      (∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (x_val : ℕ), x_val < 2 ^ s →
        ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
          ApplyGate
            (sharedStateSelectedBlockIdealMatrix s r q x_val (rationalBlockDirections r dirs))
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
            if o.val = x_val then
              ∑ j : Fin (2 ^ r),
                ((emittedProduct dirs (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                  Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
            else
              Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val))

#check (sharedOuterPatternEmbed :
  (s r q x_val : ℕ) →
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool)
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ℂ)

#check (sharedOuterPatternEmbed_isometry :
  ∀ (s r q x_val : ℕ),
    (sharedOuterPatternEmbed s r q x_val)ᴴ * sharedOuterPatternEmbed s r q x_val = 1)

#check (patternMatrix_mul_sharedFreshColumns :
  ∀ (s r q x_val : ℕ), s - 1 ≤ sharedReflectWorkCount r q →
    patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q) *
      sharedFreshColumns s r q =
    sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val)

#check (sharedStateSelectedBlock_error :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q x_val : ℕ),
    0 < q → s - 1 ≤ sharedReflectWorkCount r q →
    ∀ (vs : List (List ℚ)),
      (∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) →
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q x_val vs) -
          sharedStateSelectedBlockIdealMatrix s r q x_val vs) *
            sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        (vs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))))

#check (sharedStateSelectedCompiledBlock_endpoint :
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
        ∀ (x : Fin n), x.val < 2 ^ s →
          ∀ (checked : CheckedCompletion (2 ^ T.registerBits)),
            compileCheckedBlock T k x = some checked →
            ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ T.registerBits)),
              let r := T.registerBits
              let dirs := checked.block.directions
              let vs := rationalBlockDirections r dirs
              let w := sharedStateSelectedBlockWord s r q x.val vs
              let U := sharedStateSelectedBlockIdealMatrix s r q x.val vs
              finiteWordLegal (sharedWidth s r q) w = true ∧
              finiteCodeWordMatrix (sharedWidth s r q) w ∈
                Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
              U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
              QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
              GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q ∧
              ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
                  (1 : Matrix R R ℂ)‖ ≤ 1 / (2 : ℝ) ^ (k + 2) ∧
              ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
                if o.val = x.val then
                  ∑ j : Fin (2 ^ r),
                    ((emittedProduct dirs (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
                else
                  Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val))

/-- Concrete active (`o.val = x_val`) and inactive (`o.val ≠ x_val`) basis action example
for `sharedStateSelectedBlockIdealMatrix` on `s = 1, r = 1`. -/
theorem state_selected_active_and_inactive_example (q : ℕ) (j₀ : Fin (2 ^ 1)) :
    let d : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    let dirs : List (Vector ℚ (2 ^ 1)) := [d]
    let vs := rationalBlockDirections 1 dirs
    let o₀ : Fin (2 ^ 1) := ⟨0, by decide⟩
    let o₁ : Fin (2 ^ 1) := ⟨1, by decide⟩
    ApplyGate (sharedStateSelectedBlockIdealMatrix 1 1 q 0 vs)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 1 1 q o₀.val j₀.val)) =
      ∑ j : Fin (2 ^ 1),
        ((emittedProduct dirs (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister 1 1 q o₀.val j.val) ∧
    ApplyGate (sharedStateSelectedBlockIdealMatrix 1 1 q 0 vs)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 1 1 q o₁.val j₀.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister 1 1 q o₁.val j₀.val) := by
  dsimp only
  let d : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
  have hd : ∀ d' ∈ ([d] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d'.get i) ^ 2 := by
    intro d' hd_mem
    simp only [List.mem_singleton] at hd_mem
    subst hd_mem
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d, Vector.get]
  have hs : 1 - 1 ≤ sharedReflectWorkCount 1 q := Nat.zero_le _
  have hact := sharedStateSelectedBlockIdealMatrix_column_endpoint hs [d] hd 0 (by decide)
    ⟨0, by decide⟩ j₀
  have hinact := sharedStateSelectedBlockIdealMatrix_column_endpoint hs [d] hd 0 (by decide)
    ⟨1, by decide⟩ j₀
  simpa using And.intro hact hinact

/-- Concrete non-interference example: applying state-selected block `x_val = 0` followed by
state-selected block `y_val = 1` on outer state `o₀ = 0` leaves the prepared superposition
for `o₀` unchanged. -/
theorem state_selected_sequential_noninterference_example (q : ℕ) (j₀ : Fin (2 ^ 1)) :
    let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
    let vs₀ := rationalBlockDirections 1 [d₁]
    let vs₁ := rationalBlockDirections 1 [d₂]
    let o₀ : Fin (2 ^ 1) := ⟨0, by decide⟩
    ApplyGate
      (sharedStateSelectedBlockIdealMatrix 1 1 q 1 vs₁ *
        sharedStateSelectedBlockIdealMatrix 1 1 q 0 vs₀)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister 1 1 q o₀.val j₀.val)) =
      ∑ j : Fin (2 ^ 1),
        ((emittedProduct [d₁] (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister 1 1 q o₀.val j.val) := by
  dsimp only
  let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
  let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
  have hd₁ : ∀ d ∈ ([d₁] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_singleton] at hd_mem
    subst hd_mem
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₁.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d₁, Vector.get]
  have hd₂ : ∀ d ∈ ([d₂] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_singleton] at hd_mem
    subst hd_mem
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₂.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d₂, Vector.get]
  have hs : 1 - 1 ≤ sharedReflectWorkCount 1 q := Nat.zero_le _
  rw [applyGate_mul,
    sharedStateSelectedBlockIdealMatrix_column_endpoint hs [d₁] hd₁ 0 (by decide)
      ⟨0, by decide⟩ j₀,
    ite_eq_left rfl,
    sharedStateSelectedBlockIdealMatrix_superposition_inactive hs [d₂] hd₂ 1 (by decide)
      ⟨0, by decide⟩ (by decide)]

#print axioms sharedOuterSystem
#print axioms sharedOuterSystem_length
#print axioms sharedOuterSystem_pattern_nodup
#print axioms patternMatches_sharedOuterSystem_sharedRegister
#print axioms sharedStateSelectedBlockWord
#print axioms sharedStateSelectedBlockIdealMatrix
#print axioms sharedStateSelectedBlockIdealMatrix_column_endpoint
#print axioms sharedStateSelectedBlockIdealMatrix_superposition_inactive
#print axioms sharedOuterPatternEmbed
#print axioms sharedOuterPatternEmbed_isometry
#print axioms patternMatrix_mul_sharedFreshColumns
#print axioms sharedStateSelectedBlock_error
#print axioms sharedBlockRotationSlots
#print axioms sharedBlockSelectorBits
#print axioms sharedBlock_slot_error_budget
#print axioms sharedStateSelectedCompiledBlock_endpoint
#print axioms sharedStateSelectedBlockIdealMatrix_inner_endpoint
#print axioms state_selected_active_and_inactive_example
#print axioms state_selected_sequential_noninterference_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStateRegression

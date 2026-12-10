import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStateBank
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Full-space multi-state rational bank synthesis and simultaneous $n \times n$ Gram recovery

This module specializes the concatenated multi-state block bank (`SharedRationalMultiStateBank`)
to the complete finite state space `List.finRange n` on the shared physical register:

1. `allStatesBankSpecs`, `allStatesBankWord`, and `allStatesBankIdealMatrix`:
   Full-space bank specification and gate-word synthesis over `List.finRange n`, with length `n`,
   `Nodup` outer state indices, and membership for every `x : Fin n`.
2. `allStatesBankIdealMatrix_column_selected`, `allStatesBankIdealMatrix_column_unselected`,
   and `allStatesBankIdealMatrix_column_dichotomy`:
   Complete outer-selector basis action: active sectors `o.val < n` prepare the exact
   `emittedProduct` column for state `⟨o.val, ho⟩`, while inactive padding sectors `n ≤ o.val < 2 ^ s`
   are fixed point-wise.
3. `sharedSectorSystemFrame`, `sharedSectorSystemState`, `sharedSectorSystemFrame_isometry`,
   `sharedSectorSystemFrame_orthogonal_of_ne`, and `allStatesBankIdealMatrix_sector_cross_inner`:
   Sector-indexed system-register frame and state embeddings, proving orthonormality within each
   outer sector and exact cross-sector orthogonality under both the ideal and executed full-bank
   unitaries for arbitrary system superpositions.
4. `sharedFullBankRotationSlots`, `sharedFullBankSelectorBits`, `sharedFullBank_slot_error_budget`,
   and `allStatesCompiledBank_endpoint`:
   Full-bank selector precision calibration so the global L2 operator-norm error across all `n`
   concatenated state blocks is at most `1 / (2 : ℝ) ^ (k + 2)`, packaged with simultaneous
   recovery of all normalized coupling Gram entries within `1 / (2 : ℝ) ^ (k + 2)`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

/-! ## Part 1: Full-Space Bank Specification & Circuit -/

/-- Full-space bank specifications over `List.finRange n`. -/
def allStatesBankSpecs {n : ℕ} (r : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    List (ℕ × List (List ℚ)) :=
  compiledMultiStateBankSpecs r dirsOf (List.finRange n)

/-- Full-space finite gate-code word concatenating state-selected rational blocks
over all `x ∈ List.finRange n`. -/
def allStatesBankWord {n : ℕ} (s r q : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    List FiniteGateCode :=
  sharedMultiStateBankWord s r q (allStatesBankSpecs r dirsOf)

/-- Ideal reference unitary matrix for `allStatesBankWord s r q dirsOf`. -/
noncomputable def allStatesBankIdealMatrix {n : ℕ} (s r q : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  sharedMultiStateBankIdealMatrix s r q (allStatesBankSpecs r dirsOf)

@[simp] theorem allStatesBankSpecs_length {n : ℕ} (r : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    (allStatesBankSpecs r dirsOf).length = n := by
  simp [allStatesBankSpecs]

theorem allStatesBankSpecs_nodup {n : ℕ} (r : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    ((allStatesBankSpecs r dirsOf).map Prod.fst).Nodup :=
  compiledMultiStateBankSpecs_nodup_fst r dirsOf (List.finRange n) (List.nodup_finRange n)

theorem mem_allStatesBankSpecs {n : ℕ} (r : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) (x : Fin n) :
    (x.val, rationalBlockDirections r (dirsOf x).block.directions) ∈
      allStatesBankSpecs r dirsOf := by
  unfold allStatesBankSpecs compiledMultiStateBankSpecs
  exact List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩

theorem allStatesBankSpecs_fst_lt {n : ℕ} (r : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    ∀ p ∈ allStatesBankSpecs r dirsOf, p.1 < n := by
  intro p hp
  unfold allStatesBankSpecs compiledMultiStateBankSpecs at hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact x.isLt

theorem allStatesBankSpecs_bounds {n : ℕ} (s r : ℕ) (hn : n ≤ 2 ^ s)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    ∀ p ∈ allStatesBankSpecs r dirsOf, p.1 < 2 ^ s := by
  intro p hp
  exact (allStatesBankSpecs_fst_lt r dirsOf p hp).trans_le hn

theorem allStatesBankWord_legal {n : ℕ} (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    finiteWordLegal (sharedWidth s r q) (allStatesBankWord s r q dirsOf) = true :=
  sharedMultiStateBankWord_legal s r q hs (allStatesBankSpecs r dirsOf)

theorem allStatesBankWord_unitary {n : ℕ} (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    finiteCodeWordMatrix (sharedWidth s r q) (allStatesBankWord s r q dirsOf) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ :=
  sharedMultiStateBankWord_unitary s r q hs (allStatesBankSpecs r dirsOf)

theorem allStatesBankIdealMatrix_unitary {n : ℕ} (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) :
    allStatesBankIdealMatrix s r q dirsOf ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
  apply sharedMultiStateBankIdealMatrix_unitary s r q hs
  intro p hp
  unfold allStatesBankSpecs compiledMultiStateBankSpecs at hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact rationalBlockDirections_valid r (dirsOf x).block.directions (hdirs x)

theorem allStatesBankWord_queries {n : ℕ} (s r q : ℕ)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r)) :
    QueryCount (finiteCodeCircuit (sharedWidth s r q)
      (allStatesBankWord s r q dirsOf)) = 0 :=
  sharedMultiStateBankWord_queries s r q (allStatesBankSpecs r dirsOf)

/-! ## Part 2: Complete Outer-Selector Column Classification -/

/-- On any active outer sector `o : Fin (2 ^ s)` with `ho : o.val < n`, the full-space ideal
bank matrix prepares the exact `emittedProduct` column for state `⟨o.val, ho⟩ : Fin n`. -/
theorem allStatesBankIdealMatrix_column_selected {n : ℕ}
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q) (hn : n ≤ 2 ^ s)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (o : Fin (2 ^ s)) (ho : o.val < n) (j₀ : Fin (2 ^ r)) :
    ApplyGate
      (allStatesBankIdealMatrix s r q dirsOf)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      ∑ j : Fin (2 ^ r),
        ((emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions
          (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val) := by
  let x : Fin n := ⟨o.val, ho⟩
  exact sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup hs
    (allStatesBankSpecs r dirsOf)
    (allStatesBankSpecs_nodup r dirsOf)
    (allStatesBankSpecs_bounds s r hn dirsOf)
    x.val (dirsOf x).block.directions (hdirs x)
    (mem_allStatesBankSpecs r dirsOf x) o j₀ rfl

/-- On any inactive padding outer sector `o : Fin (2 ^ s)` with `ho : n ≤ o.val`, the full-space
ideal bank matrix acts as the identity on `Ket (sharedRegister s r q o.val j₀.val)`. -/
theorem allStatesBankIdealMatrix_column_unselected {n : ℕ}
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q) (hn : n ≤ 2 ^ s)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (o : Fin (2 ^ s)) (ho : n ≤ o.val) (j₀ : Fin (2 ^ r)) :
    ApplyGate
      (allStatesBankIdealMatrix s r q dirsOf)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val) := by
  apply sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne hs
    (allStatesBankSpecs r dirsOf) (allStatesBankSpecs_bounds s r hn dirsOf) o j₀
  intro p hp
  have hlt := allStatesBankSpecs_fst_lt r dirsOf p hp
  omega

/-- Complete outer-selector column dichotomy for `allStatesBankIdealMatrix s r q dirsOf`
across all `o : Fin (2 ^ s)` and `j₀ : Fin (2 ^ r)`. -/
theorem allStatesBankIdealMatrix_column_dichotomy {n : ℕ}
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q) (hn : n ≤ 2 ^ s)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)) :
    ApplyGate
      (allStatesBankIdealMatrix s r q dirsOf)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      if ho : o.val < n then
        ∑ j : Fin (2 ^ r),
          ((emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions
            (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
      else
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val) := by
  split_ifs with ho
  · exact allStatesBankIdealMatrix_column_selected hs hn dirsOf hdirs o ho j₀
  · exact allStatesBankIdealMatrix_column_unselected hs hn dirsOf o (Nat.le_of_not_lt ho) j₀

/-! ## Part 3: Full-Space Sector Embeddings & Superposition Action -/

/-- Sector-indexed system-register frame matrix on the shared register: column `j : Fin (2 ^ r)`
is `Ket (sharedRegister s r q o j.val)`. -/
def sharedSectorSystemFrame (s r q o : ℕ) :
    Matrix (Reg (sharedWidth s r q)) (Fin (2 ^ r)) ℂ :=
  fun y j => Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o j.val) y

/-- Embed a `2 ^ r`-dimensional system state vector `ψ : Fin (2 ^ r) → ℂ` into outer sector `o`
of the shared physical register. -/
noncomputable def sharedSectorSystemState (s r q o : ℕ) (ψ : Fin (2 ^ r) → ℂ) :
    Qatlib.Foundations.PureStateMath.QState (Reg (sharedWidth s r q)) :=
  (sharedSectorSystemFrame s r q o) *ᵥ ψ

/-- `sharedSectorSystemState s r q o ψ` expands into the basis ket superposition
`∑ j : Fin (2 ^ r), ψ j • Ket (sharedRegister s r q o j.val)`. -/
theorem sharedSectorSystemState_superposition (s r q o : ℕ) (ψ : Fin (2 ^ r) → ℂ) :
    sharedSectorSystemState s r q o ψ =
      ∑ j : Fin (2 ^ r), ψ j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o j.val) := by
  ext y
  simp only [sharedSectorSystemState, sharedSectorSystemFrame, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- For any outer sector `o : Fin (2 ^ s)`, `sharedSectorSystemFrame s r q o.val` is an isometry. -/
theorem sharedSectorSystemFrame_isometry (s r q : ℕ) (o : Fin (2 ^ s)) :
    (sharedSectorSystemFrame s r q o.val)ᴴ * sharedSectorSystemFrame s r q o.val = 1 := by
  ext j₁ j₂
  change Qatlib.Foundations.PureStateMath.Inner
    (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₁.val))
    (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₂.val)) = _
  rw [inner_ket_ket]
  simp only [(sharedRegister_system_basis_injective s r q o).eq_iff, Matrix.one_apply]

/-- For distinct outer sectors `o₁ ≠ o₂`, `sharedSectorSystemFrame` columns are pairwise orthogonal:
`(sharedSectorSystemFrame s r q o₁.val)ᴴ * sharedSectorSystemFrame s r q o₂.val = 0`. -/
theorem sharedSectorSystemFrame_orthogonal_of_ne (s r q : ℕ)
    (o₁ o₂ : Fin (2 ^ s)) (hne : o₁ ≠ o₂) :
    (sharedSectorSystemFrame s r q o₁.val)ᴴ * sharedSectorSystemFrame s r q o₂.val = 0 := by
  ext j₁ j₂
  change Qatlib.Foundations.PureStateMath.Inner
    (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val))
    (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val)) = 0
  exact inner_sharedRegister_of_ne s r q o₁ o₂ j₁ j₂ hne

/-- Any two system superpositions embedded in distinct outer sectors `o₁ ≠ o₂` are orthogonal. -/
theorem inner_sharedSectorSystemState_of_ne (s r q : ℕ)
    (o₁ o₂ : Fin (2 ^ s)) (hne : o₁ ≠ o₂)
    (ψ₁ ψ₂ : Fin (2 ^ r) → ℂ) :
    Qatlib.Foundations.PureStateMath.Inner
      (sharedSectorSystemState s r q o₁.val ψ₁)
      (sharedSectorSystemState s r q o₂.val ψ₂) = 0 := by
  unfold Qatlib.Foundations.PureStateMath.Inner sharedSectorSystemState
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    sharedSectorSystemFrame_orthogonal_of_ne s r q o₁ o₂ hne,
    Matrix.vecMul_zero, zero_dotProduct]

/-- Both the ideal and executed full-bank unitaries preserve exact orthogonality between
arbitrary system superpositions `ψ₁, ψ₂` in distinct outer sectors `o₁ ≠ o₂`. -/
theorem allStatesBankIdealMatrix_sector_cross_inner {n : ℕ}
    (s r q : ℕ) (hs : s - 2 ≤ sharedReflectWorkCount r q)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (o₁ o₂ : Fin (2 ^ s)) (hne : o₁ ≠ o₂)
    (ψ₁ ψ₂ : Fin (2 ^ r) → ℂ) :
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
        (sharedSectorSystemState s r q o₂.val ψ₂)) = 0 := by
  have horth := inner_sharedSectorSystemState_of_ne s r q o₁ o₂ hne ψ₁ ψ₂
  constructor
  · rw [inner_applyGate_unitary _
      (allStatesBankIdealMatrix_unitary s r q hs dirsOf hdirs), horth]
  · rw [inner_applyGate_unitary _
      (allStatesBankWord_unitary s r q hs dirsOf), horth]

/-! ## Part 4: Precision Slot Calibration & Full $n \times n$ Gram Matrix Synthesis -/

/-- Total number of rotation slots across a full `n`-state bank where each block has at most
`2 * n` reflections on `r` system bits. -/
def sharedFullBankRotationSlots (n r : ℕ) : ℕ :=
  n * sharedBlockRotationSlots n r

/-- Selector precision `q` guaranteeing that the entire `n`-state bank on `r` system bits
has global L2 operator-norm error at most `1 / 2 ^ (k + 2)` on `sharedFreshColumns s r q`. -/
def sharedFullBankSelectorBits (n r k : ℕ) : ℕ :=
  (k + 2) + Nat.size (max 1 (sharedFullBankRotationSlots n r)) + 6

theorem sharedFullBankSelectorBits_pos (n r k : ℕ) :
    0 < sharedFullBankSelectorBits n r k := by
  unfold sharedFullBankSelectorBits
  omega

theorem sharedBlockSelectorBits_le_sharedFullBankSelectorBits (n r k : ℕ) :
    sharedBlockSelectorBits n r k ≤ sharedFullBankSelectorBits n r k := by
  unfold sharedBlockSelectorBits sharedFullBankSelectorBits
  have hle : max 1 (sharedBlockRotationSlots n r) ≤ max 1 (sharedFullBankRotationSlots n r) := by
    by_cases hn : n = 0
    · subst hn
      simp [sharedBlockRotationSlots, sharedFullBankRotationSlots]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hmul : sharedBlockRotationSlots n r ≤ n * sharedBlockRotationSlots n r :=
        Nat.le_mul_of_pos_left _ hn1
      unfold sharedFullBankRotationSlots
      omega
  have hsize : Nat.size (max 1 (sharedBlockRotationSlots n r)) ≤
      Nat.size (max 1 (sharedFullBankRotationSlots n r)) :=
    Nat.size_le_size hle
  omega

/-- With `sharedFullBankSelectorBits n r k ≤ q`, the worst-case `n`-block additive error budget
`(n : ℝ) * (((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))))`
is at most `1 / (2 : ℝ) ^ (k + 2)`. -/
theorem sharedFullBank_slot_error_budget (n r k q : ℕ)
    (hq : sharedFullBankSelectorBits n r k ≤ q) :
    (n : ℝ) * (((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))))) ≤
      1 / (2 : ℝ) ^ (k + 2) := by
  have hs : sharedFullBankRotationSlots n r <
      2 ^ Nat.size (max 1 (sharedFullBankRotationSlots n r)) :=
    (Nat.le_max_right _ _).trans_lt (Nat.lt_size_self _)
  have hs' : (sharedFullBankRotationSlots n r : ℝ) <
      (2 : ℝ) ^ Nat.size (max 1 (sharedFullBankRotationSlots n r)) := by
    exact_mod_cast hs
  have hslots :
      (n : ℝ) * (((2 * n : ℕ) : ℝ) * ((2 ^ r - 1 : ℕ) : ℝ)) =
        (sharedFullBankRotationSlots n r : ℝ) := by
    simp [sharedFullBankRotationSlots, sharedBlockRotationSlots, Nat.cast_mul, mul_assoc]
  have hpow_le : (2 : ℝ) ^ sharedFullBankSelectorBits n r k ≤ (2 : ℝ) ^ q :=
    pow_le_pow_right₀ (by norm_num) hq
  have hpow_eq : (2 : ℝ) ^ sharedFullBankSelectorBits n r k =
      (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ Nat.size (max 1 (sharedFullBankRotationSlots n r)) * 64 := by
    simp [sharedFullBankSelectorBits, pow_add]
    ring
  have hrew :
      (n : ℝ) * (((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))))) =
        (48 * (sharedFullBankRotationSlots n r : ℝ)) / (2 : ℝ) ^ q := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← hslots]
    ring
  rw [hrew]
  calc (48 * (sharedFullBankRotationSlots n r : ℝ)) / (2 : ℝ) ^ q
      ≤ (48 * (sharedFullBankRotationSlots n r : ℝ)) /
          (2 : ℝ) ^ sharedFullBankSelectorBits n r k := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ ≤ (64 * (2 : ℝ) ^ Nat.size (max 1 (sharedFullBankRotationSlots n r))) /
          ((2 : ℝ) ^ (k + 2) *
            (2 : ℝ) ^ Nat.size (max 1 (sharedFullBankRotationSlots n r)) * 64) := by
        rw [hpow_eq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2)
          (Nat.size (max 1 (sharedFullBankRotationSlots n r)))]
    _ = 1 / (2 : ℝ) ^ (k + 2) := by field_simp

/-- Flagship full-space compiled bank endpoint:
Given a `CouplingSource (Fin n)` with rational step data `(C, P)`, compiled targets
`compileTargets n C P k = some T`, and compiled checked completions
`∀ x : Fin n, compileCheckedBlock T k x = some (checked x)`, the single concatenated full-bank
circuit `w := allStatesBankWord s T.registerBits q checked` satisfies:
1. Legality, unitarity of executed and ideal bank matrices, zero queries, and
   `GateCount ≤ n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q)`;
2. Global clean-frame L2 operator-norm error `≤ 1 / (2 : ℝ) ^ (k + 2)` when
   `sharedFullBankSelectorBits n r k ≤ q`;
3. Complete outer-selector column dichotomy across all `o : Fin (2 ^ s)` (`emittedProduct`
   preparation on `o.val < n` and point-wise identity on `n ≤ o.val < 2 ^ s`);
4. Exact cross-sector orthogonality for arbitrary system superpositions `ψ₁, ψ₂` on `o₁ ≠ o₂`
   under both the ideal and executed full-bank unitaries;
5. Simultaneous recovery of the entire $n \times n$ normalized coupling Gram matrix within
   `1 / (2 : ℝ) ^ (k + 2)` across all transitions `(a, x)` and `(b, y)` with `0 < P a x` and `0 < P b y`. -/
theorem allStatesCompiledBank_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) :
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
          1 / (2 : ℝ) ^ (k + 2)) := by
  dsimp only
  have hs2 : s - 2 ≤ sharedReflectWorkCount T.registerBits q :=
    (Nat.sub_le_sub_left (by decide : 1 ≤ 2) s).trans hs
  have hq_block : sharedBlockSelectorBits n T.registerBits k ≤ q :=
    (sharedBlockSelectorBits_le_sharedFullBankSelectorBits n T.registerBits k).trans hq
  have hq_pos : 0 < q := (sharedFullBankSelectorBits_pos n T.registerBits k).trans_le hq
  have hx_props (x : Fin n) :
      (checked x).block.directions.length ≤ 2 * n ∧
      ∀ d ∈ (checked x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ T.registerBits), (d.get j) ^ 2 := by
    obtain ⟨cx, hcx, _, _, _, _, _, hlen, hsafe, _, _⟩ :=
      compileCheckedBlock_endpoint S C P hC hP k T hT x
    have heq : checked x = cx := Option.some.inj ((hchk x).symm.trans hcx)
    subst heq
    exact ⟨hlen, hsafe⟩
  have hdirs (x : Fin n) :
      ∀ d ∈ (checked x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ T.registerBits), (d.get j) ^ 2 :=
    (hx_props x).2
  have hblocks_valid :
      ∀ p ∈ allStatesBankSpecs T.registerBits checked,
        ∀ v ∈ p.2, v.length ≤ 2 ^ T.registerBits ∧ ∃ x ∈ v, x ≠ 0 := by
    intro p hp
    unfold allStatesBankSpecs compiledMultiStateBankSpecs at hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact rationalBlockDirections_valid T.registerBits (checked x).block.directions (hx_props x).2
  have hblocks_len :
      ∀ p ∈ allStatesBankSpecs T.registerBits checked, p.2.length ≤ 2 * n := by
    intro p hp
    unfold allStatesBankSpecs compiledMultiStateBankSpecs at hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    simpa only [rationalBlockDirections_length] using (hx_props x).1
  have hfin_lt : ∀ x ∈ List.finRange n, x.val < 2 ^ s :=
    fun x _ => x.isLt.trans_le hn
  have hmulti := sharedCompiledMultiStateBank_endpoint (R := R) S C P hC hP k T hT s q
    hq_block hs checked hchk (List.finRange n) (List.nodup_finRange n) hfin_lt
  dsimp only at hmulti
  rcases hmulti with ⟨hleg, hunitW, hunitU, hqueries, hgate_raw, _, _, _, _⟩
  have hgate :
      GateCount (finiteCodeCircuit (sharedWidth s T.registerBits q)
        (allStatesBankWord s T.registerBits q checked)) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill T.registerBits q) := by
    simpa only [allStatesBankWord, allStatesBankSpecs, List.length_finRange] using hgate_raw
  have herr :
      ‖((finiteCodeWordMatrix (sharedWidth s T.registerBits q)
            (allStatesBankWord s T.registerBits q checked) -
          allStatesBankIdealMatrix s T.registerBits q checked) *
            sharedFreshColumns s T.registerBits q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        1 / (2 : ℝ) ^ (k + 2) := by
    have hbank := sharedMultiStateBank_error (R := R) s T.registerBits q (2 * n) hq_pos hs
      (allStatesBankSpecs T.registerBits checked) hblocks_len hblocks_valid
    rw [allStatesBankSpecs_length] at hbank
    exact hbank.trans (sharedFullBank_slot_error_budget n T.registerBits k q hq)
  have hgram (x y a b : Fin n) (ha : 0 < P a x) (hb : 0 < P b y)
      (aD bD : Fin (2 ^ T.registerBits)) (haD : aD.val = a.val) (hbD : bD.val = b.val) :
      |(∑ j : Fin (2 ^ T.registerBits),
          emittedProduct (checked x).block.directions
            (1 : Matrix (Fin (2 ^ T.registerBits)) (Fin (2 ^ T.registerBits)) ℝ) j aD *
            emittedProduct (checked y).block.directions
              (1 : Matrix (Fin (2 ^ T.registerBits)) (Fin (2 ^ T.registerBits)) ℝ) j bD) -
        S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
        1 / (2 : ℝ) ^ (k + 2) := by
    have happrox := compileCheckedBlock_cross_gram_approx S C P hC hP k T hT
      x y a b ha hb aD bD haD hbD (checked x) (checked y) (hchk x) (hchk y)
    exact happrox.1.trans happrox.2
  refine ⟨hleg, hunitW, hunitU, hqueries, hgate, herr,
    fun o j₀ => allStatesBankIdealMatrix_column_dichotomy hs hn checked hdirs o j₀,
    fun o₁ o₂ hne ψ₁ ψ₂ =>
      allStatesBankIdealMatrix_sector_cross_inner s T.registerBits q hs2 checked hdirs
        o₁ o₂ hne ψ₁ ψ₂,
    hgram⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  allStatesBankSpecs
  allStatesBankWord
  allStatesBankIdealMatrix
  allStatesBankSpecs_length
  allStatesBankSpecs_nodup
  mem_allStatesBankSpecs
  allStatesBankSpecs_fst_lt
  allStatesBankSpecs_bounds
  allStatesBankWord_legal
  allStatesBankWord_unitary
  allStatesBankIdealMatrix_unitary
  allStatesBankWord_queries
  allStatesBankIdealMatrix_column_selected
  allStatesBankIdealMatrix_column_unselected
  allStatesBankIdealMatrix_column_dichotomy
  sharedSectorSystemFrame
  sharedSectorSystemState
  sharedSectorSystemState_superposition
  sharedSectorSystemFrame_isometry
  sharedSectorSystemFrame_orthogonal_of_ne
  inner_sharedSectorSystemState_of_ne
  allStatesBankIdealMatrix_sector_cross_inner
  sharedFullBankRotationSlots
  sharedFullBankSelectorBits
  sharedFullBankSelectorBits_pos
  sharedBlockSelectorBits_le_sharedFullBankSelectorBits
  sharedFullBank_slot_error_budget
  allStatesCompiledBank_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  allStatesBankSpecs
  allStatesBankWord
  allStatesBankIdealMatrix
  allStatesBankSpecs_length
  allStatesBankSpecs_nodup
  mem_allStatesBankSpecs
  allStatesBankSpecs_fst_lt
  allStatesBankSpecs_bounds
  allStatesBankWord_legal
  allStatesBankWord_unitary
  allStatesBankIdealMatrix_unitary
  allStatesBankWord_queries
  allStatesBankIdealMatrix_column_selected
  allStatesBankIdealMatrix_column_unselected
  allStatesBankIdealMatrix_column_dichotomy
  sharedSectorSystemFrame
  sharedSectorSystemState
  sharedSectorSystemState_superposition
  sharedSectorSystemFrame_isometry
  sharedSectorSystemFrame_orthogonal_of_ne
  inner_sharedSectorSystemState_of_ne
  allStatesBankIdealMatrix_sector_cross_inner
  sharedFullBankRotationSlots
  sharedFullBankSelectorBits
  sharedFullBankSelectorBits_pos
  sharedBlockSelectorBits_le_sharedFullBankSelectorBits
  sharedFullBank_slot_error_budget
  allStatesCompiledBank_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  allStatesBankSpecs
  allStatesBankWord
  allStatesBankIdealMatrix
  allStatesBankSpecs_length
  allStatesBankSpecs_nodup
  mem_allStatesBankSpecs
  allStatesBankSpecs_fst_lt
  allStatesBankSpecs_bounds
  allStatesBankWord_legal
  allStatesBankWord_unitary
  allStatesBankIdealMatrix_unitary
  allStatesBankWord_queries
  allStatesBankIdealMatrix_column_selected
  allStatesBankIdealMatrix_column_unselected
  allStatesBankIdealMatrix_column_dichotomy
  sharedSectorSystemFrame
  sharedSectorSystemState
  sharedSectorSystemState_superposition
  sharedSectorSystemFrame_isometry
  sharedSectorSystemFrame_orthogonal_of_ne
  inner_sharedSectorSystemState_of_ne
  allStatesBankIdealMatrix_sector_cross_inner
  sharedFullBankRotationSlots
  sharedFullBankSelectorBits
  sharedFullBankSelectorBits_pos
  sharedBlockSelectorBits_le_sharedFullBankSelectorBits
  sharedFullBank_slot_error_budget
  allStatesCompiledBank_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

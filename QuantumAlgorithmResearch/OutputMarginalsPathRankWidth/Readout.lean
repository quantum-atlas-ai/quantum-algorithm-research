import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Fourier
import Mathlib.Algebra.BigOperators.Fin

/-! Sparse chains of output rows and the inverse readout on every port group. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators

/-- The observed row reads the first port. The remaining rows read adjacent parities. -/
def chainRows {n : ℕ} (x : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) :=
  Fin.cases (x 0) (fun i => x i.castSucc + x i.succ)

/-- On transposing the rows, a port occurs in its own row and the next row, if any. -/
def chainTranspose {n : ℕ} (y : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) :=
  Fin.lastCases (y (Fin.last n)) (fun i => y i.castSucc + y i.succ)

/-- Each row of the binary output matrix has no more than two nonzero entries. -/
theorem chainRows_sparse {n : ℕ} (i : Fin (n + 1)) :
    ∃ s : Finset (Fin (n + 1)), s.card ≤ 2 ∧
      ∀ x : Bits (Fin (n + 1)), chainRows x i = ∑ j ∈ s, x j := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨{0}, by simp, fun x => by simp [chainRows]⟩
  · have hne : j.castSucc ≠ j.succ := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
    exact ⟨{j.castSucc, j.succ}, by simp [hne], fun x => by simp [chainRows, hne]⟩

/-- Each column of the binary output matrix also has no more than two nonzero entries. -/
theorem chainTranspose_sparse {n : ℕ} (i : Fin (n + 1)) :
    ∃ s : Finset (Fin (n + 1)), s.card ≤ 2 ∧
      ∀ y : Bits (Fin (n + 1)), chainTranspose y i = ∑ j ∈ s, y j := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨{Fin.last n}, by simp, fun y => by simp [chainTranspose]⟩
  · have hne : j.castSucc ≠ j.succ := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
    exact ⟨{j.castSucc, j.succ}, by simp [hne], fun y => by simp [chainTranspose, hne]⟩

/-- The adjacent parities vanish precisely on constant port assignments. -/
theorem chain_parities_zero_iff {n : ℕ} (d : Bits (Fin (n + 1))) :
    (∀ i : Fin n, d i.castSucc + d i.succ = 0) ↔ ∀ i, d i = d 0 := by
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      calc d j.succ = d j.castSucc + (d j.castSucc + d j.succ) := by
             rw [← add_assoc, bit_add_self, zero_add]
        _ = d 0 := by rw [h j, add_zero, ih]
  · intro h i
    rw [h i.castSucc, h i.succ, bit_add_self]

/-- Product of row and output bits is preserved when projecting onto the transpose. -/
theorem chain_transpose_pairing {n : ℕ} (x y : Bits (Fin (n + 1))) :
    (∑ i, y i * chainRows x i) = ∑ i, chainTranspose y i * x i := by
  have hleft : (∑ i, y i * chainRows x i) =
      (∑ i, y i * x i) + ∑ j : Fin n, y j.succ * x j.castSucc := by
    rw [Fin.sum_univ_succ (fun i => y i * chainRows x i), Fin.sum_univ_succ (fun i => y i * x i)]
    simp only [chainRows, Fin.cases_zero, Fin.cases_succ, mul_add, Finset.sum_add_distrib]
    ac_rfl
  have hright : (∑ i, chainTranspose y i * x i) =
      (∑ i, y i * x i) + ∑ j : Fin n, y j.succ * x j.castSucc := by
    rw [Fin.sum_univ_castSucc (fun i => chainTranspose y i * x i),
      Fin.sum_univ_castSucc (fun i => y i * x i)]
    simp only [chainTranspose, Fin.lastCases_last, Fin.lastCases_castSucc, add_mul,
      Finset.sum_add_distrib]
    ac_rfl
  exact hleft.trans hright.symm

/-- Prefix scan is the inverse of the sparse row map over the binary field. -/
def chainPrefixScan {n : ℕ} (z : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) :=
  Fin.induction (z 0) (fun i previous => previous + z i.succ)

/-- The scan and the row map are mutually inverse. -/
theorem chainRows_inverses {n : ℕ} :
    Function.LeftInverse (@chainPrefixScan n) chainRows ∧
      Function.RightInverse (@chainPrefixScan n) chainRows := by
  constructor
  · intro x
    funext i
    induction i using Fin.induction with
    | zero => simp [chainPrefixScan, chainRows]
    | succ j ih =>
      simp only [chainPrefixScan, Fin.induction_succ] at ih ⊢
      rw [ih]
      simp [chainRows, ← add_assoc]
  · intro z
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [chainRows, chainPrefixScan]
    · simp [chainRows, chainPrefixScan, ← add_assoc]

/-- Reverse scan applies the suffix XOR readout, with the last port left unchanged. -/
def chainSuffixScan {n : ℕ} (z : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) :=
  Fin.reverseInduction (z (Fin.last n)) (fun i next => z i.castSucc + next)

/-- The suffix XOR readout inverts the transpose in both directions. -/
theorem chainTranspose_inverses {n : ℕ} :
    Function.LeftInverse (@chainSuffixScan n) chainTranspose ∧
      Function.RightInverse (@chainSuffixScan n) chainTranspose := by
  constructor
  · intro y
    funext i
    induction i using Fin.reverseInduction with
    | last => simp [chainSuffixScan, chainTranspose]
    | cast j ih =>
      simp only [chainSuffixScan, Fin.reverseInduction_castSucc, chainTranspose,
        Fin.lastCases_castSucc] at ih ⊢
      rw [ih, add_assoc, bit_add_self, add_zero]
  · intro z
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [chainSuffixScan, chainTranspose]
    · simp [chainSuffixScan, chainTranspose, add_assoc]

/-- One output row and one path column per ordered port. Each group is nonempty. -/
abbrev GroupPort {V : Type*} (tailSize : V → ℕ) := Σ v : V, Fin (tailSize v + 1)

/-- The observed rows are the anchor coordinates, one at the head of each chain. -/
def anchorMap {V : Type*} (tailSize : V → ℕ) : Bits (GroupPort tailSize) →+ Bits V where
  toFun d v := d ⟨v, 0⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The unobserved rows are all the adjacent parity rows. -/
def parityMap {V : Type*} (tailSize : V → ℕ) :
    Bits (GroupPort tailSize) →+ Bits (Σ v : V, Fin (tailSize v)) where
  toFun d i := d ⟨i.1, i.2.castSucc⟩ + d ⟨i.1, i.2.succ⟩
  map_zero' := by ext i; exact zero_add 0
  map_add' x y := by ext i; exact add_add_add_comm _ _ _ _

/-- There is exactly one free difference bit per port group in the unobserved kernel. -/
theorem parityMap_kernel {V : Type*} (tailSize : V → ℕ) (d : Bits (GroupPort tailSize)) :
    parityMap tailSize d = 0 ↔ ∀ i : GroupPort tailSize, d i = d ⟨i.1, 0⟩ := by
  constructor
  · intro hd i
    exact (chain_parities_zero_iff (fun j => d ⟨i.1, j⟩)).mp
      (fun j => congrFun hd ⟨i.1, j⟩) i.2
  · intro h
    funext i
    exact (chain_parities_zero_iff (fun j => d ⟨i.1, j⟩)).mpr
      (fun j => h ⟨i.1, j⟩) i.2

/-- The full sparse output map applies the row chains group by group. -/
def groupedRows {V : Type*} (tailSize : V → ℕ) (d : Bits (GroupPort tailSize)) :
    Bits (GroupPort tailSize) :=
  fun i => chainRows (fun j => d ⟨i.1, j⟩) i.2

/-- The full output map is invertible, by applying the prefix scans group by group. -/
theorem groupedRows_bijective {V : Type*} (tailSize : V → ℕ) :
    Function.Bijective (groupedRows tailSize) := by
  let g (d : Bits (GroupPort tailSize)) (i : GroupPort tailSize) :=
    chainPrefixScan (fun j => d ⟨i.1, j⟩) i.2
  have hl : Function.LeftInverse g (groupedRows tailSize) := by
    intro x
    funext i
    exact congrFun (chainRows_inverses.1 (fun j => x ⟨i.1, j⟩)) i.2
  have hr : Function.RightInverse g (groupedRows tailSize) := by
    intro x
    funext i
    exact congrFun (chainRows_inverses.2 (fun j => x ⟨i.1, j⟩)) i.2
  exact ⟨hl.injective, hr.surjective⟩

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

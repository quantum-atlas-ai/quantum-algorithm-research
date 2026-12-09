module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.QueryProgress
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

The triangular input with block-diagonal sign data. The support and the
right-hand side are public. Only the sign bit of an addressed entry is queried.
-/

@[expose] public section

open Finset

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.SparseHardFamily

/-- A row or column of the unpadded triangular system is addressed by a
block number and a slot in that block. -/
abbrev Index (blocks m : ℕ) := Fin blocks × Fin m

/-- The complete fixed-weight product, including the possible bad-spectrum inputs. -/
abbrev Input (blocks m low high : ℕ) :=
  Index blocks m → {s : Finset (Fin m) // s.card = low ∨ s.card = high}

/-- The sign table addressed by the binary input oracle. -/
def signBit {blocks m low high : ℕ} (x : Input blocks m low high)
    (address : Index blocks m × Fin m) : Bool :=
  decide (address.2 ∈ (x address.1).val)

/-- The tag of a value in the input-independent set of four matrix values. -/
def valueTag {blocks m low high : ℕ} (x : Input blocks m low high)
    (i j : Index blocks m ⊕ Index blocks m) : BitVec 2 :=
  match i, j with
  | .inl r, .inr c => if r.1 = c.1 then
      if signBit x (r, c.2) then 2 else 3
    else 0
  | .inl r, .inl c => if r = c then 1 else 0
  | .inr r, .inr c => if r = c then 1 else 0
  | .inr _, .inl _ => 0

/-- Numeric interpretation of the four exact tags. The parameters are public. -/
noncomputable def decode (a gamma : ℝ) (m : ℕ) (tag : BitVec 2) : ℝ :=
  if tag = 1 then a else if tag = 2 then a * gamma / Real.sqrt m
  else if tag = 3 then -(a * gamma / Real.sqrt m) else 0

/-- The rectangular sign block, with zero entries off the chosen diagonal blocks. -/
noncomputable def signBlock {blocks m low high : ℕ}
    (x : Input blocks m low high) (gamma : ℝ) (r c : Index blocks m) : ℝ :=
  if r.1 = c.1 then
    (if signBit x (r, c.2) then gamma else -gamma) / Real.sqrt m
  else 0

/-- Reading the tagged point table gives the specified numerical off-diagonal block. -/
theorem decode_offDiagonal {blocks m low high : ℕ} (x : Input blocks m low high)
    (a gamma : ℝ) (r c : Index blocks m) :
    decode a gamma m (valueTag x (.inl r) (.inr c)) = a * signBlock x gamma r c := by
  by_cases hc : r.1 = c.1
  · cases hb : signBit x (r, c.2) <;>
      norm_num [decode, valueTag, signBlock, hb, hc] <;> ring
  · norm_num [decode, valueTag, signBlock, hc]

/-- The tagged point table of a top row is supported on its diagonal and the
public bottom columns specified by its block. -/
theorem top_support {blocks m low high : ℕ} (x : Input blocks m low high)
    (r : Index blocks m) :
    (univ.filter fun c : Index blocks m ⊕ Index blocks m => valueTag x (.inl r) c ≠ 0).card = m + 1 := by
  have h : (univ.filter fun c : Index blocks m ⊕ Index blocks m =>
      valueTag x (.inl r) c ≠ 0) =
      insert (Sum.inl r) (univ.image (fun j : Fin m => Sum.inr (r.1, j))) := by
    ext c
    cases c with
    | inl c =>
      by_cases hc : r = c
      · subst c
        simp [valueTag]
      · simp [valueTag, hc, Ne.symm hc]
    | inr c =>
      rcases c with ⟨b, j⟩
      by_cases hb : r.1 = b
      · subst b
        cases hs : signBit x (r, j) <;> simp [valueTag, hs]
      · simp [valueTag, hb]
  rw [h, card_insert_of_notMem (by simp), card_image_of_injective]
  · simp
  · intro j k he
    exact congrArg Prod.snd (Sum.inr.inj he)

/-- The classical coefficient actually returned by the binary oracle, before
uncomputing it. The two accesses both point to the same addressed bit. -/
inductive ValueOp where
  | readBit
  | xorTag
  deriving DecidableEq

/-- Compute, use, and uncompute the queried sign bit. -/
def valueWord : List ValueOp := [.readBit, .xorTag, .readBit]

/-- A reversible execution over the work bit and the target value register. -/
def runValue (bit : Bool) (word : List ValueOp) (work : Bool) (target : BitVec 2) : Bool × BitVec 2 :=
  word.foldl (fun st op => match op with
    | .readBit => (Bool.xor st.1 bit, st.2)
    | .xorTag => (st.1, st.2 ^^^ (if st.1 then 2 else 3))) (work, target)

/-- Query cost and scratch cleanup of the active-entry value oracle follow
from the same executed word. -/
theorem valueWord_simulates {blocks m low high : ℕ} (x : Input blocks m low high)
    (r c : Index blocks m) (hc : r.1 = c.1) (target : BitVec 2) :
    runValue (signBit x (r, c.2)) valueWord false target =
      (false, target ^^^ valueTag x (.inl r) (.inr c)) ∧
    (valueWord.filter (· == .readBit)).length = 2 := by
  cases hb : signBit x (r, c.2) <;> simp [valueTag, valueWord, runValue, hc, hb]

/-- Uniform right-hand side on the bottom block. -/
noncomputable def bottomRhs (blocks m : ℕ) (_ : Index blocks m) : ℝ :=
  (Real.sqrt (blocks * m : ℕ))⁻¹

private theorem block_sum {blocks m low high : ℕ} (x : Input blocks m low high)
    (gamma u : ℝ) (r : Index blocks m) :
    blockMul (signBlock x gamma) (fun _ => u) r =
      (2 * ((x r).val.card : ℝ) - m) * (gamma / Real.sqrt m) * u := by
  unfold blockMul
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r.1]
  · let z := gamma / Real.sqrt m * u
    have h : (∑ j : Fin m, (if signBit x (r, j) = true then gamma else -gamma) /
        Real.sqrt m * u) = ∑ j : Fin m, (if j ∈ (x r).val then z else -z) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ (x r).val <;> simp [signBit, hj, z, neg_div]
    simp only [signBlock, ↓reduceIte]
    rw [h]
    have he (j : Fin m) : (if j ∈ (x r).val then z else -z) =
        (if j ∈ (x r).val then 2 * z else 0) - z := by
      split <;> ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
    dsimp [z]
    ring
  · intro b hb
    simp [signBlock, Ne.symm hb]

/-- The hard input has the explicit solution, and its top rows charge the
signed deviation of their prescribed weights from half the block size. -/
theorem hard_solution {blocks m low high : ℕ} (x : Input blocks m low high)
    (a gamma : ℝ) (ha : a ≠ 0) :
    let E := signBlock x gamma
    let u := bottomRhs blocks m
    let y := triangularSolution a E u
    triangularAction a E y = (fun _ => 0, u) ∧
      ∀ r, y.1 r =
        -(2 * ((x r).val.card : ℝ) - m) * (gamma / Real.sqrt m) *
          ((Real.sqrt (blocks * m : ℕ))⁻¹ / a) := by
  refine ⟨triangular_solution a ha _ _, fun r => ?_⟩
  change -blockMul (signBlock x gamma) (fun _ => (Real.sqrt (blocks * m : ℕ))⁻¹ / a) r = _
  rw [block_sum]
  ring


/-- High-weight positive-sign rows have a negative top solution coordinate. -/
def highLabel {blocks m low high : ℕ} (x : Input blocks m low high) (r : Index blocks m) : Bool :=
  decide (countElements (x r).val = high)

/-- The absolute value of the hard solution's top coordinate. -/
noncomputable def signal (blocks m low high : ℕ) (a gamma : ℝ) : ℝ :=
  ((high - low : ℕ) : ℝ) * (gamma / Real.sqrt m) * ((Real.sqrt (blocks * m : ℕ))⁻¹ / a)

/-- The exact triangular solution carries the slice label in its top sign. -/
theorem solution_label {blocks m low high : ℕ} (x : Input blocks m low high)
    (a gamma : ℝ) (ha : a ≠ 0) (hl : low < high) (hs : high + low = m) (r : Index blocks m) :
    (triangularSolution a (signBlock x gamma) (bottomRhs blocks m)).1 r =
      if highLabel x r then -signal blocks m low high a gamma else signal blocks m low high a gamma := by
  have hz : (m : ℝ) = high + low := by exact_mod_cast hs.symm
  rw [(hard_solution x a gamma ha).2]
  unfold highLabel signal
  rw [Nat.cast_sub hl.le, hz]
  rcases (x r).property with h | h
  · simp [h, hl.ne]
    ring_nf
    simp
  · simp [h]
    ring

/-- The number of erroneous top-row signs costs disjoint squared-coordinate
error on the solution of the actual block family. -/
theorem hard_sign_error {blocks m low high : ℕ} (x : Input blocks m low high)
    (a gamma : ℝ) (ha : 0 < a) (hg : 0 ≤ gamma) (hl : low < high) (hs : high + low = m)
    (estimate : Index blocks m → ℝ) :
    let s := signal blocks m low high a gamma
    let y := (triangularSolution a (signBlock x gamma) (bottomRhs blocks m)).1
    let bad := univ.filter (fun r => decide (estimate r < 0) ≠ highLabel x r)
    (bad.card : ℝ) * s ^ 2 ≤ ∑ r, (estimate r - y r) ^ 2 := by
  dsimp only
  apply sign_error_budget _ (by unfold signal; positivity)
  · intro r
    rw [solution_label x a gamma ha.ne' hl hs]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro r hr
    have hs0 : 0 ≤ signal blocks m low high a gamma := by unfold signal; positivity
    have he := (Finset.mem_filter.mp hr).2
    rw [solution_label x a gamma ha.ne' hl hs]
    cases h : highLabel x r
    · have hn : estimate r < 0 := by simpa [h] using he
      simp only [Bool.false_eq_true, ite_false]
      exact mul_nonpos_of_nonneg_of_nonpos hs0 hn.le
    · have hn : 0 ≤ estimate r := by simpa [h] using he
      simp only [ite_true]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) hn

end ExplicitQLS.SparseHardFamily

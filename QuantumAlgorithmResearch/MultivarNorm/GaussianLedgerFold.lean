module

public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecJoin
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedIndices
/-! # Paid reduction of one field of saved Runs

Each node encodes its current field once, adds the actual saved suffix word,
and decodes the output into the returned scalar. Costs are selected source
tariffs; list traversal and the observer's own arithmetic remain separate.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerFold
open GaussianTraversal

structure Result (w : ℕ) where
  observed : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Summed
  bits : List Bool
  length_le : bits.length ≤ w
  bitValue_eq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue bits = observed.value
  bitWork : ℕ
  bitCells : ℕ
  codecWork : ℕ
  codecCells : ℕ

def Result.work {w : ℕ} (out : Result w) : ℕ := out.bitWork+out.codecWork
def Result.cells {w : ℕ} (out : Result w) : ℕ := out.bitCells+out.codecCells

def zero (w : ℕ) : Result w :=
  ⟨⟨0,1,0⟩,[],Nat.zero_le _,rfl,0,0,0,0⟩

def prepend (C x : ℕ) (tail : Result C.size)
    (h : x+tail.observed.value ≤ C) : Result C.size :=
  let encoded := BinomialStructural.encode x
  have hl : encoded.value.length ≤ C.size := by
    rw [(BinomialStructural.encode_spec x).1,Nat.size_eq_bits_len]
    exact Nat.size_le_size (by omega)
  let added := LedgerBitAddition.addTrim C.size encoded.value tail.bits
  have ha := LedgerBitAddition.addTrim_cap C encoded.value tail.bits hl tail.length_le
    (by rw [(BinomialStructural.encode_spec x).1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,tail.bitValue_eq]
        exact h)
  let decoded := BinomialStructural.decode added.value
  ⟨⟨decoded.value,tail.observed.checks+1,tail.observed.reads+1⟩,
    added.value,le_of_eq ha.2.1,(BinomialStructural.decode_spec _).1.symm,
    tail.bitWork+added.work,tail.bitCells+added.cells,
    tail.codecWork+(encoded.work+decoded.work),
    tail.codecCells+(encoded.cells+decoded.cells)⟩

theorem prepend_spec (C x : ℕ) (tail : Result C.size)
    (h : x+tail.observed.value ≤ C) (ht : tail.cells ≤ tail.work) :
    let out := prepend C x tail h
    out.observed = ⟨x+tail.observed.value,tail.observed.checks+1,tail.observed.reads+1⟩ ∧
    out.bits.length = C.size ∧ out.cells ≤ out.work ∧
    out.work ≤ tail.work+40*(C.size+1)^2 ∧
    out.codecWork ≤ tail.codecWork+20*(C.size+1)^2 := by
  have he := BinomialStructural.encode_spec x
  have hx : x ≤ C := by omega
  have hl : (BinomialStructural.encode x).value.length ≤ C.size := by
    rw [he.1,Nat.size_eq_bits_len]; exact Nat.size_le_size hx
  have ha := LedgerBitAddition.addTrim_cap C (BinomialStructural.encode x).value
    tail.bits hl tail.length_le
    (by rw [he.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,tail.bitValue_eq]; exact h)
  have hd := BinomialStructural.decode_spec
    (LedgerBitAddition.addTrim C.size (BinomialStructural.encode x).value tail.bits).value
  rw [ha.2.1] at hd
  have hp : (x.size+1)^2 ≤ (C.size+1)^2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size hx) 1) 2
  refine ⟨?_,ha.2.1,?_,?_,?_⟩
  · dsimp only [prepend]
    rw [hd.1,ha.1,he.1,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,tail.bitValue_eq]
  · dsimp only [prepend,Result.work,Result.cells] at ht ⊢
    omega
  · dsimp only [prepend,Result.work]
    nlinarith [he.2.2.2,ha.2.2.2,hd.2.2]
  · dsimp only [prepend]
    nlinarith [he.2.2.2,hd.2.2]

def Invariant (C n : ℕ) (reference : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Summed) (out : Result C.size) : Prop :=
  out.observed = reference ∧ out.bits.length = (if n=0 then 0 else C.size) ∧
    out.cells ≤ out.work ∧ out.work ≤ 40*n*(C.size+1)^2 ∧
    out.codecWork ≤ 20*n*(C.size+1)^2

/-- Only saved Runs are consumed; total bounds constrain all actual suffixes. -/
def sumField {α : Type} (C : ℕ) (field : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α → ℕ) :
    (qs : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α)) → (qs.map field).sum ≤ C →
    {out : Result C.size // Invariant C qs.length (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField field qs) out}
  | [], _ => ⟨zero C.size,rfl,rfl,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  | q::qs, h =>
    have hs : field q+(qs.map field).sum ≤ C := by simpa only [List.map_cons,List.sum_cons] using h
    let tail := sumField C field qs (by omega)
    have hv : tail.val.observed.value = (qs.map field).sum :=
      (congrArg Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Summed.value tail.property.1).trans (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField_spec field qs).1
    have hb : field q+tail.val.observed.value ≤ C := by rw [hv]; exact hs
    let out := prepend C (field q) tail.val hb
    have ho := prepend_spec C (field q) tail.val hb tail.property.2.2.1
    ⟨out,by
      refine ⟨?_,?_,ho.2.2.1,?_,?_⟩
      · rw [ho.1,tail.property.1]; rfl
      · simpa only [List.length_cons,Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false] using ho.2.1
      · calc
          out.work ≤ tail.val.work+40*(C.size+1)^2 := ho.2.2.2.1
          _ ≤ 40*qs.length*(C.size+1)^2+40*(C.size+1)^2 :=
            Nat.add_le_add_right tail.property.2.2.2.1 _
          _ = 40*(q::qs).length*(C.size+1)^2 := by simp only [List.length_cons]; ring
      · calc
          out.codecWork ≤ tail.val.codecWork+20*(C.size+1)^2 := ho.2.2.2.2
          _ ≤ 20*qs.length*(C.size+1)^2+20*(C.size+1)^2 :=
            Nat.add_le_add_right tail.property.2.2.2.2 _
          _ = 20*(q::qs).length*(C.size+1)^2 := by simp only [List.length_cons]; ring⟩

theorem sumField_spec {α : Type} (C : ℕ) (field : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α → ℕ)
    (qs : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α)) (h : (qs.map field).sum ≤ C) :
    Invariant C qs.length (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField field qs) (sumField C field qs h).val :=
  (sumField C field qs h).property

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerFold

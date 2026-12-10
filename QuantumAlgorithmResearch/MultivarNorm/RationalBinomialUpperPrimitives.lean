module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperWidths
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceRational
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketAssembly
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Uniform certificates for the already verified, actually executed interfaces -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

private theorem binary_budget {α β : Type} [Width α] [Width β] (op : α → α → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run β) (C : ℕ)
    (ho : ∀ a b, width (op a b).value ≤ width a+width b+1)
    (hc : ∀ a b, (op a b).cells ≤ (op a b).work)
    (hw : ∀ a b, (op a b).work ≤ C*(max (width a) (width b)+1)^4) :
    SourceBudget (fun p : α × α => op p.1 p.2) := by
  refine ⟨⟨1,?_⟩,fun p => hc p.1 p.2,C,?_⟩
  · intro p
    change width (op p.1 p.2).value ≤ 1*(width p.1+width p.2+1)
    simpa only [one_mul] using ho p.1 p.2
  · intro p
    exact (hw p.1 p.2).trans (by gcongr; change max (width p.1) (width p.2) ≤ width p.1+width p.2; omega)

 theorem ratMul_budget : SourceBudget (fun p : ℚ × ℚ => ratMul p.1 p.2) := by
  apply binary_budget _ 2000000000
  · intro a b; change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (ratMul a b).value).size ≤ _
    rw [ratMul_value,BinomialErased.ratMul_eq]
    have h := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits a b).2.1
    change _ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1; omega
  · intro a b; exact (ratMul_bound a b).1
  · intro a b; exact (ratMul_bound a b).2.trans (by dsimp only [Width.width]; omega)

 theorem ratDiv_budget : SourceBudget (fun p : ℚ × ℚ => ratDiv p.1 p.2) := by
  apply binary_budget _ 2000000000
  · intro a b; change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (ratDiv a b).value).size ≤ _
    rw [ratDiv_value,BinomialErased.ratDiv_eq]
    have h := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits a b).2.1
    change _ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1; omega
  · intro a b; exact (ratDiv_bound a b).1
  · intro a b; exact (ratDiv_bound a b).2.trans (by dsimp only [Width.width]; omega)

 theorem ratAdd_budget : SourceBudget (fun p : ℚ × ℚ => ratAdd p.1 p.2) := by
  apply binary_budget _ 2000000000
  · intro a b; change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (ratAdd a b).value).size ≤ _
    rw [ratAdd_value,BinomialErased.ratAdd_eq]
    have h := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits a b).2.1
    change _ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1; omega
  · intro a b; exact (ratAdd_bound a b).1
  · intro a b; exact (ratAdd_bound a b).2.trans (by dsimp only [Width.width]; omega)

 theorem ratSub_budget : SourceBudget (fun p : ℚ × ℚ => ratSub p.1 p.2) := by
  apply binary_budget _ 2000000000
  · intro a b; change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (ratSub a b).value).size ≤ _
    rw [ratSub_value,BinomialErased.ratSub_eq]
    have h := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits a b).2.1
    change _ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1; omega
  · intro a b; exact (ratSub_bound a b).1
  · intro a b; exact (ratSub_bound a b).2

private theorem cube_le_fourth (n : ℕ) : (n+1)^3 ≤ (n+1)^4 :=
  Nat.pow_le_pow_right (by omega) (by decide)

 theorem intMul_budget : SourceBudget (fun p : ℤ × ℤ => intMul p.1 p.2) := by
  apply binary_budget _ 10000
  · intro a b; change (intMul a b).value.natAbs.size ≤ _
    rw [intMul_value,BinomialErased.intMul_eq]
    have h := (binomial_int_mul_bits a b).2.1
    change _ ≤ a.natAbs.size+b.natAbs.size+1; omega
  · intro a b; exact (intMul_bound a b).1
  · intro a b; exact (intMul_bound a b).2.trans ((Nat.mul_le_mul_left _ (cube_le_fourth _)).trans (by dsimp only [Width.width]; omega))

 theorem intAdd_budget : SourceBudget (fun p : ℤ × ℤ => intAdd p.1 p.2) := by
  apply binary_budget _ 10000
  · intro a b; change (intAdd a b).value.natAbs.size ≤ _
    rw [intAdd_value,BinomialErased.intAdd_eq]
    have h := (binomial_int_add_bits a b).2.1
    change _ ≤ a.natAbs.size+b.natAbs.size+1; omega
  · intro a b; exact (intAdd_bound a b).1
  · intro a b; exact (intAdd_bound a b).2.trans ((Nat.mul_le_mul_left _ (cube_le_fourth _)).trans (by dsimp only [Width.width]; omega))

 theorem intSub_budget : SourceBudget (fun p : ℤ × ℤ => intSub p.1 p.2) := by
  apply binary_budget _ 10000
  · intro a b; change (intSub a b).value.natAbs.size ≤ _
    rw [intSub_value,BinomialErased.intSub_eq]
    have h := (binomial_int_sub_bits a b).2.1
    change _ ≤ a.natAbs.size+b.natAbs.size+1; omega
  · intro a b; exact (intSub_bound a b).1
  · intro a b; exact (intSub_bound a b).2.trans (Nat.mul_le_mul_left _ (cube_le_fourth _))

 theorem root_budget : SourceBudget root := by
  refine ⟨⟨1,?_⟩,fun n => (root_spec n).2.1,2000000,fun n => (root_spec n).2.2⟩
  intro n; change (root n).value.size ≤ 1*(n.size+1)
  rw [(root_complete n).1]
  have h := Nat.size_le_size (Nat.sqrt_le_self n); omega

 theorem floor_budget : SourceBudget floor := by
  refine ⟨⟨1,?_⟩,fun q => (floor_bound q).1,2000,?_⟩
  · intro q; change (floor q).value.size ≤ 1*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)
    rw [floor_value,BinomialErased.floor_eq]
    have h := (binomial_rat_floor_divided q).2.1
    have hq := (rational_widths q).1; omega
  · intro q; exact (floor_bound q).2.trans (Nat.mul_le_mul_left _ (cube_le_fourth _))

 theorem grid_budget : SourceBudget grid := by
  refine ⟨⟨4,?_⟩,fun q => (grid_bound q).1,10000,?_⟩
  · intro q
    have hc := (ceil_bound q).1
    change (grid q).value.size ≤ 4*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)
    simp only [grid,decode_value,length_value]
    have h := bitValue_width (add (max (ceil q).value.length 1) (ceil q).value [true] false).value
    rw [add_length] at h
    omega
  · intro q; exact (grid_bound q).2.trans (Nat.mul_le_mul_left _ (cube_le_fourth _))

 theorem nonzero_budget : SourceBudget nonzero := by
  refine ⟨⟨1,by intro q; change 1 ≤ 1*(width q+1); omega⟩,?_,100,?_⟩
  · intro q
    have he := encode_spec q.num.natAbs
    have ha := any_bound (encode q.num.natAbs).value
    dsimp only [nonzero]; omega
  · intro q
    have he := encode_spec q.num.natAbs
    have ha := any_bound (encode q.num.natAbs).value
    rw [he.1,Nat.size_eq_bits_len] at ha
    have hq : q.num.natAbs.size ≤ width q := (rational_widths q).1
    have hp : (width q+1)^2 ≤ (width q+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hg : (encode q.num.natAbs).work ≤ 10*(width q+1)^2 := he.2.2.2.trans (by gcongr)
    have hl : width q+1 ≤ (width q+1)^2 := by nlinarith
    simp only [nonzero,encode_value]
    change _ ≤ 100*(width q+1)^4
    nlinarith

 theorem budget_binary_apply {α β γ : Type} [Width α] [Width β] [Width γ]
    {op : β → β → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run γ} (ho : SourceBudget (fun p : β × β => op p.1 p.2))
    {f g : α → β} (hf : LinearSize f) (hg : LinearSize g) :
    SourceBudget (fun x => op (f x) (g x)) :=
  budget_comp (f := fun p : β × β => op p.1 p.2) (g := fun x => (f x,g x)) ho (linear_pair hf hg)

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

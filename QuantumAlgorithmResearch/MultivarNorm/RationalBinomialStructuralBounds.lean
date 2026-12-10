module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralSemantics
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Width-sensitive source work and cumulative allocation bounds -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

theorem size_le (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; nlinarith

theorem length_bound (xs : List Bool) : (length xs).cells = 0 ∧
    (length xs).work ≤ 3*(xs.length+1)^2 := by
  induction xs with
  | nil => norm_num [length]
  | cons x xs ih =>
    simp only [length,List.length_cons,length_value]
    constructor
    · exact ih.1
    · have h := size_le xs.length; nlinarith [ih.2]

theorem take_bound (k : ℕ) (xs : List Bool) :
    (take k xs).cells ≤ (take k xs).work ∧ (take k xs).work ≤ 5*(k+1)^2 := by
  induction k generalizing xs with
  | zero => norm_num [take]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [take]
      refine ⟨by omega,?_⟩
      have hp : 0 < (k+1+1)^2 := by positivity
      omega
    | cons x xs =>
      have h := ih xs; have hs := size_le (k+1)
      simp only [take]; constructor <;> nlinarith [h.1,h.2]

theorem replicate_bound (k : ℕ) (b : Bool) :
    (replicate k b).cells = k ∧ (replicate k b).cells ≤ (replicate k b).work ∧
    (replicate k b).work ≤ 5*(k+1)^2 := by
  induction k with
  | zero => norm_num [replicate]
  | succ k ih =>
    have h := size_le (k+1)
    simp only [replicate]
    exact ⟨by omega,by omega,by nlinarith [ih.2.2]⟩

theorem append_bound (xs ys : List Bool) : (append xs ys).cells = xs.length ∧
    (append xs ys).work = 2*xs.length+1 := by
  induction xs with
  | nil => simp [append]
  | cons x xs ih => simp only [append,List.length_cons]; constructor <;> omega

theorem add_bound (k : ℕ) (xs ys : List Bool) (c : Bool) :
    (add k xs ys c).cells = k+1 ∧ (add k xs ys c).cells ≤ (add k xs ys c).work ∧
    (add k xs ys c).work ≤ 15*(k+1)^2 := by
  induction k generalizing xs ys c with
  | zero => norm_num [add]
  | succ k ih =>
    have h := ih xs.tail ys.tail (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialFullAdder (xs.headD false) (ys.headD false) c).2
    have hs := size_le (k+1)
    simp only [add]
    exact ⟨by omega,by omega,by nlinarith [h.2.2]⟩

theorem mask_bound (b : Bool) (xs : List Bool) : (mask b xs).cells = xs.length ∧
    (mask b xs).work = 4*xs.length+1 := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih => simp only [mask,List.length_cons]; constructor <;> omega

theorem compare_bound (k : ℕ) (xs ys : List Bool) (c : Bool) :
    (compare k xs ys c).cells = 0 ∧ (compare k xs ys c).work ≤ 15*(k+1)^2 := by
  induction k generalizing xs ys c with
  | zero => norm_num [compare]
  | succ k ih =>
    have h := ih xs.tail ys.tail (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialCompareCarry (xs.headD false) (ys.headD false) c)
    have hs := size_le (k+1)
    simp only [compare]
    exact ⟨h.1,by nlinarith [h.2]⟩

theorem subtract_bound (k : ℕ) (xs ys : List Bool) (c : Bool) :
    (subtract k xs ys c).cells = k ∧ (subtract k xs ys c).cells ≤ (subtract k xs ys c).work ∧
    (subtract k xs ys c).work ≤ 17*(k+1)^2 := by
  induction k generalizing xs ys c with
  | zero => norm_num [subtract]
  | succ k ih =>
    have h := ih xs.tail ys.tail (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialFullAdder (xs.headD false) (!(ys.headD false)) c).2
    have hs := size_le (k+1)
    simp only [subtract]
    exact ⟨by omega,by omega,by nlinarith [h.2.2]⟩

theorem any_bound (xs : List Bool) : (any xs).cells = 0 ∧ (any xs).work = 3*xs.length+1 := by
  induction xs with
  | nil => simp [any]
  | cons x xs ih => simp only [any,List.length_cons]; constructor <;> omega

theorem maxWork_bound (a b : ℕ) : maxWork a b ≤ 1+a+b := by
  have ha := size_le a; have hb := size_le b
  unfold maxWork; omega

theorem widthWork_bound (a b : ℕ) : widthWork a b ≤ 3+5*a+2*b := by
  have h1 := size_le a; have h2 := size_le (2*a)
  have h3 := size_le b; have h4 := size_le (2*a+b)
  unfold widthWork; omega

/-- Even invalid padded inputs retain the expected allocation-sized output lengths. -/
theorem add_length (k : ℕ) (xs ys : List Bool) (c : Bool) : (add k xs ys c).value.length = k+1 := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [add,List.length_cons,ih]

theorem subtract_length (k : ℕ) (xs ys : List Bool) (c : Bool) :
    (subtract k xs ys c).value.1.length = k := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [subtract,List.length_cons,ih]

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

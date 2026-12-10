module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
/-! # Register simulation for the strict list-source interpretation -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

@[simp] theorem length_value (xs : List Bool) : (length xs).value = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [length,List.length_cons,ih]

@[simp] theorem take_value (k : ℕ) (xs : List Bool) : (take k xs).value = xs.take k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => cases xs <;> simp only [take,List.take_succ_cons,List.take_nil,ih]

@[simp] theorem replicate_value (k : ℕ) (b : Bool) : (replicate k b).value = List.replicate k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [replicate,List.replicate_succ,ih]

@[simp] theorem append_value (xs ys : List Bool) : (append xs ys).value = xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [append,List.cons_append,ih]

@[simp] theorem add_value (k : ℕ) (xs ys : List Bool) (c : Bool) :
    (add k xs ys c).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add k xs ys c := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [add,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add,ih]

@[simp] theorem mask_value (b : Bool) (xs : List Bool) : (mask b xs).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mask b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mask,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mask,ih]

@[simp] theorem compare_value (k : ℕ) (xs ys : List Bool) (c : Bool) :
    (compare k xs ys c).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare k xs ys c := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [compare,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare,ih]

@[simp] theorem subtract_value (k : ℕ) (xs ys : List Bool) (c : Bool) :
    (subtract k xs ys c).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract k xs ys c := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [subtract,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract,ih]

@[simp] theorem any_value (xs : List Bool) : (any xs).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [any,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any,ih]

@[simp] theorem mul_value (xs ys : List Bool) : (mul xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mul,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul,length_value,add_value,mask_value,ih]

@[simp] theorem divmod_value (xs ys : List Bool) :
    (divmod xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod xs ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [divmod,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod,length_value,compare_value,subtract_value,ih]
    split <;> rfl

@[simp] theorem gcdRun_value (w k : ℕ) (xs ys : List Bool) :
    (gcdRun w k xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun w k xs ys := by
  induction k generalizing xs ys with
  | zero => rfl
  | succ k ih =>
    simp only [gcdRun,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun,any_value,divmod_value,take_value]
    split
    · split <;> simp only [ih]
    · rfl

@[simp] theorem gcd_value (xs ys : List Bool) : (gcd xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcd xs ys := by
  simp only [gcd,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcd,length_value,gcdRun_value]

@[simp] theorem rootRun_value (ns : List Bool) (k : ℕ) (a p : List Bool) :
    (rootRun ns k a p).value = BinomialErased.rootRun ns k a p := by
  induction k generalizing a p with
  | zero => rfl
  | succ k ih =>
    simp only [rootRun,BinomialErased.rootRun,length_value,add_value,mul_value,compare_value,ih]

@[simp] theorem rootBits_value (ns : List Bool) :
    (rootBits ns).value = BinomialErased.rootRun ns ns.length [] (List.replicate ns.length false++[true]) := by
  simp only [rootBits,length_value,replicate_value,append_value,rootRun_value]

/-- Encoding and decoding remain external boundaries, explicitly visible in this theorem. -/
theorem rootBits_decode (n : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (rootBits n.bits).value = BinomialErased.root n := by
  rw [rootBits_value]
  rfl

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

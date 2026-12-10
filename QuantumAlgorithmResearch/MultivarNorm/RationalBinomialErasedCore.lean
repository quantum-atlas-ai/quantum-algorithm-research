module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasedData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
/-! # Exact erasure of all recursive arithmetic-kernel instrumentation -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialErased

theorem add_eq (k : ℕ) (xs ys : List Bool) (c : Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add k xs ys c = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd k xs ys c).1 := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd,ih]

theorem mask_eq (b : Bool) (xs : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mask b xs = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMask b xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mask,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMask,ih]

theorem mul_eq (xs ys : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul xs ys = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul,ih,mask_eq,add_eq]

theorem compare_eq (k : ℕ) (xs ys : List Bool) (c : Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare k xs ys c = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare k xs ys c).1 := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare,ih]

theorem subtract_eq (k : ℕ) (xs ys : List Bool) (c : Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract k xs ys c = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitSubtract k xs ys c).1 := by
  induction k generalizing xs ys c with
  | zero => rfl
  | succ k ih => simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitSubtract,ih]

theorem any_eq (xs : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any xs = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny,ih]

theorem divmod_eq (xs ys : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod xs ys =
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod xs ys).quotient,(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod xs ys).remainder) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod,ih,compare_eq,subtract_eq]
    split <;> rfl

theorem gcdRun_eq (w k : ℕ) (xs ys : List Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun w k xs ys = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialGcdRun w k xs ys).bits := by
  induction k generalizing xs ys with
  | zero => rfl
  | succ k ih =>
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialGcdRun,any_eq,divmod_eq]
    split
    · split <;> simp only [ih]
    · rfl

theorem gcd_eq (xs ys : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcd xs ys = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd xs ys).bits :=
  gcdRun_eq _ _ _ _

theorem reduce_eq (a d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction a d).1 := by
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction,gcd_eq,divmod_eq]

theorem rootRun_eq (ns : List Bool) (k : ℕ) (a p : List Bool) :
    rootRun ns k a p = (binomialRegisterRun ns k a p).1.1 := by
  induction k generalizing a p with
  | zero => rfl
  | succ k ih =>
    simp only [rootRun,binomialRegisterRun,add_eq,mul_eq,compare_eq,ih]

theorem root_eq (n : ℕ) : root n = (binomialRegisterRoot n).1.1 := by
  simp only [root,binomialRegisterRoot,binomialRegisterSqrt,rootRun_eq]

end QuantumAlgorithmResearch.MultivarNorm.BinomialErased

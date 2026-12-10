module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasedCore
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketArithmeticData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Reduction
/-! # Value-only rational and integer interfaces

Proof fields certify the actual erased integers; counted computations occur only
in proofs, never to supply an executable value or to normalize a value again.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialErased

def reduced (a d : ℕ) (hd : 0 < d) : ℚ :=
  let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d
  ⟨(r.1 : ℤ),r.2,
    by change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d).2 ≠ 0; rw [reduce_eq]; exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd).2.2.1.ne',
    by change ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d).1 : ℤ).natAbs.Coprime (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d).2
       rw [reduce_eq]; simpa only [Int.natAbs_natCast] using (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd).2.1⟩

theorem reduced_eq (a d : ℕ) (hd : 0 < d) : reduced a d hd = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReducedRat a d hd).1 := by
  simp only [reduced,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReducedRat,reduce_eq]

def signed (a : ℤ) (d : ℕ) : ℚ :=
  if hd : d = 0 then 0 else
    let q := reduced a.natAbs d (Nat.pos_of_ne_zero hd)
    if a < 0 then -q else q

theorem signed_eq (a : ℤ) (d : ℕ) : signed a d = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat a d).1 := by
  simp only [signed,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat,reduced_eq]
  split <;> rfl

def signedAdd (s t : Bool) (xs ys : List Bool) : ℤ :=
  let k := max xs.length ys.length
  if Bool.xor s t then
    if Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare k xs ys true then Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude t (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract k ys xs true).1)
    else Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract k xs ys true).1)
  else Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add k xs ys false))

theorem signedAdd_eq (s t : Bool) (xs ys : List Bool) :
    signedAdd s t xs ys = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits s t xs ys).1 := by
  simp only [signedAdd,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits,compare_eq,subtract_eq,add_eq]
  split
  · split <;> rfl
  · rfl

def ratMul (a b : ℚ) : ℚ :=
  let n := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.num.natAbs.bits b.num.natAbs.bits
  let d := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.den.bits b.den.bits
  let s := Bool.xor (decide (a.num < 0)) (decide (b.num < 0))
  signed (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue n)) (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue d)

def ratDiv (a b : ℚ) : ℚ :=
  let n := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.num.natAbs.bits b.den.bits
  let d := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.den.bits b.num.natAbs.bits
  let s := Bool.xor (decide (a.num < 0)) (decide (b.num < 0))
  signed (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue n)) (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue d)

def ratAdd (a b : ℚ) : ℚ :=
  let x := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.num.natAbs.bits b.den.bits
  let y := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul b.num.natAbs.bits a.den.bits
  let d := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.den.bits b.den.bits
  signed (signedAdd (decide (a.num < 0)) (decide (b.num < 0)) x y) (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue d)

def ratSub (a b : ℚ) : ℚ := ratAdd a (-b)

theorem ratMul_eq (a b : ℚ) : ratMul a b = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits a b).1 := by
  simp only [ratMul,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits,mul_eq,signed_eq]

theorem ratDiv_eq (a b : ℚ) : ratDiv a b = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits a b).1 := by
  simp only [ratDiv,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits,mul_eq,signed_eq]

theorem ratAdd_eq (a b : ℚ) : ratAdd a b = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits a b).1 := by
  simp only [ratAdd,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits,mul_eq,signed_eq,signedAdd_eq]

theorem ratSub_eq (a b : ℚ) : ratSub a b = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits a b).1 := ratAdd_eq _ _

def intMul (a b : ℤ) : ℤ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude (Bool.xor (decide (a < 0)) (decide (b < 0)))
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.natAbs.bits b.natAbs.bits))
def intAdd (a b : ℤ) : ℤ := signedAdd (decide (a < 0)) (decide (b < 0)) a.natAbs.bits b.natAbs.bits
def intSub (a b : ℤ) : ℤ := intAdd a (-b)

theorem intMul_eq (a b : ℤ) : intMul a b = (binomialIntMulBits a b).1 := by
  simp only [intMul,binomialIntMulBits,mul_eq]
theorem intAdd_eq (a b : ℤ) : intAdd a b = (binomialIntAddBits a b).1 := signedAdd_eq _ _ _ _
theorem intSub_eq (a b : ℤ) : intSub a b = (binomialIntSubBits a b).1 := intAdd_eq _ _

def floor (q : ℚ) : ℕ :=
  if q.num < 0 then 0 else Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod q.den.bits q.num.natAbs.bits).1

def ceil (q : ℚ) : List Bool :=
  if q.num ≤ 0 then [] else
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod q.den.bits q.num.natAbs.bits
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add (max r.1.length 1) r.1 [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any r.2] false

def grid (q : ℚ) : ℕ := let c := ceil q; Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add (max c.length 1) c [true] false)

theorem floor_eq (q : ℚ) : floor q = (binomialRatFloorDivided q).1 := by
  simp only [floor,binomialRatFloorDivided,divmod_eq]
  split <;> rfl

theorem ceil_eq (q : ℚ) : ceil q = (binomialRatCeilBits q).1 := by
  simp only [ceil,binomialRatCeilBits,divmod_eq,any_eq,add_eq]
  split <;> rfl

theorem grid_eq (q : ℚ) : grid q = (binomialRatGridCeil q).1 := by
  simp only [grid,binomialRatGridCeil,ceil_eq,add_eq]

end QuantumAlgorithmResearch.MultivarNorm.BinomialErased

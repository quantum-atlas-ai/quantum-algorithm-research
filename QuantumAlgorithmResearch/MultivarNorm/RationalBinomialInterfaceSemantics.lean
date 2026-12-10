module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
/-! # Exact values of the complete source-level interfaces -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

@[simp] theorem attach_value (s : Bool) (xs : List Bool) :
    (attach s xs).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs) := by
  simp only [attach,decode_value]

@[simp] theorem signedAdd_value (s t : Bool) (xs ys : List Bool) :
    (signedAdd s t xs ys).value = BinomialErased.signedAdd s t xs ys := by
  simp only [signedAdd,BinomialErased.signedAdd,length_value,compare_value,add_value,attach_value]
  split
  · split <;> simp only [subtract_value]
  · rfl

@[simp] theorem mulBits_value (a b : ℕ) :
    (mulBits a b).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.bits b.bits := by
  simp only [mulBits,encode_value,mul_value]

@[simp] theorem natMul_value (a b : ℕ) :
    (natMul a b).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul a.bits b.bits) := by
  simp only [natMul,mulBits_value,decode_value]

@[simp] theorem intMul_value (a b : ℤ) : (intMul a b).value = BinomialErased.intMul a b := by
  simp only [intMul,BinomialErased.intMul,natMul_value]

@[simp] theorem intAdd_value (a b : ℤ) : (intAdd a b).value = BinomialErased.intAdd a b := by
  simp only [intAdd,BinomialErased.intAdd,encode_value,signedAdd_value]
@[simp] theorem intSub_value (a b : ℤ) : (intSub a b).value = BinomialErased.intSub a b := by
  simp only [intSub,BinomialErased.intSub,intAdd_value]

@[simp] theorem ratMul_value (a b : ℚ) : (ratMul a b).value = BinomialErased.ratMul a b := by
  simp only [ratMul,BinomialErased.ratMul,natMul_value,signed_value]
@[simp] theorem ratDiv_value (a b : ℚ) : (ratDiv a b).value = BinomialErased.ratDiv a b := by
  simp only [ratDiv,BinomialErased.ratDiv,natMul_value,signed_value]
@[simp] theorem ratAdd_value (a b : ℚ) : (ratAdd a b).value = BinomialErased.ratAdd a b := by
  simp only [ratAdd,BinomialErased.ratAdd,mulBits_value,natMul_value,signedAdd_value,signed_value]
@[simp] theorem ratSub_value (a b : ℚ) : (ratSub a b).value = BinomialErased.ratSub a b := by
  simp only [ratSub,BinomialErased.ratSub,ratAdd_value]

@[simp] theorem floor_value (q : ℚ) : (floor q).value = BinomialErased.floor q := by
  simp only [floor,BinomialErased.floor,encode_value,divmod_value,decode_value]
  split <;> rfl
@[simp] theorem ceil_value (q : ℚ) : (ceil q).value = BinomialErased.ceil q := by
  simp only [ceil,BinomialErased.ceil,encode_value,divmod_value,any_value,length_value,add_value]
  split <;> rfl
@[simp] theorem grid_value (q : ℚ) : (grid q).value = BinomialErased.grid q := by
  simp only [grid,BinomialErased.grid,ceil_value,length_value,add_value,decode_value]

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

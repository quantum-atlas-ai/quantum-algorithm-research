import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifference
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Saturating natural subtraction by the actual canonical integer-difference
machine followed by physical first-field projection and complete tail cleanup.
The first canonical integer numerator is exactly the natural difference. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSubtraction

def input (a b : ℕ) : Bits:=natBits a++natBits b
def differenceTail (a b : ℕ) : Bits:=
  natBits (-((a : ℤ)-b)).toNat++(natBits 1++natBits 0)

theorem encode_difference (a b : ℕ) :
    RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((a : ℤ)-b))=
      natBits (a-b)++differenceTail a b := by
  have hfirst:((a : ℤ)-b).toNat=a-b:=by omega
  simp only [RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.ofInt,
    differenceTail,hfirst,List.append_assoc]

theorem difference_length_bound (a b : ℕ) :
    1+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((a : ℤ)-b))).length≤
      100*(1+(input a b).length) := by
  have hm:=PaidCanonicalIntegerDifferenceModel.magnitude_length_bound a b
  have hw:a.bits.length+b.bits.length≤(input a b).length:=by
    simp only [input,List.length_append,natBits_length]
    omega
  rw [←PaidCanonicalIntegerDifference.format_eq,PaidCanonicalIntegerDifference.format_length]
  unfold PaidCanonicalIntegerDifferenceModel.height PaidCanonicalIntegerDifferenceModel.width at hm
  omega

/-- Both actual machines are chosen before every pair of original naturals.
No difference fields, sign, initialized bank or execution is supplied. -/
theorem raw_subtraction :
    ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
      ∀ a b : ℕ,Runs M (natBits a++natBits b) (natBits (a-b))
        (coef*(1+(natBits a++natBits b).length)^2)
        (coef*(1+(natBits a++natBits b).length)^2) := by
  obtain ⟨qD,CD,D,hCD,hD⟩:=PaidCanonicalIntegerDifference.raw_difference
  obtain ⟨qP,CP,P,hCP,hP⟩:=PaidNaturalPrefix.raw_prefix
  let C:=CD+10000*CP+1
  refine ⟨(qD+1)+qP,C,@composeMachine qD qP D P,by dsimp [C];omega,?_⟩
  intro a b
  let u:=1+(input a b).length
  let word:=RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((a : ℤ)-b))
  have hu:1≤u^2:=Nat.one_le_pow 2 _ (by dsimp [u];omega)
  have hp:=hP (a-b) (differenceTail a b)
  rw [←encode_difference] at hp
  have hl:1+word.length≤100*u:=difference_length_bound a b
  have hb:(1+word.length)^2≤10000*u^2:=by
    calc
      _≤(100*u)^2:=Nat.pow_le_pow_left hl 2
      _=10000*u^2:=by ring
  have hrP:=runs_mono hp (Nat.mul_le_mul_left CP hb) (Nat.mul_le_mul_left CP hb)
  have ht:CD*u^2+CP*(10000*u^2)+1≤C*u^2:=by
    dsimp [C]
    nlinarith only [hu]
  have hsD:CD*u^2≤C*u^2:=Nat.mul_le_mul_right _ (by dsimp [C];omega)
  have hsP:CP*(10000*u^2)≤C*u^2:=by
    calc
      _=(10000*CP)*u^2:=by ring
      _≤_:=Nat.mul_le_mul_right _ (by dsimp [C];omega)
  exact compose_runs D P (input a b) word (natBits (a-b)) _ _ _ _ _ _
    (hD a b) hrP ht hsD hsP

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSubtraction

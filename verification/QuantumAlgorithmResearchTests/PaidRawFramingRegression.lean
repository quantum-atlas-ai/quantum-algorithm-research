import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRawFraming
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRawFramingRegression

-- The actual word and its runtime length header are produced by one fixed M.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ bits : Bits, Runs M bits (natBits bits.length++bits)
  (coef*(1+bits.length)^3) (coef*(1+bits.length)^3) := PaidRawFraming.raw_frame

example : framed ([] : Bits)=[false] := rfl
example (bits : Bits) : (framed bits).length≤3*bits.length+1 := PaidRawFraming.output_length bits
example (bits : Bits) : PaidFramedPairPack.initial bits []=
 TM2.init PaidFramedPairPack.leftSlot bits.reverse := PaidRawFraming.initial_eq bits

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRawFramingRegression

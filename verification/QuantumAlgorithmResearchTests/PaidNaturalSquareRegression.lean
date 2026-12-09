import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSquare
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSquareRegression

-- The actual raw input contains only n, with no supplied duplicate or fraction.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ n : ℕ, Runs M (natBits n)
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (n*n)))
  (coef*(1+(natBits n).length)^3) (coef*(1+(natBits n).length)^3) :=
 PaidNaturalSquare.raw_fraction_square

example (n : ℕ) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (n*n) := PaidNaturalSquare.square_ofNat n

example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 := PaidNaturalSquare.square_ofNat 0

example (n : ℕ) : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat n)).length=
 (natBits n).length+5 := PaidNaturalSquare.fraction_length n

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSquareRegression

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSubtraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Canonical signed difference has exactly the natural truncated difference
-- in its first field. The opposite numerator and denominator fields are the
-- actual tail that the prefix machine consumes.
example (a b : ℕ) : RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((a : ℤ)-b))=
    natBits (a-b)++(natBits (-((a : ℤ)-b)).toNat++(natBits 1++natBits 0)) :=
  PaidNaturalSubtraction.encode_difference a b
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.ofInt (-5)=((0 : ℕ),5) := rfl
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.ofInt 5=((5 : ℕ),0) := rfl
example : RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-3))=
    natBits 0++(natBits 3++(natBits 1++natBits 0)) := by
  simp only [RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.ofInt,List.append_assoc]
  rfl
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
    ∀ a b : ℕ,Runs M (natBits a++natBits b) (natBits (a-b))
      (coef*(1+(natBits a++natBits b).length)^2) (coef*(1+(natBits a++natBits b).length)^2) :=
  PaidNaturalSubtraction.raw_subtraction
example : 3-5=(0 : ℕ) := rfl
example : 5-3=(2 : ℕ) := rfl
example (n : ℕ) : n-n=0 := Nat.sub_self n
example : 0-0=(0 : ℕ) := rfl

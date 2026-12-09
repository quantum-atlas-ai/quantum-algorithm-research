import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtLoopInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Qatlib Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicSqrtLoopInputRegression

-- Same fixed machine before both the count and all four original fraction fields.
example :
 ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (natBits j++RedundantGridTable.encode q)
  (natBits j++framed (RedundantGridTable.encode q++(natBits 0++natBits 1)))
  (coef*PaidDyadicSqrtLoopInput.sizeBudget C (natBits j++RedundantGridTable.encode q).length)
  (coef*PaidDyadicSqrtLoopInput.sizeBudget C (natBits j++RedundantGridTable.encode q).length) :=
 PaidDyadicSqrtLoopInput.raw_prepare

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : PaidDyadicSqrtLoopInput.output j q=
 natBits j++framed (DyadicSqrtData.encode q (0,1)) := rfl
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (natBits j++framed (DyadicSqrtData.encode q DyadicSqrtData.seed)).length ≤
 4*(natBits j++RedundantGridTable.encode q).length+13 :=
 PaidDyadicSqrtLoopInput.output_length_bound q j
example (C : ℕ) {m n : ℕ} (hm : m ≤ n) :
 PaidDyadicSqrtLoopInput.sizeBudget C m ≤ PaidDyadicSqrtLoopInput.sizeBudget C n :=
 PaidDyadicSqrtLoopInput.sizeBudget_mono C hm

-- The empty iteration count is preserved while the actual seed is framed.
example : PaidDyadicSqrtLoopInput.output 0 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=natBits 0++
 (natBits 10++(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)++(natBits 0++natBits 1))) := rfl
example : PaidDyadicSqrtLoopInput.seedBits.length=4 := rfl

end QuantumAlgorithmResearchTests.PaidDyadicSqrtLoopInputRegression

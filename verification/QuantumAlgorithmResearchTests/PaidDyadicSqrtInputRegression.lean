import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicSqrtInputRegression

-- Sole original six-field input, one fixed program and no initialized bank.
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidDyadicSqrtInput.program
  (TM2.init PaidDyadicSqrtInput.rawSlot (RedundantGridTable.encode q++(natBits a++natBits b)).reverse)
  ⟨none,default,
   Function.update (Function.update (Function.update (fun _=>[]) PaidDyadicSqrtInput.qSlot
    (RedundantGridTable.encode q).reverse) PaidDyadicSqrtInput.lowerSlot (natBits a).reverse)
    PaidDyadicSqrtInput.denominatorSlot (natBits b).reverse⟩
  (10000*(1+(RedundantGridTable.encode q++(natBits a++natBits b)).length)^2) := by
 rw [←PaidDyadicSqrtInput.finalState_eq_updates]
 exact PaidDyadicSqrtInput.source_exec q a b

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : PaidDyadicSqrtInput.budget q a b ≤
 10000*(1+(RedundantGridTable.encode q++(natBits a++natBits b)).length)^2 :=
 PaidDyadicSqrtInput.budget_bound q a b

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) (j : PaidDyadicSqrtInput.Slot)
 (hq:j≠PaidDyadicSqrtInput.qSlot) (ha:j≠PaidDyadicSqrtInput.lowerSlot)
 (hb:j≠PaidDyadicSqrtInput.denominatorSlot) : PaidDyadicSqrtInput.finalState q a b j=[] :=
 PaidDyadicSqrtInput.outside q a b j hq ha hb

-- Cancelled numerator and negative signed denominator keep all four original
-- unreduced fields. Zero lower and denominator words are physically retained.
def cancelledNegative : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,5),by decide⟩
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidDyadicSqrtInput.program
 (PaidDyadicSqrtInput.initial cancelledNegative 0 0)
 ⟨none,default,PaidDyadicSqrtInput.finalState cancelledNegative 0 0⟩
 (PaidDyadicSqrtInput.budget cancelledNegative 0 0) :=
 PaidDyadicSqrtInput.source_exec cancelledNegative 0 0
example : PaidDyadicSqrtInput.finalState cancelledNegative 0 0 PaidDyadicSqrtInput.qSlot=
 (natBits 7++natBits 7++natBits 2++natBits 5).reverse := rfl
example : PaidDyadicSqrtInput.finalState cancelledNegative 0 0 PaidDyadicSqrtInput.lowerSlot=(natBits 0).reverse := rfl
example : PaidDyadicSqrtInput.finalState cancelledNegative 0 0 PaidDyadicSqrtInput.denominatorSlot=(natBits 0).reverse := rfl
example : Fintype PaidDyadicSqrtInput.Slot := inferInstance
example : Fintype PaidDyadicSqrtInput.Local := inferInstance
end QuantumAlgorithmResearchTests.PaidDyadicSqrtInputRegression

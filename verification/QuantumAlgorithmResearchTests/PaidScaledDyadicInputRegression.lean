import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidScaledDyadicInputRegression

-- One fixed source consumes the original nine natural fields. No prefilled
-- count/fraction/scale bank, parity bit or source execution is supplied.
example (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidScaledDyadicInput.program
  (TM2.init PaidScaledDyadicInput.rawSlot
   (natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode S)).reverse)
  ⟨none,default,
   Function.update (Function.update (Function.update (fun _=>[]) PaidScaledDyadicInput.countSlot (natBits j).reverse)
    PaidScaledDyadicInput.qSlot (RedundantGridTable.encode q).reverse)
    PaidScaledDyadicInput.scaleSlot (RedundantGridTable.encode S).reverse⟩
  (20000*(1+(natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode S)).length)^2) := by
 rw [←PaidScaledDyadicInput.finalState_eq_updates j q S]
 exact PaidScaledDyadicInput.source_exec j q S

example (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : PaidScaledDyadicInput.budget j q S ≤
 20000*(1+(natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode S)).length)^2 :=
 PaidScaledDyadicInput.budget_bound j q S

example (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidScaledDyadicInput.Slot)
 (hj:k≠PaidScaledDyadicInput.countSlot) (hq:k≠PaidScaledDyadicInput.qSlot)
 (hS:k≠PaidScaledDyadicInput.scaleSlot) : PaidScaledDyadicInput.finalState j q S k=[] :=
 PaidScaledDyadicInput.outside j q S k hj hq hS

-- Zero count retains its canonical natural word. Cancelled numerators,
-- signed denominators and zero scale are only parsed, never normalized away.
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidScaledDyadicInput.program
 (PaidScaledDyadicInput.initial 0 cancelled (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0))
 ⟨none,default,PaidScaledDyadicInput.finalState 0 cancelled (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)⟩
 (PaidScaledDyadicInput.budget 0 cancelled (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)) :=
 PaidScaledDyadicInput.source_exec 0 cancelled (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)
example : PaidScaledDyadicInput.finalState 0 cancelled (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) PaidScaledDyadicInput.countSlot=(natBits 0).reverse := rfl
example : PaidScaledDyadicInput.finalState 0 cancelled (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) PaidScaledDyadicInput.qSlot=
 (natBits 5++natBits 5++natBits 2++natBits 7).reverse := rfl
example : PaidScaledDyadicInput.finalState 0 cancelled (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) PaidScaledDyadicInput.scaleSlot=
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).reverse := rfl
end QuantumAlgorithmResearchTests.PaidScaledDyadicInputRegression

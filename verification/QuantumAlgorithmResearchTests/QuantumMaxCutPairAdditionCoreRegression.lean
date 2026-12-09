import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0 < coef ∧ ∀ a b : ℕ,
  Runs M (natBits a ++ natBits b) (natBits (a+b))
    (coef*(1+(natBits a ++ natBits b).length)^2) (coef*(1+(natBits a ++ natBits b).length)^2) := raw_adder
example (a b : ℕ) : ∃ ticks,
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init Slot.raw (natBits a ++ natBits b).reverse) =
    some ⟨none,default,state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse⟩ ∧
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (natBits a ++ natBits b).reverse) ≤
    10000*(1+(natBits a ++ natBits b).length)^2+1 := source_exec a b
example :
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 119 (TM2.init Slot.raw (natBits 3 ++ natBits 5).reverse)).map
    (fun c => (c.l,[c.stk .raw,c.stk .reader,c.stk .markers,c.stk .payload,c.stk .first,c.stk .second,c.stk .result,c.stk .temp,c.stk .output])) =
  some (none,[[],[],[],[],[],[],[],[],[true,false,false,false,false,true,true,true,true]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 119
    (TM2.init Slot.raw (natBits 3 ++ natBits 5).reverse) = 1762 := by decide +kernel
example :
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 37 (TM2.init Slot.raw (natBits 0 ++ natBits 0).reverse)).map
    (fun c => (c.l,[c.stk .raw,c.stk .reader,c.stk .markers,c.stk .payload,c.stk .first,c.stk .second,c.stk .result,c.stk .temp,c.stk .output])) =
  some (none,[[],[],[],[],[],[],[],[],[false]]) := by decide +kernel

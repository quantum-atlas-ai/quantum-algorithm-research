import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinAdderCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

/-! An independent consumer of the actual canonical natural adder as the
join program's paid child. Both operands and the result are literal codec
words; the unrelated left payload bank survives the very same execution. -/
example :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0 < c ∧
      ∀ (m n : ℕ) (v : PaidWordJoin.Local) (saved : PaidWordJoin.Slot → Bits),
        PaidWordJoin.getCall v = default →
        saved (.bank .header) = (natBits m ++ natBits n).reverse →
        saved (.bank .output) = [] →
        (∀ s : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot, s ≠ .raw → s ≠ .output → saved (.call s) = []) →
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidWordJoin.program M) ⟨some (.call default), v, saved⟩
          ⟨some (.reset .leftPrepare), PaidWordJoin.putCall v default,
            PaidWordJoinAdderCall.callResult saved (natBits (m+n))⟩
          (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits m ++ natBits n).length
            (c * (1 + (natBits m ++ natBits n).length)^2)) ∧
        PaidWordJoinAdderCall.callResult saved (natBits (m+n)) (.bank .header) = [] ∧
        PaidWordJoinAdderCall.callResult saved (natBits (m+n)) (.bank .output) =
          (natBits (m+n)).reverse ∧
        PaidWordJoinAdderCall.callResult saved (natBits (m+n)) (.bank .left) =
          saved (.bank .left) := by
  obtain ⟨q,c,M,hc,hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.raw_adder
  refine ⟨q,c,M,hc,?_⟩
  intro m n v saved hlocal hheader houtput hscratch
  have hi : ∀ k, saved (PaidWordJoin.callCode k) =
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q) (natBits m ++ natBits n)).stk k := by
    intro k
    cases k <;>
      simp [PaidWordJoin.callCode, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init,
        Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot, hheader, houtput, hscratch]
  refine ⟨PaidWordJoinAdderCall.call_execution M v saved _ _ _ _ hlocal hi (hM m n),
    PaidWordJoinAdderCall.callResult_raw _ _,
    PaidWordJoinAdderCall.callResult_output _ _, ?_⟩
  apply PaidWordJoinAdderCall.callResult_preserves
  intro k
  cases k <;> simp [PaidWordJoin.callCode]

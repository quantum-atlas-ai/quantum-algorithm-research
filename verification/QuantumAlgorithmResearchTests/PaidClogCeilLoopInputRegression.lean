import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilLoopInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidClogCeilLoopInputRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
/-- The runtime loop count is measured by the producer. No count, seed word,
frame or child execution is an input of this same fixed machine. -/
example : ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode q)
  (natBits (ClogCeilData.encode q ClogCeilData.seed).length++framed (ClogCeilData.encode q ClogCeilData.seed))
  (coef*PaidClogCeilLoopInput.sizeBudget C (RedundantGridTable.encode q).length)
  (coef*PaidClogCeilLoopInput.sizeBudget C (RedundantGridTable.encode q).length) := PaidClogCeilLoopInput.raw_prepare
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : PaidClogCeilLoopInput.output q=
 natBits ((RedundantGridTable.encode q).length+4)++
 (natBits ((RedundantGridTable.encode q).length+4)++ClogCeilData.encode q (0,1)) := by
 unfold PaidClogCeilLoopInput.output framed
 rw [PaidClogCeilLoopInput.seed_word_length]
 rfl
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (PaidClogCeilLoopInput.output q).length≤5*(RedundantGridTable.encode q).length+22 :=
 PaidClogCeilLoopInput.output_length_bound q
example (C : ℕ) {m n : ℕ} (h:m≤n) :
 PaidClogCeilLoopInput.sizeBudget C m≤PaidClogCeilLoopInput.sizeBudget C n := PaidClogCeilLoopInput.sizeBudget_mono C h
end QuantumAlgorithmResearchTests.PaidClogCeilLoopInputRegression

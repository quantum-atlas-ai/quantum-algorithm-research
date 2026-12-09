import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtUpper
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicSqrtUpperRegression

-- Same actual machine and positive constants before all six original fields.
-- No successor, zero-field bank or child execution is an input premise.
example : ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ),
 Runs M (RedundantGridTable.encode q++(natBits a++natBits b))
  (natBits (a+1)++(natBits 0++(natBits b++natBits 0)))
  (coef*PaidDyadicSqrtUpper.sizeBudget C (RedundantGridTable.encode q++(natBits a++natBits b)).length)
  (coef*PaidDyadicSqrtUpper.sizeBudget C (RedundantGridTable.encode q++(natBits a++natBits b)).length) :=
 PaidDyadicSqrtUpper.raw_upper

-- Total raw production includes b=0, without giving that byte word a Frac type.
example : ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ),
 Runs M (RedundantGridTable.encode q++(natBits a++natBits 0))
  (natBits (a+1)++(natBits 0++(natBits 0++natBits 0)))
  (coef*PaidDyadicSqrtUpper.sizeBudget C (RedundantGridTable.encode q++(natBits a++natBits 0)).length)
  (coef*PaidDyadicSqrtUpper.sizeBudget C (RedundantGridTable.encode q++(natBits a++natBits 0)).length) := by
 obtain ⟨states,C,coef,M,hC,hcoef,hM⟩:=PaidDyadicSqrtUpper.raw_upper
 exact ⟨states,C,coef,M,hC,hcoef,fun q a=>hM q a 0⟩

-- Exact stored fields, without ofRat reduction or replacement of b.
example (a b : ℕ) (hb:0<b) : PaidDyadicSqrtUpper.upperBits a b=
 RedundantGridTable.encode ⟨(a+1,0),(b,0),Nat.ne_of_gt hb⟩ :=
 PaidDyadicSqrtUpper.upperBits_eq_encode a b hb
example (a b : ℕ) (hb:0<b) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (PaidDyadicSqrtUpper.upperFrac a b hb)=
 ((a:ℚ)+1)/(b:ℚ) := PaidDyadicSqrtUpper.upper_value a b hb
example : PaidDyadicSqrtUpper.upperBits 1 2=natBits 2++(natBits 0++(natBits 2++natBits 0)) := rfl
example : PaidDyadicSqrtUpper.upperBits 0 0=natBits 1++(natBits 0++(natBits 0++natBits 0)) := rfl
example (word : Bits) (j : PaidDyadicSqrtUpper.Slot) (h:j≠PaidDyadicSqrtUpper.outputSlot) :
 PaidDyadicSqrtUpper.finalState word j=[] := by simp [PaidDyadicSqrtUpper.finalState,h]
example (C : ℕ) {m n : ℕ} (hm:m ≤ n) : PaidDyadicSqrtUpper.sizeBudget C m ≤ PaidDyadicSqrtUpper.sizeBudget C n :=
 PaidDyadicSqrtUpper.sizeBudget_mono C hm
end QuantumAlgorithmResearchTests.PaidDyadicSqrtUpperRegression

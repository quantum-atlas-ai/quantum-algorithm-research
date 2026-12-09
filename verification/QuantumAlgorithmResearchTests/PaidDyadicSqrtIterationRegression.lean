import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtIteration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicSqrtIterationRegression

-- A single actual machine precedes both the original fraction and the runtime
-- count. The seed and its outer frame are real input here, not free preparation.
example :
 ∃ (states : ℕ) (P : DyadicSqrtStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
  Runs M (natBits j++framed (RedundantGridTable.encode q++(natBits 0++natBits 1)))
   (RedundantGridTable.encode q++
    (natBits (DyadicSqrtData.trajectory q j).1++natBits (DyadicSqrtData.trajectory q j).2))
   (coef*PaidDyadicSqrtIteration.sizeBudget P C
    (RedundantGridTable.encode q++(natBits 0++natBits 1)).length j)
   (coef*PaidDyadicSqrtIteration.sizeBudget P C
    (RedundantGridTable.encode q++(natBits 0++natBits 1)).length j) :=
 PaidDyadicSqrtIteration.raw_seed_loop

-- The same produced fields are precisely the endpoints of the original
-- rational bracket. No independently chosen endpoint word is supplied.
example :
 ∃ (states : ℕ) (P : DyadicSqrtStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
  Runs M (natBits j++framed (DyadicSqrtData.encode q DyadicSqrtData.seed))
   (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j))
   (coef*PaidDyadicSqrtIteration.sizeBudget P C (DyadicSqrtData.encode q DyadicSqrtData.seed).length j)
   (coef*PaidDyadicSqrtIteration.sizeBudget P C (DyadicSqrtData.encode q DyadicSqrtData.seed).length j) ∧
  DyadicSqrtData.lower (DyadicSqrtData.trajectory q j)=(rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).1 ∧
  DyadicSqrtData.upper (DyadicSqrtData.trajectory q j)=(rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).2.1 := by
 obtain ⟨states,P,C,coef,M,hC,hcoef,hM⟩:=PaidDyadicSqrtIteration.raw_seed_loop
 exact ⟨states,P,C,coef,M,hC,hcoef,fun q j=>⟨hM q j,DyadicSqrtData.lower_eq q j,DyadicSqrtData.upper_eq q j⟩⟩

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j t : ℕ) (ht:t ≤ j) :
 (PaidDyadicSqrtIteration.encode
  ((PaidDyadicSqrtIteration.step^[t]) (PaidDyadicSqrtIteration.item q DyadicSqrtData.seed))).length ≤
 (DyadicSqrtData.encode q DyadicSqrtData.seed).length+4*j+4 :=
 PaidDyadicSqrtIteration.width_bound q j t ht

example (P : DyadicSqrtStepResources.Constants) (C : ℕ) {n N j J : ℕ}
 (hn:n ≤ N) (hj:j ≤ J) :
 PaidDyadicSqrtIteration.sizeBudget P C n j ≤PaidDyadicSqrtIteration.sizeBudget P C N J :=
 PaidDyadicSqrtIteration.sizeBudget_mono_count P C hn hj

example (P : DyadicSqrtStepResources.Constants) (C n j : ℕ) :
 PaidDyadicSqrtIteration.sizeBudget P C n j=
  (10*(1+n+j+(n+4*j+4))+j*(C*DyadicSqrtStepResources.sizeBudget P (n+4*j+4))+j*(n+4*j+4))^2 := rfl

-- The actual loop also handles zero iterations; no positivity premise is used.
example :
 ∃ (states : ℕ) (P : DyadicSqrtStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
  Runs M (natBits 0++framed (DyadicSqrtData.encode q DyadicSqrtData.seed))
   (DyadicSqrtData.encode q DyadicSqrtData.seed)
   (coef*PaidDyadicSqrtIteration.sizeBudget P C (DyadicSqrtData.encode q DyadicSqrtData.seed).length 0)
   (coef*PaidDyadicSqrtIteration.sizeBudget P C (DyadicSqrtData.encode q DyadicSqrtData.seed).length 0) := by
 obtain ⟨states,P,C,coef,M,hC,hcoef,hM⟩:=PaidDyadicSqrtIteration.raw_seed_loop
 exact ⟨states,P,C,coef,M,hC,hcoef,fun q=>hM q 0⟩

example : DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 3=(0,8) := by decide
example : DyadicSqrtData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) 3=(7,8) := by decide
example : DyadicSqrtData.trajectory ⟨(1,0),(4,0),by decide⟩ 2=(2,4) := by decide

end QuantumAlgorithmResearchTests.PaidDyadicSqrtIterationRegression

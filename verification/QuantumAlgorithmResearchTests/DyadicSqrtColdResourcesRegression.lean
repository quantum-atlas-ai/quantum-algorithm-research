import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.DyadicSqrtColdResourcesRegression

-- Both the body and the physical seed/header are selected and generated
-- internally. The literal external input has only count and original q.
example : ∃ (states : ℕ) (P : DyadicSqrtColdResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (natBits j++RedundantGridTable.encode q)
  (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j))
  (coef*DyadicSqrtColdResources.sizeBudget P (natBits j++RedundantGridTable.encode q).length j)
  (coef*DyadicSqrtColdResources.sizeBudget P (natBits j++RedundantGridTable.encode q).length j) :=
 DyadicSqrtColdResources.raw_state

example : ∃ (states : ℕ) (P : DyadicSqrtColdResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
 Runs M (natBits 0++RedundantGridTable.encode q)
  (RedundantGridTable.encode q++(natBits 0++natBits 1))
  (coef*DyadicSqrtColdResources.sizeBudget P (natBits 0++RedundantGridTable.encode q).length 0)
  (coef*DyadicSqrtColdResources.sizeBudget P (natBits 0++RedundantGridTable.encode q).length 0) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=DyadicSqrtColdResources.raw_state
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q
 exact hM q 0

example (P : DyadicSqrtColdResources.Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 DyadicSqrtColdResources.sizeBudget P m i ≤ DyadicSqrtColdResources.sizeBudget P n j :=
 DyadicSqrtColdResources.sizeBudget_mono P hm hi

end QuantumAlgorithmResearchTests.DyadicSqrtColdResourcesRegression

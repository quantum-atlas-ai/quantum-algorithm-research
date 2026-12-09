import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.DyadicSqrtStepResourcesRegression

-- One fixed machine, no supplied affine result, guard flag, bank or child run.
example : ∃ (states : ℕ) (P : DyadicSqrtStepResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ),
 Runs M (RedundantGridTable.encode q++(natBits a++natBits b))
  (RedundantGridTable.encode q++
   (natBits (if DyadicSqrtData.guard q (a,b) then 2*a else 2*a+1)++natBits (2*b)))
  (coef*DyadicSqrtStepResources.sizeBudget P (RedundantGridTable.encode q++(natBits a++natBits b)).length)
  (coef*DyadicSqrtStepResources.sizeBudget P (RedundantGridTable.encode q++(natBits a++natBits b)).length) :=
 DyadicSqrtStepResources.raw_step

-- This very machine advances every original bracket trajectory, not just a
-- host-produced candidate tuple. This is still one step, not the runtime loop.
example : ∃ (states : ℕ) (P : DyadicSqrtStepResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j))
  (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q (j+1)))
  (coef*DyadicSqrtStepResources.sizeBudget P (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j)).length)
  (coef*DyadicSqrtStepResources.sizeBudget P (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j)).length) :=
 DyadicSqrtStepResources.raw_trajectory_step

example (P : DyadicSqrtStepResources.Constants) {m n : ℕ} (h:m ≤ n) :
 DyadicSqrtStepResources.sizeBudget P m ≤ DyadicSqrtStepResources.sizeBudget P n :=
 DyadicSqrtStepResources.sizeBudget_mono P h

end QuantumAlgorithmResearchTests.DyadicSqrtStepResourcesRegression

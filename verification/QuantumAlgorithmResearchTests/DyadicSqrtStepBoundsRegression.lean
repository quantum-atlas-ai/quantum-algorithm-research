import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepBounds
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option warningAsError true
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.DyadicSqrtStepBoundsRegression

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (DyadicSqrtGuardData.input q (2*a+1) (2*b)).length ≤
 3*DyadicSqrtStepBounds.width (DyadicSqrtData.encode q (a,b)).length :=
 DyadicSqrtStepBounds.guard_input_length q a b

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b))).length ≤
 DyadicSqrtStepBounds.width (DyadicSqrtData.encode q (a,b)).length :=
 DyadicSqrtStepBounds.output_length q a b

example (c20 c21 : ℕ) {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 DyadicSqrtStepBounds.sizeBudget c20 c21 m t ≤ DyadicSqrtStepBounds.sizeBudget c20 c21 n u :=
 DyadicSqrtStepBounds.sizeBudget_mono c20 c21 hm ht

end QuantumAlgorithmResearchTests.DyadicSqrtStepBoundsRegression

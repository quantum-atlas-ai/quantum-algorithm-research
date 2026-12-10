import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.ScaledDyadicSqrtResourcesRegression

-- Fixed machine before every count, original q and scale, with neither a
-- normalized fraction nor unit bracket, retained scale or child run supplied.
example : ∃ (states : ℕ) (P : ScaledDyadicSqrtResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode s))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul s
   (DyadicSqrtColdUpper.endpoint (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div q (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul s s)) j)))
  (coef*ScaledDyadicSqrtResources.sizeBudget P
   (natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode s)).length j)
  (coef*ScaledDyadicSqrtResources.sizeBudget P
   (natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode s)).length j) :=
 ScaledDyadicSqrtResources.raw_upper

-- Quality conditions certify the same written output; they do not initialize
-- a run or provide an intermediate machine result.
example : ∃ (states : ℕ) (P : ScaledDyadicSqrtResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s →
 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s*Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s →
 Runs M (ScaledDyadicSqrtData.input j q s) (ScaledDyadicSqrtData.output q s j)
  (coef*ScaledDyadicSqrtResources.sizeBudget P (ScaledDyadicSqrtData.input j q s).length j)
  (coef*ScaledDyadicSqrtResources.sizeBudget P (ScaledDyadicSqrtData.input j q s).length j) ∧
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ScaledDyadicSqrtData.endpoint q s j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ScaledDyadicSqrtData.endpoint q s j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ≤
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s:ℝ)/(2:ℝ)^j := ScaledDyadicSqrtResources.raw_accurate_upper

example (P : ScaledDyadicSqrtResources.Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 ScaledDyadicSqrtResources.sizeBudget P m i ≤ ScaledDyadicSqrtResources.sizeBudget P n j :=
 ScaledDyadicSqrtResources.sizeBudget_mono P hm hi

end QuantumAlgorithmResearchTests.ScaledDyadicSqrtResourcesRegression

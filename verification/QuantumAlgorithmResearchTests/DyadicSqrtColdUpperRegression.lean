import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdUpper
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.DyadicSqrtColdUpperRegression

-- Same machine and output, without seed, frame header, state, endpoint or Run.
example : ∃ (states : ℕ) (P : DyadicSqrtColdUpper.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (natBits j++RedundantGridTable.encode q)
  (RedundantGridTable.encode (DyadicSqrtColdUpper.endpoint q j))
  (coef*DyadicSqrtColdUpper.sizeBudget P (natBits j++RedundantGridTable.encode q).length j)
  (coef*DyadicSqrtColdUpper.sizeBudget P (natBits j++RedundantGridTable.encode q).length j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DyadicSqrtColdUpper.endpoint q j)=
  (rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).2.1 :=
 DyadicSqrtColdUpper.raw_certified_upper

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) (hq0:0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q)
 (hq1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ 1) :
 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DyadicSqrtColdUpper.endpoint q j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DyadicSqrtColdUpper.endpoint q j) ≤ 1 ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DyadicSqrtColdUpper.endpoint q j)^2 ∧
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DyadicSqrtColdUpper.endpoint q j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DyadicSqrtColdUpper.endpoint q j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ≤ 1/(2:ℝ)^j :=
 DyadicSqrtColdUpper.endpoint_accuracy q j hq0 hq1

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DyadicSqrtColdUpper.endpoint q j) :=
 DyadicSqrtColdUpper.endpoint_pos q j

def quarter : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(1,0),(4,0),by decide⟩
-- Equality moves the lower endpoint to 1/2; the upper output after one step
-- is really unreduced 2/2, not a host-normalized ofRat(1).
example : RedundantGridTable.encode (DyadicSqrtColdUpper.endpoint quarter 1)=
 natBits 2++(natBits 0++(natBits 2++natBits 0)) := by decide

example (P : DyadicSqrtColdUpper.Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 DyadicSqrtColdUpper.sizeBudget P m i ≤ DyadicSqrtColdUpper.sizeBudget P n j :=
 DyadicSqrtColdUpper.sizeBudget_mono P hm hi

end QuantumAlgorithmResearchTests.DyadicSqrtColdUpperRegression

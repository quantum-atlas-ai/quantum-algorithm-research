import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Only the original four tolerance fields enter this fixed machine. The
-- ceiling count, scale, radicand and seed are genuinely generated internally.
example :
 ∃ (states : ℕ) (P : SchmidtRootUpperResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
 Runs M (RedundantGridTable.encode delta)
  (RedundantGridTable.encode (ScaledDyadicSqrtData.endpoint (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)
   (RationalSchmidtCoordinates.rootFuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta))))
  (coef*SchmidtRootUpperResources.sizeBudget P (RedundantGridTable.encode delta).length)
  (coef*SchmidtRootUpperResources.sizeBudget P (RedundantGridTable.encode delta).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=SchmidtRootUpperResources.raw_upper
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro delta
 simpa only [SchmidtRootUpperData.output,SchmidtRootUpperData.endpoint,SchmidtRootUpperData.fuel_eq]
  using hM delta

example :
 ∃ (states : ℕ) (P : SchmidtRootUpperResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
 Runs M (RedundantGridTable.encode delta) (SchmidtRootUpperData.output delta)
  (coef*SchmidtRootUpperResources.sizeBudget P (RedundantGridTable.encode delta).length)
  (coef*SchmidtRootUpperResources.sizeBudget P (RedundantGridTable.encode delta).length) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (SchmidtRootUpperData.endpoint delta)=RationalSchmidtCoordinates.rootUpper (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta→1≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (SchmidtRootUpperData.endpoint delta):ℝ) ∧
  |(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (SchmidtRootUpperData.endpoint delta):ℝ)-RationalSchmidtCoordinates.root|≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/16) :=
 SchmidtRootUpperResources.raw_certified

example (P : SchmidtRootUpperResources.Constants) {m n : ℕ} (h:m≤n) :
 SchmidtRootUpperResources.sizeBudget P m ≤ SchmidtRootUpperResources.sizeBudget P n :=
 SchmidtRootUpperResources.sizeBudget_mono P h

-- Total inv(delta)*128 retains its actual fields even at cancellation zero;
-- equality with 128/delta is semantic and is not used as a codec rewrite.
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : SchmidtRootUpperData.ratio delta=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128) := rfl
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (SchmidtRootUpperData.ratio delta)=128/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta :=
 SchmidtRootUpperData.ratio_value delta
example : SchmidtRootUpperData.ratio (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128) := rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperResourcesRegression

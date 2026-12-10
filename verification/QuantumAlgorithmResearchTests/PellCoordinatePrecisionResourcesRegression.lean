import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- A single fixed actual machine accepts the sole original index. Its output
-- is the four original fields of inv(mul(ofNat(q*q))(ofNat 1000)).
example :
 ∃ (states H coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<H ∧ 0<coef ∧ ∀ k : ℕ, Runs M (natBits k)
  (RedundantGridTable.encode
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (PellGateParameters.denominator k*PellGateParameters.denominator k))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000))))
  (coef*PellCoordinatePrecisionResources.sizeBudget H k)
  (coef*PellCoordinatePrecisionResources.sizeBudget H k) :=
 PellCoordinatePrecisionResources.raw_precision

example (H : ℕ) {k l : ℕ} (hk : k≤l) :
 PellCoordinatePrecisionResources.sizeBudget H k≤PellCoordinatePrecisionResources.sizeBudget H l :=
 PellCoordinatePrecisionResources.sizeBudget_mono H hk

example : PellCoordinatePrecisionData.q 0=1 := rfl

-- Even at k=0 the literal output fields are produced by the same raw machine.
example : PellCoordinatePrecisionData.delta 0=
 ({num:=(1,0),den:=(1000,0),den_ne:=by decide} : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := by decide

example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (PellCoordinatePrecisionData.delta 0)=1/1000 := by
 rw [PellCoordinatePrecisionData.delta_value]
 norm_num [PellCoordinatePrecisionData.q,PellGateParameters.denominator,PellGateParameters.pair]

example (k : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (PellCoordinatePrecisionData.delta k)=
 1/(1000*(PellGateParameters.denominator k:ℚ)^2) := PellCoordinatePrecisionData.delta_value k

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionResourcesRegression

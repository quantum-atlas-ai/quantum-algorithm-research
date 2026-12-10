import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The original precision fuel from its sole twelve-field input. Both the
ratio and its exact ceiling logarithm are physically computed by internally
selected machines. No prepared rational ratio or numerical count is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelResources
structure Constants where
 ratio : FuelRatioResources.Constants
 clog : ClogCeilResources.Constants

def input (x : FuelRatioData.Vec) := FuelRatioData.encode x
def output (x : FuelRatioData.Vec) := natBits
 (RationalFrameCoordinates.fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 0))
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 1)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 2)))
def sizeBudget (P : Constants) (n : ℕ) := FuelRatioResources.sizeBudget P.ratio n+
 ClogCeilResources.sizeBudget P.clog (FuelRatioData.width n)+1

/-- The same actual machine precedes all three original fractions, including
zero divisors and signed denominators. Its output is exactly the original
fuel, with all ratio production, ceiling-log work, I/O and space charged. -/
theorem raw_fuel :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : FuelRatioData.Vec,
 Runs M (FuelRatioData.encode x)
  (natBits (RationalFrameCoordinates.fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 0))
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 1)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 2))))
  (coef*sizeBudget P (FuelRatioData.encode x).length)
  (coef*sizeBudget P (FuelRatioData.encode x).length) := by
 obtain ⟨qR,PR,CR,R,hCR,hR⟩:=FuelRatioResources.raw_ratio
 obtain ⟨qC,PC,CC,C,hCC,hC⟩:=ClogCeilResources.raw_clog_ceil
 let P:Constants:=⟨PR,PC⟩
 let coef:=CR+CC+1
 refine ⟨(qR+1)+qC,P,coef,@composeMachine qR qC R C,by dsimp only [coef];omega,?_⟩
 intro x
 let n:=(FuelRatioData.encode x).length
 let U:=FuelRatioResources.sizeBudget PR n
 let V:=ClogCeilResources.sizeBudget PC (FuelRatioData.width n)
 let B:=sizeBudget P n
 have hr:Runs R (input x) (FuelRatioData.output x) (CR*U) (CR*U):=hR x
 have hlen:(RedundantGridTable.encode (FuelRatioData.ratio x)).length ≤ FuelRatioData.width n:=
  FuelRatioData.ratio_length x
 have hb:=Nat.mul_le_mul_left CC (ClogCeilResources.sizeBudget_mono PC hlen)
 have hc:Runs C (FuelRatioData.output x) (output x) (CC*V) (CC*V):=by
  have hout:output x=natBits (FuelRatioData.target x):=
   congrArg natBits (FuelRatioData.target_eq_fuel x).symm
  rw [hout]
  exact runs_mono (hC (FuelRatioData.ratio x)) hb hb
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hpos:1 ≤ B:=by omega
 have ht:CR*U+CC*V+1 ≤ coef*B:=by
  calc
   _ ≤ CR*B+CC*B+1*B:=Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left CR hu) (Nat.mul_le_mul_left CC hv)) (by omega)
   _=coef*B:=by dsimp only [coef];ring
 have hsR:CR*U ≤ coef*B:=by omega
 have hsC:CC*V ≤ coef*B:=by omega
 exact compose_runs R C _ _ _ _ _ _ _ _ _ hr hc ht hsR hsC

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) :
 sizeBudget P m ≤ sizeBudget P n :=
 Nat.add_le_add_right (Nat.add_le_add (FuelRatioResources.sizeBudget_mono P.ratio h)
  (ClogCeilResources.sizeBudget_mono P.clog (FuelRatioData.width_mono h))) 1
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelResources

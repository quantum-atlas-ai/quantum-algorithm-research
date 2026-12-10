import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.FuelRatioDataRegression

-- rho/R/delta are the original three redundant fraction codecs, in order.
example (x : FuelRatioData.Vec) : FuelRatioData.encode x=
 RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)) := rfl
example (x : FuelRatioData.Vec) : FuelRatioData.output x=
 RedundantGridTable.encode (div (mul (ofNat 8) (add (div (x 1) (x 0)) (ofNat 1))) (x 2)) := rfl
example (x : FuelRatioData.Vec) : value (FuelRatioData.ratio x)=8*(value (x 1)/value (x 0)+1)/value (x 2) :=
 FuelRatioData.ratio_value x
example (x : FuelRatioData.Vec) : Nat.clog 2 (Nat.ceil (value (FuelRatioData.ratio x)))=
 RationalFrameCoordinates.fuel (value (x 0)) (value (x 1)) (value (x 2)) := FuelRatioData.target_eq_fuel x

example (x : FuelRatioData.Vec) (i : Fin 3) : Bound (FuelRatioData.encode x).length (x i) :=
 FuelRatioData.coordinate_bound x i
example (x : FuelRatioData.Vec) :
 Bound (2*(FuelRatioData.encode x).length+1) (FuelRatioData.quotient x) ∧
 Bound (2*(FuelRatioData.encode x).length+4) (FuelRatioData.plus x) ∧
 Bound (2*(FuelRatioData.encode x).length+8) (FuelRatioData.scaled x) ∧
 Bound (3*(FuelRatioData.encode x).length+9) (FuelRatioData.ratio x) :=
 ⟨FuelRatioData.quotient_bound x,FuelRatioData.plus_bound x,FuelRatioData.scaled_bound x,FuelRatioData.ratio_bound x⟩
example (x : FuelRatioData.Vec) :
 (FuelRatioData.quotientInput x).length ≤ FuelRatioData.width (FuelRatioData.encode x).length ∧
 (FuelRatioData.plusInput x).length ≤ FuelRatioData.width (FuelRatioData.encode x).length ∧
 (FuelRatioData.scaledInput x).length ≤ FuelRatioData.width (FuelRatioData.encode x).length ∧
 (FuelRatioData.ratioInput x).length ≤ FuelRatioData.width (FuelRatioData.encode x).length ∧
 (FuelRatioData.output x).length ≤ FuelRatioData.width (FuelRatioData.encode x).length :=
 ⟨FuelRatioData.quotient_input_length x,FuelRatioData.plus_input_length x,FuelRatioData.scaled_input_length x,
  FuelRatioData.ratio_input_length x,FuelRatioData.output_length x⟩
example (x : FuelRatioData.Vec) : RationalFrameCoordinates.fuel (value (x 0)) (value (x 1)) (value (x 2)) ≤
 10000*(1+(FuelRatioData.encode x).length) := FuelRatioData.fuel_bound x
example {m n : ℕ} (h:m ≤ n) : FuelRatioData.width m ≤ FuelRatioData.width n := FuelRatioData.width_mono h

def half : Frac := ⟨(1,0),(2,0),by decide⟩
def sample : FuelRatioData.Vec | 0=>ofNat 2 | 1=>ofNat 6 | _=>half
example : (FuelRatioData.ratio sample).num=(128,0) := by decide
example : (FuelRatioData.ratio sample).den=(2,0) := by decide
example : value (FuelRatioData.ratio sample)=64 := by
 rw [FuelRatioData.ratio_value]
 norm_num [sample,value_ofNat,half,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,ofNat]
example : FuelRatioData.target sample=6 := by
 have h:value (FuelRatioData.ratio sample)=64:=by
  rw [FuelRatioData.ratio_value]
  norm_num [sample,value_ofNat,half,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,ofNat]
 norm_num [FuelRatioData.target,ClogCeilData.target,h]

-- A canceling rho has value zero, and the original total quotient is zero.
-- Its remaining signed denominator is retained in the exact final fields.
def cancelled : Frac := ⟨(7,7),(0,2),by decide⟩
def negativeDen : Frac := ⟨(0,6),(0,2),by decide⟩
def zeroRho : FuelRatioData.Vec | 0=>cancelled | 1=>negativeDen | _=>ofNat 2
example : (FuelRatioData.ratio zeroRho).num=(0,16) := by decide
example : (FuelRatioData.ratio zeroRho).den=(0,4) := by decide
example : value (FuelRatioData.ratio zeroRho)=4 := by
 rw [FuelRatioData.ratio_value]
 norm_num [zeroRho,cancelled,negativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,ofNat]

-- Neither zero delta nor a negative delta is excluded by the data contract.
def zeroDelta : FuelRatioData.Vec | 0=>ofNat 1 | 1=>negativeDen | _=>cancelled
example : value (FuelRatioData.ratio zeroDelta)=0 := by
 have hd:value (zeroDelta 2)=0:=by
  change value cancelled=0
  norm_num [cancelled,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 rw [FuelRatioData.ratio_value,hd,div_zero]
example : FuelRatioData.target zeroDelta=0 := by
 apply ClogCeilData.target_nonpos
 have hd:value (zeroDelta 2)=0:=by
  change value cancelled=0
  norm_num [cancelled,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 rw [FuelRatioData.ratio_value,hd,div_zero]
def negativeDelta : FuelRatioData.Vec | 0=>ofNat 1 | 1=>ofNat 0 | _=>ofInt (-2)
example : FuelRatioData.target negativeDelta=0 := by
 apply ClogCeilData.target_nonpos
 rw [FuelRatioData.ratio_value]
 norm_num [negativeDelta,value_ofNat,value_ofInt]

end QuantumAlgorithmResearchTests.FuelRatioDataRegression

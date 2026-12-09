import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ScaledSqrt.SqrtBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SchmidtRootUpperDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtRootUpperData
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ratio delta)=128/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta := ratio_value delta
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : fuel delta=RationalSchmidtCoordinates.rootFuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := fuel_eq delta
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint delta)=RationalSchmidtCoordinates.rootUpper (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := endpoint_value delta
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (hdelta:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) : 1 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint delta):ℝ) ∧
 |(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint delta):ℝ)-RationalSchmidtCoordinates.root| ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/16 := endpoint_accuracy delta hdelta
example : fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=0 := by norm_num [fuel,ClogCeilData.target,ratio_value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0))=8 := by
 have hf:fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=0:=by norm_num [fuel,ClogCeilData.target,ratio_value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
 rw [endpoint,hf,ScaledDyadicSqrtData.endpoint_value]
 norm_num [Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket,rationalSqrtBracket,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-1))=0 := by
 norm_num [fuel,ClogCeilData.target,ratio_value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofInt]
 decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-1)))=8 := by
 have hf:fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-1))=0:=by
  norm_num [fuel,ClogCeilData.target,ratio_value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofInt]
  decide +kernel
 rw [endpoint,hf,ScaledDyadicSqrtData.endpoint_value]
 norm_num [Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket,rationalSqrtBracket,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
-- Equal numerator fields are zero even with a negative stored denominator.
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
def positiveNegativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,3),(0,6),by decide⟩
example : fuel cancelled=0 := by norm_num [fuel,ClogCeilData.target,ratio_value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,cancelled]
example : fuel positiveNegativeDen=8 := by
 rw [fuel,ClogCeilData.target,ratio_value]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,positiveNegativeDen]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ratio positiveNegativeDen)=256 := by
 rw [ratio_value]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,positiveNegativeDen]
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (productInput delta).length ≤ width (input delta).length := inversion_input_length delta
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (scaledInput delta).length ≤ scaledWidth (input delta).length := scaledInput_length delta
example (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (output delta).length ≤ outputWidth (input delta).length := output_length delta
example : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128)).length=22 ∧
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50)).length=18 ∧ (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)).length=14 :=
 ⟨literal128_length,literal50_length,literal8_length⟩
example {m n : ℕ} (h:m ≤ n) : outputWidth m ≤ outputWidth n := outputWidth_mono h
end QuantumAlgorithmResearchTests.SchmidtRootUpperDataRegression

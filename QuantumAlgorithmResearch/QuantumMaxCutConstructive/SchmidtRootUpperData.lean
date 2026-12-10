import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalSchmidtCoordinates
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Exact stored data for the original Schmidt root, including total division.
No count, root certificate or paid machine is claimed by this data module. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def input (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantGridTable.encode delta
def ratio (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128)
def productInput (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128)
def fuel (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := ClogCeilData.target (ratio delta)
def endpoint (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := ScaledDyadicSqrtData.endpoint (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8) (fuel delta)
def scaledInput (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := ScaledDyadicSqrtData.input (fuel delta) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)
def output (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantGridTable.encode (endpoint delta)
def width (n : ℕ) := 8*n+76
def scaledWidth (n : ℕ) := 2*width n+33
def outputWidth (n : ℕ) := 8*width n+52

theorem ratio_value (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ratio delta)=128/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta := by
 simp only [ratio,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
 ring

theorem fuel_eq (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : fuel delta=RationalSchmidtCoordinates.rootFuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := by
 rw [fuel,ClogCeilData.target,ratio_value]
 rfl

theorem endpoint_value (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint delta)=RationalSchmidtCoordinates.rootUpper (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := by
 rw [endpoint,ScaledDyadicSqrtData.endpoint_value]
 simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,fuel_eq]
 rfl

theorem endpoint_accuracy (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (hdelta:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) :
 1 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint delta):ℝ) ∧
 |(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint delta):ℝ)-RationalSchmidtCoordinates.root| ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/16 := by
 rw [endpoint_value]
 exact RationalSchmidtCoordinates.rootUpper_error (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) hdelta

theorem literal128_length : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128)).length=22 := by decide
theorem literal50_length : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50)).length=18 := by decide
theorem literal8_length : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)).length=14 := by decide

theorem ratio_bound (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((input delta).length+8) (ratio delta) :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound (ScaledDyadicSqrtData.codec_bound delta)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide:128 ≤ 2^7))

theorem inverse_length (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta)).length ≤ width (input delta).length := by
 have h:=RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound (ScaledDyadicSqrtData.codec_bound delta))
 unfold width input
 omega

theorem inversion_input_length (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (productInput delta).length ≤ width (input delta).length := by
 have h:=RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound (ScaledDyadicSqrtData.codec_bound delta))
 simp only [productInput,List.length_append,literal128_length,width,input]
 unfold input at h
 omega

theorem ratio_length (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (RedundantGridTable.encode (ratio delta)).length ≤ width (input delta).length := by
 have h:=RedundantGridTable.encode_length (ratio_bound delta)
 unfold width
 omega

theorem fuel_bound (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : fuel delta ≤ width (input delta).length :=
 (ClogCeilData.target_le_length (ratio delta)).trans (ratio_length delta)

theorem fuel_length (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (natBits (fuel delta)).length ≤ 2*width (input delta).length+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (fuel delta)
 have hf:=fuel_bound delta
 rw [natBits_length]
 omega

theorem scaledInput_length (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (scaledInput delta).length ≤ scaledWidth (input delta).length := by
 have h:=fuel_length delta
 simp only [scaledInput,ScaledDyadicSqrtData.input,List.length_append,literal50_length,literal8_length,scaledWidth]
 omega

theorem endpoint_bound (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (fuel delta+5) (endpoint delta) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide:8 ≤ 2^3))
  (ScaledDyadicSqrtData.unitEndpoint_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8) (fuel delta))
 unfold endpoint ScaledDyadicSqrtData.endpoint
 convert h using 1; omega

theorem output_length (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (output delta).length ≤ outputWidth (input delta).length := by
 have h:=RedundantGridTable.encode_length (endpoint_bound delta)
 have hf:=fuel_bound delta
 unfold output outputWidth
 omega

theorem width_mono {m n : ℕ} (h:m ≤ n) : width m ≤ width n := by unfold width;omega
theorem scaledWidth_mono {m n : ℕ} (h:m ≤ n) : scaledWidth m ≤ scaledWidth n := by
 have hw:=width_mono h
 unfold scaledWidth
 omega
theorem outputWidth_mono {m n : ℕ} (h:m ≤ n) : outputWidth m ≤ outputWidth n := by
 have hw:=width_mono h
 unfold outputWidth
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperData

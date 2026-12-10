import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdUpper
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.ScaledSqrt.SqrtBounds

/-! Stored-field data and bit-width bridges for scaled dyadic square roots.
Division is the total redundant operation, including a zero scale. Positivity
and square-root accuracy are semantic conditions only. No normalization to a
host rational codec, paid arithmetic, or finite-machine contract is asserted. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def squareS (S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul S S
def normalized (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div q (squareS S)
def unitEndpoint (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) := DyadicSqrtColdUpper.endpoint (normalized q S) j
def endpoint (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul S (unitEndpoint q S j)
def input (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode S)
def unitInput (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := natBits j++RedundantGridTable.encode (normalized q S)
def divisionInput (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantGridTable.encode q++RedundantGridTable.encode (squareS S)
def productInput (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) := RedundantGridTable.encode S++RedundantGridTable.encode (unitEndpoint q S j)
def output (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) := RedundantGridTable.encode (endpoint q S j)
def width (n j : ℕ) := 10000*(1+n+j)

theorem normalized_value (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (normalized q S)=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q/(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S*Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S) := by
 simp only [normalized,squareS,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul]

/-- Exact equality with the original total scaled-bracket definition. This
identity also holds for zero or negative scales and does not grant accuracy. -/
theorem endpoint_value (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q S j)=(Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S) j).2.1 := by
 simp only [endpoint,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,unitEndpoint,DyadicSqrtColdUpper.endpoint_value,
  normalized_value,Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket]

theorem endpoint_accuracy (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ)
 (hS:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S) (hq:0≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) (hqS:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S*Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S) :
 0≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q S j) ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q S j)≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q S j)^2 ∧
 0≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q S j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint q S j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ)≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S:ℝ)/(2:ℝ)^j := by
 rw [endpoint_value]
 obtain ⟨hlo,hlu,hu,_,hqu,hw,_,hlR,huR⟩:=Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S) j hS hq hqS
 have hwR : ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S) j).2.1:ℝ)-
  ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S) j).1:ℝ)=(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value S:ℝ)/(2:ℝ)^j := by
  exact_mod_cast hw
 exact ⟨hlo.trans hlu,hu,hqu,sub_nonneg.mpr huR,by linarith only [hwR,hlR]⟩

private theorem nat_le_pow_of_bits {a n : ℕ} (h:a.bits.length≤n) : a≤2^n := by
 apply Nat.le_of_lt
 apply Nat.size_le.mp
 rwa [←Nat.size_eq_bits_len]

theorem codec_bound (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (RedundantGridTable.encode x).length x := by
 refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
 all_goals
  apply nat_le_pow_of_bits
  simp only [RedundantGridTable.encode,List.length_append,natBits_length]
  omega

theorem input_lengths (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (natBits j).length≤(input j q S).length ∧
 (RedundantGridTable.encode q).length≤(input j q S).length ∧
 (RedundantGridTable.encode S).length≤(input j q S).length := by
 simp only [input,List.length_append]
 omega

theorem input_bounds (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Bound (input j q S).length q ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (input j q S).length S :=
 ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (codec_bound q) (input_lengths j q S).2.1,
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (codec_bound S) (input_lengths j q S).2.2⟩

theorem squareS_bound (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Bound (2*(input j q S).length+1) (squareS S) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (input_bounds j q S).2 (input_bounds j q S).2
 unfold squareS
 convert h using 1
 omega

theorem normalized_bound (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Bound (3*(input j q S).length+2) (normalized q S) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div_bound (input_bounds j q S).1 (squareS_bound j q S)
 unfold normalized
 convert h using 1
 omega

/-- The actual upper-endpoint numerator and denominator are at most 2^(j+1).
This is a bound on their stored dyadic fields, independent of q's value. -/
theorem unitEndpoint_bound (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (j+1) (unitEndpoint q S j) := by
 have ha:=DyadicSqrtData.trajectory_numerator_lt (normalized q S) j
 have hb:=DyadicSqrtData.trajectory_denominator (normalized q S) j
 have hp:2^j≤2^(j+1):=Nat.pow_le_pow_right (by decide) (by omega)
 change (((DyadicSqrtData.trajectory (normalized q S) j).1+1≤2^(j+1) ∧ 0≤2^(j+1)) ∧
  ((DyadicSqrtData.trajectory (normalized q S) j).2≤2^(j+1) ∧ 0≤2^(j+1)))
 omega

theorem endpoint_bound (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 Bound ((input j q S).length+j+2) (endpoint q S j) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (input_bounds j q S).2 (unitEndpoint_bound q S j)
 unfold endpoint
 convert h using 1

theorem squareS_length (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (RedundantGridTable.encode (squareS S)).length≤width (input j q S).length 0 := by
 have h:=RedundantGridTable.encode_length (squareS_bound j q S)
 unfold width
 omega

theorem normalized_length (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (RedundantGridTable.encode (normalized q S)).length≤width (input j q S).length 0 := by
 have h:=RedundantGridTable.encode_length (normalized_bound j q S)
 unfold width
 omega

theorem division_input_length (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (divisionInput q S).length≤width (input j q S).length 0 := by
 have hs:=RedundantGridTable.encode_length (squareS_bound j q S)
 have hq:=(input_lengths j q S).2.1
 simp only [divisionInput,List.length_append,width]
 omega

theorem unit_input_length (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (unitInput j q S).length≤width (input j q S).length 0 := by
 have hs:=RedundantGridTable.encode_length (normalized_bound j q S)
 have hj:=(input_lengths j q S).1
 simp only [unitInput,List.length_append,width]
 omega

theorem unitEndpoint_length (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (RedundantGridTable.encode (unitEndpoint q S j)).length≤width (input j q S).length j := by
 have h:=RedundantGridTable.encode_length (unitEndpoint_bound q S j)
 unfold width
 omega

theorem product_input_length (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (productInput q S j).length≤width (input j q S).length j := by
 have hu:=RedundantGridTable.encode_length (unitEndpoint_bound q S j)
 have hS:=(input_lengths j q S).2.2
 simp only [productInput,List.length_append,width]
 omega

theorem output_length (j : ℕ) (q S : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (output q S j).length≤width (input j q S).length j := by
 have h:=RedundantGridTable.encode_length (endpoint_bound q S j)
 unfold output width
 omega

theorem width_mono {n N j J : ℕ} (hn:n≤N) (hj:j≤J) : width n j≤width N J := by
 unfold width
 omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtData

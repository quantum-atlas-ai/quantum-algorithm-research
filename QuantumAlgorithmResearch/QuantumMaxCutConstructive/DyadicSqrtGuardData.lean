import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Exact comparison data and linear codec widths for the dyadic square-root
step. Bounds use original stored-field bit lengths, with no cancellation credit
or polynomial bound in the numerical values of the two natural inputs. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtGuardData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def input (q : Frac) (c d : ℕ) := RedundantGridTable.encode q++(natBits c++natBits d)
def square (c : ℕ) := ofNat (c*c)
def product (q : Frac) (d : ℕ) := mul q (square d)
def flag (q : Frac) (c d : ℕ) := RedundantOrder.lt (product q d) (square c)
def productInput (q : Frac) (d : ℕ) := RedundantGridTable.encode q++RedundantGridTable.encode (square d)
def compareInput (q : Frac) (c d : ℕ) := RedundantGridTable.encode (product q d)++RedundantGridTable.encode (square c)
def width (n : ℕ) := 1000*(1+n)

theorem flag_eq_guard (q : Frac) (a b : ℕ) :
 flag q (2*a+1) (2*b)=DyadicSqrtData.guard q (a,b) := rfl

theorem flag_spec (q : Frac) (c d : ℕ) :
 flag q c d=decide (value q*((d:ℚ)*(d:ℚ))<(c:ℚ)*(c:ℚ)) := by
 simp only [flag,product,square,RedundantOrder.lt_spec,value_mul,value_ofNat,Nat.cast_mul]

theorem flag_false_iff (q : Frac) (c d : ℕ) :
 flag q c d=false ↔ (c:ℚ)*(c:ℚ)≤value q*((d:ℚ)*(d:ℚ)) := by
 rw [flag_spec,decide_eq_false_iff_not,not_lt]

theorem flag_tie (q : Frac) (c d : ℕ)
 (h:value q*((d:ℚ)*(d:ℚ))=(c:ℚ)*(c:ℚ)) : flag q c d=false :=
 (flag_false_iff q c d).2 h.ge

theorem component_bits (q : Frac) (c d : ℕ) :
 q.num.1.bits.length≤(input q c d).length ∧ q.num.2.bits.length≤(input q c d).length ∧
 q.den.1.bits.length≤(input q c d).length ∧ q.den.2.bits.length≤(input q c d).length ∧
 c.bits.length≤(input q c d).length ∧ d.bits.length≤(input q c d).length := by
 simp only [input,RedundantGridTable.encode,List.length_append,natBits_length]
 omega

private theorem nat_le_pow_of_bits {x b : ℕ} (h:x.bits.length≤b) : x≤2^b := by
 apply Nat.le_of_lt
 apply Nat.size_le.mp
 rwa [←Nat.size_eq_bits_len]

theorem input_bound (q : Frac) (c d : ℕ) : Bound (input q c d).length q := by
 obtain ⟨h0,h1,h2,h3,_,_⟩:=component_bits q c d
 exact ⟨⟨nat_le_pow_of_bits h0,nat_le_pow_of_bits h1⟩,⟨nat_le_pow_of_bits h2,nat_le_pow_of_bits h3⟩⟩

theorem square_bound {c n : ℕ} (h:c.bits.length≤n) : Bound (3*n) (square c) := by
 apply ofNat_bound
 apply nat_le_pow_of_bits
 have hm:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.product_bits_length c c
 omega

theorem square_length {c n : ℕ} (h:c.bits.length≤n) :
 (RedundantGridTable.encode (square c)).length≤24*n+12 := by
 have hh:=RedundantGridTable.encode_length (square_bound h)
 omega

theorem square_c_length (q : Frac) (c d : ℕ) :
 (RedundantGridTable.encode (square c)).length≤width (input q c d).length := by
 have h:=square_length (component_bits q c d).2.2.2.2.1
 unfold width
 omega

theorem square_d_length (q : Frac) (c d : ℕ) :
 (RedundantGridTable.encode (square d)).length≤width (input q c d).length := by
 have h:=square_length (component_bits q c d).2.2.2.2.2
 unfold width
 omega

theorem product_bound (q : Frac) (c d : ℕ) : Bound (4*(input q c d).length+1) (product q d) := by
 have h:=mul_bound (input_bound q c d) (square_bound (component_bits q c d).2.2.2.2.2)
 unfold product
 convert h using 1;omega

theorem product_length (q : Frac) (c d : ℕ) :
 (RedundantGridTable.encode (product q d)).length≤width (input q c d).length := by
 have h:=RedundantGridTable.encode_length (product_bound q c d)
 unfold width
 omega

theorem product_input_length (q : Frac) (c d : ℕ) :
 (productInput q d).length≤width (input q c d).length := by
 have h:=square_length (component_bits q c d).2.2.2.2.2
 have hq:(RedundantGridTable.encode q).length≤(input q c d).length:=by
  simp only [input,List.length_append];omega
 simp only [productInput,List.length_append,width]
 omega

theorem compare_input_length (q : Frac) (c d : ℕ) :
 (compareInput q c d).length≤width (input q c d).length := by
 have hp:=RedundantGridTable.encode_length (product_bound q c d)
 have hc:=square_length (component_bits q c d).2.2.2.2.1
 simp only [compareInput,List.length_append,width]
 omega

theorem codec_lengths (q : Frac) (c d : ℕ) :
 (RedundantGridTable.encode q).length≤width (input q c d).length ∧
 (natBits c).length≤width (input q c d).length ∧ (natBits d).length≤width (input q c d).length ∧
 (RedundantGridTable.encode (square c)).length≤width (input q c d).length ∧
 (RedundantGridTable.encode (square d)).length≤width (input q c d).length ∧
 (RedundantGridTable.encode (product q d)).length≤width (input q c d).length ∧
 (productInput q d).length≤width (input q c d).length ∧
 (compareInput q c d).length≤width (input q c d).length := by
 refine ⟨?_,?_,?_,square_c_length q c d,square_d_length q c d,product_length q c d,
  product_input_length q c d,compare_input_length q c d⟩
 all_goals simp only [input,List.length_append,width];omega

/-- The next original dyadic state's fields also have a linear codec bound,
without substituting the numerical values a or b for their bit lengths. -/
theorem step_encode_length (q : Frac) (a b : ℕ) :
 (DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b))).length≤
 width (DyadicSqrtData.encode q (a,b)).length := by
 have ha0:=PaidNaturalAffine.output_length 2 0 a
 have ha1:=PaidNaturalAffine.output_length 2 1 a
 have hb:=PaidNaturalAffine.output_length 2 0 b
 have h2:(natBits 2).length=5:=by decide
 have h0:(natBits 0).length=1:=rfl
 have h1:(natBits 1).length=3:=rfl
 simp only [Nat.add_zero,h2,h0,h1] at ha0 ha1 hb
 simp only [DyadicSqrtData.encode,DyadicSqrtData.step,List.length_append,width]
 split_ifs <;> omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtGuardData

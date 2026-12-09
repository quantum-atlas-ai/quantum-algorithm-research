import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalFrameCoordinates
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantOrder
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Exact redundant vector data for the original rational norm and radius.
All field bounds use the original twelve-field codec, without cancellation or
host rational normalization. This module makes no machine-production claim. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

abbrev Vec := Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac
def values (x : Vec) (i : Fin 3) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)
def encode (x : Vec) := RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))
def absFrac (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := if RedundantOrder.negative x then Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x else x
def square (x : Vec) (i : Fin 3) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (x i) (x i)
def normTail (x : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (square x 1) (square x 2)
def norm (x : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (square x 0) (normTail x)
def radiusTail (x : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (absFrac (x 1)) (absFrac (x 2))
def radiusSum (x : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (absFrac (x 0)) (radiusTail x)
def radius (x : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (radiusSum x)
def output (x : Vec) := RedundantGridTable.encode (norm x)++RedundantGridTable.encode (radius x)
def width (n : ℕ) := 10000*(1+n)

theorem absFrac_value (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (absFrac x)=|Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x| := by
 by_cases h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<0
 · simp [absFrac,RedundantOrder.negative_spec,h,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg,abs_of_neg h]
 · simp [absFrac,RedundantOrder.negative_spec,h,abs_of_nonneg (le_of_not_gt h)]

theorem norm_value (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x)=RationalDirectionIntervals.rationalNormSq (values x) := by
 simp only [norm,normTail,square,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,RationalDirectionIntervals.rationalNormSq,Fin.sum_univ_three,values]
 ring

theorem radius_value (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x)=RationalFrameCoordinates.radius (values x) := by
 simp only [radius,radiusSum,radiusTail,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,absFrac_value,RationalFrameCoordinates.radius,Fin.sum_univ_three,values]
 ring

theorem radius_pos (x : Vec) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x) := by
 rw [radius_value]
 exact RationalFrameCoordinates.radius_pos (values x)

theorem norm_le_radius_sq (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x)≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x)^2 := by
 rw [norm_value,radius_value]
 exact RationalFrameCoordinates.radius_bound (values x)

private theorem nat_le_pow_of_bits {a n : ℕ} (h:a.bits.length≤n) : a≤2^n := by
 apply Nat.le_of_lt
 apply Nat.size_le.mp
 rwa [←Nat.size_eq_bits_len]

private theorem codec_bound (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (RedundantGridTable.encode x).length x := by
 refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
 all_goals
  apply nat_le_pow_of_bits
  simp only [RedundantGridTable.encode,List.length_append,natBits_length]
  omega

theorem coordinate_length (x : Vec) (i : Fin 3) : (RedundantGridTable.encode (x i)).length≤(encode x).length := by
 fin_cases i
 · change (RedundantGridTable.encode (x 0)).length≤_
   simp only [encode,List.length_append]
   omega
 · change (RedundantGridTable.encode (x 1)).length≤_
   simp only [encode,List.length_append]
   omega
 · change (RedundantGridTable.encode (x 2)).length≤_
   simp only [encode,List.length_append]
   omega

theorem coordinate_bound (x : Vec) (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (encode x).length (x i) :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (codec_bound (x i)) (coordinate_length x i)

theorem absFrac_bound {n : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound n x) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound n (absFrac x) := by
 unfold absFrac
 split
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound h
 · exact h

theorem abs_bound (x : Vec) (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (encode x).length (absFrac (x i)) :=
 absFrac_bound (coordinate_bound x i)

theorem square_bound (x : Vec) (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*(encode x).length+1) (square x i) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (coordinate_bound x i) (coordinate_bound x i)
 unfold square
 convert h using 1
 omega

theorem normTail_bound (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*(encode x).length+4) (normTail x) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (square_bound x 1) (square_bound x 2)
 unfold normTail
 convert h using 1
 omega

theorem norm_bound (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (6*(encode x).length+7) (norm x) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (square_bound x 0) (normTail_bound x)
 unfold norm
 convert h using 1
 omega

theorem radiusTail_bound (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*(encode x).length+2) (radiusTail x) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (abs_bound x 1) (abs_bound x 2)
 unfold radiusTail
 convert h using 1
 omega

theorem radiusSum_bound (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (3*(encode x).length+4) (radiusSum x) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (abs_bound x 0) (radiusTail_bound x)
 unfold radiusSum
 convert h using 1
 omega

theorem radius_bound (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (3*(encode x).length+7) (radius x) := by
 have h1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound 1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1):=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide)
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound h1 (radiusSum_bound x)
 unfold radius
 convert h using 1
 omega

theorem abs_length (x : Vec) (i : Fin 3) :
 (RedundantGridTable.encode (absFrac (x i))).length≤width (encode x).length := by
 have h:=RedundantGridTable.encode_length (abs_bound x i)
 unfold width
 omega

theorem square_length (x : Vec) (i : Fin 3) :
 (RedundantGridTable.encode (square x i)).length≤width (encode x).length := by
 have h:=RedundantGridTable.encode_length (square_bound x i)
 unfold width
 omega

theorem normTail_length (x : Vec) : (RedundantGridTable.encode (normTail x)).length≤width (encode x).length := by
 have h:=RedundantGridTable.encode_length (normTail_bound x)
 unfold width
 omega

theorem norm_length (x : Vec) : (RedundantGridTable.encode (norm x)).length≤width (encode x).length := by
 have h:=RedundantGridTable.encode_length (norm_bound x)
 unfold width
 omega

theorem radiusTail_length (x : Vec) : (RedundantGridTable.encode (radiusTail x)).length≤width (encode x).length := by
 have h:=RedundantGridTable.encode_length (radiusTail_bound x)
 unfold width
 omega

theorem radiusSum_length (x : Vec) : (RedundantGridTable.encode (radiusSum x)).length≤width (encode x).length := by
 have h:=RedundantGridTable.encode_length (radiusSum_bound x)
 unfold width
 omega

theorem radius_length (x : Vec) : (RedundantGridTable.encode (radius x)).length≤width (encode x).length := by
 have h:=RedundantGridTable.encode_length (radius_bound x)
 unfold width
 omega

theorem output_length (x : Vec) : (output x).length≤width (encode x).length := by
 have hn:=RedundantGridTable.encode_length (norm_bound x)
 have hr:=RedundantGridTable.encode_length (radius_bound x)
 simp only [output,List.length_append,width]
 omega

theorem width_mono {m n : ℕ} (h:m≤n) : width m≤width n := by unfold width;omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData

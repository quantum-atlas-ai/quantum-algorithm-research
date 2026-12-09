import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefixCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! An actual upper norm from the original count and twelve vector fields.
The natural prefix is really retained while norm and radius are produced.
Their actual output becomes the existing scaled square-root machine's input.
No prepared norm, radius, count copy, framing, or child run is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormUpperResources
open VectorNormRadiusData
structure Constants where
 vector : VectorNormRadiusResources.Constants
 vectorCoef : ℕ
 sqrt : ScaledDyadicSqrtResources.Constants

def input (j : ℕ) (x : Vec) := natBits j++encode x
def endpoint (x : Vec) (j : ℕ) := ScaledDyadicSqrtData.endpoint (norm x) (radius x) j
def output (j : ℕ) (x : Vec) := RedundantGridTable.encode (endpoint x j)
def vectorTime (P : Constants) (n : ℕ) := P.vectorCoef*VectorNormRadiusResources.sizeBudget P.vector n
def prefixSize (P : Constants) (n : ℕ) := PaidNaturalPrefixCall.sizeBudget n (width n) (vectorTime P n)
def sqrtSize (P : Constants) (n j : ℕ) := ScaledDyadicSqrtResources.sizeBudget P.sqrt (n+width n) j
def sizeBudget (P : Constants) (n j : ℕ) := prefixSize P n+sqrtSize P n j+1

theorem input_lengths (j : ℕ) (x : Vec) :
 (natBits j).length≤(input j x).length ∧ (encode x).length≤(input j x).length := by
 simp only [input,List.length_append]
 omega

theorem intermediate_length (j : ℕ) (x : Vec) :
 (ScaledDyadicSqrtData.input j (norm x) (radius x)).length ≤ (input j x).length+width (input j x).length := by
 have hw:=VectorNormRadiusData.output_length x
 have hm:=width_mono (input_lengths j x).2
 have hj:=(input_lengths j x).1
 have hn: (natBits j).length+(VectorNormRadiusData.output x).length≤(input j x).length+width (input j x).length := by
  omega
 simpa only [ScaledDyadicSqrtData.input,VectorNormRadiusData.output,List.length_append] using hn

theorem endpoint_value (x : Vec) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j)=
 RationalDirectionIntervals.upperNorm (values x) (RationalFrameCoordinates.radius (values x)) j := by
 rw [endpoint,ScaledDyadicSqrtData.endpoint_value,norm_value,radius_value]
 rfl

theorem endpoint_pos (x : Vec) (j : ℕ) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j) := by
 change 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (radius x)
  (DyadicSqrtColdUpper.endpoint (ScaledDyadicSqrtData.normalized (norm x) (radius x)) j))
 rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul]
 exact mul_pos (radius_pos x) (DyadicSqrtColdUpper.endpoint_pos _ j)

theorem endpoint_accuracy (x : Vec) (j : ℕ) :
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt (RationalDirectionIntervals.rationalNormSq (values x):ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt (RationalDirectionIntervals.rationalNormSq (values x):ℝ) ≤
  (RationalFrameCoordinates.radius (values x):ℝ)/(2:ℝ)^j := by
 have hn:0≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x):=by
  rw [norm_value]
  exact RationalDirectionIntervals.rationalNormSq_nonneg _
 have hb:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x)≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x)*Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x):=by
  simpa only [pow_two] using norm_le_radius_sq x
 have h:=ScaledDyadicSqrtData.endpoint_accuracy (norm x) (radius x) j (radius_pos x) hn hb
 simpa only [endpoint,norm_value,radius_value] using And.intro h.2.2.2.1 h.2.2.2.2

/-- One fixed machine precedes every original vector and runtime count. The
parent pays prefix preservation and the complete scaled machine on the actual
produced norm/radius input, retaining every nested simulation cost. -/
theorem raw_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (output j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) := by
 obtain ⟨qV,PV,CV,V,hCV,hV⟩:=VectorNormRadiusResources.raw_output
 obtain ⟨qL,CL,L,hCL,hL⟩:=PaidNaturalPrefixCall.raw_lift V
 obtain ⟨qS,PS,CS,S,hCS,hS⟩:=ScaledDyadicSqrtResources.raw_upper
 let P:Constants:=⟨PV,CV,PS⟩
 let coef:=CL+CS+1
 refine ⟨(qL+1)+qS,P,coef,@composeMachine qL qS L S,by dsimp [coef];omega,?_⟩
 intro j x
 let n:=(input j x).length
 let U:=prefixSize P n
 let W:=sqrtSize P n j
 let B:=sizeBudget P n j
 have hv:=hV x
 have hl:=hL j (encode x) (VectorNormRadiusData.output x) _ _ hv
 have hc:CV*VectorNormRadiusResources.sizeBudget PV (encode x).length≤vectorTime P n:=
  Nat.mul_le_mul_left CV (VectorNormRadiusResources.sizeBudget_mono PV (input_lengths j x).2)
 have ho:(VectorNormRadiusData.output x).length≤width n:=
  (VectorNormRadiusData.output_length x).trans (width_mono (input_lengths j x).2)
 have hf:=PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) ho hc
 have hlf:=Nat.mul_le_mul_left CL hf
 have hleft:Runs L (input j x) (ScaledDyadicSqrtData.input j (norm x) (radius x)) (CL*U) (CL*U):=
  runs_mono hl hlf hlf
 have hs:=hS j (norm x) (radius x)
 have hsf:=Nat.mul_le_mul_left CS (ScaledDyadicSqrtResources.sizeBudget_mono PS (i:=j) (j:=j) (intermediate_length j x) le_rfl)
 have hright:Runs S (ScaledDyadicSqrtData.input j (norm x) (radius x)) (output j x) (CS*W) (CS*W):=
  runs_mono hs hsf hsf
 have hu:U≤B:=by dsimp [B,sizeBudget];omega
 have hw:W≤B:=by dsimp [B,sizeBudget];omega
 have hb:1≤B:=by dsimp [B,sizeBudget];omega
 have ht:CL*U+CS*W+1≤coef*B:=by
  calc
   _≤CL*B+CS*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hu) (Nat.mul_le_mul_left CS hw)) hb
   _=coef*B:=by dsimp [coef];ring
 have hsl:CL*U≤coef*B:=by omega
 have hsr:CS*W≤coef*B:=by omega
 exact compose_runs L S _ _ _ _ _ _ _ _ _ hleft hright ht hsl hsr

theorem raw_accurate_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (output j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j)=
  RationalDirectionIntervals.upperNorm (values x) (RationalFrameCoordinates.radius (values x)) j ∧
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j) ∧
 0≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt (RationalDirectionIntervals.rationalNormSq (values x):ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt (RationalDirectionIntervals.rationalNormSq (values x):ℝ)≤
  (RationalFrameCoordinates.radius (values x):ℝ)/(2:ℝ)^j := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_upper
 exact ⟨states,P,coef,M,hcoef,fun j x=>⟨hM j x,endpoint_value x j,endpoint_pos x j,endpoint_accuracy x j⟩⟩

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m≤n) (hi:i≤j) :
 sizeBudget P m i≤ sizeBudget P n j := by
 have hv:vectorTime P m≤vectorTime P n:=Nat.mul_le_mul_left P.vectorCoef (VectorNormRadiusResources.sizeBudget_mono P.vector hm)
 have hp:prefixSize P m≤prefixSize P n:=PaidNaturalPrefixCall.sizeBudget_mono hm (width_mono hm) hv
 have hs:sqrtSize P m i≤ sqrtSize P n j:=ScaledDyadicSqrtResources.sizeBudget_mono P.sqrt (Nat.add_le_add hm (width_mono hm)) hi
 unfold sizeBudget
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormUpperResources

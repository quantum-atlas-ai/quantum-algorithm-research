import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalFrameData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! A stored rational accuracy and original frame data use an actually
producible finer reciprocal. The codes need not equal the codes at z itself. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := ReciprocalFrameData.Vec

def body (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := RedundantGridTable.encode rho++VectorNormRadiusData.encode x
def input (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := GaussianCodec.encode (z,rho)++VectorNormRadiusData.encode x
def N (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := DyadicAccuracyData.denominator z
def prepared (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := ReciprocalFrameData.input (N z) rho x
def preparedWidth (n : ℕ) := 2*n+9
def codes (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := ReciprocalFrameData.codes (N z) rho x
noncomputable def phase (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := ReciprocalFrameData.phase (N z) rho x
def word {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :=
 FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (codes z rho x))
def wireInput (w : ℕ) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := natBits w++input z rho x

theorem input_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : input z rho x =
 RedundantGridTable.encode z++body rho x := by
 simp only [input,body,GaussianCodec.encode,List.append_assoc]

theorem prepared_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : prepared z rho x=natBits (N z)++body rho x := rfl

theorem input_components (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (RedundantGridTable.encode z).length ≤ (input z rho x).length ∧
 (body rho x).length ≤ (input z rho x).length := by
 rw [input_eq]
 simp only [List.length_append]
 omega

theorem prepared_length (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (prepared z rho x).length ≤ preparedWidth (input z rho x).length := by
 have hn:=DyadicAccuracyResources.output_length z
 simp only [prepared_eq,input_eq,List.length_append,preparedWidth,N] at hn ⊢
 omega

theorem preparedWidth_mono {m n : ℕ} (h:m≤n) : preparedWidth m ≤ preparedWidth n := by
 unfold preparedWidth
 omega

theorem codes_eq_original (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : codes z rho x =
 RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) :=
 ReciprocalFrameData.codes_eq_frame (N z) rho x

theorem compile_frame (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖phase z rho x‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes z rho x)-phase z rho x •
  spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖ < (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
 ((codes z rho x).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by
 have h:=ReciprocalFrameData.compile_frame (N z) rho x (DyadicAccuracyData.denominator_pos z) hρ hx
 have hcast : ((1/(N z:ℚ)):ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by exact_mod_cast (DyadicAccuracyData.finer z hz).2
 have hf : (1:ℝ)/(N z:ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hcast
 have hl:((codes z rho x).length:ℚ)<288*(N z:ℚ):=by exact_mod_cast h.2.2
 have hb:=DyadicAccuracyData.denominator_le z hz hz1
 have hm:=mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ)≤288)
 have he : (288:ℚ)*(4/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z)=1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by ring
 exact ⟨h.1,lt_of_lt_of_le h.2.1 hf,lt_of_lt_of_le hl (he ▸ hm)⟩

theorem compile_wire_density {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec)
 (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho x))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
 have h:=ReciprocalFrameData.compile_wire_density w (N z) rho x (DyadicAccuracyData.denominator_pos z) hρ hx ψ hψ
 have hcast : ((1/(N z:ℚ)):ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by exact_mod_cast (DyadicAccuracyData.finer z hz).2
 have hf : (1:ℝ)/(N z:ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hcast
 have hf2 : (2:ℝ)/(N z:ℝ) ≤ 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤2)
 exact lt_of_lt_of_le h hf2
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameData

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Original stored accuracy and Schmidt parameters with the actual finer
dyadic reciprocal. No prepared index or matrix is an input. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSchmidtData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := SchmidtReciprocalData.Vec

def body (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := RedundantGridTable.encode rho++
 (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)
def input (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := GaussianCodec.encode (z,rho)++
 (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)
def N (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := DyadicAccuracyData.denominator z
def prepared (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := SchmidtReciprocalData.input (N z) rho x y
def preparedWidth (n : ℕ) := 2*n+9
def codes (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := SchmidtReciprocalData.codes (N z) rho x y
noncomputable def phase (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := SchmidtReciprocalData.phase (N z) rho x y
def word {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :=
 FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (codes z rho x y))
def wireInput (w : ℕ) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := natBits w++input z rho x y

theorem input_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : input z rho x y =
 RedundantGridTable.encode z++body rho x y := by
 simp only [input,body,GaussianCodec.encode,List.append_assoc]

theorem prepared_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : prepared z rho x y =
 natBits (N z)++body rho x y := rfl

theorem input_components (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (RedundantGridTable.encode z).length ≤ (input z rho x y).length ∧
 (body rho x y).length ≤ (input z rho x y).length := by
 rw [input_eq]
 simp only [List.length_append]
 omega

theorem prepared_length (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (prepared z rho x y).length ≤ preparedWidth (input z rho x y).length := by
 have hn:=DyadicAccuracyResources.output_length z
 simp only [prepared_eq,input_eq,List.length_append,preparedWidth,N] at hn ⊢
 omega

theorem preparedWidth_mono {m n : ℕ} (h:m≤n) : preparedWidth m ≤ preparedWidth n := by
 unfold preparedWidth
 omega

theorem codes_eq_original (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : codes z rho x y =
 RationalSchmidtCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) :=
 SchmidtReciprocalData.codes_eq_schmidt (N z) rho x y

theorem compile_schmidt (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 ‖phase z rho x y‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes z rho x y)-phase z rho x y •
  UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
   (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖ < (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
 ((codes z rho x y).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by
 have h:=SchmidtReciprocalData.compile_schmidt (N z) rho x y (DyadicAccuracyData.denominator_pos z) hρ hx hy hg
 have hcast : ((1/(N z:ℚ)):ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by exact_mod_cast (DyadicAccuracyData.finer z hz).2
 have hf : (1:ℝ)/(N z:ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hcast
 have hl:((codes z rho x y).length:ℚ)<288*(N z:ℚ):=by exact_mod_cast h.2.2
 have hb:=DyadicAccuracyData.denominator_le z hz hz1
 have hm:=mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ)≤288)
 have he : (288:ℚ)*(4/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z)=1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by ring
 exact ⟨h.1,lt_of_lt_of_le h.2.1 hf,lt_of_lt_of_le hl (he ▸ hm)⟩

theorem compile_wire_density {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
 (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho x y))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
 have h:=SchmidtReciprocalData.compile_wire_density w (N z) rho x y (DyadicAccuracyData.denominator_pos z) hρ hx hy hg ψ hψ
 have hcast : ((1/(N z:ℚ)):ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by exact_mod_cast (DyadicAccuracyData.finer z hz).2
 have hf : (1:ℝ)/(N z:ℝ) ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hcast
 have hf2 : (2:ℝ)/(N z:ℝ) ≤ 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤2)
 exact lt_of_lt_of_le h hf2
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSchmidtData

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonSignedVectorData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Original accuracy, radius, actual singleton branch bit and vector. The
frame codes use the physically producible signed vector and finer reciprocal. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := DyadicFrameData.Vec

def input (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) :=
 GaussianCodec.encode (z,rho)++SingletonSignedVectorData.input b x
def signed (b : Bool) (x : Vec) := SingletonSignedVectorData.signed b x
def label (b : Bool) := SingletonSignedVectorData.label b
def prepared (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) := DyadicFrameData.input z rho (signed b x)
def preparedWidth (n : ℕ) := n
def N (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := DyadicAccuracyData.denominator z
def codes (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) := DyadicFrameData.codes z rho (signed b x)
noncomputable def phase (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) := DyadicFrameData.phase z rho (signed b x)
def word {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) :=
 FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (codes z rho b x))
def wireInput (w : ℕ) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) := natBits w++input z rho b x

theorem input_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) : input z rho b x =
 RedundantGridTable.encode z++(RedundantGridTable.encode rho++SingletonSignedVectorData.input b x) := by
 simp only [input,GaussianCodec.encode,List.append_assoc]

theorem prepared_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) : prepared z rho b x =
 RedundantGridTable.encode z++(RedundantGridTable.encode rho++SingletonSignedVectorData.output b x) := by
 simp only [prepared,DyadicFrameData.input,GaussianCodec.encode,SingletonSignedVectorData.output,signed,List.append_assoc]

theorem input_components (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) :
 (RedundantGridTable.encode z).length ≤ (input z rho b x).length ∧
 (RedundantGridTable.encode rho).length ≤ (input z rho b x).length ∧
 (SingletonSignedVectorData.input b x).length ≤ (input z rho b x).length := by
 simp only [input_eq,List.length_append]
 omega

theorem prepared_length (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) :
 (prepared z rho b x).length ≤ preparedWidth (input z rho b x).length := by
 rw [prepared_eq,input_eq]
 simp only [List.length_append,preparedWidth,SingletonSignedVectorData.input_length]
 omega

theorem preparedWidth_mono {m n : ℕ} (h:m≤n) : preparedWidth m ≤ preparedWidth n := h

theorem codes_eq_original (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec) : codes z rho b x =
 RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (label b)) := by
 rw [codes,DyadicFrameData.codes_eq_original]
 simp only [signed,SingletonSignedVectorData.values_signed]
 rfl

theorem compile_singleton (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec)
 (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖phase z rho b x‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes z rho b x)-phase z rho b x •
  UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b)‖ < (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
 ((codes z rho b x).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by
 have hs : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values (signed b x)) := by
  simpa only [signed,SingletonSignedVectorData.norm_signed] using hx
 have h:=DyadicFrameData.compile_frame z rho (signed b x) hz hz1 hρ hs
 dsimp only [signed] at h
 rw [SingletonSignedVectorData.singleton_target b x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) hρ hx] at h
 exact h

theorem compile_wire_density {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec)
 (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho b x))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
 have hs : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values (signed b x)) := by
  simpa only [signed,SingletonSignedVectorData.norm_signed] using hx
 have h:=DyadicFrameData.compile_wire_density w z rho (signed b x) hz hρ hs ψ hψ
 dsimp only [signed] at h
 rw [SingletonSignedVectorData.singleton_target b x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) hρ hx] at h
 exact h
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameData

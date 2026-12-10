import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! One actual original singleton fair-bit block and vector, with original
accuracy and radius. The branch bit is the original counted result, not an
additional input or a new independent random choice. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SampledSingletonData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := SingletonFrameData.Vec

def bit (a : ℕ) (bits : Reg a) := SingletonCoinPrefixData.bit a bits
def label (a : ℕ) (bits : Reg a) := DyadicSingletonPreparation.coinLabel a bits
def input (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 GaussianCodec.encode (z,rho)++SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x)
def prepared (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 SingletonFrameData.input z rho (bit a bits) x
def preparedWidth (n : ℕ) := n
def N (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := DyadicAccuracyData.denominator z
def codes (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 SingletonFrameData.codes z rho (bit a bits) x
noncomputable def phase (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 SingletonFrameData.phase z rho (bit a bits) x
def word {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (codes z rho a bits x))
def wireInput (w : ℕ) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 natBits w++input z rho a bits x

theorem input_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) : input z rho a bits x =
 GaussianCodec.encode (z,rho)++SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x) := rfl

theorem prepared_eq (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) : prepared z rho a bits x =
 GaussianCodec.encode (z,rho)++SingletonCoinPrefixData.output a bits (VectorNormRadiusData.encode x) := by
 rfl

theorem input_components (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :
 (GaussianCodec.encode (z,rho)).length ≤ (input z rho a bits x).length ∧
 (SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x)).length ≤ (input z rho a bits x).length := by
 simp only [input,List.length_append]
 omega

theorem prepared_length (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :
 (prepared z rho a bits x).length ≤ preparedWidth (input z rho a bits x).length := by
 rw [prepared_eq,input_eq]
 simp only [List.length_append,preparedWidth]
 have h:=SingletonCoinPrefixData.output_length_le a bits (VectorNormRadiusData.encode x)
 omega

theorem preparedWidth_mono {m n : ℕ} (h:m≤n) : preparedWidth m ≤ preparedWidth n := h

theorem label_eq (a : ℕ) (bits : Reg a) : SingletonFrameData.label (bit a bits)=label a bits :=
 SingletonSignedVectorData.label_counted a bits

theorem codes_eq_original (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) : codes z rho a bits x =
 RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (label a bits)) := by
 rw [codes,SingletonFrameData.codes_eq_original,label_eq]
 rfl

theorem compile_singleton (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec)
 (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖phase z rho a bits x‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes z rho a bits x)-phase z rho a bits x •
  UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label a bits)‖ < (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
 ((codes z rho a bits x).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := by
 have h:=SingletonFrameData.compile_singleton z rho (bit a bits) x hz hz1 hρ hx
 rw [label_eq] at h
 exact h

theorem compile_wire_density {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec)
 (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho a bits x))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label a bits))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) := by
 have h:=SingletonFrameData.compile_wire_density w z rho (bit a bits) x hz hρ hx ψ hψ
 rw [label_eq] at h
 exact h
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SampledSingletonData

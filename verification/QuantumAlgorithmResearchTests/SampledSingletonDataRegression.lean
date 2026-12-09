import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SampledSingletonData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SampledSingletonDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SampledSingletonData

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) : input z rho a bits x =
 GaussianCodec.encode (z,rho)++SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x) := input_eq z rho a bits x
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) : prepared z rho a bits x =
 GaussianCodec.encode (z,rho)++SingletonCoinPrefixData.output a bits (VectorNormRadiusData.encode x) := prepared_eq z rho a bits x
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :
 (prepared z rho a bits x).length ≤ (input z rho a bits x).length := prepared_length z rho a bits x
example (a : ℕ) (bits : Reg a) : SingletonFrameData.label (bit a bits)=DyadicSingletonPreparation.coinLabel a bits := label_eq a bits
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) : codes z rho a bits x =
 RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (DyadicSingletonPreparation.coinLabel a bits)) := codes_eq_original z rho a bits x

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖phase z rho a bits x‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes z rho a bits x)-phase z rho a bits x •
  UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
   (DyadicSingletonPreparation.coinLabel a bits)‖ < (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
 ((codes z rho a bits x).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := compile_singleton z rho a bits x hz hz1 hρ hx

example {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho a bits x))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
    (DyadicSingletonPreparation.coinLabel a bits))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) :=
 compile_wire_density w z rho a bits x hz hρ hx ψ hψ
end QuantumAlgorithmResearchTests.SampledSingletonDataRegression

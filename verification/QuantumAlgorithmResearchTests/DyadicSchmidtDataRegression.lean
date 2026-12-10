import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSchmidtData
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
namespace QuantumAlgorithmResearchTests.DyadicSchmidtDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicSchmidtData

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : input z rho x y = RedundantGridTable.encode z++
 (RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) := input_eq z rho x y
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : prepared z rho x y =
 natBits (DyadicAccuracyData.denominator z)++body rho x y := prepared_eq z rho x y
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (prepared z rho x y).length ≤ 2*(input z rho x y).length+9 := prepared_length z rho x y
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : codes z rho x y =
 RationalSchmidtCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) := codes_eq_original z rho x y

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hz1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 ‖phase z rho x y‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes z rho x y)-phase z rho x y •
  UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
   (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖ < (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
 ((codes z rho x y).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z := compile_schmidt z rho x y hz hz1 hρ hx hy hg

example {d : ℕ} (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (hz:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho x y))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) :=
 compile_wire_density w z rho x y hz hρ hx hy hg ψ hψ
end QuantumAlgorithmResearchTests.DyadicSchmidtDataRegression

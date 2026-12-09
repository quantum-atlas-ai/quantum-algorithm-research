import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSchmidtResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.DyadicSchmidtResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicSchmidtData

-- Actual production from the original rational accuracy, radius and vectors.
example :
 ∃ (states : ℕ) (P : DyadicSchmidtResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec), Runs M (input z rho x y)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (RationalSchmidtCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))))
  (coef*DyadicSchmidtResources.sizeBudget P (input z rho x y).length z)
  (coef*DyadicSchmidtResources.sizeBudget P (input z rho x y).length z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=DyadicSchmidtResources.raw_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro z rho x y
 rw [←codes_eq_original]
 change Runs M (input z rho x y) (DyadicSchmidtResources.word (0:Fin 1) z rho x y) _ _
 exact hM z rho x y

-- The wire is part of the real input and the machine is selected once.
example :
 ∃ (states : ℕ) (P : DyadicSchmidtResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec),
 Runs M (natBits w.val++(RedundantGridTable.encode z++body rho x y))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (RationalSchmidtCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))))
  (coef*DyadicSchmidtResources.wireBudget P (DyadicSchmidtResources.wireInput w.val z rho x y).length z)
  (coef*DyadicSchmidtResources.wireBudget P (DyadicSchmidtResources.wireInput w.val z rho x y).length z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=DyadicSchmidtResources.raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho x y
 rw [←input_eq,←codes_eq_original]
 change Runs M (DyadicSchmidtResources.wireInput w.val z rho x y) (DyadicSchmidtResources.word w z rho x y) _ _
 exact hM d w z rho x y

-- Total runs and decoding precede the quality assumptions. The density
-- guarantee quantifies over every normalized, possibly entangled state.
example :
 ∃ (states : ℕ) (P : DyadicSchmidtResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec),
 Runs M (DyadicSchmidtResources.wireInput w.val z rho x y) (DyadicSchmidtResources.word w z rho x y)
  (coef*DyadicSchmidtResources.wireBudget P (DyadicSchmidtResources.wireInput w.val z rho x y).length z)
  (coef*DyadicSchmidtResources.wireBudget P (DyadicSchmidtResources.wireInput w.val z rho x y).length z) ∧
 FiniteAlgorithmContract.decodeWord d (DyadicSchmidtResources.word w z rho x y)=
  some (LocalMacroCompiler.onWire w (codes z rho x y)) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1 → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
  ‖phase z rho x y‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho x y)-phase z rho x y •
   UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖<(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
  ((codes z rho x y).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho x y))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
      (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ)) :=
 DyadicSchmidtResources.raw_wire_certified

example (P : DyadicSchmidtResources.WireConstants) {m n : ℕ} (h:m≤n) (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 DyadicSchmidtResources.wireBudget P m z ≤ DyadicSchmidtResources.wireBudget P n z :=
 DyadicSchmidtResources.wireBudget_mono P h z
end QuantumAlgorithmResearchTests.DyadicSchmidtResourcesRegression

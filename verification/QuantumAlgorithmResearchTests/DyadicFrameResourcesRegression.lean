import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameResources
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
namespace QuantumAlgorithmResearchTests.DyadicFrameResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicFrameData

-- Original inputs really produce the original frame codes at the finer 1/N.
example :
 ∃ (states : ℕ) (P : DyadicFrameResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec), Runs M (input z rho x)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x))))
  (coef*DyadicFrameResources.sizeBudget P (input z rho x).length z)
  (coef*DyadicFrameResources.sizeBudget P (input z rho x).length z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=DyadicFrameResources.raw_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro z rho x
 have h:=hM z rho x
 change Runs M (input z rho x) (FiniteAlgorithmContract.wordBits
  (LocalMacroCompiler.onWire (0:Fin 1) (codes z rho x))) _ _ at h
 rw [codes_eq_original] at h
 exact h

-- The selected wire is really retained as part of the input tape.
example :
 ∃ (states : ℕ) (P : DyadicFrameResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec),
 Runs M (natBits w.val++(RedundantGridTable.encode z++body rho x))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x))))
  (coef*DyadicFrameResources.wireBudget P (DyadicFrameResources.wireInput w.val z rho x).length z)
  (coef*DyadicFrameResources.wireBudget P (DyadicFrameResources.wireInput w.val z rho x).length z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=DyadicFrameResources.raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho x
 have h:=hM d w z rho x
 change Runs M (natBits w.val++input z rho x) (FiniteAlgorithmContract.wordBits
  (LocalMacroCompiler.onWire w (codes z rho x))) _ _ at h
 rw [input_eq,codes_eq_original] at h
 exact h

-- Decode and all quality guarantees refer to the same fixed actual machine.
example :
 ∃ (states : ℕ) (P : DyadicFrameResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec),
 Runs M (DyadicFrameResources.wireInput w.val z rho x) (DyadicFrameResources.word w z rho x)
  (coef*DyadicFrameResources.wireBudget P (DyadicFrameResources.wireInput w.val z rho x).length z)
  (coef*DyadicFrameResources.wireBudget P (DyadicFrameResources.wireInput w.val z rho x).length z) ∧
 FiniteAlgorithmContract.decodeWord d (DyadicFrameResources.word w z rho x)=
  some (LocalMacroCompiler.onWire w (codes z rho x)) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1 → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  ‖phase z rho x‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho x)-phase z rho x •
   spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖<(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
  ((codes z rho x).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho x))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ)) :=
 DyadicFrameResources.raw_wire_certified

example (P : DyadicFrameResources.WireConstants) {m n : ℕ} (h:m≤n) (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 DyadicFrameResources.wireBudget P m z ≤ DyadicFrameResources.wireBudget P n z :=
 DyadicFrameResources.wireBudget_mono P h z
end QuantumAlgorithmResearchTests.DyadicFrameResourcesRegression

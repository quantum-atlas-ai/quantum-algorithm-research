import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameResources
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
namespace QuantumAlgorithmResearchTests.SingletonFrameResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SingletonFrameData

-- The branch bit is the actual counted singleton convention, including both labels.
example : label true=0 := rfl
example : label false=1 := rfl
example (a : ℕ) (bits : Reg a) :
 label ((FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1)=
 DyadicSingletonPreparation.coinLabel a bits := SingletonSignedVectorData.label_counted a bits

-- Exact original codes at the internally computed finer reciprocal.
example :
 ∃ (states : ℕ) (P : SingletonFrameResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec), Runs M (input z rho b x)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (label b)))))
  (coef*SingletonFrameResources.sizeBudget P (input z rho b x).length z)
  (coef*SingletonFrameResources.sizeBudget P (input z rho b x).length z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=SingletonFrameResources.raw_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro z rho b x
 have h:=hM z rho b x
 change Runs M (input z rho b x) (FiniteAlgorithmContract.wordBits
  (LocalMacroCompiler.onWire (0:Fin 1) (codes z rho b x))) _ _ at h
 rw [codes_eq_original] at h
 exact h

-- The actual runtime wire and branch bit are both part of the input tape.
example :
 ∃ (states : ℕ) (P : SingletonFrameResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec),
 Runs M (natBits w.val++(RedundantGridTable.encode z++
   (RedundantGridTable.encode rho++SingletonSignedVectorData.input b x)))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (label b)))))
  (coef*SingletonFrameResources.wireBudget P (SingletonFrameResources.wireInput w.val z rho b x).length z)
  (coef*SingletonFrameResources.wireBudget P (SingletonFrameResources.wireInput w.val z rho b x).length z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=SingletonFrameResources.raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho b x
 have h:=hM d w z rho b x
 change Runs M (natBits w.val++input z rho b x) (FiniteAlgorithmContract.wordBits
  (LocalMacroCompiler.onWire w (codes z rho b x))) _ _ at h
 rw [input_eq,codes_eq_original] at h
 exact h

-- Every conclusion, including singletonGate on a possibly entangled input,
-- concerns the same fixed machine and the same actual emitted bytes.
example :
 ∃ (states : ℕ) (P : SingletonFrameResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (x : Vec),
 Runs M (SingletonFrameResources.wireInput w.val z rho b x) (SingletonFrameResources.word w z rho b x)
  (coef*SingletonFrameResources.wireBudget P (SingletonFrameResources.wireInput w.val z rho b x).length z)
  (coef*SingletonFrameResources.wireBudget P (SingletonFrameResources.wireInput w.val z rho b x).length z) ∧
 FiniteAlgorithmContract.decodeWord d (SingletonFrameResources.word w z rho b x)=
  some (LocalMacroCompiler.onWire w (codes z rho b x)) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1 → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  ‖phase z rho b x‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho b x)-phase z rho b x •
   UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b)‖<(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
  ((codes z rho b x).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho b x))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ)) :=
 SingletonFrameResources.raw_wire_certified

example (P : SingletonFrameResources.WireConstants) {m n : ℕ} (h:m≤n) (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 SingletonFrameResources.wireBudget P m z ≤ SingletonFrameResources.wireBudget P n z :=
 SingletonFrameResources.wireBudget_mono P h z
end QuantumAlgorithmResearchTests.SingletonFrameResourcesRegression

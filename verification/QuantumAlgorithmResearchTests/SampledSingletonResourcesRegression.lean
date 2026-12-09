import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SampledSingletonResources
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
namespace QuantumAlgorithmResearchTests.SampledSingletonResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SampledSingletonData
open SampledSingletonResources (WireConstants PreparationConstants wireBudget raw_wire_word raw_wire_certified
 preparationSize preparationCoef preparationSize_eighth)

-- The length is a real natural-code prefix and the fair bits are in their
-- original most-significant-first order; the vector immediately follows.
example (w : ℕ) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec) :
 wireInput w z rho a bits x = natBits w++(GaussianCodec.encode (z,rho)++
  (natBits a++(List.ofFn bits++VectorNormRadiusData.encode x))) := rfl

example (bits : Reg 0) : label 0 bits=1 := by
 have hb : (FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF 0 bits).1=false := by
  rw [←SingletonCoinScanData.output_eq_counted 0 bits]
  simp only [List.ofFn_zero,SingletonCoinScanData.output_nil]
 simp only [label,DyadicSingletonPreparation.coinLabel,hb,Bool.false_eq_true,↓reduceIte]

-- The actual same emitted word is the original frame code at 1/N with the
-- original counted coinLabel; it is not asserted equal to the code at ζ.
example :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec),
 Runs M (wireInput w.val z rho a bits x)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (RationalFrameCoordinates.codes (1/(N z:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (DyadicSingletonPreparation.coinLabel a bits)))))
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z)
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho a bits x
 have h:=hM d w z rho a bits x
 change Runs M (wireInput w.val z rho a bits x)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (codes z rho a bits x))) _ _ at h
 rw [codes_eq_original] at h
 exact h

-- Quality, exact decoding and physical execution concern the same word.
example :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : Vec),
 Runs M (wireInput w.val z rho a bits x) (word w z rho a bits x)
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z)
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z) ∧
 FiniteAlgorithmContract.decodeWord d (word w z rho a bits x)=
  some (LocalMacroCompiler.onWire w (codes z rho a bits x)) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z≤1 → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  ‖phase z rho a bits x‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho a bits x)-phase z rho a bits x •
   UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label a bits)‖<(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ) ∧
  ((codes z rho a bits x).length:ℚ)<1152/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho a bits x))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label a bits))) ψ)).traceNorm < 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z:ℝ)) :=
 raw_wire_certified

example (P : PreparationConstants) (n : ℕ) :
 preparationSize P n ≤ preparationCoef P*(1+n)^8 := preparationSize_eighth P n
end QuantumAlgorithmResearchTests.SampledSingletonResourcesRegression

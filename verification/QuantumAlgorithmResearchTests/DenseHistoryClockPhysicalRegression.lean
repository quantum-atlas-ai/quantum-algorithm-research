import QuantumAlgorithmResearch.DenseHistory.ClockPaidReadout
import QuantumAlgorithmResearch.DenseHistory.DyadicClockPulses
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteSharedFrame
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEnvironment
import QuantumAlgorithmResearch.DenseHistory.FinitePredicateControl
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Consumers of emitted clock words, physical Born events and shared work.
The predicate error covers all source/passive amplitudes and flag leakage.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryClockPhysicalRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open QuantumAlgorithmResearch.RitzQuantumAccess
open FilteredEvolution FilteredEvolution.Clock PauliFiniteZeroFrame
open scoped Matrix.Norms.L2Operator

-- The executable clock coefficient has no arbitrary rational-rotation tag.
example (q m d b s : ℕ) (primitive : Bool)
    (t : Fin (q1ComputedMeanWires (clockWeightProgram q m d b primitive)+s))
    (z : GaussianRat) :
    Instruction.rotate t z ∉ ClockNativeDiscrete.clockInstructions q m d b primitive s :=
  ClockNativeDiscrete.clock_no_rotate q m d b primitive s t z

-- The minus phase is exact on the entire target space, including dirty input.
example {N : ℕ} (t : Fin N) :
    ClockNativeDiscrete.program (ClockNativeDiscrete.minusWord t) =
      wireGate N t (TaylorTreeRotation.realRotation (-1,0)) :=
  ClockNativeDiscrete.minusWord_matrix t

-- This event measures the emitted circuit from the complete physical zero seed.
example (q m d : ℕ) (hd : Odd d) (primitive : Bool) :
    Qatlib.Foundations.PureStateMath.MeasureProb (ClockPaidReadout.physicalOutput (clockWeightProgram q m d 0 primitive))
      (PaidKnownReadout.outerEvent (q1ComputedMeanWires (clockWeightProgram q m d 0 primitive))
        false) = 0 := by
  have hz := ClockPaidReadout.clock_pfalse_zero_bits q m d hd primitive
  simpa only [ClockPaidReadout.pfalse,PaidKnownReadout.probability,PaidKnownReadout.output,
    ClockPaidReadout.physicalOutput,ClockPaidReadout.instructions,
    ClockPaidReadout.paid_input_zero] using hz

example (q m d b : ℕ) (hd : Odd d) (primitive : Bool) :
    |ClockPaidReadout.pfalse (clockWeightProgram q m d b primitive) -
      (1+ClockPaidReadout.unclippedAverage q m d primitive)/2| ≤ 1/(2:ℝ)^b :=
  ClockPaidReadout.clock_unclipped_probability_error q m d b hd primitive

-- The finite descriptor list reconstructs the actual two-clock time.
example (q : ℕ) (S : ℚ) (x y : Reg q) :
    (DyadicClockPulses.activeTime (DyadicClockPulses.primitivePulses q S) x y : ℝ) =
      Clock.primitiveTime (2^q) (S:ℝ) (Clock.clockLabel q x,Clock.clockLabel q y) :=
  DyadicClockPulses.primitive_activeTime q S x y

example (S : ℚ) : (DyadicClockPulses.primitivePulses 0 S).length = 1 := by
  simpa using DyadicClockPulses.primitivePulses_length 0 S

-- Different times and source precisions use one actual common work pool.
example (n R : ℕ) (hRn : R ≤ n) (T0 T1 : ℚ) (s0 s1 : ℕ)
    (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (PauliFiniteSharedFrame.matrix
          (PauliFiniteSharedFrame.twoInstructions n R hRn T0 T1 s0 s1 h J) *ᵥ
        (zeroFrame (PauliFiniteSharedFrame.commonWork n R hRn T0 T1 s0 s1 h J) n 0 *ᵥ ψ) -
        zeroFrame (PauliFiniteSharedFrame.commonWork n R hRn T0 T1 s0 s1 h J) n 0 *ᵥ
          ((PauliFiniteSharedFrame.target n R T1 h J *
            PauliFiniteSharedFrame.target n R T0 h J) *ᵥ ψ))‖ ≤
      (1/(2:ℝ)^s0+1/(2:ℝ)^s1)*‖toEuclidean_fromVec ψ‖ :=
  PauliFiniteSharedFrame.two_output_error n R hRn T0 T1 s0 s1 h J ψ

-- The full arbitrary coherent input is controlled without a clean-old-work law.
example (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e b : ℕ)
    (h J : ℕ → ℚ) (Ψ0 Ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix
          (PauliFiniteControlledEnvironment.inverseInstructions n R hRn T s e b h J) *ᵥ
        PauliFiniteControlledEnvironment.inputState n R hRn T s e h J Ψ0 Ψ1 -
        PauliFiniteControlledEnvironment.inputState n R hRn T s e h J Ψ0
          ((PauliFiniteControlledEnvironment.target n R T e h J)ᴴ *ᵥ Ψ1))‖ ≤
      (1/(2:ℝ)^s + 4*(FiniteKnownControlWhole.rotationCount
        (PauliFiniteControlledEnvironment.oldInstructions n R hRn T s e h J):ℝ)/(2:ℝ)^b) *
        ‖toEuclidean_fromVec (PauliFiniteControlledEvolution.pairState Ψ0 Ψ1)‖ :=
  PauliFiniteControlledEnvironment.original_inverse_output_error n R hRn T s e b h J Ψ0 Ψ1

-- Predicate selection retains both clocks as coherent passive inputs.
example {N k : ℕ} (g : FinitePredicateControl.Guard k)
    (word : List (Instruction N)) (b : ℕ) (hw : reflectionLegal (word.map interpret))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N+k))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (FinitePredicateControl.guardedWord g word b) *ᵥ
        (FinitePredicateControl.inputFrame N k *ᵥ ψ) -
        FinitePredicateControl.inputFrame N k *ᵥ
          (FinitePredicateControl.selectedMatrix g word *ᵥ ψ))‖ ≤
      (4*(FiniteKnownControlWhole.rotationCount
        (FinitePredicateControl.prefixBody k word):ℝ)/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ :=
  FinitePredicateControl.guarded_output_error g word b hw ψ

-- Even an empty body pays both real predicate flips; alias controls are total.
example : (FinitePredicateControl.guardedWord (FinitePredicateControl.Guard.always :
    FinitePredicateControl.Guard 0) ([] : List (Instruction 0)) 0).length = 2 := rfl

example : (FinitePredicateControl.guardedWord (.both (0 : Fin 1) 0)
    ([] : List (Instruction 0)) 0).length = 2 := rfl

end QuantumAlgorithmResearchTests.DenseHistoryClockPhysicalRegression

import QuantumAlgorithmResearch.DenseHistory.PauliClockPhysicalSignal
import QuantumAlgorithmResearch.DenseHistory.PaidPredicatePhase
import QuantumAlgorithmResearch.DenseHistory.PauliClockSignalBound
import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeSignal
import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeReadout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Physical zero-seed events and the same preparation marginal.
The zero-bit coefficient and phase-eigenvalue checks retain relative signs.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryPhysicalSignalRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open QuantumAlgorithmResearch.RitzQuantumAccess DyadicClockPulses
open scoped Matrix.Norms.L2Operator

-- The measured register contains the paid data/purifier preparation, all
-- coefficient workspace and both outer controller bits. Only outer is read.
example (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (P : List (Instruction (n+e))) (hP : reflectionLegal (P.map interpret)) :
    |(Qatlib.Foundations.PureStateMath.MeasureProb (PaidPauliClockReadout.physicalOutput n R hRn q s m d bw e br h J ps primitive P)
        (PaidKnownReadout.outerEvent
          (PaidPauliClockReadout.totalWidth n R hRn q s m d bw e h J ps primitive) false)-
      Qatlib.Foundations.PureStateMath.MeasureProb (PaidPauliClockReadout.physicalOutput n R hRn q s m d bw e br h J ps primitive P)
        (PaidKnownReadout.outerEvent
          (PaidPauliClockReadout.totalWidth n R hRn q s m d bw e h J ps primitive) true))-
      FilteredEvolution.Clock.signal
        (PauliClockSignalExpectation.actualWeight q m d bw primitive)
        (fun z => PauliClockSignalExpectation.scalarObservable R h J P
          (PauliClockSignalExpectation.activeTime ps z))| ≤
      2*((ps.length:ℝ)/(2:ℝ)^s)+16*(FiniteKnownControlWhole.rotationCount
        (PaidPauliClockReadout.signal n R hRn q s m d bw e h J ps primitive):ℝ)/(2:ℝ)^br := by
  simpa only [PaidPauliClockReadout.mean,PaidPauliClockReadout.probability,
    PauliClockWeightedSignal.error] using
    PauliClockPhysicalSignal.physical_signal_error n R hRn q s m d bw e br h J ps primitive P hP

-- Tracing out the actual purifier produces a trace-one density, without
-- dividing by either the data dimension or the purifier dimension.
example {n e : ℕ} (P : List (Instruction (n+e))) (hP : reflectionLegal (P.map interpret)) :
    Matrix.trace (PauliClockSignalExpectation.rhoPrep P)=1 :=
  PauliClockSignalExpectation.rhoPrep_trace P hP

-- Even zero coefficient precision retains the actual minus phase.
example (q m d : ℕ) (primitive : Bool) (z : Reg (2*q)) :
    PauliClockSignalExpectation.actualWeight q m d 0 primitive z = -1 := by
  unfold PauliClockSignalExpectation.actualWeight FilteredEvolution.Clock.thresholdActualWeight
    q1ComparisonValue
  have hz : (bitVecEquiv 0
      (q1ComputedMeanWord (FilteredEvolution.Clock.clockWeightProgram q m d 0 primitive)
        (ClockCoefficientSharedFrame.firstClock q z))).val=0 := by
    have hi := (bitVecEquiv 0
      (q1ComputedMeanWord (FilteredEvolution.Clock.clockWeightProgram q m d 0 primitive)
        (ClockCoefficientSharedFrame.firstClock q z))).isLt
    norm_num at hi
    omega
  rw [hz]
  norm_num

-- The empty data register means the empty Pauli tensor identity.
example : PaidLocalY.localTarget 0=1 := PaidLocalY.localTarget_zero

-- Y-minus kickback gives +i for the literal rotation pair (0,1).
example : FiniteKnownControlWord.matrix (PaidPredicatePhase.sourceWord (0,1))*ᵥ
      PaidPredicatePhase.eigenState=Complex.I • PaidPredicatePhase.eigenState := by
  simpa [PaidPredicatePhase.phaseData,gaussianRatComplex] using
    PaidPredicatePhase.source_eigen (0,1)

-- Static normalization genuinely removes the unused second clock; at q=0
-- the remaining raw register is a singleton, so its average is evaluation.
example (w F : Reg 0 → ℝ) :
    FilteredEvolution.Clock.signal (fun xy : Reg 0 × Reg 0 => w xy.1)
        (fun xy => F xy.1)=w (ZeroStr 0)*F (ZeroStr 0) := by
  rw [PauliClockThreeSignal.signal_first_clock]
  simp [FilteredEvolution.Clock.signal]
  exact congrArg₂ (fun x y => w x*F y) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

-- With zero data bits the observable is identity even for an arbitrary
-- legal purifier preparation; this is not a zero-Hamiltonian premise.
example {e : ℕ} (R : ℕ) (h J : ℕ → ℚ) (P : List (Instruction (0+e)))
    (hP : reflectionLegal (P.map interpret)) (t : ℝ) :
    PauliClockSignalExpectation.scalarObservable (n:=0) (e:=e) R h J P t=1 :=
  PauliClockSignalBound.scalarObservable_zero_data R h J P hP t

-- One actual paid preparation supplies all three means and the norm-one
-- families used by the real threshold approximation, with separate fees.
example (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (P : List (Instruction (n+e)))
    (hP : reflectionLegal (P.map interpret)) (hd : Odd d)
    (g : ℝ) (S T : ℚ) (hg : 0≤g) (hS : 0≤S) (hT : 0≤T) :
    |PauliClockThreeReadout.actualCombination n R hRn q s m d bw e br h J P g S T-
      PauliClockThreeReadout.idealCombination R q m d h J P g S T| ≤
      PauliClockThreeReadout.combinationError n R hRn q s m d bw e br h J g S T+
        g*((T:ℝ)+2*(S:ℝ))*(2/(2:ℝ)^bw) :=
  PauliClockThreeReadout.actual_ideal_error n R hRn q s m d bw e br h J P hP hd g S T hg hS hT

end QuantumAlgorithmResearchTests.DenseHistoryPhysicalSignalRegression

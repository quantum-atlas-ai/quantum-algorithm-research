import QuantumAlgorithmResearch.DenseHistory.PaidPauliClockReadout
import QuantumAlgorithmResearch.DenseHistory.PauliClockSignalExpectation
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!
The actual full-zero-seed Born signal and its scalar clock specification.
The density is the marginal of the same supplied finite preparation word.
The coefficient is the actual clipped arithmetic/comparison output, and the
Hamiltonian is the original cut. No postselection or free purification is
introduced. The constructor and all its paid resources remain those of
PaidPauliClockReadout. Three-clock specialization, quadrature, locality and
amplitude estimation are separate consumers.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockPhysicalSignal

open Matrix TaylorFiniteInstructions
open DyadicClockPulses
open scoped Classical

/-- Exact identification of the target mean, with no legality premise on P.
Legality is needed for the subsequent normalized physical readout bound. -/
theorem targetMean_eq_signal (n R q m d bw e : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (primitive : Bool) (Pprep : List (Instruction (n+e))) :
    PaidPauliClockReadout.targetMean n R q m d bw e h J ps primitive Pprep=
      FilteredEvolution.Clock.signal
        (PauliClockSignalExpectation.actualWeight q m d bw primitive)
        (fun z => PauliClockSignalExpectation.scalarObservable R h J Pprep
          (PauliClockSignalExpectation.activeTime ps z)) := by
  simpa only [PaidPauliClockReadout.targetMean,PaidPauliClockReadout.environmentTarget] using
    PauliClockSignalExpectation.weighted_signal (n:=n) (e:=e) R q m d bw h J Pprep ps primitive

/-- Signed probability of the actual outer wire from the complete physical
zero seed. Every other physical bit is summed, including dirty coefficient
workspace. There is no conditioning on a successful work-register outcome. -/
theorem physical_signal_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    |PaidPauliClockReadout.mean n R hRn q s m d bw e br h J ps primitive Pprep-
      FilteredEvolution.Clock.signal
        (PauliClockSignalExpectation.actualWeight q m d bw primitive)
        (fun z => PauliClockSignalExpectation.scalarObservable R h J Pprep
          (PauliClockSignalExpectation.activeTime ps z))| ≤
      PauliClockWeightedSignal.error q s ps+
        16*(FiniteKnownControlWhole.rotationCount
          (PaidPauliClockReadout.signal n R hRn q s m d bw e h J ps primitive):ℝ)/(2:ℝ)^br := by
  rw [← targetMean_eq_signal n R q m d bw e h J ps primitive Pprep]
  exact PaidPauliClockReadout.mean_error n R hRn q s m d bw e br h J ps primitive Pprep hP

end QuantumAlgorithmResearch.DenseHistory.PauliClockPhysicalSignal

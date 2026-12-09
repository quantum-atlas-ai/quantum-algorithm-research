import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedLatticeSimulation
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.LongRangeLatticeExecutionTests
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Literal accuracy-driven finite plans and their actual full-target word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeSelectedLatticeTests
open Matrix TrotterLongRangeResearch TrotterLongRangeLatticeExecutionTests
open scoped Classical BigOperators Matrix.Norms.L2Operator

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)

theorem literal_selected_cutoff :
    selectedLatticeCutoff 1 3 3 2 4 1 (1/25) (1/10) = 1 := by
  have hi : Finset.Icc (1 : ℕ) 2 = {1,2} := by decide
  have hzero : latticeTailProfileRat 1 3 0 3 2 4 = 5/4 := by
    norm_num [latticeTailProfileRat,hi,latticeShellCapacity,
      computed_half_integer_weights.1,computed_half_integer_weights.2]
  have hone : latticeTailProfileRat 1 3 1 3 2 4 = 1/2 := by
    norm_num [latticeTailProfileRat,latticeShellCapacity,computed_half_integer_weights.2]
  norm_num [selectedLatticeCutoff,firstSafeUpTo,hzero,hone]

theorem literal_selected_segments :
    selectedLatticeSegments 1 3 1 3 2 4 0 1 (1/25) (1/10) = 1 := by
  norm_num [selectedLatticeSegments,leastPositivePowerThreshold,latticeFormulaNumeratorRat,
    latticeRetainedProfileRat,latticeShellCapacity,computed_half_integer_weights.1,
    Nat.nthRoot_zero_right]

/-- Automatic nontrivial truncation consumes arbitrary valid physical matrices.
The target keeps all three pairs; the actual selected word uses the two nearest. -/
theorem literal_selected_execution
    (A : LatticeSite 1 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite 1 3 × LatticeSite 1 3) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq 1 3 2, (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ 1)
    (hBnorm : ∀ e ∈ pairSeq 1 3 2,
      ‖B e‖ ≤ rationalDecay (latticeDist e.1 e.2+1) 3 2) :
    let word := recursiveSuzukiWord ((actualLatticeSources 1 3 1 A B).map Prod.snd) 0 (1/25) 1
    word.prod ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧ word.length = 10 ∧
      ‖word.prod-NormedSpace.exp ((1/25 : ℝ) •
        ((actualLatticeSources 1 3 2 A B).map Prod.snd).sum)‖ ≤ 1/15 := by
  have h := selected_lattice_simulation 1 3 3 2 4 0 (by decide) 1 (1/25) (1/10)
    (by norm_num) (by norm_num) A B hA hB (by simpa using! hAnorm) (by simpa using! hBnorm)
  norm_num [literal_selected_cutoff,literal_selected_segments] at h
  exact h

theorem zero_time_cutoff (d L a b w : ℕ) (c delta : ℚ) (hd : 0 < delta) :
    selectedLatticeCutoff d L a b w c 0 delta = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply selectedLatticeCutoff_minimal d L a b w 0 c 0 delta (Nat.zero_le _)
  simp only [abs_zero,zero_mul]
  positivity

theorem zero_threshold_segments (p : ℕ) (hp : 0 < p) : leastPositivePowerThreshold 0 p = 1 := by
  simp [leastPositivePowerThreshold,Nat.nthRoot_zero_right (Nat.ne_of_gt hp)]

#print axioms literal_selected_cutoff
#print axioms literal_selected_segments
#print axioms literal_selected_execution
#print axioms zero_time_cutoff
#print axioms zero_threshold_segments
end TrotterLongRangeSelectedLatticeTests

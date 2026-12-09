import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerTensorClockGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerClockSlowVectors
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleClockGapTimeInvariant
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ShellClockWindowBudget
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory
open QuantumAlgorithmResearch.GibbsParentHamiltonian

-- A nonsymmetric deterministic clock has the same true explicit-matrix gap
-- as the original clock for two different couplings, at every positive beta.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] {β : ℝ} (hb : 0 < β) (t : ℝ) :
    let J : ℕ → ℝ := fun i => (i+1:ℕ)
    sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedTensorMatrix (Measure.dirac t) β J 2) ∧ 0<x} =
      sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedTensorMatrix μ β J 2) ∧ 0<x} := by
  dsimp only
  apply dimerNormalizedTensorMatrix_dirac_gap μ β _ 2 (1:Fin 2) _ t
  intro i
  fin_cases i <;> simp [abs_of_pos hb]
  linarith

#print axioms physicalLocalPauliDllNodePositiveGap_singleTime
#print axioms physicalLocalPauliCkgGap_relative_shell_clock
#print axioms dimerNormalizedTensorMatrix_positive_gap

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDepthBudget

public section

set_option autoImplicit false

open Qatlib.Papers.CommutLCHS26.MainResults
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDepthBudget

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The locked MPF segment count is Borel for a two-level spin flip and loss
projector with the frequency-dependent tolerance `exp (-|k|)`. -/
theorem two_level_frequency_segments_measurable (m : ℕ) (T : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i => if i = 0 then 0 else 1)
    Measurable (fun k : ℝ =>
      MPFLongTime.segments [H, k • L] (ChebyshevNodes.weight m) m T (Real.exp (-|k|))) := by
  intro H L
  exact measurable_frequency_segments H L m T _
    (Real.continuous_exp.comp continuous_abs.neg).measurable

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

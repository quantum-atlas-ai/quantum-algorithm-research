/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false

open MeasureTheory

namespace QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair

noncomputable section

/-- Push a density through a measurable equivalence by composing with its inverse. -/
theorem map_withDensity_measurableEquiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ENNReal) (hf : Measurable f) :
    (μ.withDensity f).map e =
      (μ.map e).withDensity (fun y => f (e.symm y)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hpush :
      (∫⁻ y, f (e.symm y) * g y ∂(μ.map e)) =
        ∫⁻ x, f (e.symm (e x)) * g (e x) ∂μ :=
    lintegral_map ((hf.comp e.symm.measurable).mul hg) e.measurable
  calc
    (∫⁻ y, g y ∂((μ.withDensity f).map e)) =
        ∫⁻ x, g (e x) ∂(μ.withDensity f) :=
      lintegral_map hg e.measurable
    _ = ∫⁻ x, f x * g (e x) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ hf (hg.comp e.measurable)
    _ = ∫⁻ y, f (e.symm y) * g y ∂(μ.map e) := by
      simpa only [e.symm_apply_apply] using hpush.symm
    _ = ∫⁻ y, g y ∂((μ.map e).withDensity (fun y => f (e.symm y))) :=
      (lintegral_withDensity_eq_lintegral_mul (μ.map e)
        (hf.comp e.symm.measurable) hg).symm

end

end QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair

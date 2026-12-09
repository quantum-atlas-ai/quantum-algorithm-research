module

import QuantumAlgorithmResearch.Concepts.QuantumCircuit.NormalizedTargetPrecision
import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetAdaptiveJumpCore

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetPackedInstrumentRegression

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder

/-- The raw mass of the packed instrument is the spectral-population
formula and obeys trace nonincrease on the same joint input. -/
theorem packed_success_mass_and_trace_bound
    (l m r : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin r × Fin (l + m)) (Fin r × Fin (l + m)) ℂ) (hX : X.PosSemidef) :
    let I := liftInstrument l m κ p C e c hκ hp hp1 he hc htni
    let f : Fin l ⊕ Fin m ≃ Fin (l + m) := finSumFinEquiv
    let Y := ChannelAmplification (I.branch true) r X
    (Matrix.trace Y).re ≤ (Matrix.trace X).re ∧
      Matrix.trace Y =
        ((p * C / κ ^ 2 : ℝ) : ℂ) *
          (∑ a : Fin r, ∑ i : Fin l, X (a, f (Sum.inl i)) (a, f (Sum.inl i))) +
        (p : ℂ) * (∑ a : Fin r, ∑ j : Fin m, X (a, f (Sum.inr j)) (a, f (Sum.inr j))) := by
  intro I f Y
  exact ⟨amplification_trace_nonincreasing (I.branch true) (I.tni true) X hX,
    finite_multiplicity_amplified_mass_eq_populations l m r κ p C e c hκ hp hp1 he hc htni X⟩

end Qatlib.Tests.NormalizedTargetPackedInstrumentRegression

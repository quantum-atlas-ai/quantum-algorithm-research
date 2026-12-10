module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicitySuccess
public import Qatlib.Foundations.PureStateMath.MixedState

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# One physical instrument: exact worst success and gated conditional density

All clauses concern the same fixed instrument and its actual input-dependent
Born mass. A valid conditional density does not assert closeness to the
normalized target; that target-error connection remains a separate bridge.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- A single physical construction supplies the uniform positive rate, its worst
input, and a gated density output on every normalized complex pure input. -/
theorem lift_uniform_conditioning (l m : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (κ p C e c : ℝ) (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C) :
    let I := liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni
    0 < liftWorstSuccess κ p C ∧
      (∀ (ψ : Fin l ⊕ Fin m → ℂ), Qatlib.Foundations.PureStateMath.Normalized ψ →
        liftWorstSuccess κ p C ≤ Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (liftPureInput l m ψ) true ∧
          Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (liftPureInput l m ψ) true ≤ 1) ∧
      (∃ ψ : Fin l ⊕ Fin m → ℂ, Qatlib.Foundations.PureStateMath.Normalized ψ ∧
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (liftPureInput l m ψ) true = liftWorstSuccess κ p C) ∧
      ∀ (ψ : Fin l ⊕ Fin m → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ),
        Qatlib.Foundations.PureStateMath.IsDensityOperator
          (liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ) := by
  refine ⟨lift_worst_success_pos κ p C hκ hp hC, ?_, ?_, ?_⟩
  · intro ψ hψ
    exact lift_pure_success_bounds l m κ p C e c hκ hp.le hp1 he hc htni ψ hψ
  · exact lift_worst_success_attained l m hl hm κ p C e c hκ hp.le hp1 he hc htni
  · intro ψ hψ
    exact liftConditionalState_isDensity l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ

/-- Trace one belongs to the actual positive-mass conditional state, not a
normalization of a possibly zero raw branch. -/
theorem lift_conditional_trace_one (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Matrix.trace (liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ) = 1 :=
  (liftConditionalState_isDensity l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ).2

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

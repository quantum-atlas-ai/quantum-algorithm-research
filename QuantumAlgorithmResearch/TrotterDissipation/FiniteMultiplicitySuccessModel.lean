module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityKrausConsumers
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-!
# Pure-input masses for the actual fixed Kraus instrument

The input is an arbitrary complex vector in the split low/high carrier.
Unit vectors are specified by `Qatlib.Foundations.PureStateMath.Normalized`, the sum of
squared coordinate moduli, not the default Pi-space sup norm. Index packing
is a fixed relabeling, not a preparation operation.

The scalar formulas here are not unconditional probability or conditioning
claims. The proof module identifies the actual Born mass, proves its bounds
on normalized inputs, and only then constructs a gated conditional state.
No normalized target-error statement is built into these definitions.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
open scoped BigOperators

/-- Total squared modulus in the low spectral subspace. -/
def liftLowMass (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) : ℝ :=
  ∑ i : Fin l, ‖ψ (Sum.inl i)‖ ^ 2

/-- Total squared modulus in the high spectral subspace. -/
def liftHighMass (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) : ℝ :=
  ∑ j : Fin m, ‖ψ (Sum.inr j)‖ ^ 2

/-- The same input vector in the existing instrument's Fin carrier. -/
def liftPackedInputState (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) : Fin (l + m) → ℂ :=
  fun i => ψ ((finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)).symm i)

/-- The actual packed pure-input operator, without assuming normalization by definition. -/
def liftPureInput (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) : Qatlib.Foundations.PureStateMath.Operator (l + m) :=
  liftSplitToFin l m (Qatlib.Foundations.PureStateMath.Reflection.outerProduct ψ)

/-- Closed-form input-dependent success mass, to be identified with instrumentProb. -/
def liftPureSuccessMass (l m : ℕ) (κ p C : ℝ) (ψ : Fin l ⊕ Fin m → ℂ) : ℝ :=
  p * (C / κ ^ 2 * liftLowMass l m ψ + liftHighMass l m ψ)

/-- Candidate worst-input success rate; exact attainment needs both spectral blocks nonempty. -/
def liftWorstSuccess (κ p C : ℝ) : ℝ := p * min (C / κ ^ 2) 1

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelityDefs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# A deterministic single-copy qubit approximation model

Fixed source: an earlier research draft, commit
3f702397b5dad956bbda22d38864627536d705b0. This is a specialization of the
source's analytic result, not a claim of original discovery.

The target is the actual normalized density of diag(1, sqrt 2) applied to an
unknown pure qubit. The explicit operation retains both Kraus outcomes and
is a CPTP channel. Error means half of the actual matrix trace norm, without
a reference system. The two endpoint propositions do not supply error
certificates, symmetries, pure output, or branchwise correctness hypotheses.
No multi-copy, postselection, or gate complexity claim is made here.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

open Matrix

def targetMatrix : Operator 2 :=
  Matrix.diagonal ![1, (Real.sqrt 2 : ℂ)]

def kraus : Fin 2 → Operator 2 :=
  ![Matrix.diagonal ![(Real.sqrt (8 / 9 : ℝ) : ℂ), 1],
    Matrix.single 1 0 (1 / 3 : ℂ)]

-- This is actual completeness of the given matrices, not a premise or field
-- supplied by the caller. No trace-distance claim is included in this proof.
theorem kraus_complete : ∑ j : Fin 2, (kraus j)ᴴ * kraus j = 1 := by
  have hs : (Real.sqrt (8 : ℝ) : ℂ) *
      (Real.sqrt (8 : ℝ) : ℂ) = (8 : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ))
      (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8))
    push_cast at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kraus, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.single, map_ofNat]
  rw [div_mul_div_comm, hs]
  norm_num [show Real.sqrt 9 = 3 from
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]

def instrument : Instrument (Fin 2) 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus kraus kraus_complete

-- Both Kraus outcomes are retained and then forgotten. This is a CPTP map,
-- not a selected successful branch or a postselected state.
def channel : QuantumChannel 2 2 := instrument.forget

def targetMass (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ‖(targetMatrix *ᵥ ψ) i‖ ^ 2

def targetDensity (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : Operator 2 :=
  ((targetMass ψ)⁻¹ : ℂ) • outerProduct (targetMatrix *ᵥ ψ)

-- Precisely half of Physlib's actual Matrix.traceNorm of the actual output
-- difference. This is the same normalization as MixedFidelity.traceDistance.
def approximationError (Φ : QuantumChannel 2 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * Matrix.traceNorm (Φ.map (outerProduct ψ) - targetDensity ψ)

/-- The specified deterministic channel approximates every normalized complex
qubit input to half trace distance at most 1/9, and an actual input attains it.
No branchwise/pure-output/diagonal-input hypothesis is supplied. -/
def ExplicitChannelOptimalErrorSpecification : Prop :=
  (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
    approximationError channel ψ ≤ (1 / 9 : ℝ)) ∧
  (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
    approximationError channel ψ = (1 / 9 : ℝ))

/-- Any CPTP qubit map with a uniform all-pure-input error guarantee must have
error at least 1/9. The output may be mixed, and the channel need not share
the explicit construction's Kraus basis, symmetries, or endpoint behavior. -/
def DeterministicLowerBoundSpecification : Prop :=
  ∀ (Φ : QuantumChannel 2 2) (δ : ℝ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError Φ ψ ≤ δ) →
    (1 / 9 : ℝ) ≤ δ

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

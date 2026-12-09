module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelityDefs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Deterministic approximation for the full diagonal qubit family

For every real κ ≥ 1, the actual target is diag(1, κ). The error is the
half trace norm between the actual channel output and the actual normalized
matrix-vector target. The model retains arbitrary complex pure inputs.

K0 has real diagonal amplitude (κ + sqrt 2)/(sqrt 2 * κ + 1); this is the
nonnegative simplification of sqrt(1 - sharpError κ). K1 has jump amplitude
sqrt(sharpError κ). Completeness is computed internally from κ ≥ 1, without
an error or positivity certificate supplied by the caller.

Source: an earlier research draft, commit 3f702397.
No claim about arbitrary matrix SVD transport, higher dimensions, copies,
reference-system error or circuit costs is included in these propositions.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily
open Matrix

def sharpError (κ : ℝ) : ℝ := (κ ^ 2 - 1) / (Real.sqrt 2 * κ + 1) ^ 2

def keepAmplitude (κ : ℝ) : ℝ := (κ + Real.sqrt 2) / (Real.sqrt 2 * κ + 1)

theorem sharpError_nonneg (κ : ℝ) (hκ : 1 ≤ κ) : 0 ≤ sharpError κ := by
  unfold sharpError
  apply div_nonneg
  · nlinarith
  · positivity

theorem amplitude_completeness (κ : ℝ) (hκ : 1 ≤ κ) :
    keepAmplitude κ ^ 2 + sharpError κ = 1 := by
  have hκ0 : 0 < κ := by linarith
  have hd : Real.sqrt 2 * κ + 1 ≠ 0 := by positivity
  unfold keepAmplitude sharpError
  field_simp
  ring_nf
  norm_num
  ring

def targetMatrix (κ : ℝ) : Operator 2 := Matrix.diagonal ![1, (κ : ℂ)]

def kraus (κ : ℝ) : Fin 2 → Operator 2 :=
  ![Matrix.diagonal ![(keepAmplitude κ : ℂ), 1],
    Matrix.single 1 0 (Real.sqrt (sharpError κ) : ℂ)]

theorem kraus_complete (κ : ℝ) (hκ : 1 ≤ κ) : ∑ j : Fin 2, (kraus κ j)ᴴ * kraus κ j = 1 := by
  have hs : keepAmplitude κ ^ 2 + Real.sqrt (sharpError κ) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sharpError_nonneg κ hκ)]
    exact amplitude_completeness κ hκ
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kraus, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.single]
  have hs' : keepAmplitude κ * keepAmplitude κ + Real.sqrt (sharpError κ) * Real.sqrt (sharpError κ) = 1 := by simpa only [pow_two] using hs
  exact_mod_cast hs'

def channel (κ : ℝ) (hκ : 1 ≤ κ) : QuantumChannel 2 2 :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (kraus κ) (kraus_complete κ hκ)).forget

def targetMass (κ : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ‖(targetMatrix κ *ᵥ ψ) i‖ ^ 2

def targetDensity (κ : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : Operator 2 :=
  ((targetMass κ ψ)⁻¹ : ℂ) • outerProduct (targetMatrix κ *ᵥ ψ)

def approximationError (κ : ℝ) (Φ : QuantumChannel 2 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * Matrix.traceNorm (Φ.map (outerProduct ψ) - targetDensity κ ψ)

def ExplicitFamilyOptimalSpecification : Prop :=
  ∀ (κ : ℝ) (hκ : 1 ≤ κ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
      approximationError κ (channel κ hκ) ψ ≤ sharpError κ) ∧
    (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
      approximationError κ (channel κ hκ) ψ = sharpError κ)

def FamilyLowerBoundSpecification : Prop :=
  ∀ (κ : ℝ), 1 ≤ κ → ∀ (Φ : QuantumChannel 2 2) (δ : ℝ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError κ Φ ψ ≤ δ) →
      sharpError κ ≤ δ

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily

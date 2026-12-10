module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyModel
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Arbitrary invertible qubit targets and their actual Euclidean condition number

Target normalization and error use the actual matrix-vector image, its squared
Euclidean mass, and Matrix.traceNorm. Only the input matrix and invertibility
are premises: no SVD, normal-form, norm, or error certificate is supplied.
The deterministic sharp formula is from an earlier research draft, commit 3f702397. Its arbitrary-matrix transport remains a theorem
obligation; these definitions do not assume it.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix

open Matrix
open DeterministicQubitFamily (sharpError)

def targetMassForMatrix (M : Operator 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ‖(M *ᵥ ψ) i‖ ^ 2

def targetDensityForMatrix (M : Operator 2) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : Operator 2 :=
  ((targetMassForMatrix M ψ)⁻¹ : ℂ) • outerProduct (M *ᵥ ψ)

def errorForMatrix (M : Operator 2) (Φ : QuantumChannel 2 2)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * Matrix.traceNorm (Φ.map (outerProduct ψ) - targetDensityForMatrix M ψ)

-- Explicit Euclidean CLM norms prevent any default matrix-norm ambiguity.
def euclideanConditionNumber (M : Operator 2) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) M‖ *
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (M⁻¹)‖

/-- Full matrix feasibility endpoint. There is no nonnegativity restriction on δ, no
restriction on the competing CPTP map, and no external normal-form input. -/
def MatrixFeasibleErrorSpecification : Prop :=
  ∀ (M : Operator 2), IsUnit M → ∀ (δ : ℝ),
    (∃ Φ : QuantumChannel 2 2,
      ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → errorForMatrix M Φ ψ ≤ δ) ↔
      sharpError (euclideanConditionNumber M) ≤ δ

/-- Additional exact attainment by one channel and one actual unit input.
The same channel satisfies the uniform upper bound and attains equality. -/
def MatrixSharpAttainmentSpecification : Prop :=
  ∀ (M : Operator 2), IsUnit M →
    ∃ Φ : QuantumChannel 2 2,
      (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
        errorForMatrix M Φ ψ ≤ sharpError (euclideanConditionNumber M)) ∧
      (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
        errorForMatrix M Φ ψ = sharpError (euclideanConditionNumber M))

/-- The full feasible-error threshold and actual sharp attainment. -/
def MatrixOptimalApproximationSpecification : Prop :=
  MatrixFeasibleErrorSpecification ∧ MatrixSharpAttainmentSpecification

def unitaryChannel (U : Matrix.unitaryGroup (Fin 2) ℂ) : QuantumChannel 2 2 :=
  (unitaryInstrument U.val U.property).forget

def transportChannel (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : QuantumChannel 2 2) : QuantumChannel 2 2 :=
  (unitaryChannel U).comp (Φ.comp (unitaryChannel (star V)))

def pullbackChannel (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : QuantumChannel 2 2) : QuantumChannel 2 2 :=
  (unitaryChannel (star U)).comp (Φ.comp (unitaryChannel V))

/-- Invertibility alone must produce a sorted scaled diagonal normal form
with the parameter equal to the actual Euclidean condition number. -/
def MatrixScaledDiagonalSpecification : Prop :=
  ∀ (M : Operator 2), IsUnit M →
    1 ≤ euclideanConditionNumber M ∧
      ∃ (s : ℝ) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
        0 < s ∧ M = (s : ℂ) •
          (U.val * DeterministicQubitFamily.targetMatrix (euclideanConditionNumber M) * V.valᴴ)

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix

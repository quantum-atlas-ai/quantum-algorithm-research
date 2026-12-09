module

public import QuantumAlgorithmResearch.SinglePairResistance.AdaptiveQuery
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Complex.BigOperators

/-!

Finite POVM effects and their exact realization as a recorded Kraus instrument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical Matrix InnerProductSpace
open Matrix Unitary

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery

variable {D O : Type*} [Fintype D] [Fintype O]

/-- A finite POVM. Positive semidefiniteness is expressed by Hermiticity and nonnegative
eigenvalues, and the effects resolve the identity. -/
structure POVM (D O : Type*) [Fintype D] [Fintype O] where
  effect : O → Matrix D D ℂ
  hermitian : ∀ o, (effect o).IsHermitian
  nonneg : ∀ o i, 0 ≤ (hermitian o).eigenvalues i
  total : ∑ o, effect o = 1

namespace POVM

/-- Spectral positive square root of each effect. -/
def root (M : POVM D O) (o : O) : Matrix D D ℂ :=
  conjStarAlgAut ℂ _ (M.hermitian o).eigenvectorUnitary
    (diagonal fun i => (Real.sqrt ((M.hermitian o).eigenvalues i) : ℂ))

/-- The square root is Hermitian, so its adjoint is itself. -/
theorem star_root (M : POVM D O) (o : O) : star (M.root o) = M.root o := by
  unfold root
  rw [← map_star]
  congr 1
  rw [star_eq_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst j
    simp [conjTranspose_apply]
  · simp [conjTranspose_apply, h, Ne.symm h]

/-- The root squared is the original effect. -/
theorem root_mul_root (M : POVM D O) (o : O) : M.root o * M.root o = M.effect o := by
  unfold root
  apply Eq.trans _ (M.hermitian o).spectral_theorem.symm
  rw [← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  change (Real.sqrt ((M.hermitian o).eigenvalues i) : ℂ) *
    (Real.sqrt ((M.hermitian o).eigenvalues i) : ℂ) = ((M.hermitian o).eigenvalues i : ℂ)
  exact_mod_cast Real.mul_self_sqrt (M.nonneg o i)

/-- A Kraus operator for one outcome, acting on the unnormalized parent state. -/
def kraus (M : POVM D O) (o : O) : EuclideanSpace ℂ D →ₗ[ℂ] EuclideanSpace ℂ D :=
  (WithLp.linearEquiv 2 ℂ (D → ℂ)).symm.toLinearMap.comp
    ((M.root o).mulVecLin.comp (WithLp.linearEquiv 2 ℂ (D → ℂ)).toLinearMap)

/-- The usual Born expectation of an effect on the incoming pure branch. -/
def born (M : POVM D O) (ψ : EuclideanSpace ℂ D) (o : O) : ℝ :=
  (star (WithLp.ofLp ψ) ⬝ᵥ (M.effect o *ᵥ WithLp.ofLp ψ)).re

/-- Measuring the stored label gives exactly the effect's original Born probability. -/
theorem kraus_norm_sq (M : POVM D O) (ψ : EuclideanSpace ℂ D) (o : O) :
    ‖M.kraus o ψ‖ ^ 2 = M.born ψ o := by
  have eq := inner_self_eq_norm_sq (𝕜 := ℂ) (M.kraus o ψ)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at eq
  rw [← eq, dotProduct_comm]
  change (star (M.root o *ᵥ WithLp.ofLp ψ) ⬝ᵥ (M.root o *ᵥ WithLp.ofLp ψ)).re = _
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
    M.star_root, M.root_mul_root, ← dotProduct_mulVec]
  rfl

/-- The Kraus family is complete, as required for a deferred-measurement step. -/
theorem kraus_complete (M : POVM D O) (ψ : EuclideanSpace ℂ D) :
    ∑ o, ‖M.kraus o ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [M.kraus_norm_sq, born, ← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec,
    M.total, one_mulVec]
  rw [dotProduct_comm]
  change (⟪ψ, ψ⟫_ℂ).re = _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ

/-- Record any history-dependent POVM as the final instrument of a query stage. This
composes its Kraus operator with the preceding instrument, so it adds no query slot. -/
def appendKraus {J : Type*} (M : J → POVM D O)
    (K : J → EuclideanSpace ℂ D →ₗ[ℂ] EuclideanSpace ℂ D) (j : J × O) :
    EuclideanSpace ℂ D →ₗ[ℂ] EuclideanSpace ℂ D :=
  ((M j.1).kraus j.2).comp (K j.1)

/-- Composing the readout with the final instrument preserves the Born law on all events,
including joint events involving the preceding history. -/
theorem appendKraus_probability {J : Type*} [Fintype J] (M : J → POVM D O)
    (K : J → EuclideanSpace ℂ D →ₗ[ℂ] EuclideanSpace ℂ D)
    (ψ : J → EuclideanSpace ℂ D) (E : J × O → Prop) :
    (∑ j, if E j then ‖appendKraus M K j (ψ j.1)‖ ^ 2 else 0) =
      ∑ j, ∑ o, if E (j,o) then (M j).born (K j (ψ j)) o else 0 := by
  simp [Fintype.sum_prod_type, appendKraus, kraus_norm_sq]

/-- For each previous history the appended readout keeps exactly the preceding branch mass. -/
theorem appendKraus_complete {J : Type*} (M : J → POVM D O)
    (K : J → EuclideanSpace ℂ D →ₗ[ℂ] EuclideanSpace ℂ D)
    (j : J) (ψ : EuclideanSpace ℂ D) :
    ∑ o, ‖appendKraus M K (j,o) ψ‖ ^ 2 = ‖K j ψ‖ ^ 2 :=
  (M j).kraus_complete (K j ψ)

end POVM

end QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery

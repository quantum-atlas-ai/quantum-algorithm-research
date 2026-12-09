module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullParent
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity

@[expose] public section

/-! # Positivity of the complete source-weighted plain parent

The existing Gaussian integral theorem permits repeated frequency labels.
We transport it by the actual source factors `exp(beta*nu/4)` and retain
the physical half in every proposal's family Gram. No frequency-injectivity
or positive-definiteness premise is introduced. All matrix-unit directions
and all same-frequency cross terms of the complete parent remain present.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ} {ι : Type*} [Fintype ι]

private theorem fullConjTranspose_sum {κ : Type*} [Fintype κ]
    (f : κ → Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ) :
    (∑ k, f k)ᴴ = ∑ k, (f k)ᴴ := by
  classical
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply]
  change (starRingEnd ℂ) (∑ k, f k q p) = ∑ k, (starRingEnd ℂ) (f k q p)
  exact map_sum (starRingEnd ℂ) _ Finset.univ

private theorem fullMatrix_rayleigh_im {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (z : κ → ℂ) :
    (star z ⬝ᵥ (M *ᵥ z)).im = 0 := by
  classical
  let q : ℂ := star z ⬝ᵥ (M *ᵥ z)
  have hexpand : q = ∑ i, ∑ j, star (z i) * M i j * z j := by
    simp only [q, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hstar : star q = q := by
    simp only [hexpand]
    change (starRingEnd ℂ) (∑ i, ∑ j, star (z i) * M i j * z j) =
      ∑ i, ∑ j, star (z i) * M i j * z j
    simp only [map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change star (star (z j)) * star (M j i) * star (z i) = star (z i) * M i j * z j
    rw [star_star, hM.apply i j]
    ring
  have him : -q.im = q.im := by
    simpa only [Complex.star_def, Complex.conj_im] using congrArg Complex.im hstar
  change q.im = 0
  linarith

/-- Actual six-Pauli TFIM consumer of the complete parent nonnegativity theorem. -/
theorem tfim2FullParent_plain_nonneg (J h : ℝ) {β : ℝ} (hβ : 0 < β)
    (X : Operator 4) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (tfim2FullParent J h β (fun _ => 1) X)).re :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp_plain_nonneg hβ (tfim2FullLam J h) (tfim2FullProposal J h) X

/-- Actual complete sixteen-dimensional TFIM plain matrix, with the original
six equal-weight Pauli proposals and the physical half, is PSD. -/
theorem tfim2FullPlainMatrix_posSemidef (J h : ℝ) {β : ℝ} (hβ : 0 < β) :
    (tfim2FullPlainMatrix J h β).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_posSemidef hβ (tfim2FullLam J h) (tfim2FullProposal J h)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

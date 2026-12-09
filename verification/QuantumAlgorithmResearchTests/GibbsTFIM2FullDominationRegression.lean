import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullDifferenceKernel
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly


/-! Strict consumers of the complete physical domination and exact kernel.

The full sixteen coordinates and the two distinct parent kernels are
restated literally. An equally spaced interacting spectrum exercises the
repeated-frequency regime. All vector conclusions are over complex numbers.
-/

open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsTFIM2FullDominationRegression

/-- The full source entry formula accepts arbitrary Hermitian proposals and
arbitrary energies, with no frequency-injectivity or positivity hypothesis. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (hA : ∀ P, (A P).IsHermitian)
    (p q : Fin D × Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A p q =
      (if p.2 = q.2 then fullPlainTheta lam β A p.1 q.1 else 0) +
      (if p.1 = q.1 then fullPlainTheta lam β A q.2 p.2 else 0) -
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam q.1 - lam p.1) (lam q.2 - lam p.2) *
        Real.cosh (β * ((lam q.1 - lam p.1) - (lam q.2 - lam p.2)) / 4) : ℝ) : ℂ) *
        (∑ P, A P p.1 q.1 * A P q.2 p.2) :=
  fullGramMatrix_plain_entry lam β A hA p q

/-- Direct consumption on the original complete Gram assembly, retaining
all six separate Pauli families and the source's physical half. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    ((3 / 2 : ℂ) •
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun _ => 1) (tfim2FullProposal J h) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (tfim2FullProposal J h)).PosSemidef :=
  tfim2FullDifferenceMatrix_posSemidef J h β hJ hh hβ

/-- The comparison covers every complex direction in the complete space. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β)
    (z : Fin 4 × Fin 4 → ℂ) :
    (star z ⬝ᵥ (tfim2FullDampedMatrix J h β *ᵥ z)).re ≤
      (3 / 2 : ℝ) * (star z ⬝ᵥ (tfim2FullPlainMatrix J h β *ᵥ z)).re :=
  tfim2FullDampedMatrix_rayleigh_le J h β hJ hh hβ z

/-- Kernel uniqueness is asserted for the literal full physical difference. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β)
    (z : Fin 4 × Fin 4 → ℂ) :
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β) *ᵥ z = 0) ↔
      ∃ c : ℂ, z = c • tfim2FullGibbsVector J h β :=
  tfim2FullDifferenceMatrix_kernel J h β hJ hh hβ z

/-- This interacting parameter has an equally spaced spectrum, so adjacent
transition labels have repeated frequencies. -/
example :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam 1 (Real.sqrt 2)) (0, 1) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam 1 (Real.sqrt 2)) (1, 2) := by
  have hr : Real.sqrt ((1 : ℝ) ^ 2 + 4 * (Real.sqrt 2) ^ 2) = 3 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  change -Real.sqrt ((1 : ℝ) ^ 2 + 4 * (Real.sqrt 2) ^ 2) - (-1) = (-1 : ℝ) - 1
  rw [hr]
  norm_num

example (β : ℝ) (hβ : 0 < β) :
    ((3 / 2 : ℂ) • tfim2FullPlainMatrix 1 (Real.sqrt 2) β -
      tfim2FullDampedMatrix 1 (Real.sqrt 2) β).PosSemidef :=
  tfim2FullDifferenceMatrix_posSemidef 1 (Real.sqrt 2) β (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) hβ

#print axioms fullGramMatrix_plain_entry
#print axioms tfim2FullDifferenceMatrix_posSemidef
#print axioms tfim2FullDifferenceMatrix_kernel

end GibbsTFIM2FullDominationRegression

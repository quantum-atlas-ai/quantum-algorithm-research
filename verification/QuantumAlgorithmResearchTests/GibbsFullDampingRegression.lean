import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceSechGapTransport
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceSechSchur
import Qatlib.Foundations.SpectralForms.CauchyKernel.FullSpaceCauchy


/-! Strict consumers of the complete physical damping and lower-bound transport.

The kernel is written literally on arbitrary finite complex coordinate spaces.
Nonzero repeated labels are exercised explicitly. Actual source consumers
retain the rotated six-Pauli family, every transition, the physical half,
and the exact multiplier `2 * phaseKernel`.
-/

set_option warningAsError true

open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsFullDampingRegression

/-- Arbitrary repeated frequency labels are allowed, and the coefficient
field of the entire kernel is complex. -/
example {κ : Type*} [Fintype κ] (β : ℝ) (ν : κ → ℝ) :
    Matrix.PosSemidef
      (fun i j => ((1 / Real.cosh (β * (ν i - ν j) / 4) : ℝ) : ℂ) : Matrix κ κ ℂ) :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullSechKernel_posSemidef β ν

example {κ : Type*} [Fintype κ] (β : ℝ) (ν : κ → ℝ) (z : κ → ℂ) :
    0 ≤ star z ⬝ᵥ
      ((fun i j => ((1 / Real.cosh (β * (ν i - ν j) / 4) : ℝ) : ℂ)) *ᵥ z) :=
  (Qatlib.Concepts.GibbsSource.SourceForms.fullSechKernel_posSemidef β ν).dotProduct_mulVec_nonneg z

/-- Two distinct labels have the same genuinely nonzero frequency. -/
example (β ω : ℝ) (hω : ω ≠ 0) :
    let ν : Fin 3 → ℝ := ![ω, ω, -ω]
    ν 0 = ν 1 ∧ ν 0 ≠ 0 ∧
      Matrix.PosSemidef
        (fun i j => ((1 / Real.cosh (β * (ν i - ν j) / 4) : ℝ) : ℂ) :
          Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨rfl, hω, ?_⟩
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullSechKernel_posSemidef β ![ω, ω, -ω]

/-- Full sixteen-dimensional source assembly with the actual six rotated
local Paulis, stated directly through the complete Gram definition. -/
example (J h : ℝ) {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
      (fun P : Fin 6 => (tfim2FullBasis J h)ᴴ * tfim2FullPauli P *
        tfim2FullBasis J h)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_damped_posSemidef hβ (tfim2FullLam J h) _

/-- The physical `W/2` appears literally, with the adjoint on the first
factor and all proposal and transition labels still in the finite sums. -/
example (J h : ℝ) {β : ℝ} (hβ : 0 < β) :
    (∑ P : Fin 6, ∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4,
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) b) *
        (2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) a - Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) b)) /
          2 : ℝ) : ℂ) •
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (tfim2FullLam J h) β
          ((tfim2FullBasis J h)ᴴ * tfim2FullPauli P * tfim2FullBasis J h) a)ᴴ *
          Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (tfim2FullLam J h) β
            ((tfim2FullBasis J h)ᴴ * tfim2FullPauli P * tfim2FullBasis J h) b)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_damped_posSemidef hβ (tfim2FullLam J h) _

/-- A completely unrestricted complex direction in the actual full space. -/
example (J h : ℝ) {β : ℝ} (hβ : 0 < β) (z : Fin 4 × Fin 4 → ℂ) :
    0 ≤ star z ⬝ᵥ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (tfim2FullProposal J h) *ᵥ z) :=
  (tfim2FullDampedMatrix_posSemidef J h hβ).dotProduct_mulVec_nonneg z

/-- The interacting parameter with colliding nonzero Bohr frequencies is
covered by the exact actual damped positivity theorem. -/
example (β : ℝ) (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam 1 (Real.sqrt 2)) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
      (tfim2FullProposal 1 (Real.sqrt 2))).PosSemidef :=
  tfim2FullDampedMatrix_posSemidef 1 (Real.sqrt 2) hβ

/-- Actual lower-bound transport, with the entire normalized complement
written out and no damped-positivity assumption. -/
example (J h β δ : ℝ)
    (hplain : (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun _ => 1) (tfim2FullProposal J h) -
      (δ : ℂ) •
        (1 - (((Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β))⁻¹ : ℝ) : ℂ) •
          Matrix.vecMulVec (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β)
            (star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β)))).PosSemidef) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (tfim2FullProposal J h) -
      (δ : ℂ) •
        (1 - (((Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β))⁻¹ : ℝ) : ℂ) •
          Matrix.vecMulVec (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β)
            (star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β)))).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_damped_lowerBound (tfim2FullLam J h) β (tfim2FullProposal J h) δ hplain

example (J h β δ : ℝ)
    (hplain : (tfim2FullPlainMatrix J h β -
      (δ : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement (tfim2FullGibbsVector J h β)).PosSemidef)
    (z : Fin 4 × Fin 4 → ℂ) :
    0 ≤ star z ⬝ᵥ ((tfim2FullDampedMatrix J h β -
      (δ : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement (tfim2FullGibbsVector J h β)) *ᵥ z) :=
  (tfim2FullDampedMatrix_lowerBound J h β δ hplain).dotProduct_mulVec_nonneg z

#print axioms Qatlib.Foundations.SpectralForms.CauchyKernel.fullCauchyKernel_posSemidef
#print axioms tfim2FullDampedMatrix_posSemidef
#print axioms tfim2FullDampedMatrix_lowerBound

end GibbsFullDampingRegression

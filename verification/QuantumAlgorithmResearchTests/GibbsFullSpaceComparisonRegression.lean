import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceComparison


/-! Strict consumers for complete frequency damping and the actual comparison.

The first consumer uses a non-even kernel and therefore tests the direction of
the frequency difference. The physical consumers keep the sixteen coordinates,
the six separate proposal Grams, and the single source factor `W/2`. They assert
entry identities, sector support and Gibbs membership, not positivity of the
complete difference or uniqueness of its kernel.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsFullSpaceComparisonRegression

/-- A signed, non-even kernel detects reversal of input and output frequency.
The energies may coincide and the proposals may be arbitrary complex matrices. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (p q : Fin D × Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => ω) A p q =
      ((lam q.1 - lam q.2 - (lam p.1 - lam p.2) : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A p q :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_kernel_entry lam β (fun ω => ω) A p q

/-- The actual sech damping uses the opposite convention only after evenness
is established; no distinct-frequency premise is supplied. -/
example (J h β : ℝ) (p q : Fin 4 × Fin 4) :
    tfim2FullDampedMatrix J h β p q =
      ((1 / Real.cosh (β *
          (tfim2FullLam J h p.1 - tfim2FullLam J h p.2 -
            (tfim2FullLam J h q.1 - tfim2FullLam J h q.2)) / 4) : ℝ) : ℂ) *
        tfim2FullPlainMatrix J h β p q := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2Full_damping] using tfim2FullDampedMatrix_entry J h β p q

/-- Literal source assembly of the actual comparison, including the physical
half. The proposal sum is outside the transition Gram, preventing cross-proposal terms. -/
example (J h β : ℝ) :
    (3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β =
      ∑ P : Fin 6, ∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4,
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
            (tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
            (tfim2FullLam J h b.1 - tfim2FullLam J h b.2) *
          (3 / 2 - 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
            ((tfim2FullLam J h a.1 - tfim2FullLam J h a.2) -
              (tfim2FullLam J h b.1 - tfim2FullLam J h b.2))) / 2 : ℝ) : ℂ) •
          ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (tfim2FullLam J h) β (tfim2FullProposal J h P) a)ᴴ *
            Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (tfim2FullLam J h) β (tfim2FullProposal J h P) b) := by
  simpa only [tfim2FullDifferenceMatrix, tfim2FullMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight,
    tfim2FullDifferenceKernel, Qatlib.Concepts.GibbsSource.SourceForms.fullNu] using tfim2FullDifferenceMatrix_eq_fullMatrix J h β

/-- Different proved physical sectors remain uncoupled in the same actual difference. -/
example (J h β : ℝ) (p q : Fin 4 × Fin 4)
    (hne : tfim2FullSector p ≠ tfim2FullSector q) :
    ((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β) p q = 0 :=
  tfim2FullDifferenceMatrix_off_sector J h β p q hne

/-- The explicitly retained Gibbs vector is nonzero and is annihilated by
the actual matrix difference. The assertion does not identify the whole kernel. -/
example (J h β : ℝ) :
    tfim2FullGibbsVector J h β ≠ 0 ∧
      ((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β) *ᵥ
        tfim2FullGibbsVector J h β = 0 :=
  tfim2FullDifferenceMatrix_gibbs J h β

end GibbsFullSpaceComparisonRegression

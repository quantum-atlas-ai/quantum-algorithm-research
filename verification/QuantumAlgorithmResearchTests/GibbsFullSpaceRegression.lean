import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullParent
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs


/-! Strict consumers for the complete four-level TFIM parent representation.

The tests restate the physical Pauli inputs, all sixteen transition labels,
the source thermal transport, the actual weighted operator action, a nonzero
explicit Gibbs vector, and the full symmetry support. They do not certify the
analytic `3/2` inequality, uniqueness of the kernel, or a spectral-gap bound.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsFullSpaceRegression

/-- Independent literal inputs in the computational basis, in physical order
`X0,Y0,Z0,X1,Y1,Z1`, with no normalization factor. -/
private def pauliLiteral : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, -Complex.I, 0; 0, 0, 0, -Complex.I;
       Complex.I, 0, 0, 0; 0, Complex.I, 0, 0],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0;
       0, 0, 0, -Complex.I; 0, 0, Complex.I, 0],
    !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]]

private theorem physical_pauli_literal : tfim2FullPauli = pauliLiteral := by
  funext P
  ext i j
  fin_cases P <;> fin_cases i <;> fin_cases j <;>
    norm_num [tfim2FullPauli, pauliLiteral, tfim2X0, tfim2A0, tfim2Z0,
      tfim2X1, tfim2A1, tfim2Z1, Matrix.map_apply, Matrix.smul_apply]

/-- Both inverse identities are consumed: the complete basis cannot be a
two-column embedding disguised as a change of coordinates. -/
example (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2FullBasis J h)ᴴ * tfim2FullBasis J h = (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      tfim2FullBasis J h * (tfim2FullBasis J h)ᴴ = 1 :=
  ⟨tfim2FullBasis_conjTranspose_mul J h hJ, tfim2FullBasis_mul_conjTranspose J h hJ⟩

/-- Literal physical Hamiltonian and literal four-level spectrum. -/
example (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2FullBasis J h)ᴴ *
      ( (!![2 * h, 0, 0, J; 0, 0, J, 0; 0, J, 0, 0; J, 0, 0, -2 * h] :
          Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal) * tfim2FullBasis J h =
      Matrix.diagonal (fun i =>
        (( ![-Real.sqrt (J ^ 2 + 4 * h ^ 2), -J, J,
             Real.sqrt (J ^ 2 + 4 * h ^ 2)] : Fin 4 → ℝ) i : ℂ)) := by
  simpa only [tfim2H, tfim2FullLam] using tfim2FullBasis_diagonalizes J h hJ

/-- All sixteen transitions reconstruct each of the actual six rotated
Paulis, including diagonal transitions and repeated-frequency labels. -/
example (J h : ℝ) (P : Fin 6) :
    (∑ a : Fin 4 × Fin 4, matUnit a.1 a.2
      (((tfim2FullBasis J h)ᴴ * pauliLiteral P * tfim2FullBasis J h) a.1 a.2)) =
      (tfim2FullBasis J h)ᴴ * pauliLiteral P * tfim2FullBasis J h := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullTransition, tfim2FullProposal, physical_pauli_literal] using
    Qatlib.Concepts.GibbsSource.SourceForms.fullTransition_sum (tfim2FullProposal J h P)

/-- The physical transition labels have the source's commutator sign. -/
example (J h : ℝ) (P : Fin 6) (a : Fin 4 × Fin 4) :
    Matrix.diagonal (fun i => (tfim2FullLam J h i : ℂ)) *
        matUnit a.1 a.2 (tfim2FullProposal J h P a.1 a.2)
      - matUnit a.1 a.2 (tfim2FullProposal J h P a.1 a.2) *
        Matrix.diagonal (fun i => (tfim2FullLam J h i : ℂ)) =
      ((tfim2FullLam J h a.1 - tfim2FullLam J h a.2 : ℝ) : ℂ) •
        matUnit a.1 a.2 (tfim2FullProposal J h P a.1 a.2) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullTransition, Qatlib.Concepts.GibbsSource.SourceForms.fullNu] using
    Qatlib.Concepts.GibbsSource.SourceForms.fullTransition_bohr (tfim2FullLam J h) (tfim2FullProposal J h P) a

/-- Explicit alpha-to-W transport on actual physical transition frequencies. -/
example (J h β : ℝ) (kern : ℝ → ℝ) (a b : Fin 4 × Fin 4) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullWeight (tfim2FullLam J h) β kern a b =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β (tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
        (tfim2FullLam J h b.1 - tfim2FullLam J h b.2)
        * Real.exp (β * ((tfim2FullLam J h a.1 - tfim2FullLam J h a.2) +
            (tfim2FullLam J h b.1 - tfim2FullLam J h b.2)) / 4)
        * kern ((tfim2FullLam J h a.1 - tfim2FullLam J h a.2) -
            (tfim2FullLam J h b.1 - tfim2FullLam J h b.2)) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNu] using
    Qatlib.Concepts.GibbsSource.SourceForms.fullWeight_eq_source_transport (tfim2FullLam J h) β kern a b

/-- The damped multiplier is sech, not half of sech. The separate physical
half remains inside each `parentGramFamOp`. -/
example (β ω : ℝ) : 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω = 1 / Real.cosh (β * ω / 4) :=
  tfim2Full_damping β ω

set_option maxRecDepth 4096 in
/-- An actual matrix entry equals the parent applied to the corresponding
matrix unit. The outer proposal sum and inner sixteen-label family are literal. -/
example (J h β : ℝ) (kern : ℝ → ℝ) (p q : Fin 4 × Fin 4) :
    tfim2FullMatrix J h β kern p q =
      (∑ P : Fin 6, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin 4 × Fin 4 =>
          Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
            (tfim2FullLam J h b.1 - tfim2FullLam J h b.2)
            * kern ((tfim2FullLam J h a.1 - tfim2FullLam J h a.2) -
              (tfim2FullLam J h b.1 - tfim2FullLam J h b.2)))
        (gibbsDiag (tfim2FullLam J h) β)
        (fun a : Fin 4 × Fin 4 =>
          matUnit a.1 a.2 (tfim2FullProposal J h P a.1 a.2))
        (matUnit q.1 q.2 1)) p.1 p.2 := by
  simpa only [tfim2FullMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp, LinearMap.sum_apply,
    Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Qatlib.Concepts.GibbsSource.SourceForms.fullTransition] using!
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_entry (tfim2FullLam J h) β kern (tfim2FullProposal J h) p q

set_option maxRecDepth 4096 in
/-- End-to-end action on every complex 4-by-4 input. The right-hand side
restates the physical spectrum, literal six Pauli inputs, source weights,
all sixteen transitions, and actual library family operators independently. -/
example (J h β : ℝ) (kern : ℝ → ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    let lam : Fin 4 → ℝ :=
      ![-Real.sqrt (J ^ 2 + 4 * h ^ 2), -J, J, Real.sqrt (J ^ 2 + 4 * h ^ 2)]
    let A : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
      fun P => (tfim2FullBasis J h)ᴴ * pauliLiteral P * tfim2FullBasis J h
    (tfim2FullMatrix J h β kern).mulVec (fun p : Fin 4 × Fin 4 => X p.1 p.2) =
      fun p : Fin 4 × Fin 4 =>
        (∑ P : Fin 6, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
          (fun a b : Fin 4 × Fin 4 =>
            Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam a.1 - lam a.2) (lam b.1 - lam b.2)
              * kern ((lam a.1 - lam a.2) - (lam b.1 - lam b.2)))
          (gibbsDiag lam β)
          (fun a : Fin 4 × Fin 4 => matUnit a.1 a.2 (A P a.1 a.2)) X) p.1 p.2 := by
  dsimp only
  simpa only [tfim2FullParent, Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp, LinearMap.sum_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    tfim2FullLam, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Qatlib.Concepts.GibbsSource.SourceForms.fullTransition, tfim2FullProposal,
    physical_pauli_literal] using! tfim2FullMatrix_mulVec J h β kern X

/-- The physical plain parent's Rayleigh form consumes the existing source
form on each actual complete sixteen-transition proposal family. -/
example (J h β : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (tfim2FullParent J h β (fun _ => 1) X)).re =
      ∑ P : Fin 6, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag (tfim2FullLam J h) β)
        (fun a : Fin 4 × Fin 4 => tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
        (fun a : Fin 4 × Fin 4 =>
          matUnit a.1 a.2 (tfim2FullProposal J h P a.1 a.2)) X).re := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Qatlib.Concepts.GibbsSource.SourceForms.fullTransition] using! tfim2FullParent_plain_rayleigh J h β X

/-- Literal sech damping matches the source damped form, including the
factor two relative to phaseKernel and the physical half in the parent. -/
example (J h β : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (tfim2FullParent J h β
      (fun ω => 1 / Real.cosh (β * ω / 4)) X)).re =
      ∑ P : Fin 6, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag (tfim2FullLam J h) β)
        (fun a : Fin 4 × Fin 4 => tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
        (fun a : Fin 4 × Fin 4 =>
          matUnit a.1 a.2 (tfim2FullProposal J h P a.1 a.2)) X).re := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Qatlib.Concepts.GibbsSource.SourceForms.fullTransition, tfim2Full_damping] using!
    tfim2FullParent_damped_rayleigh J h β X

/-- The explicit unnormalized Gibbs matrix has its exact normalization
relative to the positive square root consumed by `parentFactor`. -/
example (J h β : ℝ) :
    (Matrix.diagonal (fun i : Fin 4 =>
        (Real.exp (-(β * tfim2FullLam J h i) / 2) : ℂ))) =
      (Real.sqrt (∑ i : Fin 4, Real.exp (-(β * tfim2FullLam J h i))) : ℂ) •
        CFC.sqrt (gibbsDiag (tfim2FullLam J h) β) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsPartition] using
    Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix_eq_smul_sqrt (tfim2FullLam J h) β

/-- The concrete full diagonal Gibbs vector is nonzero and belongs to both
physical kernels. No small coordinate or positive eigenvalue is discarded. -/
example (J h β : ℝ) :
    let lam : Fin 4 → ℝ :=
      ![-Real.sqrt (J ^ 2 + 4 * h ^ 2), -J, J, Real.sqrt (J ^ 2 + 4 * h ^ 2)]
    let r : (Fin 4 × Fin 4) → ℂ := fun p =>
      if p.1 = p.2 then (Real.exp (-(β * lam p.1) / 2) : ℂ) else 0
    r ≠ 0 ∧ (tfim2FullPlainMatrix J h β).mulVec r = 0 ∧
      (tfim2FullDampedMatrix J h β).mulVec r = 0 := by
  dsimp only
  simpa only [tfim2FullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix, Matrix.diagonal_apply, tfim2FullLam] using!
    tfim2FullMatrices_gibbs J h β

/-- A literal complete sector partition is consumed by the physical
off-block theorem, not by an independently truncated model. -/
example (J h β : ℝ) (kern : ℝ → ℝ) (p q : Fin 4 × Fin 4)
    (hne :
      ( !![0, 1, 2, 0; 1, 0, 3, 1; 2, 3, 0, 2; 0, 1, 2, 0] :
        Matrix (Fin 4) (Fin 4) (Fin 4)) p.1 p.2 ≠
      ( !![0, 1, 2, 0; 1, 0, 3, 1; 2, 3, 0, 2; 0, 1, 2, 0] :
        Matrix (Fin 4) (Fin 4) (Fin 4)) q.1 q.2) :
    tfim2FullMatrix J h β kern p q = 0 :=
  tfim2FullMatrix_off_sector J h β kern p q hne

/-- The sector sizes account for all sixteen coordinates exactly once. -/
example :
    let sector : (Fin 4 × Fin 4) → Fin 4 := fun p =>
      ( !![0, 1, 2, 0; 1, 0, 3, 1; 2, 3, 0, 2; 0, 1, 2, 0] :
        Matrix (Fin 4) (Fin 4) (Fin 4)) p.1 p.2
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => sector p = 0)).card = 6 ∧
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => sector p = 1)).card = 4 ∧
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => sector p = 2)).card = 4 ∧
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => sector p = 3)).card = 2 :=
  tfim2FullSector_cards

end GibbsFullSpaceRegression

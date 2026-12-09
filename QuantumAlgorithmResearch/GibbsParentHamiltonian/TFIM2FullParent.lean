module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullBasis
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSymmetry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # The complete two-qubit TFIM source parent

The proposals are the six unnormalized local Pauli matrices, rotated by the
proved complete four-level eigenbasis. The parent is the physical half-weighted
sum of their individual complete transition Grams. All sixteen operator
coordinates and all repeated-frequency cross terms are retained.

This module proves the source-factor/matrix bridge, a nonzero Gibbs vector in
both kernels, and the actual `6+4+4+2` symmetry support. It does not yet prove
the analytic `3/2` theorem, uniqueness of the kernel, or a spectral-gap bound.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The original equal-weight, unnormalized local Pauli family in the order
`X0,Y0,Z0,X1,Y1,Z1`. No identity or cross-proposal Gram is added. -/
def tfim2FullPauli : Fin 6 → Operator 4 :=
  ![tfim2X0.map Complex.ofReal, Complex.I • tfim2A0.map Complex.ofReal,
    tfim2Z0.map Complex.ofReal, tfim2X1.map Complex.ofReal,
    Complex.I • tfim2A1.map Complex.ofReal, tfim2Z1.map Complex.ofReal]

/-- Actual local Pauli proposals in the complete normalized energy basis. -/
noncomputable def tfim2FullProposal (J h : ℝ) (P : Fin 6) : Operator 4 :=
  (tfim2FullBasis J h)ᴴ * tfim2FullPauli P * tfim2FullBasis J h

/-- Full source parent, with an explicit scalar damping kernel. -/
noncomputable def tfim2FullParent (J h β : ℝ) (kern : ℝ → ℝ) :
    Operator 4 →ₗ[ℂ] Operator 4 :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp (tfim2FullLam J h) β kern (tfim2FullProposal J h)

/-- The complete sixteen-dimensional matrix assembled from the actual factors. -/
noncomputable def tfim2FullMatrix (J h β : ℝ) (kern : ℝ → ℝ) :
    Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β kern (tfim2FullProposal J h)

noncomputable def tfim2FullPlainMatrix (J h β : ℝ) :
    Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ := tfim2FullMatrix J h β (fun _ => 1)

noncomputable def tfim2FullDampedMatrix (J h β : ℝ) :
    Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ :=
  tfim2FullMatrix J h β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)

/-- The damping multiplier is `sech(beta*omega/4)`, with its factor two made explicit. -/
theorem tfim2Full_damping (β ω : ℝ) :
    2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω = 1 / Real.cosh (β * ω / 4) := by
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel
  ring

/-- The complete source matrix has the action of the actual parent on every
complex operator, including all population and coherence directions. -/
theorem tfim2FullMatrix_mulVec (J h β : ℝ) (kern : ℝ → ℝ) (X : Operator 4) :
    (tfim2FullMatrix J h β kern).mulVec (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullVec (tfim2FullParent J h β kern X) :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_mulVec (tfim2FullLam J h) β kern (tfim2FullProposal J h) X

private theorem tfim2Full_hs_sum_re (X : Operator 4) (f : Fin 6 → Operator 4) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (∑ P, f P)).re = ∑ P, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (f P)).re := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right]
  exact map_sum Qatlib.Concepts.GibbsSource.CkgBounds.complexReAddMonoidHom (fun P => Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (f P)) Finset.univ

/-- The actual plain parent's Rayleigh form is the sum of the six library
CKG source forms on their complete transition families. -/
theorem tfim2FullParent_plain_rayleigh (J h β : ℝ) (X : Operator 4) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (tfim2FullParent J h β (fun _ => 1) X)).re =
      ∑ P : Fin 6, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag (tfim2FullLam J h) β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h)) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X).re := by
  rw [tfim2FullParent, Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp_apply, tfim2Full_hs_sum_re]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hform := Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_eq_parentGramFamOp
    (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (gibbsDiag (tfim2FullLam J h) β))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullWeight (tfim2FullLam J h) β (fun _ => 1))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X
  rw [← hform]
  have hw : Qatlib.Concepts.GibbsSource.SourceForms.fullWeight (tfim2FullLam J h) β (fun _ => 1) =
      fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) a)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) b) := by
    funext a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one]
  rw [hw]
  rfl

/-- The damped parent's Rayleigh form consumes the source form with its
single built-in phase kernel. Its matrix uses `2*phaseKernel` and the physical half. -/
theorem tfim2FullParent_damped_rayleigh (J h β : ℝ) (X : Operator 4) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (tfim2FullParent J h β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) X)).re =
      ∑ P : Fin 6, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag (tfim2FullLam J h) β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h)) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X).re := by
  rw [tfim2FullParent, Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp_apply, tfim2Full_hs_sum_re]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hform := Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_eq_parentGramFamOp
    (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (gibbsDiag (tfim2FullLam J h) β))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullWeight (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X
  rw [← hform]
  congr 1
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hcoef : Qatlib.Concepts.GibbsSource.SourceForms.fullWeight (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) a b / 2 =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) b)
        * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) a - Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) b) := by
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullWeight
    ring
  rw [hcoef]

/-- Parity `Z0 Z1` on the ordered energy eigenvectors. -/
def tfim2FullParity : Fin 4 → ℂ := ![1, -1, -1, 1]

/-- Qubit swap on the ordered energy eigenvectors. -/
def tfim2FullSwapSign : Fin 4 → ℂ := ![1, -1, 1, 1]

def tfim2FullPauliParity : Fin 6 → ℂ := ![-1, -1, 1, -1, -1, 1]

/-- Swapping qubits permutes all six proposals and preserves their weights. -/
def tfim2FullSwapProposal : Fin 6 ≃ Fin 6 where
  toFun := ![3, 4, 5, 0, 1, 2]
  invFun := ![3, 4, 5, 0, 1, 2]
  left_inv := by intro P; fin_cases P <;> rfl
  right_inv := by intro P; fin_cases P <;> rfl

theorem tfim2FullParity_sq (i : Fin 4) : tfim2FullParity i * tfim2FullParity i = 1 := by
  fin_cases i <;> norm_num [tfim2FullParity]

theorem tfim2FullParity_star (i : Fin 4) : star (tfim2FullParity i) = tfim2FullParity i := by
  fin_cases i <;> simp [tfim2FullParity]

theorem tfim2FullSwapSign_sq (i : Fin 4) :
    tfim2FullSwapSign i * tfim2FullSwapSign i = 1 := by
  fin_cases i <;> norm_num [tfim2FullSwapSign]

theorem tfim2FullSwapSign_star (i : Fin 4) :
    star (tfim2FullSwapSign i) = tfim2FullSwapSign i := by
  fin_cases i <;> simp [tfim2FullSwapSign]

theorem tfim2FullPauliParity_sq (P : Fin 6) :
    tfim2FullPauliParity P * tfim2FullPauliParity P = 1 := by
  fin_cases P <;> norm_num [tfim2FullPauliParity]

theorem tfim2FullPauliParity_star (P : Fin 6) :
    star (tfim2FullPauliParity P) = tfim2FullPauliParity P := by
  fin_cases P <;> simp [tfim2FullPauliParity]

set_option maxHeartbeats 2000000 in
/-- Parity covariance is checked on the original six rotated Pauli matrices. -/
theorem tfim2FullProposal_parity (J h : ℝ) (P : Fin 6) (i j : Fin 4) :
    tfim2FullParity i * tfim2FullProposal J h P i j * tfim2FullParity j =
      tfim2FullPauliParity P * tfim2FullProposal J h P i j := by
  fin_cases P <;> fin_cases i <;> fin_cases j <;>
    simp [tfim2FullProposal, tfim2FullPauli, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
      Fin.sum_univ_four, tfim2FullBasis_apply, tfim2V, tfim2v0, tfim2v1,
      tfim2w0, tfim2w1, tfim2X0, tfim2X1, tfim2A0, tfim2A1, tfim2Z0, tfim2Z1,
      tfim2FullParity, tfim2FullPauliParity]

set_option maxHeartbeats 2000000 in
/-- Swap covariance permutes the actual equal-weight proposal family. -/
theorem tfim2FullProposal_swap (J h : ℝ) (P : Fin 6) (i j : Fin 4) :
    tfim2FullSwapSign i * tfim2FullProposal J h P i j * tfim2FullSwapSign j =
      tfim2FullProposal J h (tfim2FullSwapProposal P) i j := by
  fin_cases P <;> fin_cases i <;> fin_cases j <;>
    simp [tfim2FullProposal, tfim2FullPauli, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
      Fin.sum_univ_four, tfim2FullBasis_apply, tfim2V, tfim2v0, tfim2v1,
      tfim2w0, tfim2w1, tfim2X0, tfim2X1, tfim2A0, tfim2A1, tfim2Z0, tfim2Z1,
      tfim2FullSwapSign, tfim2FullSwapProposal] <;> ring

/-- Parity is a symmetry of the complete physical source matrix. -/
theorem tfim2FullMatrix_parity (J h β : ℝ) (kern : ℝ → ℝ) :
    fullSignMatrix tfim2FullParity * tfim2FullMatrix J h β kern *
      fullSignMatrix tfim2FullParity = tfim2FullMatrix J h β kern := by
  exact fullGramMatrix_sign_conj (tfim2FullLam J h) β kern (tfim2FullProposal J h)
    tfim2FullParity tfim2FullParity_sq tfim2FullParity_star (Equiv.refl (Fin 6))
    tfim2FullPauliParity tfim2FullPauliParity_sq tfim2FullPauliParity_star
    (tfim2FullProposal_parity J h)

/-- Swap is a symmetry of the complete physical source matrix. -/
theorem tfim2FullMatrix_swap (J h β : ℝ) (kern : ℝ → ℝ) :
    fullSignMatrix tfim2FullSwapSign * tfim2FullMatrix J h β kern *
      fullSignMatrix tfim2FullSwapSign = tfim2FullMatrix J h β kern := by
  apply fullGramMatrix_sign_conj (tfim2FullLam J h) β kern (tfim2FullProposal J h)
    tfim2FullSwapSign tfim2FullSwapSign_sq tfim2FullSwapSign_star tfim2FullSwapProposal
    (fun _ => 1) (by intro P; norm_num) (by intro P; simp)
  intro P i j
  simpa using tfim2FullProposal_swap J h P i j

/-- Sector order is `++`, `--`, `-+`, `+-`; every matrix unit occurs once. -/
def tfim2FullSector (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) : Fin 4 :=
  (!![0, 1, 2, 0; 1, 0, 3, 1; 2, 3, 0, 2; 0, 1, 2, 0] :
    Matrix (Fin 4) (Fin 4) (Fin 4)) p.1 p.2

set_option maxHeartbeats 800000 in
theorem tfim2FullSector_eq_iff (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    tfim2FullSector p = tfim2FullSector q ↔
      fullSign tfim2FullParity p = fullSign tfim2FullParity q ∧
      fullSign tfim2FullSwapSign p = fullSign tfim2FullSwapSign q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [tfim2FullSector, fullSign, tfim2FullParity, tfim2FullSwapSign] <;> decide

/-- Actual off-sector entries vanish; this conclusion is derived from the
two proved symmetries of the complete six-proposal physical assembly. -/
theorem tfim2FullMatrix_off_sector (J h β : ℝ) (kern : ℝ → ℝ)
    (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (hne : tfim2FullSector p ≠ tfim2FullSector q) :
    tfim2FullMatrix J h β kern p q = 0 := by
  by_cases hp : fullSign tfim2FullParity p = fullSign tfim2FullParity q
  · have hs : fullSign tfim2FullSwapSign p ≠ fullSign tfim2FullSwapSign q := by
      intro hs
      exact hne ((tfim2FullSector_eq_iff p q).mpr ⟨hp, hs⟩)
    exact fullMatrix_entry_zero_of_sign tfim2FullSwapSign tfim2FullSwapSign_sq
      (tfim2FullMatrix_swap J h β kern) p q hs
  · exact fullMatrix_entry_zero_of_sign tfim2FullParity tfim2FullParity_sq
      (tfim2FullMatrix_parity J h β kern) p q hp

theorem tfim2FullSector_cards :
    (Finset.univ.filter (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 => tfim2FullSector p = 0)).card = 6 ∧
    (Finset.univ.filter (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 => tfim2FullSector p = 1)).card = 4 ∧
    (Finset.univ.filter (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 => tfim2FullSector p = 2)).card = 4 ∧
    (Finset.univ.filter (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 => tfim2FullSector p = 3)).card = 2 := by
  decide

/-- The unnormalized Gibbs square root in the complete energy coordinates. -/
noncomputable def tfim2FullGibbsVector (J h β : ℝ) : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β

theorem tfim2FullGibbsVector_ne_zero (J h β : ℝ) :
    tfim2FullGibbsVector J h β ≠ 0 :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector_ne_zero (tfim2FullLam J h) β

/-- Both physical parents kill the same nonzero complete Gibbs vector. This
proves membership in the kernels, without claiming that either kernel is unique. -/
theorem tfim2FullMatrices_gibbs (J h β : ℝ) :
    tfim2FullGibbsVector J h β ≠ 0 ∧
      (tfim2FullPlainMatrix J h β).mulVec (tfim2FullGibbsVector J h β) = 0 ∧
      (tfim2FullDampedMatrix J h β).mulVec (tfim2FullGibbsVector J h β) = 0 := by
  refine ⟨tfim2FullGibbsVector_ne_zero J h β, ?_, ?_⟩
  · exact Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_gibbsVector_eq_zero (tfim2FullLam J h) β (fun _ => 1)
      (tfim2FullProposal J h)
  · exact Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_gibbsVector_eq_zero (tfim2FullLam J h) β
      (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (tfim2FullProposal J h)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceComparison
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpacePositivity
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity

@[expose] public section

/-! # Actual entries in the odd-swap two-dimensional TFIM sector

All identities below concern the actual six proposals `U^H P U` and the
complete sixteen-dimensional `tfim2FullPlainMatrix`. In particular, the
matrix is not rebuilt after compressing to the two odd energy levels.
The scalar coefficient conventions retain the physical half and the
transported source weight of `fullGramMatrix`.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- Coefficients of the existing normalized even column 0 against odd states. -/
noncomputable def tfim2OddP0 (J h : ℝ) : ℝ :=
  (J / Real.sqrt (tfim2FullNormSq J h 0) +
    (2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) /
      Real.sqrt (tfim2FullNormSq J h 0)) / Real.sqrt 2

noncomputable def tfim2OddQ0 (J h : ℝ) : ℝ :=
  ((2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) /
      Real.sqrt (tfim2FullNormSq J h 0) -
    J / Real.sqrt (tfim2FullNormSq J h 0)) / Real.sqrt 2

/-- Coefficients of the existing normalized even column 3 against odd states. -/
noncomputable def tfim2OddP3 (J h : ℝ) : ℝ :=
  (J / Real.sqrt (tfim2FullNormSq J h 3) +
    (Real.sqrt (J ^ 2 + 4 * h ^ 2) - 2 * h) /
      Real.sqrt (tfim2FullNormSq J h 3)) / Real.sqrt 2

noncomputable def tfim2OddQ3 (J h : ℝ) : ℝ :=
  (J / Real.sqrt (tfim2FullNormSq J h 3) -
    (Real.sqrt (J ^ 2 + 4 * h ^ 2) - 2 * h) /
      Real.sqrt (tfim2FullNormSq J h 3)) / Real.sqrt 2

/-- Closed rows of all six actual proposals at odd level 1. -/
noncomputable def tfim2OddRowOne (J h : ℝ) : Matrix (Fin 6) (Fin 4) ℂ :=
  !![-(tfim2OddP0 J h : ℂ), 0, 0, -(tfim2OddQ3 J h : ℂ);
    Complex.I * (tfim2OddQ0 J h : ℂ), 0, 0, -Complex.I * (tfim2OddP3 J h : ℂ);
    0, 0, 1, 0;
    (tfim2OddP0 J h : ℂ), 0, 0, (tfim2OddQ3 J h : ℂ);
    -Complex.I * (tfim2OddQ0 J h : ℂ), 0, 0, Complex.I * (tfim2OddP3 J h : ℂ);
    0, 0, -1, 0]

/-- Closed rows of all six actual proposals at odd level 2. -/
noncomputable def tfim2OddRowTwo (J h : ℝ) : Matrix (Fin 6) (Fin 4) ℂ :=
  !![-(tfim2OddQ0 J h : ℂ), 0, 0, (tfim2OddP3 J h : ℂ);
    Complex.I * (tfim2OddP0 J h : ℂ), 0, 0, Complex.I * (tfim2OddQ3 J h : ℂ);
    0, 1, 0, 0;
    -(tfim2OddQ0 J h : ℂ), 0, 0, (tfim2OddP3 J h : ℂ);
    Complex.I * (tfim2OddP0 J h : ℂ), 0, 0, Complex.I * (tfim2OddQ3 J h : ℂ);
    0, -1, 0, 0]

set_option maxHeartbeats 4000000 in
/-- This table is derived from the actual four-column basis and physical Pauli matrices. -/
theorem tfim2FullProposal_odd_row_one (J h : ℝ) (P : Fin 6) (r : Fin 4) :
    tfim2FullProposal J h P 1 r = tfim2OddRowOne J h P r := by
  have hs : (((Real.sqrt (2 : ℝ)) : ℂ)) ^ 2 = (2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hsi : (((Real.sqrt (2 : ℝ)) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    simpa only [inv_pow, one_div] using congrArg (fun z : ℂ => z⁻¹) hs
  fin_cases P <;> fin_cases r <;>
    simp [tfim2FullProposal, tfim2FullPauli, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
      Fin.sum_univ_four, tfim2FullBasis_apply, tfim2FullNormSq,
      tfim2V, tfim2v0, tfim2v1, tfim2w0, tfim2w1,
      tfim2X0, tfim2X1, tfim2A0, tfim2A1, tfim2Z0, tfim2Z1,
      tfim2OddRowOne, tfim2OddP0, tfim2OddQ0, tfim2OddP3, tfim2OddQ3,
      div_eq_mul_inv] <;>
    ring_nf <;> norm_num [hsi]

set_option maxHeartbeats 4000000 in
/-- The other odd row uses the same actual phases and unnormalized proposals. -/
theorem tfim2FullProposal_odd_row_two (J h : ℝ) (P : Fin 6) (r : Fin 4) :
    tfim2FullProposal J h P 2 r = tfim2OddRowTwo J h P r := by
  have hs : (((Real.sqrt (2 : ℝ)) : ℂ)) ^ 2 = (2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hsi : (((Real.sqrt (2 : ℝ)) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    simpa only [inv_pow, one_div] using congrArg (fun z : ℂ => z⁻¹) hs
  fin_cases P <;> fin_cases r <;>
    simp [tfim2FullProposal, tfim2FullPauli, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
      Fin.sum_univ_four, tfim2FullBasis_apply, tfim2FullNormSq,
      tfim2V, tfim2v0, tfim2v1, tfim2w0, tfim2w1,
      tfim2X0, tfim2X1, tfim2A0, tfim2A1, tfim2Z0, tfim2Z1,
      tfim2OddRowTwo, tfim2OddP0, tfim2OddQ0, tfim2OddP3, tfim2OddQ3,
      div_eq_mul_inv] <;>
    ring_nf <;> norm_num [hsi]

/-- Hermiticity is verified on the actual six physical proposals. -/
theorem tfim2FullPauli_conjTranspose (P : Fin 6) :
    (tfim2FullPauli P)ᴴ = tfim2FullPauli P := by
  fin_cases P <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [tfim2FullPauli, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.smul_apply, tfim2X0, tfim2X1, tfim2A0, tfim2A1, tfim2Z0, tfim2Z1]

/-- Adjoint congruence `U^H P U` preserves Hermiticity without assuming unitarity. -/
theorem tfim2FullProposal_conjTranspose (J h : ℝ) (P : Fin 6) :
    (tfim2FullProposal J h P)ᴴ = tfim2FullProposal J h P := by
  unfold tfim2FullProposal
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, tfim2FullPauli_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem tfim2FullProposal_odd_col_one (J h : ℝ) (P : Fin 6) (r : Fin 4) :
    tfim2FullProposal J h P r 1 = star (tfim2OddRowOne J h P r) := by
  have hh := congrArg (fun M : Operator 4 => M r 1)
    (tfim2FullProposal_conjTranspose J h P)
  simpa only [Matrix.conjTranspose_apply, tfim2FullProposal_odd_row_one] using hh.symm

theorem tfim2FullProposal_odd_col_two (J h : ℝ) (P : Fin 6) (r : Fin 4) :
    tfim2FullProposal J h P r 2 = star (tfim2OddRowTwo J h P r) := by
  have hh := congrArg (fun M : Operator 4 => M r 2)
    (tfim2FullProposal_conjTranspose J h P)
  simpa only [Matrix.conjTranspose_apply, tfim2FullProposal_odd_row_two] using hh.symm

/-- Only the two actual Z proposals connect the odd energy levels. -/
def tfim2OddZSign : Fin 6 → ℂ := ![0, 0, 1, 0, 0, -1]

theorem tfim2FullProposal_12 (J h : ℝ) (P : Fin 6) :
    tfim2FullProposal J h P 1 2 = tfim2OddZSign P := by
  rw [tfim2FullProposal_odd_row_one]
  fin_cases P <;> rfl

theorem tfim2FullProposal_21 (J h : ℝ) (P : Fin 6) :
    tfim2FullProposal J h P 2 1 = tfim2OddZSign P := by
  rw [tfim2FullProposal_odd_row_two]
  fin_cases P <;> rfl

theorem tfim2FullProposal_11 (J h : ℝ) (P : Fin 6) :
    tfim2FullProposal J h P 1 1 = 0 := by
  rw [tfim2FullProposal_odd_row_one]
  fin_cases P <;> rfl

theorem tfim2FullProposal_22 (J h : ℝ) (P : Fin 6) :
    tfim2FullProposal J h P 2 2 = 0 := by
  rw [tfim2FullProposal_odd_row_two]
  fin_cases P <;> rfl

/-- Both thermal cross terms, before any source-weight or proposal sum. -/
noncomputable def tfim2OddCrossFactor (lam : Fin 4 → ℝ) (β : ℝ) : ℂ :=
  (Real.exp (-(β * (lam 2 - lam 1)) / 4) : ℂ) *
      (Real.exp (β * (lam 1 - lam 2) / 4) : ℂ) +
    (Real.exp (β * (lam 2 - lam 1) / 4) : ℂ) *
      (Real.exp (-(β * (lam 1 - lam 2)) / 4) : ℂ)

set_option maxHeartbeats 8000000 in
/-- Complete-factor cross entry: the output supports force exactly these two transitions.
The proposal is arbitrary complex, so conjugate-first Gram orientation is explicit. -/
theorem fullFactorGram_odd_offdiag (lam : Fin 4 → ℝ) (β : ℝ) (A : Operator 4)
    (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b) (1, 2) (2, 1) =
      if a = (2, 1) ∧ b = (1, 2) then
        -(star (A 2 1) * A 1 2) * tfim2OddCrossFactor lam β else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_four, Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2OddCrossFactor,
      -Complex.ofReal_exp]
  ring

/-- The retained full-space sum collapses only after the actual factor entry has been proved. -/
theorem fullGramMatrix_odd_offdiag {ι : Type*} [Fintype ι]
    (lam : Fin 4 → ℝ) (β : ℝ) (kern : ℝ → ℝ) (A : ι → Operator 4) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A (1, 2) (2, 1) =
      ∑ P, ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern (2, 1) (1, 2) / 2 : ℝ) : ℂ) *
        (-(star (A P 2 1) * A P 1 2) * tfim2OddCrossFactor lam β) := by
  classical
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    fullFactorGram_odd_offdiag, ite_and, mul_ite]

/-- On the actual complete spectrum, these thermal factors sum to `2 cosh(beta J)`. -/
theorem tfim2OddCrossFactor_tfim (J h β : ℝ) :
    tfim2OddCrossFactor (tfim2FullLam J h) β =
      ((Real.exp (-(β * J)) + Real.exp (β * J) : ℝ) : ℂ) := by
  change
    (Real.exp (-(β * (J - -J)) / 4) : ℂ) *
        (Real.exp (β * (-J - J) / 4) : ℂ) +
      (Real.exp (β * (J - -J) / 4) : ℂ) *
        (Real.exp (-(β * (-J - J)) / 4) : ℂ) = _
  have hn : -(β * (J - -J)) / 4 + β * (-J - J) / 4 = -(β * J) := by ring
  have hp : β * (J - -J) / 4 + -(β * (-J - J)) / 4 = β * J := by ring
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Real.exp_add, ← Real.exp_add, hn, hp]

/-- Actual off-diagonal entry, with the physical half and actual six-proposal sum evaluated. -/
theorem tfim2FullPlainMatrix_odd_offdiag_source (J h β : ℝ) :
    tfim2FullPlainMatrix J h β (1, 2) (2, 1) =
      -(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (2 * J) (-(2 * J)) : ℂ) *
        ((Real.exp (-(β * J)) + Real.exp (β * J) : ℝ) : ℂ) := by
  have hn21 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (2, 1) = 2 * J := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam]
    ring
  have hn12 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (1, 2) = -(2 * J) := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam]
    ring
  unfold tfim2FullPlainMatrix tfim2FullMatrix
  rw [fullGramMatrix_odd_offdiag, tfim2OddCrossFactor_tfim]
  simp only [tfim2FullProposal_12, tfim2FullProposal_21, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, hn21, hn12,
    mul_one]
  norm_num [Fin.sum_univ_succ, tfim2OddZSign]
  ring

/-- Explicit transported Gaussian entry of the actual full parent, without assuming distinct gaps. -/
theorem tfim2FullPlainMatrix_odd_offdiag_exp (J h β : ℝ) :
    tfim2FullPlainMatrix J h β (1, 2) (2, 1) =
      ((-(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-2 * (β * J) ^ 2)) *
        (Real.exp (-(β * J)) + Real.exp (β * J)) : ℝ) : ℂ) := by
  have hw : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (2 * J) (-(2 * J)) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-2 * (β * J) ^ 2) := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight]
    congr 2
    ring
  rw [tfim2FullPlainMatrix_odd_offdiag_source, hw]
  push_cast
  ring

/-- These are actual column-normalization consequences, not assumptions on four free amplitudes. -/
theorem tfim2OddP0_sq_add_Q0_sq (J h : ℝ) (hJ : J ≠ 0) :
    tfim2OddP0 J h ^ 2 + tfim2OddQ0 J h ^ 2 = 1 := by
  have hc : (J / Real.sqrt (tfim2FullNormSq J h 0)) ^ 2 +
      ((2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) /
        Real.sqrt (tfim2FullNormSq J h 0)) ^ 2 = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0)
      (tfim2FullBasisReal_transpose_mul J h hJ)
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      tfim2FullBasisReal_apply, tfim2V, tfim2v0, tfim2v1, tfim2w0, tfim2w1,
      pow_two] at hh
    simp only [pow_two]
    convert hh using 1
    ring
  unfold tfim2OddP0 tfim2OddQ0
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [hc]

theorem tfim2OddP3_sq_add_Q3_sq (J h : ℝ) (hJ : J ≠ 0) :
    tfim2OddP3 J h ^ 2 + tfim2OddQ3 J h ^ 2 = 1 := by
  have hc : (J / Real.sqrt (tfim2FullNormSq J h 3)) ^ 2 +
      ((Real.sqrt (J ^ 2 + 4 * h ^ 2) - 2 * h) /
        Real.sqrt (tfim2FullNormSq J h 3)) ^ 2 = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 3 3)
      (tfim2FullBasisReal_transpose_mul J h hJ)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      tfim2FullBasisReal_apply, tfim2V, tfim2v0, tfim2v1, tfim2w0, tfim2w1,
      pow_two] using hh
  unfold tfim2OddP3 tfim2OddQ3
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [hc]

/-- Exact proposal strength into level 1; the even levels 0 and 3 are retained. -/
theorem tfim2FullProposal_odd_col_one_normsum (J h : ℝ) (hJ : J ≠ 0) (r : Fin 4) :
    (∑ P : Fin 6, star (tfim2FullProposal J h P r 1) * tfim2FullProposal J h P r 1) =
      if r = 1 then 0 else 2 := by
  have hp0 : (tfim2OddP0 J h : ℂ) ^ 2 + (tfim2OddQ0 J h : ℂ) ^ 2 = 1 := by
    exact_mod_cast tfim2OddP0_sq_add_Q0_sq J h hJ
  have hp3 : (tfim2OddP3 J h : ℂ) ^ 2 + (tfim2OddQ3 J h : ℂ) ^ 2 = 1 := by
    exact_mod_cast tfim2OddP3_sq_add_Q3_sq J h hJ
  fin_cases r
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 0 1) *
      tfim2FullProposal J h P 0 1) = (2 : ℂ)
    simp [tfim2FullProposal_odd_col_one, tfim2OddRowOne, Fin.sum_univ_succ]
    ring_nf
    norm_num [Complex.I_sq]
    linear_combination 2 * hp0
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 1 1) *
      tfim2FullProposal J h P 1 1) = (0 : ℂ)
    norm_num [tfim2FullProposal_odd_col_one, tfim2OddRowOne, Fin.sum_univ_succ]
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 2 1) *
      tfim2FullProposal J h P 2 1) = (2 : ℂ)
    norm_num [tfim2FullProposal_21, tfim2OddZSign, Fin.sum_univ_succ]
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 3 1) *
      tfim2FullProposal J h P 3 1) = (2 : ℂ)
    simp [tfim2FullProposal_odd_col_one, tfim2OddRowOne, Fin.sum_univ_succ]
    ring_nf
    norm_num [Complex.I_sq]
    linear_combination 2 * hp3

/-- Exact proposal strength out of level 2, including both even levels. -/
theorem tfim2FullProposal_odd_row_two_normsum (J h : ℝ) (hJ : J ≠ 0) (r : Fin 4) :
    (∑ P : Fin 6, star (tfim2FullProposal J h P 2 r) * tfim2FullProposal J h P 2 r) =
      if r = 2 then 0 else 2 := by
  have hp0 : (tfim2OddP0 J h : ℂ) ^ 2 + (tfim2OddQ0 J h : ℂ) ^ 2 = 1 := by
    exact_mod_cast tfim2OddP0_sq_add_Q0_sq J h hJ
  have hp3 : (tfim2OddP3 J h : ℂ) ^ 2 + (tfim2OddQ3 J h : ℂ) ^ 2 = 1 := by
    exact_mod_cast tfim2OddP3_sq_add_Q3_sq J h hJ
  fin_cases r
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 2 0) *
      tfim2FullProposal J h P 2 0) = (2 : ℂ)
    simp [tfim2FullProposal_odd_row_two, tfim2OddRowTwo, Fin.sum_univ_succ]
    ring_nf
    norm_num [Complex.I_sq]
    linear_combination 2 * hp0
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 2 1) *
      tfim2FullProposal J h P 2 1) = (2 : ℂ)
    norm_num [tfim2FullProposal_odd_row_two, tfim2OddRowTwo, Fin.sum_univ_succ]
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 2 2) *
      tfim2FullProposal J h P 2 2) = (0 : ℂ)
    simp [tfim2FullProposal_22]
  · change (∑ P : Fin 6, star (tfim2FullProposal J h P 2 3) *
      tfim2FullProposal J h P 2 3) = (2 : ℂ)
    simp [tfim2FullProposal_odd_row_two, tfim2OddRowTwo, Fin.sum_univ_succ]
    ring_nf
    norm_num [Complex.I_sq]
    linear_combination 2 * hp3

/-- Thermal diagonal contribution of a retained transition to the `E12` input. -/
noncomputable def tfim2OddDiagFactor (lam : Fin 4 → ℝ) (β : ℝ)
    (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) : ℂ :=
  (if a.2 = 1 then (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ) ^ 2 else 0) +
    (if a.1 = 2 then (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ) ^ 2 else 0)

set_option maxHeartbeats 8000000 in
/-- Since the actual odd diagonal proposal entries vanish, only equal transitions contribute
to this diagonal Gram entry. This still includes transitions through levels 0 and 3. -/
theorem fullFactorGram_odd_diag (lam : Fin 4 → ℝ) (β : ℝ) (A : Operator 4)
    (h11 : A 1 1 = 0) (h22 : A 2 2 = 0) (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b) (1, 2) (1, 2) =
      if a = b then
        (star (A a.1 a.2) * A a.1 a.2) * tfim2OddDiagFactor lam β a else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_four, Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2OddDiagFactor, h11, h22,
      -Complex.ofReal_exp] <;>
    ring

/-- Proposal norms appear only after collapsing the already proved full-factor identity. -/
theorem fullGramMatrix_odd_diag {ι : Type*} [Fintype ι]
    (lam : Fin 4 → ℝ) (β : ℝ) (kern : ℝ → ℝ) (A : ι → Operator 4)
    (h11 : ∀ P, A P 1 1 = 0) (h22 : ∀ P, A P 2 2 = 0) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A (1, 2) (1, 2) =
      ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4, ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a a / 2 : ℝ) : ℂ) *
        tfim2OddDiagFactor lam β a * (∑ P, star (A P a.1 a.2) * A P a.1 a.2) := by
  classical
  have hentry (P : ι) (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b)
          (1, 2) (1, 2) =
        if a = b then
          (star (A P a.1 a.2) * A P a.1 a.2) * tfim2OddDiagFactor lam β a else 0 :=
    fullFactorGram_odd_diag lam β (A P) (h11 P) (h22 P) a b
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hentry]
  simp only [mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

/-- The two original full-space coordinates, in the fixed sector order. -/
def tfim2OddCoord : Fin 2 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 := ![(1, 2), (2, 1)]

/-- The positive contributions through the two even energy levels, with multiplicity retained. -/
noncomputable def tfim2OddS (J h β : ℝ) : ℝ :=
  Real.exp (-((β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / 2) ^ 2)) *
      Real.cosh (β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / 2) +
    Real.exp (-((β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + J) / 2) ^ 2)) *
      Real.cosh (β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + J) / 2)

noncomputable def tfim2OddT (J β : ℝ) : ℝ :=
  Real.exp (-((β * J) ^ 2)) * Real.cosh (β * J)

noncomputable def tfim2OddEta (y : ℝ) : ℝ :=
  Real.exp (-(y ^ 2)) * (3 - 2 / Real.cosh y)

/-- A submatrix of the actual full difference matrix, with no new parent model. -/
noncomputable def tfim2OddDifferenceBlock (J h β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (tfim2FullDifferenceMatrix J h β).submatrix tfim2OddCoord tfim2OddCoord

/-- The paired thermal contribution of one indexed transition path. -/
noncomputable def tfim2OddPairRate (β ν : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν ν *
    (Real.exp (-(β * ν) / 4) ^ 2 + Real.exp (β * ν / 4) ^ 2)

theorem tfim2OddPairRate_cosh (β ν : ℝ) :
    tfim2OddPairRate β ν =
      2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-((β * ν / 2) ^ 2)) * Real.cosh (β * ν / 2) := by
  have hn : Real.exp (-(β * ν) / 4) ^ 2 = Real.exp (-(β * ν / 2)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (β * ν / 4) ^ 2 = Real.exp (β * ν / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hw : -(β ^ 2 / 4) * ν ^ 2 = -((β * ν / 2) ^ 2) := by ring
  rw [tfim2OddPairRate, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self, hn, hp, hw, Real.cosh_eq]
  ring

theorem tfim2OddPairRate_neg (β ν : ℝ) : tfim2OddPairRate β (-ν) = tfim2OddPairRate β ν := by
  rw [tfim2OddPairRate_cosh, tfim2OddPairRate_cosh]
  simp only [mul_neg, neg_div, neg_sq, Real.cosh_neg]

/-- The actual diagonal is a sum of three path contributions, not a set of distinct gaps. -/
theorem tfim2FullPlainMatrix_odd_diag_one_source (J h β : ℝ) (hJ : J ≠ 0) :
    tfim2FullPlainMatrix J h β (1, 2) (1, 2) =
      ((tfim2OddPairRate β (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) +
        tfim2OddPairRate β (Real.sqrt (J ^ 2 + 4 * h ^ 2) + J) +
        tfim2OddPairRate β (2 * J) : ℝ) : ℂ) := by
  let R := Real.sqrt (J ^ 2 + 4 * h ^ 2)
  have hn01 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (0, 1) = -(R - J) := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
    ring
  have hn21 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (2, 1) = 2 * J := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam]
    ring
  have hn31 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (3, 1) = R + J := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
  have hn20 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (2, 0) = R + J := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
    ring
  have hn23 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (2, 3) = -(R - J) := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
  have hraw : tfim2FullPlainMatrix J h β (1, 2) (1, 2) =
      ((tfim2OddPairRate β (-(R - J)) + tfim2OddPairRate β (R + J) +
        tfim2OddPairRate β (2 * J) : ℝ) : ℂ) := by
    unfold tfim2FullPlainMatrix tfim2FullMatrix
    rw [fullGramMatrix_odd_diag _ _ _ _
      (tfim2FullProposal_11 J h) (tfim2FullProposal_22 J h)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [tfim2OddDiagFactor, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one, Fin.isValue, reduceIte]
    simp only [
      tfim2FullProposal_odd_col_one_normsum J h hJ,
      tfim2FullProposal_odd_row_two_normsum J h hJ, Fin.isValue, reduceIte,
      mul_zero, add_zero]
    simp only [hn01, hn21, hn31, hn20, hn23, tfim2OddPairRate]
    push_cast
    ring
  rw [hraw, tfim2OddPairRate_neg]

theorem tfim2FullPlainMatrix_odd_diag_one (J h β : ℝ) (hJ : J ≠ 0) :
    tfim2FullPlainMatrix J h β (1, 2) (1, 2) =
      ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (tfim2OddS J h β + tfim2OddT J β) : ℝ) : ℂ) := by
  rw [tfim2FullPlainMatrix_odd_diag_one_source J h β hJ]
  have htwo : β * (2 * J) / 2 = β * J := by ring
  simp only [tfim2OddPairRate_cosh, htwo, tfim2OddS, tfim2OddT]
  congr 1
  ring

/-- Hermiticity transports the already computed column strength to the corresponding row. -/
theorem tfim2FullProposal_odd_row_one_normsum (J h : ℝ) (hJ : J ≠ 0) (r : Fin 4) :
    (∑ P : Fin 6, star (tfim2FullProposal J h P 1 r) * tfim2FullProposal J h P 1 r) =
      if r = 1 then 0 else 2 := by
  have hh := tfim2FullProposal_odd_col_one_normsum J h hJ r
  simpa only [tfim2FullProposal_odd_col_one, tfim2FullProposal_odd_row_one,
    star_star, mul_comm] using hh

theorem tfim2FullProposal_odd_col_two_normsum (J h : ℝ) (hJ : J ≠ 0) (r : Fin 4) :
    (∑ P : Fin 6, star (tfim2FullProposal J h P r 2) * tfim2FullProposal J h P r 2) =
      if r = 2 then 0 else 2 := by
  have hh := tfim2FullProposal_odd_row_two_normsum J h hJ r
  simpa only [tfim2FullProposal_odd_col_two, tfim2FullProposal_odd_row_two,
    star_star, mul_comm] using hh

noncomputable def tfim2OddDiagFactorReverse (lam : Fin 4 → ℝ) (β : ℝ)
    (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) : ℂ :=
  (if a.2 = 2 then (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ) ^ 2 else 0) +
    (if a.1 = 1 then (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ) ^ 2 else 0)

set_option maxHeartbeats 8000000 in
/-- The second diagonal is computed from the actual factors as well; Hermiticity alone
would not imply equality of the two diagonal entries. -/
theorem fullFactorGram_odd_diag_reverse (lam : Fin 4 → ℝ) (β : ℝ) (A : Operator 4)
    (h11 : A 1 1 = 0) (h22 : A 2 2 = 0) (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b) (2, 1) (2, 1) =
      if a = b then
        (star (A a.1 a.2) * A a.1 a.2) * tfim2OddDiagFactorReverse lam β a else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_four, Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2OddDiagFactorReverse, h11, h22,
      -Complex.ofReal_exp] <;>
    ring

theorem fullGramMatrix_odd_diag_reverse {ι : Type*} [Fintype ι]
    (lam : Fin 4 → ℝ) (β : ℝ) (kern : ℝ → ℝ) (A : ι → Operator 4)
    (h11 : ∀ P, A P 1 1 = 0) (h22 : ∀ P, A P 2 2 = 0) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A (2, 1) (2, 1) =
      ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4, ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a a / 2 : ℝ) : ℂ) *
        tfim2OddDiagFactorReverse lam β a * (∑ P, star (A P a.1 a.2) * A P a.1 a.2) := by
  classical
  have hentry (P : ι) (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b)
          (2, 1) (2, 1) =
        if a = b then
          (star (A P a.1 a.2) * A P a.1 a.2) * tfim2OddDiagFactorReverse lam β a else 0 :=
    fullFactorGram_odd_diag_reverse lam β (A P) (h11 P) (h22 P) a b
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hentry]
  simp only [mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

theorem tfim2FullPlainMatrix_odd_diag_two_source (J h β : ℝ) (hJ : J ≠ 0) :
    tfim2FullPlainMatrix J h β (2, 1) (2, 1) =
      ((tfim2OddPairRate β (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) +
        tfim2OddPairRate β (Real.sqrt (J ^ 2 + 4 * h ^ 2) + J) +
        tfim2OddPairRate β (2 * J) : ℝ) : ℂ) := by
  let R := Real.sqrt (J ^ 2 + 4 * h ^ 2)
  have hn02 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (0, 2) = -(R + J) := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
    ring
  have hn12 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (1, 2) = -(2 * J) := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam]
    ring
  have hn32 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (3, 2) = R - J := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
  have hn10 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (1, 0) = R - J := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
    ring
  have hn13 : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (1, 3) = -(R + J) := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam, R]
    ring
  have hraw : tfim2FullPlainMatrix J h β (2, 1) (2, 1) =
      ((tfim2OddPairRate β (R - J) + tfim2OddPairRate β (-(R + J)) +
        tfim2OddPairRate β (-(2 * J)) : ℝ) : ℂ) := by
    unfold tfim2FullPlainMatrix tfim2FullMatrix
    rw [fullGramMatrix_odd_diag_reverse _ _ _ _
      (tfim2FullProposal_11 J h) (tfim2FullProposal_22 J h)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [tfim2OddDiagFactorReverse, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one, Fin.isValue, reduceIte]
    simp only [
      tfim2FullProposal_odd_col_two_normsum J h hJ,
      tfim2FullProposal_odd_row_one_normsum J h hJ, Fin.isValue, reduceIte,
      mul_zero, add_zero]
    simp only [hn02, hn12, hn32, hn10, hn13, tfim2OddPairRate]
    push_cast
    ring
  rw [hraw, tfim2OddPairRate_neg, tfim2OddPairRate_neg]

theorem tfim2FullPlainMatrix_odd_diag_two (J h β : ℝ) (hJ : J ≠ 0) :
    tfim2FullPlainMatrix J h β (2, 1) (2, 1) =
      ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (tfim2OddS J h β + tfim2OddT J β) : ℝ) : ℂ) := by
  rw [tfim2FullPlainMatrix_odd_diag_two_source J h β hJ]
  have htwo : β * (2 * J) / 2 = β * J := by ring
  simp only [tfim2OddPairRate_cosh, htwo, tfim2OddS, tfim2OddT]
  congr 1
  ring

theorem tfim2FullPlainMatrix_odd_offdiag_cosh (J h β : ℝ) :
    tfim2FullPlainMatrix J h β (1, 2) (2, 1) =
      ((-2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-2 * (β * J) ^ 2) * Real.cosh (β * J) : ℝ) : ℂ) := by
  rw [tfim2FullPlainMatrix_odd_offdiag_exp]
  congr 1
  rw [Real.cosh_eq]
  ring

theorem tfim2FullPlainMatrix_odd_offdiag_reverse (J h β : ℝ) :
    tfim2FullPlainMatrix J h β (2, 1) (1, 2) =
      ((-2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-2 * (β * J) ^ 2) * Real.cosh (β * J) : ℝ) : ℂ) := by
  have hh : (tfim2FullPlainMatrix J h β)ᴴ = tfim2FullPlainMatrix J h β :=
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_isHermitian (tfim2FullLam J h) β (tfim2FullProposal J h)
  have he := congrArg (fun M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ => M (2, 1) (1, 2)) hh
  simpa only [Matrix.conjTranspose_apply, tfim2FullPlainMatrix_odd_offdiag_cosh,
    Qatlib.Concepts.GibbsSource.CkgBounds.star_ofReal] using he.symm

theorem tfim2FullDifferenceMatrix_odd_diag_one (J h β : ℝ) (hJ : J ≠ 0) :
    tfim2FullDifferenceMatrix J h β (1, 2) (1, 2) =
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (tfim2OddS J h β + tfim2OddT J β) : ℝ) : ℂ) := by
  rw [tfim2FullDifferenceMatrix_entry, tfim2FullPlainMatrix_odd_diag_one J h β hJ]
  simp only [sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  push_cast
  ring

theorem tfim2FullDifferenceMatrix_odd_diag_two (J h β : ℝ) (hJ : J ≠ 0) :
    tfim2FullDifferenceMatrix J h β (2, 1) (2, 1) =
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (tfim2OddS J h β + tfim2OddT J β) : ℝ) : ℂ) := by
  rw [tfim2FullDifferenceMatrix_entry, tfim2FullPlainMatrix_odd_diag_two J h β hJ]
  simp only [sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  push_cast
  ring

theorem tfim2FullDifferenceMatrix_odd_offdiag (J h β : ℝ) :
    tfim2FullDifferenceMatrix J h β (1, 2) (2, 1) =
      ((-Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (tfim2OddT J β * tfim2OddEta (β * J)) : ℝ) : ℂ) := by
  have hnu : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (1, 2) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (2, 1) = -(4 * J) := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam]
    ring
  have harg : β * (-(4 * J)) / 4 = -(β * J) := by ring
  have he : Real.exp (-2 * (β * J) ^ 2) =
      Real.exp (-((β * J) ^ 2)) * Real.exp (-((β * J) ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [tfim2FullDifferenceMatrix_entry, tfim2FullPlainMatrix_odd_offdiag_cosh,
    hnu, tfim2Full_damping, harg, Real.cosh_neg, ← Complex.ofReal_mul]
  congr 1
  rw [he]
  unfold tfim2OddT tfim2OddEta
  ring

theorem tfim2FullDifferenceMatrix_odd_offdiag_reverse (J h β : ℝ) :
    tfim2FullDifferenceMatrix J h β (2, 1) (1, 2) =
      ((-Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (tfim2OddT J β * tfim2OddEta (β * J)) : ℝ) : ℂ) := by
  have hnu : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (2, 1) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) (1, 2) = 4 * J := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2FullLam]
    ring
  have harg : β * (4 * J) / 4 = β * J := by ring
  have he : Real.exp (-2 * (β * J) ^ 2) =
      Real.exp (-((β * J) ^ 2)) * Real.exp (-((β * J) ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [tfim2FullDifferenceMatrix_entry, tfim2FullPlainMatrix_odd_offdiag_reverse,
    hnu, tfim2Full_damping, harg, ← Complex.ofReal_mul]
  congr 1
  rw [he]
  unfold tfim2OddT tfim2OddEta
  ring

/-- Exact equality of the actual submatrix with its four closed entries.
The three diagonal path contributions retain multiplicity even at coincident gaps. -/
theorem tfim2OddDifferenceBlock_eq (J h β : ℝ) (hJ : J ≠ 0) :
    tfim2OddDifferenceBlock J h β = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) •
      !![((tfim2OddS J h β + tfim2OddT J β : ℝ) : ℂ),
          -((tfim2OddT J β * tfim2OddEta (β * J) : ℝ) : ℂ);
        -((tfim2OddT J β * tfim2OddEta (β * J) : ℝ) : ℂ),
          ((tfim2OddS J h β + tfim2OddT J β : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change tfim2FullDifferenceMatrix J h β (1, 2) (1, 2) =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ((tfim2OddS J h β + tfim2OddT J β : ℝ) : ℂ)
    simpa only [Complex.ofReal_mul] using tfim2FullDifferenceMatrix_odd_diag_one J h β hJ
  · change tfim2FullDifferenceMatrix J h β (1, 2) (2, 1) =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * -((tfim2OddT J β * tfim2OddEta (β * J) : ℝ) : ℂ)
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, mul_neg] using
      tfim2FullDifferenceMatrix_odd_offdiag J h β
  · change tfim2FullDifferenceMatrix J h β (2, 1) (1, 2) =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * -((tfim2OddT J β * tfim2OddEta (β * J) : ℝ) : ℂ)
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, mul_neg] using
      tfim2FullDifferenceMatrix_odd_offdiag_reverse J h β
  · change tfim2FullDifferenceMatrix J h β (2, 1) (2, 1) =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ((tfim2OddS J h β + tfim2OddT J β : ℝ) : ℂ)
    simpa only [Complex.ofReal_mul] using tfim2FullDifferenceMatrix_odd_diag_two J h β hJ

end QuantumAlgorithmResearch.GibbsParentHamiltonian

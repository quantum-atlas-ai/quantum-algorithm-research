module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
public import Mathlib.Analysis.Matrix.Order
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Actual Gaussian density rows and certified principal modes

The Gaussian proposal preserves positivity and the literal matrix trace.
Residuals in the complete one-body space then isolate a unique principal
mode and control its phase-aligned distance from a supplied trial vector.
-/

open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

private theorem gaussianMode_closed_positive :
    IsClosed {M : Operator D | M.PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_id
  · have h : IsClosed (⋂ v : Fin D → ℂ,
        {M : Operator D | 0 ≤ star v ⬝ᵥ M *ᵥ v}) :=
      isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)
    have heq : {M : Operator D | ∀ v : Fin D → ℂ, 0 ≤ star v ⬝ᵥ M *ᵥ v} =
        ⋂ v : Fin D → ℂ, {M : Operator D | 0 ≤ star v ⬝ᵥ M *ᵥ v} := by
      ext M
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
    have hclosed : IsClosed
        {M : Operator D | ∀ v : Fin D → ℂ, 0 ≤ star v ⬝ᵥ M *ᵥ v} := heq.symm ▸ h
    simpa only [] using! hclosed

@[reducible] private def gaussianModeClosedIci : ClosedIciTopology (Operator D) where
  isClosed_Ici A := by
    change IsClosed {B : Operator D | (B-A).PosSemidef}
    exact gaussianMode_closed_positive.preimage (by fun_prop)

/-- Positivity of the actual Gaussian-filtered proposal follows from its
same-H real-time integral. This includes every finite temperature parameter. -/
theorem physicalFilteredProposal_posSemidef
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.PosSemidef) :
    (physicalFilteredProposal H hH β A).PosSemidef := by
  rw [physicalFilteredProposal_eq_gaussianMatrixExponentialIntegral]
  have hpos : 0 ≤ ∫ t, NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
      NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) ∂dllProposalMeasure β := by
    apply @integral_nonneg ℝ (Operator D) _ _ _ _ _ _ _
      (gaussianModeClosedIci (D := D))
    intro t
    change 0 ≤ NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
      NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H)
    have hstar : (NormedSpace.exp (((t : ℂ) * Complex.I) • H))ᴴ =
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
      congr 1
      simp
    rw [← hstar]
    exact (hA.mul_mul_conjTranspose_same _).nonneg
  exact Matrix.nonneg_iff_posSemidef.mp hpos

/-- The actual Gaussian multiplier fixes every diagonal energy coordinate. -/
theorem trace_physicalFilteredProposal
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Matrix.trace (physicalFilteredProposal H hH β A) = Matrix.trace A := by
  rw [physicalFilteredProposal_eq_spectralMultiplier, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates,
    Matrix.trace_mul_cycle, hermUnitary_star_mul, Matrix.one_mul]
  have hdiag : Matrix.trace
      (bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) =
      Matrix.trace (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) := by
    simp [Matrix.trace, bohrMultiplier, dllGaussianFilter]
  rw [hdiag, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.trace_mul_cycle,
    mul_eq_one_comm.mp (hermUnitary_star_mul H hH), Matrix.one_mul]

/-- A unit one-body vector supplies an actual positive trace-one Gaussian row. -/
theorem physicalFilteredProposal_rankOne_density
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (v : EuclideanSpace ℂ (Fin D)) (hv : ‖v‖ = 1) :
    (physicalFilteredProposal H hH β (Matrix.vecMulVec v (star v))).PosSemidef ∧
      Matrix.trace (physicalFilteredProposal H hH β
        (Matrix.vecMulVec v (star v))) = 1 := by
  refine ⟨physicalFilteredProposal_posSemidef H hH β _
    (Matrix.posSemidef_vecMulVec_self_star _), ?_⟩
  rw [trace_physicalFilteredProposal]
  have hsum := PiLp.norm_sq_eq_of_L2 (fun _ : Fin D => ℂ) v
  rw [hv, one_pow] at hsum
  calc
    Matrix.trace (Matrix.vecMulVec v (star v)) =
        (∑ i, ‖v i‖ ^ 2 : ℝ) := by
      simp only [Matrix.trace, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      change v i * star (v i) = _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = 1 := by exact_mod_cast hsum.symm

/-- The existing complete eigenvector basis diagonalizes the literal matrix action. -/
theorem gaussianMode_eigenvector_apply
    (M : Operator D) (hM : M.IsHermitian) (i : Fin D) :
    M.toEuclideanLin (hM.eigenvectorBasis i) =
      (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
  apply PiLp.ext
  intro k
  change (M *ᵥ ⇑(hM.eigenvectorBasis i)) k =
    (hM.eigenvalues i : ℂ) * (hM.eigenvectorBasis i) k
  simpa only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul, smul_eq_mul] using!
    congrFun (hM.mulVec_eigenvectorBasis i) k

/-- Every residual coefficient uses the same actual matrix and spectral basis. -/
theorem gaussianMode_residual_coefficient
    (M : Operator D) (hM : M.IsHermitian)
    (v : EuclideanSpace ℂ (Fin D)) (ell : ℝ) (i : Fin D) :
    inner ℂ (hM.eigenvectorBasis i) (M.toEuclideanLin v-(ell : ℂ) • v) =
      ((hM.eigenvalues i-ell : ℝ) : ℂ) *
        inner ℂ (hM.eigenvectorBasis i) v := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  rw [inner_sub_right, inner_smul_right, ← hs,
    gaussianMode_eigenvector_apply, inner_smul_left]
  simp only [Complex.conj_ofReal, Complex.ofReal_sub]
  ring

/-- Parseval keeps all one-body residual coordinates. -/
theorem gaussianMode_residual_norm_sq
    (M : Operator D) (hM : M.IsHermitian)
    (v : EuclideanSpace ℂ (Fin D)) (ell : ℝ) :
    ‖M.toEuclideanLin v-(ell : ℂ) • v‖ ^ 2 =
      ∑ i, (hM.eigenvalues i-ell)^2 *
        ‖inner ℂ (hM.eigenvectorBasis i) v‖^2 := by
  rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right
    (M.toEuclideanLin v-(ell : ℂ) • v)]
  apply Finset.sum_congr rfl
  intro i _
  rw [gaussianMode_residual_coefficient, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The literal trace-one condition controls the sum of the actual eigenvalues. -/
theorem gaussianMode_eigenvalues_sum
    (M : Operator D) (hM : M.IsHermitian) (htrace : Matrix.trace M=1) :
    ∑ i, hM.eigenvalues i=1 := by
  have h := congrArg Complex.re (hM.trace_eq_sum_eigenvalues)
  rw [htrace] at h
  simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using! h.symm


/-- A spectral distance bound controls the full Euclidean residual. -/
theorem gaussianMode_separation_residual_lower
    (M : Operator D) (hM : M.IsHermitian)
    (v : EuclideanSpace ℂ (Fin D)) (ell d : ℝ)
    (hsep : ∀ i, d^2 ≤ (hM.eigenvalues i-ell)^2) :
    d^2*‖v‖^2 ≤ ‖M.toEuclideanLin v-(ell : ℂ) • v‖^2 := by
  rw [gaussianMode_residual_norm_sq,
    ← hM.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hsep i) (sq_nonneg _)

/-- A small residual above two thirds forces an actual eigenvalue above three fifths. -/
theorem gaussianMode_exists_principal
    (M : Operator D) (hM : M.IsHermitian)
    (v : EuclideanSpace ℂ (Fin D)) {ell r : ℝ}
    (hell : (2:ℝ)/3<ell) (hv : (1:ℝ)/2<‖v‖)
    (hr : r<(1:ℝ)/30)
    (hres : ‖M.toEuclideanLin v-(ell : ℂ) • v‖≤r) :
    ∃ i, (3:ℝ)/5<hM.eigenvalues i := by
  by_contra hn
  push Not at hn
  have hsep (i : Fin D) : ((1:ℝ)/15)^2≤(hM.eigenvalues i-ell)^2 := by
    have hi := hn i
    have hd : (1:ℝ)/15≤ell-hM.eigenvalues i := by linarith
    nlinarith only [hd, sq_nonneg (ell-hM.eigenvalues i-(1:ℝ)/15)]
  have hlow := gaussianMode_separation_residual_lower M hM v ell ((1:ℝ)/15) hsep
  have hr0 : 0≤r := (norm_nonneg _).trans hres
  have hrsq := pow_le_pow_left₀ (norm_nonneg _) hres 2
  have hvsq : (1:ℝ)/4<‖v‖^2 := by
    nlinarith only [hv, sq_nonneg (‖v‖-(1:ℝ)/2)]
  have hsmall : r^2<(1:ℝ)/900 := by
    nlinarith only [mul_pos (sub_pos.mpr hr) (by linarith : 0<r+(1:ℝ)/30)]
  nlinarith only [hlow, hrsq, hvsq, hsmall]

/-- Positivity and the actual matrix trace force every other eigenvalue below two fifths. -/
theorem gaussianMode_other_eigenvalue_lt
    (M : Operator D) (hM : M.IsHermitian)
    (hpos : M.PosSemidef) (htrace : Matrix.trace M=1)
    {i : Fin D} (hi : (3:ℝ)/5<hM.eigenvalues i)
    (j : Fin D) (hji : j≠i) :
    hM.eigenvalues j<(2:ℝ)/5 := by
  have hsum := gaussianMode_eigenvalues_sum M hM htrace
  have hp (k : Fin D) : 0≤hM.eigenvalues k := hpos.eigenvalues_nonneg k
  have hpair : hM.eigenvalues i+hM.eigenvalues j≤1 := by
    calc
      _ = ∑ k ∈ ({i,j} : Finset (Fin D)), hM.eigenvalues k := by
        simp [Ne.symm hji]
      _ ≤ ∑ k, hM.eigenvalues k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => hp k)
      _ = 1 := hsum
  linarith

/-- The principal eigenvalue and its one-dimensional spectral index are derived. -/
theorem gaussianMode_unique_principal
    (M : Operator D) (hM : M.IsHermitian)
    (hpos : M.PosSemidef) (htrace : Matrix.trace M=1)
    (v : EuclideanSpace ℂ (Fin D)) {ell r : ℝ}
    (hell : (2:ℝ)/3<ell) (hv : (1:ℝ)/2<‖v‖)
    (hr : r<(1:ℝ)/30)
    (hres : ‖M.toEuclideanLin v-(ell : ℂ) • v‖≤r) :
    ∃! i, (3:ℝ)/5<hM.eigenvalues i := by
  obtain ⟨i, hi⟩ := gaussianMode_exists_principal M hM v hell hv hr hres
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  have hother := gaussianMode_other_eigenvalue_lt M hM hpos htrace hi j hji
  linarith

/-- Orthogonal projection onto a selected actual one-body eigenvector. -/
noncomputable def gaussianModeProjection
    (M : Operator D) (hM : M.IsHermitian) (i : Fin D)
    (v : EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  inner ℂ (hM.eigenvectorBasis i) v • hM.eigenvectorBasis i

/-- The projection removes exactly one spectral coefficient. -/
theorem gaussianModeProjection_complement_coefficient
    (M : Operator D) (hM : M.IsHermitian) (i j : Fin D)
    (v : EuclideanSpace ℂ (Fin D)) :
    inner ℂ (hM.eigenvectorBasis j) (v-gaussianModeProjection M hM i v) =
      if j=i then 0 else inner ℂ (hM.eigenvectorBasis j) v := by
  classical
  have hb := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal
  rw [gaussianModeProjection, inner_sub_right, inner_smul_right, hb]
  by_cases h : j=i
  · simp [h]
  · simp [h]

/-- The complementary vector has the full sum of the remaining squared coefficients. -/
theorem gaussianModeProjection_complement_norm_sq
    (M : Operator D) (hM : M.IsHermitian) (i : Fin D)
    (v : EuclideanSpace ℂ (Fin D)) :
    ‖v-gaussianModeProjection M hM i v‖^2 =
      ∑ j ∈ Finset.univ.erase i, ‖inner ℂ (hM.eigenvectorBasis j) v‖^2 := by
  classical
  rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right
    (v-gaussianModeProjection M hM i v)]
  simp_rw [gaussianModeProjection_complement_coefficient]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ite_true, norm_zero, zero_pow (by decide : (2:ℕ)≠0), add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

/-- The actual isolated principal eigenspace has a four-times-residual angle bound. -/
theorem gaussianModeProjection_complement_le
    (M : Operator D) (hM : M.IsHermitian)
    (hpos : M.PosSemidef) (htrace : Matrix.trace M=1)
    {i : Fin D} (hi : (3:ℝ)/5<hM.eigenvalues i)
    (v : EuclideanSpace ℂ (Fin D)) {ell r : ℝ}
    (hell : (2:ℝ)/3<ell)
    (hres : ‖M.toEuclideanLin v-(ell : ℂ) • v‖≤r) :
    ‖v-gaussianModeProjection M hM i v‖≤4*r := by
  have hr0 : 0≤r := (norm_nonneg _).trans hres
  have hs : ((1:ℝ)/4)^2 * ‖v-gaussianModeProjection M hM i v‖^2 ≤
      ‖M.toEuclideanLin v-(ell : ℂ) • v‖^2 := by
    rw [gaussianModeProjection_complement_norm_sq, Finset.mul_sum,
      gaussianMode_residual_norm_sq M hM]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, (hM.eigenvalues j-ell)^2 *
          ‖inner ℂ (hM.eigenvectorBasis j) v‖^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have ho := gaussianMode_other_eigenvalue_lt M hM hpos htrace hi j
          (Finset.ne_of_mem_erase hj)
        have hd : (1:ℝ)/4≤ell-hM.eigenvalues j := by linarith
        have hd2 : ((1:ℝ)/4)^2≤(hM.eigenvalues j-ell)^2 := by
          nlinarith only [hd, sq_nonneg (ell-hM.eigenvalues j-(1:ℝ)/4)]
        exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrsq := pow_le_pow_left₀ (norm_nonneg _) hres 2
  nlinarith only [hs, hrsq, hr0, norm_nonneg (v-gaussianModeProjection M hM i v),
    sq_nonneg (‖v-gaussianModeProjection M hM i v‖-4*r)]


/-- The selected projection lies in the actual eigenspace. -/
theorem gaussianModeProjection_eigenvector
    (M : Operator D) (hM : M.IsHermitian) (i : Fin D)
    (v : EuclideanSpace ℂ (Fin D)) :
    M.toEuclideanLin (gaussianModeProjection M hM i v) =
      (hM.eigenvalues i : ℂ) • gaussianModeProjection M hM i v := by
  unfold gaussianModeProjection
  rw [map_smul, gaussianMode_eigenvector_apply, smul_comm]

/-- Squared-norm error dominates the ordinary normalization error. -/
theorem gaussianMode_norm_error_le_sq
    (v : EuclideanSpace ℂ (Fin D)) :
    |‖v‖-1|≤|‖v‖^2-1| := by
  have hf : |‖v‖^2-1| = |‖v‖-1| *(‖v‖+1) := by
    rw [← abs_of_nonneg (by positivity : 0≤‖v‖+1), ← abs_mul]
    congr 1
    ring
  rw [hf]
  nlinarith only [mul_nonneg (abs_nonneg (‖v‖-1)) (norm_nonneg v)]

/-- Normalizing the actual principal projection chooses its phase and gives
the complete one-body vector error used by the rational certificate. -/
theorem gaussianMode_principal_eigenvector
    (M : Operator D) (hM : M.IsHermitian)
    (hpos : M.PosSemidef) (htrace : Matrix.trace M=1)
    (v : EuclideanSpace ℂ (Fin D)) {ell r : ℝ}
    (hell : (2:ℝ)/3<ell) (hv : (1:ℝ)/2<‖v‖)
    (hr : r<(1:ℝ)/30)
    (hres : ‖M.toEuclideanLin v-(ell : ℂ) • v‖≤r) :
    ∃ (i : Fin D) (u : EuclideanSpace ℂ (Fin D)),
      (3:ℝ)/5<hM.eigenvalues i ∧
      (∀ j, j≠i → hM.eigenvalues j<(2:ℝ)/5) ∧
      ‖u‖=1 ∧ M.toEuclideanLin u=(hM.eigenvalues i : ℂ) • u ∧
      ‖u-v‖≤8*r+|‖v‖^2-1| := by
  obtain ⟨i, hi⟩ := gaussianMode_exists_principal M hM v hell hv hr hres
  let p := gaussianModeProjection M hM i v
  have hperp : ‖v-p‖≤4*r :=
    gaussianModeProjection_complement_le M hM hpos htrace hi v hell hres
  have hp : p≠0 := by
    intro hz
    rw [hz, sub_zero] at hperp
    linarith
  have hpn : ‖p‖≠0 := norm_ne_zero_iff.mpr hp
  let u := (‖p‖ : ℂ)⁻¹ • p
  have hu : ‖u‖=1 := norm_smul_inv_norm hp
  have he : M.toEuclideanLin u=(hM.eigenvalues i : ℂ) • u := by
    change M.toEuclideanLin ((‖p‖ : ℂ)⁻¹ • p) = _
    rw [map_smul, gaussianModeProjection_eigenvector]
    exact smul_comm _ _ _
  have hdist : ‖u-p‖=|‖p‖-1| := by
    have hdiff : u-p = ((‖p‖ : ℂ)⁻¹-1) • p := by
      simp only [u, sub_smul, one_smul]
    have hscalar : (‖p‖⁻¹-1)*‖p‖=1-‖p‖ := by
      rw [sub_mul, inv_mul_cancel₀ hpn, one_mul]
    calc
      _ = |‖p‖⁻¹-1| *‖p‖ := by
        rw [hdiff, norm_smul, ← Complex.ofReal_inv, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ = |(‖p‖⁻¹-1)*‖p‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
      _ = |‖p‖-1| := by rw [hscalar, abs_sub_comm]
  have hnorm : |‖p‖-1|≤‖p-v‖+|‖v‖-1| := by
    calc
      _ = |(‖p‖-‖v‖)+(‖v‖-1)| := by congr 1; ring
      _ ≤ |‖p‖-‖v‖|+|‖v‖-1| := abs_add_le _ _
      _ ≤ _ := add_le_add (abs_norm_sub_norm_le p v) le_rfl
  have htri : ‖u-v‖≤‖u-p‖+‖p-v‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (u-p) (p-v)
  rw [hdist] at htri
  rw [norm_sub_rev p v] at hnorm htri
  have hnormsq := gaussianMode_norm_error_le_sq v
  refine ⟨i, u, hi,
    fun j hji => gaussianMode_other_eigenvalue_lt M hM hpos htrace hi j hji,
    hu, he, ?_⟩
  linarith

/-- Literal dyadic residual and squared-norm errors yield the certificate's
strict two-to-the-minus-twenty-eight actual-mode error. -/
theorem gaussianMode_principal_dyadic_certificate
    (M : Operator D) (hM : M.IsHermitian)
    (hpos : M.PosSemidef) (htrace : Matrix.trace M=1)
    (v : EuclideanSpace ℂ (Fin D)) {ell : ℝ}
    (hell : (2:ℝ)/3<ell)
    (hnorm : |‖v‖^2-1|<1/(2:ℝ)^38)
    (hres : ‖M.toEuclideanLin v-(ell : ℂ) • v‖<1/(2:ℝ)^32) :
    ∃ (i : Fin D) (u : EuclideanSpace ℂ (Fin D)),
      (3:ℝ)/5<hM.eigenvalues i ∧
      (∀ j, j≠i → hM.eigenvalues j<(2:ℝ)/5) ∧
      ‖u‖=1 ∧ M.toEuclideanLin u=(hM.eigenvalues i : ℂ) • u ∧
      ‖u-v‖<1/(2:ℝ)^28 := by
  have hv : (1:ℝ)/2<‖v‖ := by
    have hn := (abs_lt.mp hnorm).1
    nlinarith [norm_nonneg v]
  have hr : ‖M.toEuclideanLin v-(ell : ℂ) • v‖<(1:ℝ)/30 :=
    hres.trans (by norm_num)
  obtain ⟨i, u, hi, ho, hu, he, hd⟩ :=
    gaussianMode_principal_eigenvector M hM hpos htrace v hell hv hr le_rfl
  refine ⟨i, u, hi, ho, hu, he, ?_⟩
  have hconstant : 8*(1/(2:ℝ)^32)+1/(2:ℝ)^38<1/(2:ℝ)^28 := by norm_num
  nlinarith only [hd, hres, hnorm, hconstant]

/-- The actual Gaussian rank-one row supplies positivity and trace internally.
The only numerical inputs are the complete-space candidate residual and norm. -/
theorem physicalFilteredProposal_rankOne_principal_certificate
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (w : EuclideanSpace ℂ (Fin D)) (hw : ‖w‖=1)
    (v : EuclideanSpace ℂ (Fin D)) {ell : ℝ}
    (hell : (2:ℝ)/3<ell)
    (hnorm : |‖v‖^2-1|<1/(2:ℝ)^38)
    (hres : ‖(physicalFilteredProposal H hH β (Matrix.vecMulVec w (star w))).toEuclideanLin v-
      (ell : ℂ) • v‖<1/(2:ℝ)^32) :
    let M := physicalFilteredProposal H hH β (Matrix.vecMulVec w (star w))
    let hM := (physicalFilteredProposal_rankOne_density H hH β w hw).1.isHermitian
    ∃ (i : Fin D) (u : EuclideanSpace ℂ (Fin D)),
      (3:ℝ)/5<hM.eigenvalues i ∧
      (∀ j, j≠i → hM.eigenvalues j<(2:ℝ)/5) ∧
      ‖u‖=1 ∧ M.toEuclideanLin u=(hM.eigenvalues i : ℂ) • u ∧
      ‖u-v‖<1/(2:ℝ)^28 := by
  dsimp only
  have hdensity := physicalFilteredProposal_rankOne_density H hH β w hw
  exact gaussianMode_principal_dyadic_certificate _ hdensity.1.isHermitian
    hdensity.1 hdensity.2 v hell hnorm hres


/-- A physical site projector is the outer product of its canonical unit mode. -/
theorem gaussianMode_site_rankOne (j : Fin D) :
    Matrix.vecMulVec (EuclideanSpace.single j (1:ℂ))
      (star (EuclideanSpace.single j (1:ℂ))) = matUnit j j (1:ℂ) := by
  ext a b
  by_cases ha : a=j <;> by_cases hb : b=j <;>
    simp [Matrix.vecMulVec_apply, matUnit_apply, ha, hb]

/-- The literal Gaussian-filtered physical site row is positive with trace one. -/
theorem physicalFilteredProposal_site_density
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (j : Fin D) :
    (physicalFilteredProposal H hH β (matUnit j j (1:ℂ))).PosSemidef ∧
      Matrix.trace (physicalFilteredProposal H hH β (matUnit j j (1:ℂ)))=1 := by
  have h := physicalFilteredProposal_rankOne_density H hH β
    (EuclideanSpace.single j (1:ℂ)) (by simp)
  rwa [gaussianMode_site_rankOne] at h

/-- A certificate for the original Gaussian site row produces a unit actual
principal mode with its literal dyadic error and complementary spectral bound. -/
theorem physicalFilteredProposal_site_principal_certificate
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (j : Fin D)
    (v : EuclideanSpace ℂ (Fin D)) {ell : ℝ}
    (hell : (2:ℝ)/3<ell)
    (hnorm : |‖v‖^2-1|<1/(2:ℝ)^38)
    (hres : ‖(physicalFilteredProposal H hH β (matUnit j j (1:ℂ))).toEuclideanLin v-
      (ell : ℂ) • v‖<1/(2:ℝ)^32) :
    let M := physicalFilteredProposal H hH β (matUnit j j (1:ℂ))
    let hM := (physicalFilteredProposal_site_density H hH β j).1.isHermitian
    ∃ (i : Fin D) (u : EuclideanSpace ℂ (Fin D)),
      (3:ℝ)/5<hM.eigenvalues i ∧
      (∀ k, k≠i → hM.eigenvalues k<(2:ℝ)/5) ∧
      ‖u‖=1 ∧ M.toEuclideanLin u=(hM.eigenvalues i : ℂ) • u ∧
      ‖u-v‖<1/(2:ℝ)^28 := by
  dsimp only
  have hdensity := physicalFilteredProposal_site_density H hH β j
  exact gaussianMode_principal_dyadic_certificate _ hdensity.1.isHermitian
    hdensity.1 hdensity.2 v hell hnorm hres

#print axioms physicalFilteredProposal_posSemidef
#print axioms trace_physicalFilteredProposal
#print axioms physicalFilteredProposal_rankOne_density
#print axioms gaussianMode_eigenvector_apply
#print axioms gaussianMode_residual_coefficient
#print axioms gaussianMode_residual_norm_sq
#print axioms gaussianMode_eigenvalues_sum
#print axioms gaussianMode_separation_residual_lower
#print axioms gaussianMode_exists_principal
#print axioms gaussianMode_other_eigenvalue_lt
#print axioms gaussianMode_unique_principal
#print axioms gaussianModeProjection
#print axioms gaussianModeProjection_complement_coefficient
#print axioms gaussianModeProjection_complement_norm_sq
#print axioms gaussianModeProjection_complement_le
#print axioms gaussianModeProjection_eigenvector
#print axioms gaussianMode_norm_error_le_sq
#print axioms gaussianMode_principal_eigenvector
#print axioms gaussianMode_principal_dyadic_certificate
#print axioms physicalFilteredProposal_rankOne_principal_certificate
#print axioms gaussianMode_site_rankOne
#print axioms physicalFilteredProposal_site_density
#print axioms physicalFilteredProposal_site_principal_certificate

end QuantumAlgorithmResearch.GibbsParentHamiltonian

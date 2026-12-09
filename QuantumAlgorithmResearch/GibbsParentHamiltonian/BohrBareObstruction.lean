import QuantumAlgorithmResearch.GibbsParentHamiltonian.BohrSectorEnergy
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ImaginaryTimeMultipliers
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianFrequencyWindow
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator


/-!
# Large bare gradients on homogeneous rank-one inputs

This finite-dimensional implication requires an actual large normalized HS
moment of a modularly conjugated proposal. It constructs a spectral matrix
unit, orthogonal to the Gibbs root even when the two energies coincide.
It obstructs domination of the bare *upper* form by a bounded fused form; it
does not furnish a small eigenvalue or a failure of fused gap comparison.
-/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- For k≠i the right product has no (k,j)-entry, even for non-Hermitian C. -/
private theorem offrow_entry (B C : Operator D) (i j k : Fin D) (hk : k ≠ i) :
    (B * matUnit i j 1 - matUnit i j 1 * C) k j = B k i := by
  simp [Matrix.mul_apply, matUnit_apply, hk]

theorem bare_matUnit_row_energy_ge_column (B C : Operator D) (i j : Fin D) :
    (∑ k, Complex.normSq (B k i)) - Complex.normSq (B i i) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (B * matUnit i j 1 - matUnit i j 1 * C)
        (B * matUnit i j 1 - matUnit i j 1 * C)).re := by
  classical
  let T := B * matUnit i j 1 - matUnit i j 1 * C
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
  calc
    _ = ∑ k ∈ Finset.univ.erase i, Complex.normSq (B k i) := by
      have h := Finset.sum_erase_add Finset.univ (fun k => Complex.normSq (B k i)) (Finset.mem_univ i)
      linarith
    _ ≤ ∑ k ∈ Finset.univ.erase i, ∑ l, Complex.normSq (T k l) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← offrow_entry B C i j k (Finset.ne_of_mem_erase hk)]
      exact Finset.single_le_sum (fun l _ => Complex.normSq_nonneg (T k l)) (Finset.mem_univ j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
      (fun k _ _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg (T k l))

private theorem column_of_large_HS (B : Operator D) [NeZero D] (K : ℝ)
    (hK : (D:ℝ)*K ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner B B).re) :
    ∃ i, K ≤ ∑ k, Complex.normSq (B k i) := by
  by_contra! h
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Finset.sum_comm] at hK
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin D)) (fun i _ => h i)
  simpa using (not_lt_of_ge hK (by simpa [nsmul_eq_mul] using hh))

private theorem diag_normSq_le_one_of_unitary (A : Operator D) (hU : Aᴴ * A = 1) (i : Fin D) :
    Complex.normSq (A i i) ≤ 1 := by
  have h := congrArg (fun T : Operator D => (T i i).re) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Matrix.one_apply_eq,
    Complex.one_re] at h
  have he (z : ℂ) : (star z * z).re = Complex.normSq z := by
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp_rw [he] at h
  exact (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (A k i)) (Finset.mem_univ i)).trans h.le

private theorem sharp_gibbsDiag_diag (lam : Fin D → ℝ) (β : ℝ) (A : Operator D) (i : Fin D) :
    sharp (gibbsDiag lam β) A i i = A i i := by
  rw [sharp_gibbsDiag_eq_exponential_conj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have he : Real.exp ((-β/4)*lam i) * Real.exp ((β/4)*lam i) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  calc
    _ = ((Real.exp ((-β/4)*lam i) * Real.exp ((β/4)*lam i) : ℝ) : ℂ) * A i i := by
      push_cast; ring
    _ = _ := by simp [he]

variable [NeZero D]

private theorem diagonal_row_witness (lam : Fin D → ℝ) (β : ℝ) (A : Operator D)
    (hU : Aᴴ*A = 1) (K : ℝ)
    (hK : (D:ℝ)*K ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (sharp (gibbsDiag lam β) A) (sharp (gibbsDiag lam β) A)).re) :
    ∃ i, ∀ j, K-1 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) A (matUnit i j 1))
      (parentFactor (gibbsDiag lam β) A (matUnit i j 1))).re := by
  obtain ⟨i, hi⟩ := column_of_large_HS _ K hK
  refine ⟨i, fun j => ?_⟩
  have h := bare_matUnit_row_energy_ge_column (sharp (gibbsDiag lam β) A) (flat (gibbsDiag lam β) A) i j
  rw [sharp_gibbsDiag_diag] at h
  rw [parentFactor_apply]
  exact (sub_le_sub hi (diag_normSq_le_one_of_unitary A hU i)).trans h

/-- An original-coordinate matrix unit in a full energy eigenbasis. -/
noncomputable def physicalBohrUnit (H : Operator D) (hH : H.IsHermitian) (i j : Fin D) : Operator D :=
  Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (matUnit i j 1)

omit [NeZero D] in
theorem physicalBohrUnit_properties (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (i j : Fin D) (hij : i ≠ j) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (physicalBohrUnit H hH i j) (physicalBohrUnit H hH i j)).re = 1 ∧
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (physicalBohrUnit H hH i j) = 0 ∧
    H * physicalBohrUnit H hH i j - physicalBohrUnit H hH i j * H =
      ((hH.eigenvalues i-hH.eigenvalues j : ℝ) : ℂ) • physicalBohrUnit H hH i j := by
  have hU := hermUnitary_star_mul H hH
  refine ⟨?_, ?_, spectralMatUnit_commutator H _ _ hU (hermSpectral_representation H hH) i j 1⟩
  · simp [physicalBohrUnit, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, hsInner_unitary_conj _ _ _ hU, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left,
      matUnit_apply]
  · unfold physicalBohrUnit Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates hermGibbs
    rw [CFC_sqrt_conj _ _ hU (gibbsDiag_nonneg _ _), hsInner_unitary_conj _ _ _ hU,
      Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_right, cfc_sqrt_gibbsDiag]
    simp [hij]

/-- A modularly enlarged unitary supplies a single Gibbs-orthogonal, homogeneous
rank-one witness for the actual (unfiltered) first-order parent factor. -/
theorem exists_physicalBohrUnit_large_bare_row (hD : 1 < D)
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : Aᴴ * A = 1) (K : ℝ)
    (hK : (D:ℝ)*K ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (sharp (hermGibbs H hH β) A) (sharp (hermGibbs H hH β) A)).re) :
    ∃ i j : Fin D, i ≠ j ∧
      K-1 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (hermGibbs H hH β) A (physicalBohrUnit H hH i j))
        (parentFactor (hermGibbs H hH β) A (physicalBohrUnit H hH i j))).re := by
  classical
  let Ad := Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A
  let ρd := gibbsDiag hH.eigenvalues β
  have hU := hermUnitary_star_mul H hH
  have hU' := mul_eq_one_comm.mp hU
  have hR := fourthRoot_gibbsDiag_isUnit hH.eigenvalues β (0 : Fin D)
  have hAd : Adᴴ * Ad = 1 := by
    calc
      _ = Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (Aᴴ * A) := by
        rw [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul]
        simp [Ad, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_assoc]
      _ = 1 := by simp [hA, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, hU]
  have had : Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH Ad = A := Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse H hH A
  have hs : sharp (hermGibbs H hH β) A = Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (sharp ρd Ad) := by
    conv_lhs => arg 2; rw [← had]
    exact sharp_unitary_conj _ _ _ hU (gibbsDiag_nonneg _ _) hR
  have hk := hK
  rw [hs, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, hsInner_unitary_conj _ _ _ hU] at hk
  obtain ⟨i, hi⟩ := diagonal_row_witness _ _ Ad hAd K hk
  letI : Nontrivial (Fin D) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hD)
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨i, j, hj.symm, ?_⟩
  have hp : parentFactor (hermGibbs H hH β) A (physicalBohrUnit H hH i j) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (parentFactor ρd Ad (matUnit i j 1)) := by
    conv_lhs => arg 1; arg 2; rw [← had]
    exact parentFactor_unitary_conj _ _ _ _ hU (gibbsDiag_nonneg _ _) hR
  rw [hp, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, hsInner_unitary_conj _ _ _ hU]
  exact hi j

omit [NeZero D] in
/-- Norm of a complete HS family, with no Hermiticity restriction on its rows. -/
theorem frequencyHSVector_norm_sq {P : Type*} [Fintype P] (T : P → Operator D) :
    ‖frequencyHSVector T‖^2 = ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (T p) (T p)).re := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [frequencyHSVector, Fintype.sum_prod_type, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Complex.normSq_eq_norm_sq]

/-- The 3n proposal normalization is kept: one unnormalized local modular
moment K forces a full normalized bare energy at least (K−1)/(3n). -/
theorem exists_bohrUnit_large_normalized_bare_gradient {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (p : Fin n × Fin 3) (K : ℝ)
    (hK : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)*K ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))).re) :
    ∃ i j : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n), i ≠ j ∧
      (K-1)/(3*(n:ℝ)) ≤ ‖frequencyHSVector (fun q =>
        parentFactor (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n q) (physicalBohrUnit H hH i j))‖^2 := by
  have hU : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p = 1 := by
    rw [(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p).eq, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul]
  obtain ⟨i,j,hij,hrow⟩ := exists_physicalBohrUnit_large_bare_row (one_lt_localPauliDimension hn)
    H hH β _ hU K hK
  refine ⟨i,j,hij, ?_⟩
  rw [frequencyHSVector_norm_sq]
  let T := fun q => parentFactor (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n q) (physicalBohrUnit H hH i j)
  have hs : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (T p) (T p)).re ≤ ∑ q, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (T q) (T q)).re :=
    Finset.single_le_sum (f := fun q => (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (T q) (T q)).re) (fun q _ => by
      change 0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (T q) (T q)).re
      rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ p)
  apply le_trans _ hs
  unfold T Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, ← mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.star_localPauliScale,
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale_mul_self hn]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hrow (by positivity)

/-- A Fourier coefficient against any unitary is a lower bound on the mean
HS square. The dimension factor shown is the physical Hilbert dimension. -/
theorem normalized_unitary_coefficient_le_HS (W B : Operator D) (hW : Wᴴ*W=1) :
    (D:ℝ) * Complex.normSq (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W B / (D:ℂ)) ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner B B).re := by
  let V := fun (T : Operator D) => WithLp.toLp 2 (fun i : Fin D × Fin D => T i.1 i.2)
  have hv (S T : Operator D) : inner ℂ (V S) (V T) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner S T := by
    simp [V, PiLp.inner_apply, RCLike.inner_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, Fintype.sum_prod_type, mul_comm]
  have hn (S : Operator D) : ‖V S‖^2 = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner S S).re := by
    rw [← hv]; exact norm_sq_eq_re_inner (𝕜 := ℂ) (V S)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (V W) (V B)) 2
  rw [hv, mul_pow, hn, hn] at h
  have hw : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W W).re = D := by simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, hW]
  rw [hw, ← Complex.normSq_eq_norm_sq] at h
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hdn : Complex.normSq (D : ℂ) = (D:ℝ)^2 := by
    rw [← Complex.ofReal_natCast, Complex.normSq_ofReal]; ring
  rw [Complex.normSq_div, hdn]
  field_simp
  exact h

end QuantumAlgorithmResearch.GibbsParentHamiltonian

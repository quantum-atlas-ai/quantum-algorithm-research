module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.MatrixExponentialBridge
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFilterEstimates
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Real-time differentiation and same-Gibbs skew cancellation

For an arbitrary Hermitian `H` (no `[H, P H P]` and no pairwise term commutation),
this module proves the actual real-time derivative of the original-coordinate flow
`physicalRealTimeEvolution` and the exact cancellation of the same-Gibbs real part
against the skew commutator direction. Both statements live on the complete matrix
space and use the same automatically selected spectral data as `hermGibbs`.

Norm convention: `HasDerivAt` is used in its current Mathlib topological-vector-space
form, so the derivative statements below live on the actual product topology of the
matrix entries of `Operator D` — the same topology induced by every standard matrix
norm. The scoped Frobenius norm instances opened in this file are local (nothing
global is introduced or changed) and only supply the `NormedRing`/`NormedAlgebra`
structure required by the matrix-exponential chain-rule lemmas.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
open scoped Matrix.Norms.Frobenius

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-! ## Conjugation helper and commutation with the exponential -/

theorem conj_conj_mul (W : Operator D) (hW : Wᴴ * W = 1) (B C : Operator D) :
    W * B * Wᴴ * (W * C * Wᴴ) = W * (B * C) * Wᴴ := by
  calc W * B * Wᴴ * (W * C * Wᴴ)
      = W * B * (Wᴴ * W) * C * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * B * (1 : Operator D) * C * Wᴴ := by rw [hW]
    _ = W * (B * C) * Wᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- The matrix exponential of any complex multiple of `H` commutes with `H` itself. -/
theorem matrixExp_smul_comm (H : Operator D) (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) * H = H * NormedSpace.exp (z • H) := by
  have hW := hermUnitary_star_mul H hH
  have hE : NormedSpace.exp (z • H) =
      hermUnitary H hH * Matrix.diagonal (fun i => Complex.exp (z * (hH.eigenvalues i : ℂ))) *
      (hermUnitary H hH)ᴴ := matrixExp_smul_hermSpectral H hH z
  have hHrep : H =
      hermUnitary H hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hermUnitary H hH)ᴴ := hermSpectral_representation H hH
  have c1 : NormedSpace.exp (z • H) * H
      = NormedSpace.exp (z • H) *
        (hermUnitary H hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
          (hermUnitary H hH)ᴴ) :=
    congrArg (fun X => NormedSpace.exp (z • H) * X) hHrep
  have c2 : H * NormedSpace.exp (z • H)
      = (hermUnitary H hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
          (hermUnitary H hH)ᴴ) * NormedSpace.exp (z • H) :=
    congrArg (fun X => X * NormedSpace.exp (z • H)) hHrep
  rw [c1, c2, hE, conj_conj_mul _ hW _ _, conj_conj_mul _ hW _ _]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    congrArg (fun M => hermUnitary H hH * M) (congrArg Matrix.diagonal (funext fun i =>
      mul_comm (Complex.exp (z * (hH.eigenvalues i : ℂ))) ((hH.eigenvalues i : ℂ))))]

/-! ## The real-time derivative of the physical flow -/

/-- The derivative of `s ↦ exp((s i) • H)` at `t` is `i • (exp((t i) • H) * H)`. -/
theorem hasDerivAt_matrixExp_it_smul (H : Operator D) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (((s : ℂ) * Complex.I) • H))
      (Complex.I • (NormedSpace.exp (((t : ℂ) * Complex.I) • H) * H)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have hc : HasDerivAt (fun s : ℝ => ((s : ℂ) * Complex.I)) (Complex.I) t := by
    simpa using h1.mul_const Complex.I
  have hF := hasDerivAt_exp_smul_const H (((t : ℂ) * Complex.I))
  have h := hF.scomp t hc
  simpa only [Function.comp_def, one_smul] using! h

/-- The derivative of `s ↦ exp((-s i) • H)` at `t` is `-(i • (exp((-t i) • H) * H))`. -/
theorem hasDerivAt_matrixExp_neg_it_smul (H : Operator D) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H))
      (-(Complex.I • (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) * H))) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have hc : HasDerivAt (fun s : ℝ => (((-s : ℝ) : ℂ) * Complex.I)) (-Complex.I) t := by
    have h0 : HasDerivAt (fun s : ℝ => -(((s : ℝ) : ℂ) * Complex.I)) (-Complex.I) t := by
      simpa only [one_mul] using! (h1.mul_const Complex.I).fun_neg
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      push_cast
      ring)
  have hF := hasDerivAt_exp_smul_const H ((((-t : ℝ) : ℂ) * Complex.I))
  have h := hF.scomp t hc
  simpa only [Function.comp_def, neg_smul] using! h

/-- **Real-time derivative of the physical flow, original coordinates.** For an
arbitrary Hermitian `H`, the complete original-coordinate matrix
`physicalRealTimeEvolution H hH t A` is differentiable in `t` with the exact commutator
derivative `i • (H * U_t A - U_t A * H)`. No commutation hypothesis on `H` is used. -/
theorem hasDerivAt_physicalRealTimeEvolution (H : Operator D) (hH : H.IsHermitian)
    (t : ℝ) (A : Operator D) :
    HasDerivAt (fun s : ℝ => physicalRealTimeEvolution H hH s A)
      (Complex.I • (H * physicalRealTimeEvolution H hH t A -
        physicalRealTimeEvolution H hH t A * H)) t := by
  have hEq : ∀ s : ℝ, physicalRealTimeEvolution H hH s A =
      NormedSpace.exp (((s : ℂ) * Complex.I) • H) * A *
      NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H) :=
    fun s => physicalRealTimeEvolution_eq_matrixExp_conj H hH s A
  have hU := hasDerivAt_matrixExp_it_smul H t
  have hV := hasDerivAt_matrixExp_neg_it_smul H t
  have hUA : HasDerivAt (fun s : ℝ =>
      NormedSpace.exp (((s : ℂ) * Complex.I) • H) * A)
      (Complex.I • (NormedSpace.exp (((t : ℂ) * Complex.I) • H) * H) * A) t :=
    hU.mul_const A
  have hAV : HasDerivAt (fun s : ℝ =>
      NormedSpace.exp (((s : ℂ) * Complex.I) • H) * A *
      NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H))
      (Complex.I • (H * physicalRealTimeEvolution H hH t A) -
      Complex.I • (physicalRealTimeEvolution H hH t A * H)) t := by
    have h := hUA.fun_mul hV
    have hc : NormedSpace.exp (((t : ℂ) * Complex.I) • H) * H =
        H * NormedSpace.exp (((t : ℂ) * Complex.I) • H) :=
      matrixExp_smul_comm H hH _
    have hP : physicalRealTimeEvolution H hH t A =
        NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) := hEq t
    have e1 : Complex.I • (NormedSpace.exp (((t : ℂ) * Complex.I) • H) * H) * A *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) =
        Complex.I • (H * physicalRealTimeEvolution H hH t A) := by
      rw [hc, hP, smul_mul_assoc, smul_mul_assoc]
      congr 1
      simp only [Matrix.mul_assoc]
    have e2 : NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
        -(Complex.I • (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) * H)) =
        -(Complex.I • (physicalRealTimeEvolution H hH t A * H)) := by
      rw [Matrix.mul_neg, mul_smul_comm, hP]
      congr 1
      simp only [Matrix.mul_assoc]
    simpa only [e1, e2, sub_eq_add_neg] using! h
  rw [show (fun s : ℝ => physicalRealTimeEvolution H hH s A) = (fun s : ℝ =>
      NormedSpace.exp (((s : ℂ) * Complex.I) • H) * A *
      NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)) from
    funext hEq]
  simpa only [smul_sub] using hAV

/-! ## Same-Gibbs skew cancellation via actual energy-coordinate weights -/

/-- The positive square roots of the actual diagonal Gibbs weights. -/
noncomputable def gibbsSqrtEntry (lam : Fin D → ℝ) (β : ℝ) (i : Fin D) : ℝ :=
  Real.sqrt (Real.exp (-(β * lam i)) / ∑ j, Real.exp (-(β * lam j)))

theorem cfc_sqrt_gibbsDiag (lam : Fin D → ℝ) (β : ℝ) :
    CFC.sqrt (gibbsDiag lam β) =
      Matrix.diagonal (fun i => ((gibbsSqrtEntry lam β i : ℝ) : ℂ)) := by
  unfold gibbsDiag gibbsSqrtEntry
  exact CFC_sqrt_diagonal
    (fun i => Real.exp (-(β * lam i)) / ∑ j, Real.exp (-(β * lam j)))
    (fun i => gibbsDiag_entry_nonneg lam β i)

/-- Entrywise expansion of the diagonal-basis KMS pairing with the actual weights. -/
theorem kmsInner_gibbsDiag_eq_sum (lam : Fin D → ℝ) (β : ℝ) (A B : Operator D) :
    kmsInner (gibbsDiag lam β) A B =
      ∑ i, ∑ j, star (A i j) * B i j *
        ((gibbsSqrtEntry lam β i * gibbsSqrtEntry lam β j : ℝ) : ℂ) := by
  rw [show kmsInner (gibbsDiag lam β) A B =
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A (Matrix.diagonal (fun i => ((gibbsSqrtEntry lam β i : ℝ) : ℂ)) * B *
      Matrix.diagonal (fun i => ((gibbsSqrtEntry lam β i : ℝ) : ℂ))) from by
      unfold kmsInner Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      rw [cfc_sqrt_gibbsDiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc],
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.ofReal_mul]
  ring

/-- A purely imaginary multiple of a complex number has zero real part after the
conjugate-symmetric quadratic cancellation. -/
theorem re_star_mul_I_mul_self (z : ℂ) : (star z * (Complex.I * z)).re = 0 := by
  rw [Complex.star_def]
  simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

theorem re_star_mul_I_mul_self_smul (z : ℂ) (a b : ℝ) :
    (star z * (Complex.I * ((a : ℂ) * z)) * ((b : ℂ))).re = 0 := by
  have h1 : star z * (Complex.I * ((a : ℂ) * z)) * ((b : ℂ)) =
      Complex.I * (((a * b : ℝ) : ℂ) * (star z * z)) := by
    push_cast
    ring
  have h2 : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [h1, h2]
  simp

/-- **Same-Gibbs skew cancellation, original coordinates.** For an arbitrary
Hermitian `H` and an arbitrary matrix `X`, the real part of the same-Gibbs KMS
pairing of `X` with the skew direction `i • (H * X - X * H)` is exactly zero. The
statement is derived from the actual energy-coordinate Gibbs weights, not from any
stationarity assumption. -/
theorem re_kmsInner_hermGibbs_smul_commutator (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (X : Operator D) :
    Complex.re (kmsInner (hermGibbs H hH β) X (Complex.I • (H * X - X * H))) = 0 := by
  rw [← kmsInner_hermEnergyCoordinates H hH β X (Complex.I • (H * X - X * H)),
    hermEnergyCoordinates_smul H hH Complex.I (H * X - X * H),
    kmsInner_gibbsDiag_eq_sum]
  have hcomm : ∀ i j : Fin D,
      (Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H * X - X * H)) i j =
        Complex.I * (((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) *
          Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X i j) := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul,
      hermEnergyCoordinates_commutator_entry H hH X i j]
  have : ∀ i j : Fin D,
      star (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X i j) *
        (Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H * X - X * H)) i j *
        ((gibbsSqrtEntry hH.eigenvalues β i * gibbsSqrtEntry hH.eigenvalues β j : ℝ) : ℂ) =
      star (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X i j) *
        (Complex.I * (((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) *
          Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X i j)) *
        ((gibbsSqrtEntry hH.eigenvalues β i * gibbsSqrtEntry hH.eigenvalues β j : ℝ) : ℂ) :=
    fun i j => by rw [hcomm i j]
  simp only [this, Complex.re_sum]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    re_star_mul_I_mul_self_smul _ _ _

/-! ## The Jacobi identity for the free commutator term -/

/-- Exact Jacobi decomposition of the commutator of a proposal with the Heisenberg
commutator; no commutation hypothesis on any of the three matrices. -/
theorem commutator_jacobi (P Hm Y : Operator D) :
    P * (Hm * Y - Y * Hm) - (Hm * Y - Y * Hm) * P =
      (P * Hm - Hm * P) * Y - Y * (P * Hm - Hm * P) +
      (Hm * (P * Y - Y * P) - (P * Y - Y * P) * Hm) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel


/-! ## Entry access along differentiable matrix curves -/

/-- The continuous `(i, j)`-entry functional of the actual product topology on
matrices, through which derivability transports to entries. -/
noncomputable def matrixEntryCLM (D : ℕ) (i j : Fin D) : Operator D →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => (Fin D → ℂ)) i)

theorem matrixEntryCLM_apply (i j : Fin D) (M : Operator D) :
    matrixEntryCLM D i j M = M i j := rfl

theorem hasDerivAt_matrix_entry {F : ℝ → Operator D} {F' : Operator D} {t : ℝ}
    (h : HasDerivAt F F' t) (i j : Fin D) :
    HasDerivAt (fun s => F s i j) (F' i j) t := by
  have hcomp : HasFDerivAt (fun s => matrixEntryCLM D i j (F s))
      ((matrixEntryCLM D i j).comp (ContinuousLinearMap.toSpanSingleton ℝ F')) t :=
    HasFDerivAt.comp t (ContinuousLinearMap.hasFDerivAt (matrixEntryCLM D i j))
      h.hasFDerivAt
  rw [ContinuousLinearMap.comp_toSpanSingleton (matrixEntryCLM D i j) F',
    matrixEntryCLM_apply i j F'] at hcomp
  have hfun : (fun s => matrixEntryCLM D i j (F s)) = (fun s => F s i j) :=
    funext fun _ => matrixEntryCLM_apply i j _
  rw [hfun] at hcomp
  exact (hasDerivAt_iff_hasFDerivAt).mpr hcomp

theorem hasDerivAt_re {m : ℝ → ℂ} {δ : ℂ} {t : ℝ} (h : HasDerivAt m δ t) :
    HasDerivAt (fun s => (m s).re) δ.re t := by
  rw [hasDerivAt_iff_tendsto] at h ⊢
  refine squeeze_zero
    (fun s => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ h
  intro s
  have hb : ‖(m s).re - (m t).re - (s - t) • δ.re‖ ≤
      ‖m s - m t - (s - t) • δ‖ := by
    have heq : (m s).re - (m t).re - (s - t) • δ.re =
        (m s - m t - (s - t) • δ).re := by
      simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul]
    rw [heq]
    exact Complex.abs_re_le_norm _
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem hasDerivAt_im {m : ℝ → ℂ} {δ : ℂ} {t : ℝ} (h : HasDerivAt m δ t) :
    HasDerivAt (fun s => (m s).im) δ.im t := by
  rw [hasDerivAt_iff_tendsto] at h ⊢
  refine squeeze_zero
    (fun s => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ h
  intro s
  have hb : ‖(m s).im - (m t).im - (s - t) • δ.im‖ ≤
      ‖m s - m t - (s - t) • δ‖ := by
    have heq : (m s).im - (m t).im - (s - t) • δ.im =
        (m s - m t - (s - t) • δ).im := by
      simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul]
    rw [heq]
    exact Complex.abs_im_le_norm _
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-! ## Differentiation of the sum of squared same-Gibbs commutator norms -/

theorem kmsInner_add_right (ρ X Y Z : Operator D) :
    kmsInner ρ X (Y + Z) = kmsInner ρ X Y + kmsInner ρ X Z := by
  unfold kmsInner
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

/-- Entrywise derivative of the summed squared real and imaginary parts. -/
theorem hasDerivAt_sum_re_im_sq {W : ℝ → Operator D} {W' : Operator D} {t : ℝ}
    (hW : HasDerivAt W W' t) :
    HasDerivAt (∑ a : Fin D × Fin D, fun s : ℝ => ((W s a.1 a.2).re ^ 2 + (W s a.1 a.2).im ^ 2))
      (∑ a : Fin D × Fin D, (2 * (W t a.1 a.2).re * (W' a.1 a.2).re + 2 * (W t a.1 a.2).im * (W' a.1 a.2).im)) t := by
  refine HasDerivAt.sum (𝕜 := ℝ) (A := fun a : Fin D × Fin D => fun s : ℝ =>
    ((W s a.1 a.2).re ^ 2 + (W s a.1 a.2).im ^ 2)) fun a _ => ?_
  have hre : HasDerivAt (fun s => (W s a.1 a.2).re) (W' a.1 a.2).re t :=
    hasDerivAt_re (hasDerivAt_matrix_entry hW a.1 a.2)
  have him : HasDerivAt (fun s => (W s a.1 a.2).im) (W' a.1 a.2).im t :=
    hasDerivAt_im (hasDerivAt_matrix_entry hW a.1 a.2)
  simpa only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat] using!
    (hre.fun_pow 2).fun_add (him.fun_pow 2)

/-- The derivative of the squared same-state KMS norm along an arbitrary differentiable
matrix curve: exactly `2 • Re ⟨C(t), C'(t)⟩_ρ`, with no rate or gap premise. -/
theorem hasDerivAt_kmsNorm_sq {ρ : Operator D} {C : ℝ → Operator D} {Cd : Operator D}
    {t : ℝ} (hC : HasDerivAt C Cd t) :
    HasDerivAt (fun s => kmsNorm ρ (C s) ^ 2)
      (2 * Complex.re (kmsInner ρ (C t) Cd)) t := by
  have hM : HasDerivAt (fun s => fourthRoot ρ * C s * fourthRoot ρ)
      (fourthRoot ρ * Cd * fourthRoot ρ) t := (hC.const_mul _).mul_const _
  have hq := hasDerivAt_sum_re_im_sq hM
  have hval : (∑ a : Fin D × Fin D, (2 * ((fourthRoot ρ * C t * fourthRoot ρ) a.1 a.2).re * ((fourthRoot ρ * Cd * fourthRoot ρ) a.1 a.2).re + 2 * ((fourthRoot ρ * C t * fourthRoot ρ) a.1 a.2).im * ((fourthRoot ρ * Cd * fourthRoot ρ) a.1 a.2).im)) =
      2 * Complex.re (kmsInner ρ (C t) Cd) := by
    rw [← hsInner_thermalSandwich ρ (C t) Cd, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_re_sum]
    simp only [thermalSandwich, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hval] at hq
  refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  have h1 : kmsNorm ρ (C s) ^ 2 =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (thermalSandwich ρ (C s)) (thermalSandwich ρ (C s))).re := by
    unfold kmsNorm
    rw [Real.sq_sqrt (kmsInner_re_self_nonneg ρ (C s)), hsInner_thermalSandwich]
  show kmsNorm ρ (C s) ^ 2 = _
  rw [h1, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
  simp only [thermalSandwich, Complex.normSq_apply, Fintype.sum_prod_type,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Jacobi identity plus same-Gibbs skew cancellation for one proposal: the real
pairing of the flow commutator with the derivative commutator equals the pairing with
the Jacobi double-commutator direction only. No commutation hypothesis is used. -/
theorem re_kmsInner_flow_commutator_eq_jacobi (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (Y Yd : Operator D) (hyd : Yd = Complex.I • (H * Y - Y * H))
    (Pp : Operator D) :
    Complex.re (kmsInner (hermGibbs H hH β) (Pp * Y - Y * Pp) (Pp * Yd - Yd * Pp)) =
      Complex.re (kmsInner (hermGibbs H hH β) (Pp * Y - Y * Pp)
        (Complex.I • ((Pp * H - H * Pp) * Y - Y * (Pp * H - H * Pp)))) := by
  have hsplit : Pp * Yd - Yd * Pp =
      Complex.I • ((Pp * H - H * Pp) * Y - Y * (Pp * H - H * Pp)) +
        Complex.I • (H * (Pp * Y - Y * Pp) - (Pp * Y - Y * Pp) * H) := by
    have hsmul : Pp * (Complex.I • (H * Y - Y * H)) -
        (Complex.I • (H * Y - Y * H)) * Pp =
        Complex.I • (Pp * (H * Y - Y * H) - (H * Y - Y * H) * Pp) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [hyd, hsmul, commutator_jacobi Pp H Y, smul_add]
  rw [hsplit, kmsInner_add_right, Complex.add_re,
    re_kmsInner_hermGibbs_smul_commutator H hH β (Pp * Y - Y * Pp), add_zero]

/-- **The exact noncommuting gradient derivative.** The derivative of the total
squared same-Gibbs commutator norm along the actual real-time flow equals
`2 ∑ Re ⟨[P_p, U_t Y], i • [[P_p, H], U_t Y]⟩`: the free commutator contribution
`Re ⟨[P_p, U_t Y], i • [H, [P_p, U_t Y]]⟩` is cancelled exactly by the same-Gibbs
skew cancellation and the Jacobi identity. No rate or spectral-gap premise and no
commutation hypothesis on `H` or the proposals is used. -/
theorem hasDerivAt_sum_kmsNorm_commutator_sq {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (t : ℝ)
    (pauli : P → Operator D) (Y : Operator D) :
    HasDerivAt (fun s : ℝ => ∑ q, kmsNorm (hermGibbs H hH β)
        (pauli q * physicalRealTimeEvolution H hH s Y -
          physicalRealTimeEvolution H hH s Y * pauli q) ^ 2)
      (2 * ∑ q, Complex.re (kmsInner (hermGibbs H hH β)
        (pauli q * physicalRealTimeEvolution H hH t Y -
          physicalRealTimeEvolution H hH t Y * pauli q)
        (Complex.I • ((pauli q * H - H * pauli q) *
          physicalRealTimeEvolution H hH t Y -
          physicalRealTimeEvolution H hH t Y * (pauli q * H - H * pauli q))))) t := by
  have hY := hasDerivAt_physicalRealTimeEvolution H hH t Y
  have key : ∀ q : P, HasDerivAt
      (fun s : ℝ => kmsNorm (hermGibbs H hH β)
        (pauli q * physicalRealTimeEvolution H hH s Y -
          physicalRealTimeEvolution H hH s Y * pauli q) ^ 2)
      (2 * Complex.re (kmsInner (hermGibbs H hH β)
        (pauli q * physicalRealTimeEvolution H hH t Y -
          physicalRealTimeEvolution H hH t Y * pauli q)
        (Complex.I • ((pauli q * H - H * pauli q) *
          physicalRealTimeEvolution H hH t Y -
          physicalRealTimeEvolution H hH t Y * (pauli q * H - H * pauli q))))) t := by
    intro q
    have hC : HasDerivAt (fun s : ℝ =>
        pauli q * physicalRealTimeEvolution H hH s Y -
        physicalRealTimeEvolution H hH s Y * pauli q)
        (pauli q * (Complex.I • (H * physicalRealTimeEvolution H hH t Y - physicalRealTimeEvolution H hH t Y * H)) - (Complex.I • (H * physicalRealTimeEvolution H hH t Y - physicalRealTimeEvolution H hH t Y * H)) * pauli q) t :=
      (hY.const_mul (pauli q)).sub (hY.mul_const (pauli q))
    have hQ := hasDerivAt_kmsNorm_sq (ρ := hermGibbs H hH β) hC
    rw [re_kmsInner_flow_commutator_eq_jacobi H hH β
      (physicalRealTimeEvolution H hH t Y)
      (Complex.I • (H * physicalRealTimeEvolution H hH t Y - physicalRealTimeEvolution H hH t Y * H)) rfl (pauli q)] at hQ
    exact hQ
  have hsum := HasDerivAt.sum (𝕜 := ℝ)
    (A := fun q : P => fun s : ℝ => kmsNorm (hermGibbs H hH β) (pauli q * physicalRealTimeEvolution H hH s Y - physicalRealTimeEvolution H hH s Y * pauli q) ^ 2)
    (fun q (_ : q ∈ Finset.univ) => key q)
  have hfeq : (fun s : ℝ => ∑ q, kmsNorm (hermGibbs H hH β) (pauli q * physicalRealTimeEvolution H hH s Y - physicalRealTimeEvolution H hH s Y * pauli q) ^ 2) =
    (∑ q, fun s : ℝ => kmsNorm (hermGibbs H hH β) (pauli q * physicalRealTimeEvolution H hH s Y - physicalRealTimeEvolution H hH s Y * pauli q) ^ 2) := by
    funext s
    simp only [Finset.sum_apply]
  rw [hfeq, Finset.mul_sum]
  exact hsum

end QuantumAlgorithmResearch.GibbsParentHamiltonian

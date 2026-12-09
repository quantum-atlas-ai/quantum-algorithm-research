module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianPhysicalCovariance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# Scalar Lipschitz estimates for finite weighted Hilbert--Schmidt commutators

This is an entrywise Hilbert--Schmidt estimate in a common diagonal basis.
The functional calculus may be complex valued and repeated eigenvalues are
allowed. It does not assert an operator-Lipschitz estimate in operator norm.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

section EntryEnergy

variable {D : ℕ}

/-- Entrywise expression used only to establish the actual HS sandwich bound. -/
noncomputable def entryWeightedEnergy (w : Fin D → Fin D → ℝ)
    (X : Operator D) : ℝ :=
  ∑ i, ∑ j, w i j * ‖X i j‖ ^ 2

theorem entryWeightedEnergy_nonneg (w : Fin D → Fin D → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (X : Operator D) :
    0 ≤ entryWeightedEnergy w X := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (sq_nonneg _)

/-- Pointwise norm control passes to a nonnegative finite weighted square sum. -/
theorem entryWeightedEnergy_le_of_entry_norm_le
    (w : Fin D → Fin D → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (F G : Operator D) (L : ℝ) (hL : 0 ≤ L)
    (hFG : ∀ i j, ‖F i j‖ ≤ L * ‖G i j‖) :
    entryWeightedEnergy w F ≤ L ^ 2 * entryWeightedEnergy w G := by
  unfold entryWeightedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have ha : 0 ≤ ‖F i j‖ := norm_nonneg _
  have hb : 0 ≤ L * ‖G i j‖ := mul_nonneg hL (norm_nonneg _)
  have hs : ‖F i j‖ ^ 2 ≤ L ^ 2 * ‖G i j‖ ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr (hFG i j)) (add_nonneg hb ha)
    nlinarith
  calc
    w i j * ‖F i j‖ ^ 2 ≤ w i j * (L ^ 2 * ‖G i j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (hw i j)
    _ = L ^ 2 * (w i j * ‖G i j‖ ^ 2) := by ring

theorem diagonal_commutator_entry (a : Fin D → ℂ) (Y : Operator D)
    (i j : Fin D) :
    (Matrix.diagonal a * Y - Y * Matrix.diagonal a) i j =
      (a i - a j) * Y i j := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- A scalar pairwise bound controls the actual diagonal-matrix commutator. -/
theorem entryWeightedEnergy_diagonal_commutator_le
    (w : Fin D → Fin D → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (a b : Fin D → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hab : ∀ i j, ‖a i - a j‖ ≤ L * ‖b i - b j‖)
    (Y : Operator D) :
    entryWeightedEnergy w (Matrix.diagonal a * Y - Y * Matrix.diagonal a) ≤
      L ^ 2 * entryWeightedEnergy w
        (Matrix.diagonal b * Y - Y * Matrix.diagonal b) := by
  apply entryWeightedEnergy_le_of_entry_norm_le w hw _ _ L hL
  intro i j
  rw [diagonal_commutator_entry, diagonal_commutator_entry, norm_mul, norm_mul]
  calc
    ‖a i - a j‖ * ‖Y i j‖ ≤ (L * ‖b i - b j‖) * ‖Y i j‖ :=
      mul_le_mul_of_nonneg_right (hab i j) (norm_nonneg _)
    _ = L * (‖b i - b j‖ * ‖Y i j‖) := by ring

end EntryEnergy

section DiagonalSandwich

variable {D : ℕ}

/-- The existing HS energy of the diagonal sandwich, without a new Gibbs model. -/
noncomputable def diagonalHSEnergy (r : Fin D → ℂ) (X : Operator D) : ℝ :=
  (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Matrix.diagonal r * X * Matrix.diagonal r)
    (Matrix.diagonal r * X * Matrix.diagonal r)).re

theorem diagonalHSEnergy_eq_entryWeightedEnergy (r : Fin D → ℂ)
    (X : Operator D) :
    diagonalHSEnergy r X =
      entryWeightedEnergy (fun i j => ‖r i‖ ^ 2 * ‖r j‖ ^ 2) X := by
  unfold diagonalHSEnergy entryWeightedEnergy
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.normSq_eq_norm_sq]
  simp only [norm_mul]
  ring

/-- The scalar estimate for actual weighted HS commutators in a diagonal basis. -/
theorem diagonalHSEnergy_commutator_le
    (r a b : Fin D → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hab : ∀ i j, ‖a i - a j‖ ≤ L * ‖b i - b j‖)
    (Y : Operator D) :
    diagonalHSEnergy r (Matrix.diagonal a * Y - Y * Matrix.diagonal a) ≤
      L ^ 2 * diagonalHSEnergy r
        (Matrix.diagonal b * Y - Y * Matrix.diagonal b) := by
  rw [diagonalHSEnergy_eq_entryWeightedEnergy,
    diagonalHSEnergy_eq_entryWeightedEnergy]
  exact entryWeightedEnergy_diagonal_commutator_le _
    (fun i j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) a b L hL hab Y

/-- Complex-valued functional calculus; no distinct-eigenvalue premise is used. -/
theorem diagonalHSEnergy_scalar_lipschitz_commutator
    (r : Fin D → ℂ) (tau : Fin D → ℝ) (f : ℝ → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ i j, ‖f (tau i) - f (tau j)‖ ≤ L * |tau i - tau j|)
    (Y : Operator D) :
    diagonalHSEnergy r
        (Matrix.diagonal (fun i => f (tau i)) * Y -
          Y * Matrix.diagonal (fun i => f (tau i))) ≤
      L ^ 2 * diagonalHSEnergy r
        (Matrix.diagonal (fun i => (tau i : ℂ)) * Y -
          Y * Matrix.diagonal (fun i => (tau i : ℂ))) := by
  apply diagonalHSEnergy_commutator_le r _ _ L hL _ Y
  intro i j
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hf i j

/--
The exact Gibbs-weighted form of the scalar Lipschitz estimate. `lam` is the
Hamiltonian spectrum defining the Gibbs state; `tau` is the independently
specified spectrum of the commuting observable. They are not identified.
-/
theorem gibbsDiag_scalar_lipschitz_commutator
    (lam tau : Fin D → ℝ) (β : ℝ) (f : ℝ → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ i j, ‖f (tau i) - f (tau j)‖ ≤ L * |tau i - tau j|)
    (Y : Operator D) :
    let R := fourthRoot (gibbsDiag lam β)
    let F := Matrix.diagonal (fun i => f (tau i)) * Y -
      Y * Matrix.diagonal (fun i => f (tau i))
    let T := Matrix.diagonal (fun i => (tau i : ℂ)) * Y -
      Y * Matrix.diagonal (fun i => (tau i : ℂ))
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (R * F * R) (R * F * R)).re ≤
      L ^ 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (R * T * R) (R * T * R)).re := by
  dsimp only
  have hR : fourthRoot (gibbsDiag lam β) =
      Matrix.diagonal (fun i =>
        ((Real.sqrt (Real.sqrt (Real.exp (-(β * lam i)) /
          ∑ j : Fin D, Real.exp (-(β * lam j))))) : ℂ)) := by
    unfold gibbsDiag
    exact fourthRoot_diagonal _ (fun i => gibbsDiag_entry_nonneg lam β i)
  rw [hR]
  exact diagonalHSEnergy_scalar_lipschitz_commutator _ tau f L hL hf Y

/-- The same inequality in the existing Frozen KMS inner product. -/
theorem gibbsDiag_kmsInner_scalar_lipschitz_commutator
    (lam tau : Fin D → ℝ) (β : ℝ) (f : ℝ → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ i j, ‖f (tau i) - f (tau j)‖ ≤ L * |tau i - tau j|)
    (Y : Operator D) :
    let F := Matrix.diagonal (fun i => f (tau i)) * Y -
      Y * Matrix.diagonal (fun i => f (tau i))
    let T := Matrix.diagonal (fun i => (tau i : ℂ)) * Y -
      Y * Matrix.diagonal (fun i => (tau i : ℂ))
    (kmsInner (gibbsDiag lam β) F F).re ≤
      L ^ 2 * (kmsInner (gibbsDiag lam β) T T).re := by
  dsimp only
  simpa only [kmsInner_self_eq, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, fourthRoot] using
    gibbsDiag_scalar_lipschitz_commutator lam tau β f L hL hf Y

/-- The unsquared KMS norm version of the finite scalar Lipschitz estimate. -/
theorem gibbsDiag_kmsNorm_scalar_lipschitz_commutator
    (lam tau : Fin D → ℝ) (β : ℝ) (f : ℝ → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ i j, ‖f (tau i) - f (tau j)‖ ≤ L * |tau i - tau j|)
    (Y : Operator D) :
    kmsNorm (gibbsDiag lam β)
        (Matrix.diagonal (fun i => f (tau i)) * Y -
          Y * Matrix.diagonal (fun i => f (tau i))) ≤
      L * kmsNorm (gibbsDiag lam β)
        (Matrix.diagonal (fun i => (tau i : ℂ)) * Y -
          Y * Matrix.diagonal (fun i => (tau i : ℂ))) := by
  have h := Real.sqrt_le_sqrt
    (gibbsDiag_kmsInner_scalar_lipschitz_commutator lam tau β f L hL hf Y)
  simpa only [kmsNorm, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hL] using h

end DiagonalSandwich

section LocalTimeSymbol

@[simp] theorem norm_bohrPhase (ν t : ℝ) : ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (ν * t)

/-- The exact scalar Lipschitz constant for a physical real-time phase. -/
theorem norm_bohrPhase_sub_le (ν μ t : ℝ) :
    ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase μ t‖ ≤ |t| * |ν - μ| := by
  have hprod : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase μ t * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν - μ) t = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t := by
    unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfactor : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase μ t =
      Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase μ t * (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν - μ) t - 1) := by
    rw [mul_sub, hprod, mul_one]
  have hsmall : ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν - μ) t - 1‖ ≤ |(ν - μ) * t| := by
    have he : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν - μ) t =
        Complex.exp (Complex.I * (((ν - μ) * t : ℝ) : ℂ)) := by
      unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
      congr 1
      exact mul_comm _ _
    rw [he]
    simpa only [Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (ν - μ) * t))
  calc
    ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase μ t‖ = ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν - μ) t - 1‖ := by
      rw [hfactor, norm_mul, norm_bohrPhase, one_mul]
    _ ≤ |(ν - μ) * t| := hsmall
    _ = |t| * |ν - μ| := by rw [abs_mul, mul_comm]

/-- The actual commuting-DLL symbol in `B_{s,t} = P_s f_t(H_s)`. -/
noncomputable def dllLocalTimeSymbol (q : ℝ → ℝ) (t z : ℝ) : ℂ :=
  (q (2 * z) : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * z) t

/-- The finite scalar estimate `Lip(f_t) ≤ 2 (Lip(q) + M |t|)`. -/
theorem dllLocalTimeSymbol_sub_le
    (q : ℝ → ℝ) (Lq M t u v : ℝ) (hM : 0 ≤ M)
    (hq : |q (2 * u) - q (2 * v)| ≤ Lq * |2 * u - 2 * v|)
    (hqv : |q (2 * v)| ≤ M) :
    ‖dllLocalTimeSymbol q t u - dllLocalTimeSymbol q t v‖ ≤
      2 * (Lq + M * |t|) * |u - v| := by
  have htwo : |2 * u - 2 * v| = 2 * |u - v| := by
    rw [show 2 * u - 2 * v = 2 * (u - v) by ring, abs_mul]
    norm_num
  have hminus : |-2 * u - (-2 * v)| = 2 * |u - v| := by
    rw [show -2 * u - (-2 * v) = -2 * (u - v) by ring, abs_mul]
    norm_num
  have hq' : |q (2 * u) - q (2 * v)| ≤ 2 * Lq * |u - v| := by
    rw [htwo] at hq
    nlinarith only [hq]
  have hp : ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * u) t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * v) t‖ ≤
      2 * |t| * |u - v| := by
    have h := norm_bohrPhase_sub_le (-2 * u) (-2 * v) t
    rw [hminus] at h
    nlinarith only [h]
  have hdecomp : dllLocalTimeSymbol q t u - dllLocalTimeSymbol q t v =
      ((q (2 * u) : ℂ) - (q (2 * v) : ℂ)) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * u) t +
        (q (2 * v) : ℂ) * (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * u) t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * v) t) := by
    unfold dllLocalTimeSymbol
    ring
  calc
    ‖dllLocalTimeSymbol q t u - dllLocalTimeSymbol q t v‖ ≤
        ‖((q (2 * u) : ℂ) - (q (2 * v) : ℂ)) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * u) t‖ +
          ‖(q (2 * v) : ℂ) * (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * u) t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * v) t)‖ := by
      rw [hdecomp]
      exact norm_add_le _ _
    _ = |q (2 * u) - q (2 * v)| +
        |q (2 * v)| * ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * u) t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * v) t‖ := by
      simp only [norm_mul, norm_bohrPhase, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * Lq * |u - v| + M * (2 * |t| * |u - v|) :=
      add_le_add hq' (mul_le_mul hqv hp (norm_nonneg _) hM)
    _ = 2 * (Lq + M * |t|) * |u - v| := by ring

/-- Section 4's filtered commutator bound for the actual complex time symbol. -/
theorem gibbsDiag_kmsNorm_dllLocalTimeSymbol_commutator
    {D : ℕ} (lam tau : Fin D → ℝ) (β : ℝ) (q : ℝ → ℝ)
    (Lq M : ℝ) (hLq : 0 ≤ Lq) (hM : 0 ≤ M)
    (hq : ∀ i j, |q (2 * tau i) - q (2 * tau j)| ≤
      Lq * |2 * tau i - 2 * tau j|)
    (hbound : ∀ i, |q (2 * tau i)| ≤ M) (t : ℝ) (Y : Operator D) :
    kmsNorm (gibbsDiag lam β)
        (Matrix.diagonal (fun i => dllLocalTimeSymbol q t (tau i)) * Y -
          Y * Matrix.diagonal (fun i => dllLocalTimeSymbol q t (tau i))) ≤
      (2 * (Lq + M * |t|)) * kmsNorm (gibbsDiag lam β)
        (Matrix.diagonal (fun i => (tau i : ℂ)) * Y -
          Y * Matrix.diagonal (fun i => (tau i : ℂ))) := by
  apply gibbsDiag_kmsNorm_scalar_lipschitz_commutator
    lam tau β (dllLocalTimeSymbol q t) (2 * (Lq + M * |t|))
    (by positivity) _ Y
  intro i j
  exact dllLocalTimeSymbol_sub_le q Lq M t (tau i) (tau j) hM (hq i j) (hbound j)

end LocalTimeSymbol

end QuantumAlgorithmResearch.GibbsParentHamiltonian

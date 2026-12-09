module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianTransfer
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# Finite nonaliasing time grids recover complete frequency groups

The reconstruction coefficients are derived from the actual transposed
Vandermonde matrix of the Bohr phases. The input is injectivity of the
sampled phases, not a kernel conclusion or an assumed invertible matrix.
The reconstruction is valid for every complex vector space, including the
full matrix space used by the physical DLL factors.
-/

open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The actual Bohr phase at an integer multiple of the time step. -/
theorem bohrPhase_nat_time (ν τ : ℝ) (j : ℕ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν ((j : ℝ) * τ) = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν τ ^ j := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  have h : (((ν * ((j : ℝ) * τ) : ℝ) : ℂ) * Complex.I) =
      (j : ℂ) * (((ν * τ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul]

/-- Actual inverse Fourier coefficients on an equally spaced nonaliasing grid. -/
theorem finiteFourierRecovery_fin {m : ℕ} (ν : Fin m → ℝ) (τ : ℝ)
    (hinj : Function.Injective (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) τ)) :
    ∃ R : Fin m → Fin m → ℂ, ∀ a b,
      ∑ i : Fin m, R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν b) ((i : ℝ) * τ) =
        if a = b then 1 else 0 := by
  classical
  let V : Matrix (Fin m) (Fin m) ℂ :=
    (Matrix.vandermonde (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) τ)).transpose
  have hdet : V.det ≠ 0 := by
    simpa only [V, Matrix.det_transpose] using
      (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  let invV : Matrix (Fin m) (Fin m) ℂ := V⁻¹
  refine ⟨invV, ?_⟩
  intro a b
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M a b)
    (Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet))
  simpa only [Matrix.mul_apply, Matrix.one_apply, V, Matrix.transpose_apply,
    Matrix.vandermonde_apply, bohrPhase_nat_time, invV] using h

/-- The frequency labels may be any finite type; no enumeration is assumed. -/
theorem finiteFourierRecovery {α : Type*} [Fintype α] [DecidableEq α]
    (ν : α → ℝ) (τ : ℝ)
    (hinj : Function.Injective (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) τ)) :
    ∃ R : α → Fin (Fintype.card α) → ℂ, ∀ a b,
      ∑ i : Fin (Fintype.card α), R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν b) ((i : ℝ) * τ) =
        if a = b then 1 else 0 := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  obtain ⟨R, hR⟩ := finiteFourierRecovery_fin (ν ∘ e) τ (hinj.comp e.injective)
  refine ⟨fun a i => R (e.symm a) i, ?_⟩
  intro a b
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq]
    using hR (e.symm a) (e.symm b)

/-- A genuine left inverse reconstructs vectors without choosing their coordinates. -/
theorem finiteRecovery_smul_sum {α ι E : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [AddCommGroup E] [Module ℂ E]
    (M : ι → α → ℂ) (R : α → ι → ℂ)
    (hR : ∀ a b, ∑ i, R a i * M i b = if a = b then 1 else 0)
    (v : α → E) (a : α) :
    ∑ i, R a i • (∑ b, M i b • v b) = v a := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hR]
  simp

/-- No frequency component can disappear on a nonaliasing time grid. -/
theorem finiteFourier_sum_eq_zero_iff {α E : Type*} [Fintype α]
    [DecidableEq α] [AddCommGroup E] [Module ℂ E]
    (ν : α → ℝ) (τ : ℝ)
    (hinj : Function.Injective (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) τ)) (v : α → E) :
    (∀ i : Fin (Fintype.card α),
      ∑ a, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) ((i : ℝ) * τ) • v a = 0) ↔ ∀ a, v a = 0 := by
  constructor
  · intro hz
    obtain ⟨R, hR⟩ := finiteFourierRecovery ν τ hinj
    intro a
    have h := finiteRecovery_smul_sum
      (fun (i : Fin (Fintype.card α)) a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) ((i : ℝ) * τ)) R hR v a
    simpa only [hz, smul_zero, Finset.sum_const_zero] using h.symm
  · intro hz i
    simp only [hz, smul_zero, Finset.sum_const_zero]


theorem abs_frequency_step_lt_pi {ν B : ℝ} (hB : 0 ≤ B) (hν : |ν| ≤ B) :
    |ν * (Real.pi / (B + 1))| < Real.pi := by
  have hBB : B < B + 1 := lt_add_of_pos_right B one_pos
  have hB1 : 0 < B + 1 := add_pos_of_nonneg_of_pos hB one_pos
  have hπ : 0 < Real.pi := Real.pi_pos
  have hfrac : B / (B + 1) < 1 := (div_lt_one hB1).mpr hBB
  have hform : B * (Real.pi / (B + 1)) = (B / (B + 1)) * Real.pi := by
    rw [mul_div_assoc', ← div_mul_eq_mul_div]
  have hBτ : B * (Real.pi / (B + 1)) < Real.pi := by
    rw [hform]
    have hscale := mul_lt_mul_of_pos_right hfrac hπ
    rw [one_mul] at hscale
    exact hscale
  have ht : 0 < Real.pi / (B + 1) := div_pos hπ hB1
  calc
    |ν * (Real.pi / (B + 1))| = |ν| * |Real.pi / (B + 1)| := abs_mul _ _
    _ = |ν| * (Real.pi / (B + 1)) := by rw [abs_of_pos ht]
    _ ≤ B * (Real.pi / (B + 1)) := mul_le_mul_of_nonneg_right hν ht.le
    _ < Real.pi := hBτ

theorem bohrPhase_injective_of_abs_le {α : Type*} (ν : α → ℝ) (B : ℝ)
    (hν : Function.Injective ν) (hB : 0 ≤ B) (hbound : ∀ a, |ν a| ≤ B) :
    Function.Injective (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) (Real.pi / (B + 1))) := by
  intro a b hab
  set τ : ℝ := Real.pi / (B + 1) with hτ
  have hB1 : 0 < B + 1 := add_pos_of_nonneg_of_pos hB one_pos
  have hτpos : 0 < τ := by
    rw [hτ]
    exact div_pos Real.pi_pos hB1
  have habs (c : α) : |ν c * τ| < Real.pi := by
    rw [hτ]
    exact abs_frequency_step_lt_pi hB (hbound c)
  have him (c : α) : (((ν c * τ : ℝ) : ℂ) * Complex.I).im = ν c * τ := by
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hstrip (c : α) :
      -Real.pi < (((ν c * τ : ℝ) : ℂ) * Complex.I).im ∧
        (((ν c * τ : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
    rw [him c]
    have hlt := habs c
    rw [abs_lt] at hlt
    exact ⟨hlt.1, hlt.2.le⟩
  have hab' :
      Complex.exp (((ν a * τ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((ν b * τ : ℝ) : ℂ) * Complex.I) := by
    simpa [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, hτ] using hab
  have hxy := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (hstrip a).1 (hstrip a).2 (hstrip b).1 (hstrip b).2 hab'
  have hprod : ν a * τ = ν b * τ := by
    have him_eq := congrArg Complex.im hxy
    rw [him a, him b] at him_eq
    exact him_eq
  exact hν (mul_right_cancel₀ hτpos.ne' hprod)

theorem bohrPhase_injective_sum_abs {α : Type*} [Fintype α] (ν : α → ℝ)
    (hν : Function.Injective ν) :
    0 < Real.pi / ((∑ a, |ν a|) + 1) ∧
      Function.Injective
        (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) (Real.pi / ((∑ a, |ν a|) + 1))) := by
  have hB : 0 ≤ ∑ a, |ν a| :=
    Finset.sum_nonneg (s := Finset.univ) (f := fun a => |ν a|) fun _ _ => abs_nonneg _
  have hbound : ∀ a, |ν a| ≤ ∑ i, |ν i| := by
    intro a
    exact Finset.single_le_sum (s := Finset.univ) (f := fun i => |ν i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  refine ⟨div_pos Real.pi_pos (add_pos_of_nonneg_of_pos hB one_pos), ?_⟩
  exact bohrPhase_injective_of_abs_le ν (∑ a, |ν a|) hν hB hbound

end QuantumAlgorithmResearch.GibbsParentHamiltonian

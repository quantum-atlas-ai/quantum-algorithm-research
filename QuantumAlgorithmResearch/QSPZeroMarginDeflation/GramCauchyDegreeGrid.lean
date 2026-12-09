module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGridModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyFFTGrid
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralDegreeBound
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Computed Nat grid dominates the real sampling majorant; monotonicity then
transports the public actual-log budget to this fixed, executed grid. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

private theorem degree_size_power (n : ℕ) (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hm := Nat.size_pos.mpr hn
  have hlo : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  calc
    _ = 2 ^ (n.size - 1 + 1) := by congr 1; omega
    _ = 2 ^ (n.size - 1) * 2 := pow_succ _ _
    _ ≤ _ := by omega

private theorem grid_size_aux (d s : ℕ) :
    1 ≤ gramCauchyDegreeGrid d s ∧ 2 * d < 2 ^ gramCauchyDegreeGrid d s ∧
      2 ^ gramCauchyDegreeGrid d s ≤ 1048576 * (d + 1) *
        (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) := by
  let C := 3 * (d + 1).size + s + 4
  have hd := degree_size_power (d + 1) (by omega)
  have hC := degree_size_power C (by dsimp only [C]; omega)
  have hsmall : 2 * d < 2 ^ ((d + 1).size + 1) := by
    rw [pow_succ]
    have h := Nat.lt_size_self (d + 1)
    omega
  refine ⟨by unfold gramCauchyDegreeGrid; omega, hsmall.trans_le ?_, ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (by unfold gramCauchyDegreeGrid; omega)
  · calc
      _ = 2 ^ 18 * 2 ^ (d + 1).size * 2 ^ ((s + 1) / 2) * 2 ^ C.size := by simp only [gramCauchyDegreeGrid, pow_add, C]
      _ ≤ 2 ^ 18 * (2 * (d + 1)) * 2 ^ ((s + 1) / 2) * (2 * C) := by gcongr
      _ = _ := by dsimp only [C]; ring

private theorem degree_inverse_sqrt (s : ℕ) :
    1 / Real.sqrt (1 / (2 : ℝ) ^ s) ≤ (2 : ℝ) ^ ((s + 1) / 2) := by
  let R : ℝ := (2 : ℝ) ^ ((s + 1) / 2)
  have hT : (0 : ℝ) < 2 ^ s := by positivity
  have hη : (0 : ℝ) < 1 / (2 : ℝ) ^ s := by positivity
  have hp : (2 : ℝ) ^ s ≤ R ^ 2 := by
    dsimp only [R]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : 1 ≤ (R * Real.sqrt (1 / (2 : ℝ) ^ s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη.le, ← mul_div_assoc]
    apply (le_div_iff₀ hT).mpr
    nlinarith
  have hprod : 1 ≤ R * Real.sqrt (1 / (2 : ℝ) ^ s) := by
    have hn : 0 ≤ R * Real.sqrt (1 / (2 : ℝ) ^ s) := by dsimp only [R]; positivity
    nlinarith
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hη)).mpr hprod

/-- The actual input scale occurs only inside the logarithm and is majorized by this computed grid. -/
private theorem majorant_le_grid (d s : ℕ) (p : Fin (d + 1) → ℂ) (hs : 5 ≤ s)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let η := 1 / (2 : ℝ) ^ s
    65536 * (d : ℝ) / Real.sqrt η *
      (1 + Real.log (((d + 1 : ℕ) : ℝ) * generalFloorScale p / η)) ≤
        ((2 ^ gramCauchyDegreeGrid d s : ℕ) : ℝ) := by
  let m := (d + 1).size
  let C := 3 * m + s + 4
  let D : ℝ := (d + 1 : ℕ)
  let T : ℝ := (2 : ℝ) ^ s
  let R : ℝ := (2 : ℝ) ^ ((s + 1) / 2)
  let η : ℝ := 1 / T
  let M := generalFloorScale p
  have hD1 : 1 ≤ D := by dsimp only [D]; exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hD : 0 < D := by linarith
  have hdD : (d : ℝ) ≤ D := by dsimp only [D]; push_cast; linarith
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT32 : 32 ≤ T := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one hT).mpr (by linarith)
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hscale := general_floor_scale_degree_bound d p hP
  have hDpow : D ≤ (2 : ℝ) ^ m := by dsimp only [D, m]; exact_mod_cast (Nat.lt_size_self (d + 1)).le
  have hCpow : (C : ℝ) ≤ (2 : ℝ) ^ C.size := by exact_mod_cast (Nat.lt_size_self C).le
  have hinv : 1 / Real.sqrt η ≤ R := degree_inverse_sqrt s
  have hratio : D * M / η ≤ (2 : ℝ) ^ (m * 3 + s + 3) := by
    calc
      _ = D * M * T := by dsimp only [η]; field_simp
      _ ≤ D * (6 * D ^ 2) * T := by gcongr; exact hscale.1
      _ = 6 * D ^ 3 * T := by ring
      _ ≤ 8 * ((2 : ℝ) ^ m) ^ 3 * T := by gcongr; norm_num
      _ = _ := by dsimp only [T]; rw [pow_add, pow_add, pow_mul]; norm_num; ring
  have hL : 1 + Real.log (D * M / η) ≤ (C : ℝ) := by
    have hh := Real.log_le_log (show 0 < D * M / η by positivity) hratio
    rw [Real.log_pow] at hh
    have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ (m * 3 + s + 3 : ℕ) by positivity)
    dsimp only [C]
    push_cast at hh hm ⊢
    linarith
  have hL0 : 0 ≤ 1 + Real.log (D * M / η) := by
    have hr : 1 ≤ D * M / η := (le_div_iff₀ hη).mpr (by nlinarith)
    linarith [Real.log_nonneg hr]
  have hfac : 65536 * (d : ℝ) / Real.sqrt η ≤ 65536 * D * R := by
    rw [div_eq_mul_one_div]
    gcongr
  calc
    _ ≤ (65536 * D * R) * (C : ℝ) := mul_le_mul hfac hL hL0 (by positivity)
    _ ≤ (2 : ℝ) ^ 18 * (2 : ℝ) ^ m * R * (2 : ℝ) ^ C.size := by gcongr; norm_num
    _ = (2 : ℝ) ^ (18 + m + (s + 1) / 2 + C.size) := by
      dsimp only [R]
      rw [pow_add, pow_add, pow_add]
    _ = _ := by
      push_cast
      congr 1

/-- R73/G425: full frozen deterministic-grid contract. -/
theorem gram_cauchy_degree_grid_size :
    ∀ d s : ℕ,
  1 ≤ gramCauchyDegreeGrid d s ∧ 2 * d < 2 ^ gramCauchyDegreeGrid d s ∧
  2 ^ gramCauchyDegreeGrid d s ≤ 1048576 * (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) ∧
  gaussianSqrtGrid d s = gramCauchyDegreeGrid d s + (d + 1).size ∧
  2 ^ gaussianSqrtGrid d s = 2 ^ gramCauchyDegreeGrid d s * 2 ^ (d + 1).size := by
  intro d s
  have hg := grid_size_aux d s
  have he : gaussianSqrtGrid d s = gramCauchyDegreeGrid d s + (d + 1).size := by
    unfold gaussianSqrtGrid gramCauchyDegreeGrid
    omega
  refine ⟨hg.1, hg.2.1, hg.2.2, he, ?_⟩
  rw [he, pow_add]

/-- R73/G426: full frozen deterministic-grid contract. -/
theorem gram_cauchy_degree_grid_budget :
    ∀ (d s : ℕ) (p : Fin (d + 1) → ℂ), 0 < d → 5 ≤ s →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  let η := 1 / (2 : ℝ) ^ s
  let M := generalFloorScale p
  let k := gramCauchyDegreeGrid d s
  gramCauchyFFTSampleBound d M η ≤ ((2 ^ k : ℕ) : ℝ) ∧
  gramCauchyFFTErrorBound d M η k ≤ η / (128 * M * (d + 1 : ℕ)) := by
  intro d s p hd hs hP
  let η := 1 / (2 : ℝ) ^ s
  let M := generalFloorScale p
  let k := gramCauchyDegreeGrid d s
  have hmajor : gramCauchyFFTSampleBound d M η ≤ ((2 ^ k : ℕ) : ℝ) := majorant_le_grid d s p hs hP
  have hT : 0 < (2 : ℝ) ^ s := by positivity
  have hT32 : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := (div_lt_one hT).mpr (by linarith)
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  obtain ⟨k0, _hk0, _hfit0, _hceil0, hbudget0, hN0⟩ :=
    gram_cauchy_fft_dyadic_grid_certificate d M η hd hM2 hη hη1
  have hcover : 2 ^ k0 ≤ 2 ^ k := by exact_mod_cast hN0.trans hmajor
  let r := gramCauchyAnnulusRadius d η
  have hr : 1 < r := (gram_cauchy_annulus_radius_certificate d η hd hη hη1.le).1
  have hpow : r ^ (2 ^ k0 / 2) ≤ r ^ (2 ^ k / 2) :=
    pow_le_pow_right₀ hr.le (Nat.div_le_div_right hcover)
  have hden : (r - 1) * r ^ (2 ^ k0 / 2) ≤ (r - 1) * r ^ (2 ^ k / 2) :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  have hden0 : 0 < (r - 1) * r ^ (2 ^ k0 / 2) :=
    mul_pos (sub_pos.mpr hr) (pow_pos (lt_trans zero_lt_one hr) _)
  have hα : 0 < η / M := div_pos hη hM
  have hα1 : η / M ≤ 1 := (div_le_one hM).mpr (by linarith)
  have htwo : 1 ≤ 2 / (η / M) := (le_div_iff₀ hα).mpr (by linarith)
  have hnum : 0 ≤ 4 * (Real.log (2 / (η / M)) + Real.pi / 2) := by
    positivity [Real.log_nonneg htwo]
  have he : gramCauchyFFTErrorBound d M η k ≤ gramCauchyFFTErrorBound d M η k0 :=
    div_le_div_of_nonneg_left hnum hden0 hden
  exact ⟨hmajor, he.trans hbudget0⟩

/-- R73/G427: full frozen deterministic-grid contract. -/
theorem gram_cauchy_degree_grid_reference :
    ∀ (d s : ℕ) (p : Fin (d + 1) → ℂ), 0 < d → 5 ≤ s →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  let k := gramCauchyDegreeGrid d s
  let η := 1 / (2 : ℝ) ^ s
  (generalFloorOutput p η k).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤ 2 / (2 : ℝ) ^ s ∧
    ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z)ᴴ *
      circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z - 1‖ ≤ 2 / (2 : ℝ) ^ s) := by
  intro d s p hd hs hP
  let k := gramCauchyDegreeGrid d s
  let η := 1 / (2 : ℝ) ^ s
  let M := generalFloorScale p
  let τ := η / (128 * M * (d + 1 : ℕ))
  let Δ := 2 * (d + 1 : ℕ) * τ
  have hsize := gram_cauchy_degree_grid_size d s
  have hk : 1 ≤ k := hsize.1
  have hfit : 2 * d < 2 ^ k := hsize.2.1
  have hT : 0 < (2 : ℝ) ^ s := by positivity
  have hT32 : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := (div_lt_one hT).mpr (by linarith)
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM0 : 0 < M := by linarith
  have hn1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hden : 0 < 128 * M * (d + 1 : ℕ) := by positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hMN : 2 ≤ M * (d + 1 : ℕ) := hM2.trans (le_mul_of_one_le_right hM0.le hn1)
  have hτhalf : τ ≤ 1 / 2 := by
    dsimp only [τ]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hthreshold := (gram_cauchy_degree_grid_budget d s p hd hs hP).2
  have hactual := gram_cauchy_fft_residual_certificate d k p η τ hd hη hη1.le hP
    hk hfit hτ.le hτhalf hthreshold
  have hΔ : Δ = η / (64 * M) := by dsimp only [Δ, τ]; field_simp; ring
  have hΔ1 : Δ ≤ 1 := by
    rw [hΔ]
    apply (div_le_one (by positivity : 0 < 64 * M)).mpr
    linarith
  have hMΔ : M * Δ = η / 64 := by rw [hΔ]; field_simp
  have hbudget : M * Δ * (2 + Δ) + η ≤ 2 * η := by
    rw [hMΔ]
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hΔ1)]
  refine ⟨hactual.1, ?_⟩
  intro z hz
  constructor
  · simpa only [η, mul_one_div] using ((hactual.2 z hz).1).trans hbudget
  · simpa only [η, mul_one_div] using ((hactual.2 z hz).2).trans hbudget

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

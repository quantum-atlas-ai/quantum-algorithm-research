module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileRadius
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Dyadic lengths for the general input-derived scale. This is an exact real
parameter theorem; it does not count parameter generation or finite-bit work.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem general_power_cover (a : ℕ) (ha : 0 < a) :
    ∃ k : ℕ, a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a := by
  have hex : ∃ k : ℕ, a ≤ 2 ^ k := ⟨a, Nat.lt_two_pow_self.le⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  by_cases hk : k = 0
  · simp only [hk, pow_zero]; omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hp : ¬a ≤ 2 ^ j := Nat.find_min hex (by change j < k; omega)
    rw [hj, pow_succ]; omega

set_option maxHeartbeats 1500000 in
/-- The explicit floor/accuracy budgets admit a nonaliasing dyadic length at
square-root tolerance scale, with the actual input-derived M dependence. -/
theorem general_floor_dyadic_sampling (d : ℕ) (M ε : ℝ)
    (hd : 0 < d) (hM : 2 ≤ M) (hε : 0 < ε) (hε1 : ε < 1) :
    let α := ε / (8 * M)
    let τ := ε / (128 * M * (d + 1 : ℕ))
    let r := Real.exp (Real.sqrt α / (2 * (d : ℝ)))
    let C := Real.log (2 / α) + Real.pi / 2
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧
      Nat.ceil (2 / Real.log r * Real.log (max 2 (4 * C / ((r - 1) * τ)))) ≤ 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / ε)) := by
  dsimp only
  let α := ε / (8 * M)
  let τ := ε / (128 * M * (d + 1 : ℕ))
  let r := Real.exp (Real.sqrt α / (2 * (d : ℝ)))
  let C := Real.log (2 / α) + Real.pi / 2
  let D := ((d + 1 : ℕ) : ℝ) * M / ε
  let W := (d : ℝ) * Real.sqrt M / Real.sqrt ε
  let L := 1 + Real.log D
  let X := 4 * C / ((r - 1) * τ)
  let T := 2 / Real.log r * Real.log (max 2 X)
  change ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧ Nat.ceil T ≤ 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε * L
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM0 : 0 < M := by linarith
  have hMp : M ≠ 0 := hM0.ne'
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hεsqrt : ε ≤ Real.sqrt ε := by
    have he := Real.sq_sqrt hε.le
    nlinarith [Real.sqrt_nonneg ε]
  have hsMle : Real.sqrt M ≤ M := by
    have he := Real.sq_sqrt hM0.le
    nlinarith [Real.sqrt_nonneg M]
  have hsqrtRatio : 1 ≤ Real.sqrt M / Real.sqrt ε := by
    apply (le_div_iff₀ hs).mpr
    have hmroot : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by linarith)
    have heroot : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1.le
    linarith
  have hWpos : 0 < W := by dsimp only [W]; positivity
  have hdW : (d : ℝ) ≤ W := by
    dsimp only [W]
    simpa only [mul_one, mul_div_assoc] using mul_le_mul_of_nonneg_left hsqrtRatio hdR.le
  have hW1 : 1 ≤ W := hd1.trans hdW
  have hWleD : W ≤ D := by
    have hprod := mul_le_mul hsMle hεsqrt hε.le hM0.le
    have hprodD := mul_le_mul_of_nonneg_left hprod hdR.le
    have hfirst : W ≤ (d : ℝ) * M / ε := by
      dsimp only [W]
      apply (div_le_div_iff₀ hs hε).mpr
      nlinarith only [hprodD]
    apply hfirst.trans
    dsimp only [D]
    apply (div_le_div_iff_of_pos_right hε).mpr
    push_cast
    nlinarith
  have hD1 : 1 ≤ D := hW1.trans hWleD
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hL : 0 < L := by linarith
  have hα : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    apply (div_le_one (by positivity : (0 : ℝ) < 8 * M)).mpr
    linarith
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hsα : Real.sqrt α = Real.sqrt ε / (Real.sqrt 8 * Real.sqrt M) := by
    dsimp only [α]
    rw [Real.sqrt_div hε.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  have hs8 : Real.sqrt (8 : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrad := profile_sqrt_radius_choice d α hd hα hα1
  change 1 < r ∧ r ≤ 2 ∧ Real.cosh ((d : ℝ) * Real.log r) ≤ 1 + α / 2 ∧
    Real.log r = Real.sqrt α / (2 * (d : ℝ)) ∧
    (r - 1)⁻¹ ≤ 2 * (d : ℝ) / Real.sqrt α at hrad
  have hr := hrad.1
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hscale : 2 * (d : ℝ) / Real.sqrt α ≤ 6 * W := by
    rw [hsα]
    have he : 2 * (d : ℝ) / (Real.sqrt ε / (Real.sqrt 8 * Real.sqrt M)) =
        (2 * Real.sqrt 8) * W := by dsimp only [W]; field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs8]) hWpos.le
  have hinvr : (r - 1)⁻¹ ≤ 6 * W := hrad.2.2.2.2.trans hscale
  have hinvlog : (Real.log r)⁻¹ ≤ 6 * W := by
    rw [hrad.2.2.2.1, inv_div]
    simpa only [div_eq_mul_inv] using hscale
  have hτinv : τ⁻¹ = 128 * D := by
    dsimp only [τ, D]
    field_simp
  have hCeq : 2 / α = 16 * (M / ε) := by dsimp only [α]; field_simp; norm_num
  have hratio : M / ε ≤ D := by
    dsimp only [D]
    apply (div_le_div_iff_of_pos_right hε).mpr
    have hdplus : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
    nlinarith
  have hlog16 : Real.log (16 : ℝ) ≤ 4 := by
    have he : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [he, Real.log_pow]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    norm_num
    linarith
  have hC : C ≤ 6 * L := by
    have hp : 0 < 2 / α := by positivity
    have hineq : 2 / α ≤ 16 * D := by
      rw [hCeq]
      exact mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 16)
    have hh := Real.log_le_log hp hineq
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hD.ne'] at hh
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    dsimp only [C, L]
    linarith
  have hC0 : 0 ≤ C := by
    have hh : 1 ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
    exact add_nonneg (Real.log_nonneg hh) (div_nonneg Real.pi_pos.le (by norm_num))
  have hXbound : X ≤ 18432 * L * D ^ 2 := by
    have hiD : (r - 1)⁻¹ ≤ 6 * D := hinvr.trans (mul_le_mul_of_nonneg_left hWleD (by norm_num))
    have hc4 : 4 * C ≤ 4 * (6 * L) := mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4)
    have hh := mul_le_mul hc4 hiD
      (inv_nonneg.mpr (sub_nonneg.mpr hr.le)) (by positivity : (0 : ℝ) ≤ 4 * (6 * L))
    have hh2 := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hτ.le)
    rw [hτinv] at hh2
    dsimp only [X]
    rw [div_eq_mul_inv, mul_inv, hτinv]
    calc
      _ ≤ (4 * (6 * L) * (6 * D)) * (128 * D) := by simpa only [mul_assoc] using hh2
      _ = _ := by ring
  have hY2 : (2 : ℝ) ≤ 18432 * L * D ^ 2 := by
    have hD2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD1
    have hh : 1 ≤ L * D ^ 2 := by simpa using mul_le_mul hL1 hD2 (by norm_num : (0 : ℝ) ≤ 1) hL.le
    nlinarith
  have hmax : (0 : ℝ) < max 2 X := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hlogLarge : Real.log (18432 : ℝ) ≤ 15 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 18432) (by norm_num : (18432 : ℝ) ≤ 2 ^ 15)
    rw [Real.log_pow] at hh
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    norm_num at hh
    linarith
  have hlogX0 : 0 ≤ Real.log (max 2 X) := Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hlogX : Real.log (max 2 X) ≤ 20 * L := by
    have hh := Real.log_le_log hmax (max_le hY2 hXbound)
    rw [Real.log_mul (by positivity : (18432 : ℝ) * L ≠ 0) (by positivity : D ^ 2 ≠ 0),
      Real.log_mul (by norm_num : (18432 : ℝ) ≠ 0) hL.ne', Real.log_pow] at hh
    have hlogL := Real.log_le_sub_one_of_pos hL
    have hLdef : L = 1 + Real.log D := rfl
    norm_num at hh
    linarith only [hh, hlogL, hlogLarge, hL1, hLdef]
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hT : T ≤ 240 * W * L := by
    have htwo : 2 / Real.log r ≤ 12 * W := by
      rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left hinvlog (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [hh]
    dsimp only [T]
    calc
      _ ≤ (12 * W) * (20 * L) := mul_le_mul htwo hlogX hlogX0 (by positivity)
      _ = _ := by ring
  let a : ℕ := 2 * d + 1 + Nat.ceil T
  have ha : 0 < a := by dsimp only [a]; omega
  obtain ⟨k, hak, hka⟩ := general_power_cover a ha
  have hk : 1 ≤ k := by
    by_contra hh
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hak
    dsimp only [a] at hak
    omega
  have hceil : ((Nat.ceil T : ℕ) : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0).le
  have hWL : 1 ≤ W * L := by simpa using mul_le_mul hW1 hL1 (by norm_num : (0 : ℝ) ≤ 1) hWpos.le
  have hdWL : (d : ℝ) ≤ W * L := hdW.trans (by nlinarith)
  have haR : (a : ℝ) ≤ 244 * W * L := by dsimp only [a]; push_cast; nlinarith
  have hN : ((2 ^ k : ℕ) : ℝ) ≤ 488 * W * L := by
    have hh : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hka
    nlinarith
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · dsimp only [a] at hak; omega
  · dsimp only [a] at hak; omega
  · calc
      _ ≤ 488 * W * L := hN
      _ ≤ 65536 * W * L := by
        have hh : 0 ≤ W * L := by positivity
        nlinarith
      _ = 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε * L := by dsimp only [W]; ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

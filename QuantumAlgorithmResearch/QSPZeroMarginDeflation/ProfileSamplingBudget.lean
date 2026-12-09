module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileRadius
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Positivity

/-! # A dyadic sample-length budget for the square-root radius

This is a real-arithmetic parameter theorem.  It bounds an explicit analysis
threshold and the grid padding simultaneously.  It does not assert Fourier
output accuracy, a finite-digit implementation, or a bit-time cost.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem sampling_power_cover (a : ℕ) (ha : 0 < a) :
    ∃ k : ℕ, a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a := by
  have hex : ∃ k : ℕ, a ≤ 2 ^ k := ⟨a, Nat.lt_two_pow_self.le⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  by_cases hk : k = 0
  · simp only [hk, pow_zero]
    omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hp : ¬a ≤ 2 ^ j := Nat.find_min hex (by change j < k; omega)
    rw [hj, pow_succ]
    omega

set_option maxHeartbeats 1000000 in
/-- G24: the explicit floor parameters admit a dyadic length obeying both the
analysis threshold and nonaliasing padding, with the stated size majorant. -/
theorem profile_dyadic_sampling_budget (m : ℕ) (ε : ℝ)
    (hm : 0 < m) (hε : 0 < ε) (hε1 : ε < 1) :
    let d : ℝ := ((m + 1 : ℕ) : ℝ)
    let α := ε / (3 * d ^ 2)
    let τ := ε / (18 * d ^ 3)
    let r := Real.exp (Real.sqrt α / (2 * (m : ℝ)))
    let C := Real.log (2 / α) + Real.pi / 2
    ∃ k : ℕ, 1 ≤ k ∧ 2 * m + 1 ≤ 2 ^ k ∧
      Nat.ceil (2 / Real.log r * Real.log (max 2 (4 * C / ((r - 1) * τ)))) ≤ 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 256 * (m : ℝ) * d / Real.sqrt ε *
        (1 + Real.log (d / Real.sqrt ε)) := by
  classical
  dsimp only
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  let α := ε / (3 * d ^ 2)
  let τ := ε / (18 * d ^ 3)
  let r := Real.exp (Real.sqrt α / (2 * (m : ℝ)))
  let C := Real.log (2 / α) + Real.pi / 2
  let D := d / Real.sqrt ε
  let L := 1 + Real.log D
  let X := 4 * C / ((r - 1) * τ)
  let T := 2 / Real.log r * Real.log (max 2 X)
  change ∃ k : ℕ, 1 ≤ k ∧ 2 * m + 1 ≤ 2 ^ k ∧
    Nat.ceil T ≤ 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ 256 * (m : ℝ) * d / Real.sqrt ε * L
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast (show 1 ≤ m + 1 from by omega)
  have hmd : (m : ℝ) ≤ d := by dsimp only [d]; push_cast; linarith
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1.le
  have hD : 0 < D := div_pos hd hs
  have hdD : d ≤ D := by
    dsimp only [D]
    apply (le_div_iff₀ hs).mpr
    nlinarith
  have hD1 : 1 ≤ D := hd1.trans hdD
  have hmD : (m : ℝ) ≤ D := hmd.trans hdD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLdef : L = 1 + Real.log D := rfl
  have hα : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * d ^ 2)).mpr
    nlinarith [sq_nonneg (d - 1)]
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hsα : Real.sqrt α = Real.sqrt ε / (Real.sqrt 3 * d) := by
    dsimp only [α]
    rw [Real.sqrt_div hε.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq hd.le]
  have hs3 : Real.sqrt (3 : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsinv : (Real.sqrt α)⁻¹ ≤ 2 * D := by
    have he : (Real.sqrt α)⁻¹ = Real.sqrt 3 * D := by
      rw [hsα, inv_div]
      dsimp only [D]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hs3 hD.le
  have htwoα : 2 / α = 6 * D ^ 2 := by
    dsimp only [α, D]
    rw [div_pow, Real.sq_sqrt hε.le]
    field_simp [hε.ne', hd.ne']; ring
  have hτinv : τ⁻¹ = 18 * d * D ^ 2 := by
    dsimp only [τ, D]
    rw [div_pow, Real.sq_sqrt hε.le]
    field_simp [hε.ne', hd.ne']
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog6 : Real.log (6 : ℝ) ≤ 3 := by
    calc
      Real.log (6 : ℝ) ≤ Real.log ((2 : ℝ) ^ 3) :=
        Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 3 := by linarith
  have hCeq : C = Real.log 6 + 2 * Real.log D + Real.pi / 2 := by
    dsimp only [C]
    rw [htwoα, Real.log_mul (by norm_num) (pow_ne_zero 2 hD.ne'), Real.log_pow]
    norm_num
  have hC : 0 < C := by
    have harg : 1 < 2 / α := (lt_div_iff₀ hα).mpr (by linarith)
    dsimp only [C]
    exact add_pos (Real.log_pos harg) (div_pos Real.pi_pos zero_lt_two)
  have hCbound : C ≤ 5 * L := by
    rw [hCeq]
    nlinarith [Real.pi_le_four]
  have hrad := profile_sqrt_radius_choice m α hm hα hα1
  change 1 < r ∧ r ≤ 2 ∧
    Real.cosh ((m : ℝ) * Real.log r) ≤ 1 + α / 2 ∧
    Real.log r = Real.sqrt α / (2 * (m : ℝ)) ∧
    (r - 1)⁻¹ ≤ 2 * (m : ℝ) / Real.sqrt α at hrad
  obtain ⟨hr, _hr2, _hcosh, hlogr, hinvr⟩ := hrad
  have hlogrpos : 0 < Real.log r := Real.log_pos hr
  have hloginv : (Real.log r)⁻¹ ≤ 4 * (m : ℝ) * D := by
    rw [hlogr, inv_div]
    calc
      2 * (m : ℝ) / Real.sqrt α = 2 * (m : ℝ) * (Real.sqrt α)⁻¹ := by ring
      _ ≤ 2 * (m : ℝ) * (2 * D) :=
        mul_le_mul_of_nonneg_left hsinv (by positivity)
      _ = 4 * (m : ℝ) * D := by ring
  have hrinv : (r - 1)⁻¹ ≤ 4 * (m : ℝ) * D := by
    calc
      (r - 1)⁻¹ ≤ 2 * (m : ℝ) / Real.sqrt α := hinvr
      _ = 2 * (m : ℝ) * (Real.sqrt α)⁻¹ := by ring
      _ ≤ 2 * (m : ℝ) * (2 * D) :=
        mul_le_mul_of_nonneg_left hsinv (by positivity)
      _ = 4 * (m : ℝ) * D := by ring
  have hXeq : X = 4 * C * (r - 1)⁻¹ * τ⁻¹ := by
    dsimp only [X]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hXbound : X ≤ 1440 * L * D ^ 5 := by
    have htmp : 4 * C * (r - 1)⁻¹ ≤ 4 * (5 * L) * (4 * (m : ℝ) * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hCbound (by norm_num)) hrinv
        (inv_nonneg.mpr (sub_nonneg.mpr hr.le)) (by positivity)
    have hmdD : (m : ℝ) * d ≤ D ^ 2 := by
      simpa only [pow_two] using mul_le_mul hmD hdD hd.le hD.le
    calc
      X = (4 * C * (r - 1)⁻¹) * τ⁻¹ := hXeq
      _ ≤ (4 * (5 * L) * (4 * (m : ℝ) * D)) * τ⁻¹ :=
        mul_le_mul_of_nonneg_right htmp (inv_nonneg.mpr hτ.le)
      _ = (4 * (5 * L) * (4 * (m : ℝ) * D)) * (18 * d * D ^ 2) := by rw [hτinv]
      _ = (1440 * L * D ^ 3) * ((m : ℝ) * d) := by ring
      _ ≤ (1440 * L * D ^ 3) * D ^ 2 :=
        mul_le_mul_of_nonneg_left hmdD (by positivity)
      _ = 1440 * L * D ^ 5 := by ring
  have hY2 : (2 : ℝ) ≤ 1440 * L * D ^ 5 := by
    have hD5 : (1 : ℝ) ≤ D ^ 5 := one_le_pow₀ hD1
    have hh : (1 : ℝ) ≤ L * D ^ 5 := by
      simpa using mul_le_mul hL1 hD5 (by norm_num : (0 : ℝ) ≤ 1) hL.le
    nlinarith
  have hmaxpos : (0 : ℝ) < max 2 X := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hmax1 : (1 : ℝ) ≤ max 2 X := le_trans (by norm_num) (le_max_left _ _)
  have hlogX0 : 0 ≤ Real.log (max 2 X) := Real.log_nonneg hmax1
  have hlog1440 : Real.log (1440 : ℝ) ≤ 11 := by
    calc
      Real.log (1440 : ℝ) ≤ Real.log ((2 : ℝ) ^ 11) :=
        Real.log_le_log (by norm_num) (by norm_num)
      _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 11 := by linarith
  have hlogY : Real.log (1440 * L * D ^ 5) =
      Real.log 1440 + Real.log L + 5 * Real.log D := by
    rw [Real.log_mul (by positivity : (1440 : ℝ) * L ≠ 0) (by positivity : D ^ 5 ≠ 0),
      Real.log_mul (by norm_num : (1440 : ℝ) ≠ 0) hL.ne', Real.log_pow]
    norm_num
  have hlogX : Real.log (max 2 X) ≤ 11 * L := by
    have hh := Real.log_le_log hmaxpos (max_le hY2 hXbound)
    rw [hlogY] at hh
    have hlogL := Real.log_le_sub_one_of_pos hL
    nlinarith
  have htwo : 2 / Real.log r ≤ 8 * (m : ℝ) * D := by
    calc
      2 / Real.log r = 2 * (Real.log r)⁻¹ := by ring
      _ ≤ 2 * (4 * (m : ℝ) * D) := mul_le_mul_of_nonneg_left hloginv (by norm_num)
      _ = 8 * (m : ℝ) * D := by ring
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    exact mul_nonneg (div_nonneg (by norm_num) hlogrpos.le) hlogX0
  have hT : T ≤ 96 * (m : ℝ) * D * L := by
    calc
      T ≤ (8 * (m : ℝ) * D) * (11 * L) :=
        mul_le_mul htwo hlogX hlogX0 (by positivity)
      _ = 88 * (m : ℝ) * D * L := by ring
      _ ≤ 96 * (m : ℝ) * D * L := by
        have hh : 0 ≤ (m : ℝ) * D * L := by positivity
        nlinarith
  let a : ℕ := 2 * m + 1 + Nat.ceil T
  have ha : 0 < a := by dsimp only [a]; omega
  obtain ⟨k, hak, hka⟩ := sampling_power_cover a ha
  have hk : 1 ≤ k := by
    by_contra hh
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hak
    dsimp only [a] at hak
    omega
  have hgrid : 2 * m + 1 ≤ 2 ^ k := by dsimp only [a] at hak; omega
  have hthreshold : Nat.ceil T ≤ 2 ^ k := by dsimp only [a] at hak; omega
  have hceil : ((Nat.ceil T : ℕ) : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0).le
  have hDL : (1 : ℝ) ≤ D * L := by
    simpa using mul_le_mul hD1 hL1 (by norm_num : (0 : ℝ) ≤ 1) hD.le
  have hmDL : (m : ℝ) ≤ (m : ℝ) * D * L := by
    have hh := mul_le_mul_of_nonneg_left hDL hmR.le
    simpa only [mul_one, mul_assoc] using hh
  have hareal : (a : ℝ) ≤ 100 * (m : ℝ) * D * L := by
    dsimp only [a]
    push_cast
    nlinarith
  have hNreal : ((2 ^ k : ℕ) : ℝ) ≤ 200 * (m : ℝ) * D * L := by
    have hh : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hka
    nlinarith
  refine ⟨k, hk, hgrid, hthreshold, ?_⟩
  calc
    ((2 ^ k : ℕ) : ℝ) ≤ 200 * (m : ℝ) * D * L := hNreal
    _ ≤ 256 * (m : ℝ) * D * L := by
      have hh : 0 ≤ (m : ℝ) * D * L := by positivity
      nlinarith
    _ = 256 * (m : ℝ) * d / Real.sqrt ε * L := by
      dsimp only [D]
      ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

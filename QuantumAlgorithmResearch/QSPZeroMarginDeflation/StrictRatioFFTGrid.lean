module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTAlias
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The original log-alias grid is derived for epsilon*=epsilon*delta/2048.
No comparison factor, virtual M or alias certificate is an execution input. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem fft_alias_threshold (B τ x : ℝ) (K : ℕ)
    (hB : 0 < B) (hτ : 0 < τ) (hx : 0 < x)
    (hK : Real.log (4 * B / (τ * x)) / x ≤ (K : ℝ)) :
    4 * B / ((Real.exp x - 1) * (Real.exp x) ^ K) ≤ τ := by
  have hA : 0 < 4 * B / (τ * x) := by positivity
  have hlog := (div_le_iff₀ hx).mp hK
  have hp : 4 * B / (τ * x) ≤ (Real.exp x) ^ K := by
    rw [← Real.exp_nat_mul]
    exact (Real.log_le_iff_le_exp hA).mp hlog
  have hr : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hlin : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  apply (div_le_iff₀ (mul_pos hr (pow_pos (Real.exp_pos x) K))).mpr
  calc
    4 * B ≤ (Real.exp x) ^ K * (τ * x) := (div_le_iff₀ (mul_pos hτ hx)).mp hp
    _ = τ * (x * (Real.exp x) ^ K) := by ring
    _ ≤ τ * ((Real.exp x - 1) * (Real.exp x) ^ K) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlin (pow_nonneg (Real.exp_pos x).le K)) hτ.le


private theorem fft_half_grid_from_ceil (B τ x : ℝ) (k : ℕ)
    (hB : 0 < B) (hτ : 0 < τ) (hx : 0 < x) (hk : 1 ≤ k)
    (hceil : Nat.ceil (2 / x * Real.log (max 2 (4 * B / (x * τ)))) ≤ 2 ^ k) :
    Real.log (4 * B / (τ * x)) / x ≤ ((2 ^ k / 2 : ℕ) : ℝ) := by
  have heven : ((2 ^ k : ℕ) : ℝ) = 2 * ((2 ^ k / 2 : ℕ) : ℝ) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hj, pow_succ]
    have hh : 2 ^ j * 2 / 2 = 2 ^ j := by omega
    rw [hh]
    push_cast
    ring
  have hN : 2 / x * Real.log (max 2 (4 * B / (x * τ))) ≤ ((2 ^ k : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hA : 0 < 4 * B / (x * τ) := by positivity
  have hlog := Real.log_le_log hA (le_max_right (2 : ℝ) (4 * B / (x * τ)))
  have hmul : 2 * Real.log (max 2 (4 * B / (x * τ))) ≤ ((2 ^ k : ℕ) : ℝ) * x := by
    apply (div_le_iff₀ hx).mp
    simpa only [div_mul_eq_mul_div] using hN
  rw [heven] at hmul
  apply (div_le_iff₀ hx).mpr
  rw [mul_comm τ x]
  nlinarith

private theorem fft_grid_power_cover (a : ℕ) (ha : 0 < a) :
    ∃ k : ℕ, a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a := by
  have hex : ∃ k : ℕ, a ≤ 2 ^ k := ⟨a, Nat.lt_two_pow_self.le⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  by_cases hk : k = 0
  · simp only [hk, pow_zero]; omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hp : ¬a ≤ 2 ^ j := Nat.find_min hex (by change j < k; omega)
    rw [hj, pow_succ]; omega

private theorem fft_grid_log_majorant (D L X : ℝ) (hD1 : 1 ≤ D) (hLdef : L = 1 + Real.log D)
    (hX : X ≤ 18432 * L * D ^ 2) : Real.log (max 2 X) ≤ 20 * L := by
  have hD : 0 < D := by linarith
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith [Real.log_nonneg hD1]
  have hL : 0 < L := by linarith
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
  have hh := Real.log_le_log hmax (max_le hY2 hX)
  rw [Real.log_mul (by positivity : (18432 : ℝ) * L ≠ 0) (by positivity : D ^ 2 ≠ 0),
    Real.log_mul (by norm_num : (18432 : ℝ) ≠ 0) hL.ne', Real.log_pow] at hh
  have hlogL := Real.log_le_sub_one_of_pos hL
  norm_num at hh
  linarith only [hh, hlogL, hlogLarge, hL1, hLdef]

private theorem fft_grid_cover (d : ℕ) (W L T : ℝ) (hd : 0 < d)
    (hdW : (d : ℝ) ≤ W) (hW1 : 1 ≤ W) (hL1 : 1 ≤ L)
    (hT0 : 0 ≤ T) (hT : T ≤ 240 * W * L) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧ Nat.ceil T ≤ 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * W * L := by
  have hWpos : 0 < W := by linarith
  have hL : 0 < L := by linarith
  let a : ℕ := 2 * d + 1 + Nat.ceil T
  have ha : 0 < a := by dsimp only [a]; omega
  obtain ⟨k, hak, hka⟩ := fft_grid_power_cover a ha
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
  · exact hN.trans (by nlinarith [mul_nonneg hWpos.le hL.le])

private theorem fft_real_grid (d : ℕ) (M ε : ℝ)
    (hd : 0 < d) (hM : 2 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let α := ε / M
    let τ := ε / (128 * M * (d + 1 : ℕ))
    let x := Real.sqrt ε / (4 * (d : ℝ))
    let C := Real.log (2 / α) + Real.pi / 2
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧
      Nat.ceil (2 / x * Real.log (max 2 (4 * C / (x * τ)))) ≤ 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / ε)) := by
  dsimp only
  let α := ε / M
  let τ := ε / (128 * M * (d + 1 : ℕ))
  let x := Real.sqrt ε / (4 * (d : ℝ))
  let C := Real.log (2 / α) + Real.pi / 2
  let D := ((d + 1 : ℕ) : ℝ) * M / ε
  let W := (d : ℝ) / Real.sqrt ε
  let L := 1 + Real.log D
  let X := 4 * C / (x * τ)
  let T := 2 / x * Real.log (max 2 X)
  change ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧ Nat.ceil T ≤ 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) / Real.sqrt ε * L
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM0 : 0 < M := by linarith
  have hMp : M ≠ 0 := hM0.ne'
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hεsqrt : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hWpos : 0 < W := by dsimp only [W]; positivity
  have hdW : (d : ℝ) ≤ W := by
    dsimp only [W]
    exact (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hdR.le hs1)
  have hW1 : 1 ≤ W := hd1.trans hdW
  have hWleD : W ≤ D := by
    have hh : (d : ℝ) / Real.sqrt ε ≤ (d : ℝ) / ε := div_le_div_of_nonneg_left hdR.le hε hεsqrt
    apply hh.trans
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
    apply (div_le_one hM0).mpr
    linarith
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hx : 0 < x := by dsimp only [x]; positivity
  have hinvr : x⁻¹ ≤ 6 * W := by
    have he : x⁻¹ = 4 * W := by dsimp only [x, W]; rw [inv_div]; ring
    rw [he]
    nlinarith
  have hinvlog : x⁻¹ ≤ 6 * W := hinvr
  have hτinv : τ⁻¹ = 128 * D := by
    dsimp only [τ, D]
    field_simp
  have hCeq : 2 / α = 2 * (M / ε) := by dsimp only [α]; field_simp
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
      calc
        _ ≤ 2 * D := mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ ≤ 16 * D := by nlinarith
    have hh := Real.log_le_log hp hineq
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hD.ne'] at hh
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    dsimp only [C, L]
    linarith
  have hC0 : 0 ≤ C := by
    have hh : 1 ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
    exact add_nonneg (Real.log_nonneg hh) (div_nonneg Real.pi_pos.le (by norm_num))
  have hXbound : X ≤ 18432 * L * D ^ 2 := by
    have hiD : x⁻¹ ≤ 6 * D := hinvr.trans (mul_le_mul_of_nonneg_left hWleD (by norm_num))
    have hc4 : 4 * C ≤ 4 * (6 * L) := mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4)
    have hh := mul_le_mul hc4 hiD
      (inv_nonneg.mpr hx.le) (by positivity : (0 : ℝ) ≤ 4 * (6 * L))
    have hh2 := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hτ.le)
    rw [hτinv] at hh2
    dsimp only [X]
    rw [div_eq_mul_inv, mul_inv, hτinv]
    calc
      _ ≤ (4 * (6 * L) * (6 * D)) * (128 * D) := by simpa only [mul_assoc] using hh2
      _ = _ := by ring
  have hlogX0 : 0 ≤ Real.log (max 2 X) := Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hlogX : Real.log (max 2 X) ≤ 20 * L := fft_grid_log_majorant D L X hD1 rfl hXbound
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hT : T ≤ 240 * W * L := by
    have htwo : 2 / x ≤ 12 * W := by
      rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left hinvlog (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [hh]
    dsimp only [T]
    calc
      _ ≤ (12 * W) * (20 * L) := mul_le_mul htwo hlogX hlogX0 (by positivity)
      _ = _ := by ring
  obtain ⟨k, hk, hfit, hceil, hN⟩ := fft_grid_cover d W L T hd hdW hW1 hL1 hT0 hT
  exact ⟨k, hk, hfit, hceil, hN.trans_eq (by dsimp only [W]; ring)⟩


private theorem generic_closed_grid :
    ∀ (d : ℕ) (M η : ℝ), 0 < d → 2 ≤ M → 0 < η → η ≤ 1 →
  let τ := η / (128 * M * (d + 1 : ℕ))
  let x := gramCauchyAnnulusWidth d η
  let B := Real.log (2 / (η / M)) + Real.pi / 2
  ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧
    Nat.ceil (2 / x * Real.log (max 2 (4 * B / (x * τ)))) ≤ 2 ^ k ∧
    gramCauchyFFTErrorBound d M η k ≤ τ ∧
    ((2 ^ k : ℕ) : ℝ) ≤ gramCauchyFFTSampleBound d M η := by
  intro d M η hd hM hη hη1
  dsimp only
  let τ := η / (128 * M * (d + 1 : ℕ))
  let x := gramCauchyAnnulusWidth d η
  let B := Real.log (2 / (η / M)) + Real.pi / 2
  have hM0 : 0 < M := by linarith
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hx : 0 < x := div_pos (Real.sqrt_pos.mpr hη) (by positivity)
  have hα : 0 < η / M := div_pos hη hM0
  have hα1 : η / M ≤ 1 := (div_le_one hM0).mpr (by linarith)
  have htwo : 1 ≤ 2 / (η / M) := (le_div_iff₀ hα).mpr (by linarith)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Real.log_nonneg htwo) (by positivity)
  obtain ⟨k, hk, hfit, hceil, hN⟩ := fft_real_grid d M η hd hM hη hη1
  have hhalf := fft_half_grid_from_ceil B τ x k hB hτ hx hk hceil
  have hthreshold := fft_alias_threshold B τ x (2 ^ k / 2) hB hτ hx hhalf
  exact ⟨k, hk, hfit, hceil, hthreshold, hN⟩

private theorem mass_error_mono (d k : ℕ) (M V δ : ℝ)
    (hd : 0 < d) (hM : 0 < M) (hV : 0 < V) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hMV : M ≤ V) :
    gramCauchyFFTErrorBound d M δ k ≤ gramCauchyFFTErrorBound d V δ k := by
  have hr := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
  have hden : 0 ≤ (gramCauchyAnnulusRadius d δ - 1) *
      gramCauchyAnnulusRadius d δ ^ (2 ^ k / 2) := by positivity
  have h1 : 0 < 2 / (δ / M) := by positivity
  have hratio : 2 / (δ / M) ≤ 2 / (δ / V) := by
    have hleft : 2 / (δ / M) = 2 * M / δ := by field_simp
    have hright : 2 / (δ / V) = 2 * V / δ := by field_simp
    rw [hleft, hright]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMV (by norm_num)) hδ.le
  unfold gramCauchyFFTErrorBound
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log h1 hratio) (le_refl (Real.pi / 2))) (by norm_num)) hden

private theorem strict_target_grid (d : ℕ) (M δ ε : ℝ) (hd : 0 < d) (hM2 : 2 ≤ M)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧
      gramCauchyFFTErrorBound d M δ k ≤ ε / (2 * M) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) / Real.sqrt δ *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / (δ * ε))) := by
  let V := M / ε
  have hM : 0 < M := by linarith
  have hV : 0 < V := by dsimp only [V]; positivity
  have hMV : M ≤ V := by
    apply (le_div_iff₀ hε).mpr
    exact mul_le_of_le_one_right hM.le hε1
  have hV2 : 2 ≤ V := hM2.trans hMV
  obtain ⟨k, hk, hfit, _hceil, he, hN⟩ := generic_closed_grid d V δ hd hV2 hδ hδ1
  have hmono := mass_error_mono d k M V δ hd hM hV hδ hδ1 hMV
  have htarget : δ / (128 * V * (d + 1 : ℕ)) ≤ ε / (2 * M) := by
    have hD : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
    have hden : 0 < 128 * V * (d + 1 : ℕ) := by positivity
    apply (div_le_div_iff₀ hden (by positivity : 0 < 2 * M)).mpr
    dsimp only [V]
    field_simp
    nlinarith only [hδ1, hD]
  refine ⟨k, hk, hfit, hmono.trans (he.trans htarget), ?_⟩
  apply hN.trans_eq
  unfold gramCauchyFFTSampleBound
  dsimp only [V]
  congr 3
  field_simp

/-- R85/G491: actual ratio coefficients with sqrt-margin sampling. -/
theorem strict_ratio_fft_coefficient_endpoint :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec p R ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ strictRatioFFTSampleBound d (generalFloorScale p) δ ε ∧
      (∀ l : Fin (d + 1),
        ‖(strictRatioFFTExecutionRun p k).coefficients (Fin.ofNat (2 ^ k) l.val) -
          strictRatioFFTFourier p R (l.val : ℤ)‖ ≤ ε) := by
  intro d p δ hd hδ hδ1 hP
  obtain ⟨R, hRdegree, hRre, hRim, hRclosed, hRcircle, hRexp, _hcoeff⟩ :=
    strict_gram_outer_certificate d p δ hd hδ hδ1 hP
  have hspec : strictRatioOuterSpec p R := ⟨hRdegree, hRre, hRim, hRclosed, hRcircle, hRexp⟩
  refine ⟨R, hspec, ?_⟩
  intro ε hε hε1
  let M := generalFloorScale p
  let e := ε * δ / 2048
  let τ := e / (2 * M)
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have he : 0 < e := by dsimp only [e]; positivity
  have he1 : e ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hε1 hδ.le
    dsimp only [e]
    linarith
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτhalf : τ ≤ 1 / 2 := by
    change e / (2 * M) ≤ 1 / 2
    apply (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr
    linarith
  obtain ⟨k, hk, hfit, herror, hN⟩ := strict_target_grid d M δ e hd hM2 hδ hδ1 he he1
  have hfit' : 2 * d < 2 ^ k := by omega
  have hbound : 3 * strictRatioFFTNormBound p δ * τ ≤ ε := by
    have heq : 3 * strictRatioFFTNormBound p δ * τ = ε * (3 / 128 : ℝ) := by
      unfold strictRatioFFTNormBound
      dsimp only [τ, e, M]
      field_simp [hδ.ne', show generalFloorScale p ≠ 0 from hM.ne']
      ring
    rw [heq]
    nlinarith
  refine ⟨k, hk, hfit', ?_, ?_⟩
  · have ha : (((d + 1 : ℕ) : ℝ) * M / (δ * e)) =
        2048 * ((d + 1 : ℕ) : ℝ) * M / (δ ^ 2 * ε) := by
      dsimp only [e]
      field_simp
    simpa only [strictRatioFFTSampleBound, ha] using hN
  · intro l
    exact (strict_ratio_fft_accuracy_certificate d k p δ τ R hd hδ hδ1 hP hspec
      hk hfit' hτ.le hτhalf herror l).trans hbound

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

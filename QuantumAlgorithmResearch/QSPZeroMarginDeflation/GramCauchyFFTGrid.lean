module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyFFT
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Explicit real dyadic sampling for the unchanged original-input producer.
Log-majorant, dyadic-cover and alias steps are separate default-limit proofs.
Existence here does not charge a finite parameter implementation. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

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
    (hd : 0 < d) (hM : 2 ≤ M) (hε : 0 < ε) (hε1 : ε < 1) :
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
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1.le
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


private theorem target_sample_bound (d : ℕ) (M ε : ℝ) (hM : 2 ≤ M) (hε : 0 < ε) (hε1 : ε < 1) :
    gramCauchyFFTSampleBound d M (ε / 2) ≤ gramCauchyFFTTargetSampleBound d M ε := by
  have hM0 : 0 < M := by linarith
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hNM : 2 ≤ ((d : ℝ) + 1) * M := by nlinarith [mul_nonneg hd0 hM0.le]
  have harglo : 1 ≤ 2 * ((d : ℝ) + 1) * M / ε := (le_div_iff₀ hε).mpr (by nlinarith)
  have hL : 0 ≤ 1 + Real.log (2 * ((d : ℝ) + 1) * M / ε) := by linarith [Real.log_nonneg harglo]
  have hroot : Real.sqrt ε ≤ 2 * Real.sqrt (ε / 2) := by
    have hh := Real.sqrt_le_sqrt (show ε ≤ 4 * (ε / 2) by linarith)
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hfour] at hh
    exact hh
  have hfull : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hhalf : 0 < Real.sqrt (ε / 2) := Real.sqrt_pos.mpr (by positivity)
  have hpref : 65536 * (d : ℝ) / Real.sqrt (ε / 2) ≤ 131072 * (d : ℝ) / Real.sqrt ε := by
    apply (div_le_div_iff₀ hhalf hfull).mpr
    have hh := mul_le_mul_of_nonneg_left hroot (by positivity : (0 : ℝ) ≤ 65536 * (d : ℝ))
    nlinarith only [hh]
  have harg : ((d : ℝ) + 1) * M / (ε / 2) = 2 * ((d : ℝ) + 1) * M / ε := by field_simp
  unfold gramCauchyFFTSampleBound gramCauchyFFTTargetSampleBound
  push_cast
  rw [harg]
  exact mul_le_mul_of_nonneg_right hpref hL

/-- R72/G422: complete frozen actual-program sampling contract. -/
theorem gram_cauchy_fft_dyadic_grid_certificate :
    ∀ (d : ℕ) (M η : ℝ), 0 < d → 2 ≤ M → 0 < η → η < 1 →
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

/-- R72/G423: complete frozen actual-program sampling contract. -/
theorem gram_cauchy_fft_floor_endpoint :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
  0 < d → 0 < η → η < 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ gramCauchyFFTSampleBound d (generalFloorScale p) η ∧
    (generalFloorOutput p η k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤ 2 * η ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z - 1‖ ≤ 2 * η) := by
  intro d p η hd hη hη1 hP
  let M := generalFloorScale p
  let τ := η / (128 * M * (d + 1 : ℕ))
  let Δ := 2 * (d + 1 : ℕ) * τ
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
  obtain ⟨k, hk, hfit, _hceil, hthreshold, hN⟩ :=
    gram_cauchy_fft_dyadic_grid_certificate d M η hd hM2 hη hη1
  have hfit' : 2 * d < 2 ^ k := by omega
  have hactual := gram_cauchy_fft_residual_certificate d k p η τ hd hη hη1.le hP
    hk hfit' hτ.le hτhalf hthreshold
  have hΔ : Δ = η / (64 * M) := by
    dsimp only [Δ, τ]
    field_simp
    ring
  have hΔ1 : Δ ≤ 1 := by
    rw [hΔ]
    apply (div_le_one (by positivity : 0 < 64 * M)).mpr
    linarith
  have hMΔ : M * Δ = η / 64 := by rw [hΔ]; field_simp
  have hbudget : M * Δ * (2 + Δ) + η ≤ 2 * η := by
    rw [hMΔ]
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hΔ1)]
  refine ⟨k, hk, hfit', hN, hactual.1, ?_⟩
  intro z hz
  exact ⟨((hactual.2 z hz).1).trans hbudget, ((hactual.2 z hz).2).trans hbudget⟩

/-- R72/G424: complete frozen actual-program sampling contract. -/
theorem gram_cauchy_fft_tolerance_endpoint :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ),
  0 < d → 0 < ε → ε < 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ gramCauchyFFTTargetSampleBound d (generalFloorScale p) ε ∧
    (generalFloorOutput p (ε / 2) k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p (ε / 2) k) z ≤ ε ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 2) k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 2) k) z - 1‖ ≤ ε) := by
  intro d p ε hd hε hε1 hP
  have hη : 0 < ε / 2 := by positivity
  have hη1 : ε / 2 < 1 := by linarith
  obtain ⟨k, hk, hfit, hN, hdegree, hactual⟩ :=
    gram_cauchy_fft_floor_endpoint d p (ε / 2) hd hη hη1 hP
  refine ⟨k, hk, hfit, hN.trans (target_sample_bound d (generalFloorScale p) ε
    (general_floor_scale_two_le p) hε hε1), hdegree, ?_⟩
  intro z hz
  have he : 2 * (ε / 2) = ε := by ring
  simpa only [he] using hactual z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

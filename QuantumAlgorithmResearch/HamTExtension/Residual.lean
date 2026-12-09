module

public import QuantumAlgorithmResearch.HamTExtension.Clock
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
-/

open scoped BigOperators
open Finset Complex

namespace HamTExtension

@[expose] public noncomputable section

/-- Physical positions on the period-two clock. -/
def clockPosition {N : ℕ} (j : ZMod N) : ℝ := 2 * j.val / N

/-- The distance to the moving center along the shorter arc of the period-two clock. -/
def clockDistance {N : ℕ} (s : ℝ) (j : ZMod N) : ℝ :=
  |toIcoMod (by norm_num : (0 : ℝ) < 2) (-1) (clockPosition j - s)|

/-- The exact phase used in the finite clock is the complex exponential of the spatial offset. -/
theorem clockPoint_eq_exp {N : ℕ} [NeZero N] (s : ℝ) (j : ZMod N) :
    clockPoint s j = Complex.exp (↑(Real.pi * (clockPosition j - s)) * I) := by
  rw [clockPoint, clockPhase, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [clockPosition, ofReal_div, ofReal_mul, ofReal_natCast,
    ofReal_ofNat]
  ring

/-- The short arc is bounded by the half chord of the same unit-circle pair. -/
private theorem clock_distance_sq_le {N : ℕ} [NeZero N] (s : ℝ) (j : ZMod N) :
    clockDistance s j ^ 2 ≤ (1 - (clockPoint s j).re) / 2 := by
  let p : ℝ := clockPosition j - s
  let hp : (0 : ℝ) < 2 := by norm_num
  let y : ℝ := toIcoMod hp (-1) p
  let k : ℤ := toIcoDiv hp (-1) p
  have hy := toIcoMod_mem_Ico hp (-1) p
  have hya : |y| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨hy.1, by linarith [hy.2]⟩
  have hk : y + (k : ℝ)*2 = p := by
    simp [y, k, toIcoMod_add_toIcoDiv_mul]
  have hexp : clockPoint s j = Complex.exp (↑(Real.pi * y) * I) := by
    rw [clockPoint_eq_exp]
    change Complex.exp (↑(Real.pi * p) * I) = _
    rw [← hk]
    have he : (↑(Real.pi * (y + (k : ℝ) * 2)) : ℂ) * I =
        ↑(Real.pi * y) * I + (k : ℂ) * (2 * ↑Real.pi * I) := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have ha : |Real.pi * y / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hya Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin ha
  have hsimp : 2 / Real.pi * |Real.pi * y / 2| = |y| := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    field_simp [Real.pi_ne_zero]
  rw [hsimp] at hsin
  have hre : (clockPoint s j).re = Real.cos (Real.pi * y) := by
    rw [hexp]
    simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  change |y| ^ 2 ≤ _
  rw [hre, show Real.pi * y = 2*(Real.pi*y/2) by ring, Real.cos_two_mul']
  nlinarith [sq_le_sq' (by linarith [abs_nonneg (Real.sin (Real.pi*y/2)), abs_nonneg y])
      hsin, sq_abs (Real.sin (Real.pi*y/2)), Real.sin_sq_add_cos_sq (Real.pi*y/2)]

/-- The moving clock has mean squared period-two distance at most (1/(2M)). -/
theorem clock_distance_mean {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N) (s : ℝ) :
    ∑ j : ZMod N, clockWeight M s j * clockDistance s j ^ 2 ≤ 1/(2*(M : ℝ)) := by
  rw [← clock_half_chord_mean hM hMN s]
  apply sum_le_sum
  intro j _
  have hw : 0 ≤ clockWeight M s j :=
    div_nonneg (Complex.normSq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (clock_distance_sq_le s j) hw

/-- The actual position amplitude before applying a sampled Hamiltonian. -/
def clockAmplitude {N : ℕ} [NeZero N] (M : ℕ) (s : ℝ) (j : ZMod N) : ℂ :=
  clockSum M s j / (Real.sqrt ((M : ℝ)*N) : ℂ)

/-- The squared amplitude is the probability weight used in the moment computation. -/
theorem clockAmplitude_sq {M N : ℕ} [NeZero N] (hM : 0 < M) (s : ℝ) (j : ZMod N) :
    ‖clockAmplitude M s j‖ ^ 2 = clockWeight M s j := by
  rw [clockAmplitude, clockWeight, norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    Complex.normSq_eq_norm_sq]

/-- The square sum of pointwise weighted residuals bounds their direct-sum norm. -/
private theorem weighted_clock_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M N : ℕ} [NeZero N] (hM : 0 < M) (s : ℝ)
    (v : ZMod N → E) (b : ZMod N → ℝ)
    (hb : ∀ j, ‖v j‖ ≤ b j) :
    ‖(WithLp.toLp 2 (fun j => clockAmplitude M s j • v j) : PiLp 2 (fun _ : ZMod N => E))‖ ≤
      √(∑ j : ZMod N, clockWeight M s j * (b j)^2) := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro j _
  change ‖clockAmplitude M s j • v j‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, clockAmplitude_sq hM]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Complex.normSq_nonneg _) (by positivity))
  exact pow_le_pow_left₀ (norm_nonneg _) (hb j) 2

/-- Direct-sum position-space residual, with sampling and localization controlled separately. -/
theorem clock_orbit_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N) (s : ℝ)
    (err loc : ZMod N → E) {α δ Λ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ)
    (herr : ∀ j, ‖err j‖ ≤ α*δ) (hloc : ∀ j, ‖loc j‖ ≤ α*Λ*clockDistance s j) :
    ‖(WithLp.toLp 2 (fun j => clockAmplitude M s j • (err j + loc j)) :
      PiLp 2 (fun _ : ZMod N => E))‖ ≤ α * (δ + Λ / √(2*(M : ℝ))) := by
  let v (x : ZMod N → E) : PiLp 2 (fun _ : ZMod N => E) :=
    WithLp.toLp 2 (fun j => clockAmplitude M s j • x j)
  have he := weighted_clock_norm hM s err (fun _ => α*δ) herr
  simp only [← Finset.sum_mul, clock_weight_sum hM hMN s, one_mul,
    Real.sqrt_sq (mul_nonneg hα hδ)] at he
  have hl := weighted_clock_norm hM s loc (fun j => α*Λ*clockDistance s j) hloc
  have hl' : ‖v loc‖ ≤ α*Λ / √(2*(M : ℝ)) := by
    have hh : (∑ j : ZMod N, clockWeight M s j * (α*Λ*clockDistance s j)^2) =
        (α*Λ)^2 * ∑ j : ZMod N, clockWeight M s j * (clockDistance s j)^2 := by
      simp only [mul_sum, mul_pow]
      apply sum_congr rfl
      intro j _
      ring
    have hpos : 0 ≤ α*Λ := mul_nonneg hα hΛ
    calc
      _ ≤ √((α*Λ)^2 * ∑ j : ZMod N, clockWeight M s j * (clockDistance s j)^2) := by
        rw [← hh]
        exact hl
      _ ≤ √((α*Λ)^2 * (1/(2*(M : ℝ)))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (clock_distance_mean hM hMN s) (sq_nonneg _))
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos, Real.sqrt_div (by norm_num),
          Real.sqrt_one]; ring
  have hv : (WithLp.toLp 2 (fun j => clockAmplitude M s j • (err j + loc j)) :
      PiLp 2 (fun _ : ZMod N => E)) = v err + v loc := by
    ext j
    exact smul_add _ _ _
  rw [hv]
  calc
    _ ≤ ‖v err‖ + ‖v loc‖ := norm_add_le ..
    _ ≤ α*δ + α*Λ / √(2*(M : ℝ)) := add_le_add he hl'
    _ = _ := by ring

/-- A period-two Lipschitz potential obeys the short-arc estimate at each clock position. -/
private theorem periodic_short_arc {F : Type*} [NormedAddCommGroup F]
    {N : ℕ} (K : ℝ → F) (hper : Function.Periodic K 2) (L s : ℝ)
    (hlip : ∀ x y, ‖K x - K y‖ ≤ L * |x-y|) (j : ZMod N) :
    ‖K (clockPosition j) - K s‖ ≤ L * clockDistance s j := by
  let hp : (0 : ℝ) < 2 := by norm_num
  let y := toIcoMod hp (-1) (clockPosition j - s)
  let k := toIcoDiv hp (-1) (clockPosition j - s)
  have he : s + y + (k : ℝ)*2 = clockPosition j := by
    have h := toIcoMod_add_toIcoDiv_mul hp (-1) (clockPosition j - s)
    change y + (k : ℝ)*2 = clockPosition j - s at h
    linarith
  have hp' : K (s+y+(k : ℝ)*2) = K (s+y) := by
    simpa only [zsmul_eq_mul] using (hper.zsmul k) (s+y)
  rw [← he, hp']
  change _ ≤ L * |y|
  simpa only [add_sub_cancel_left] using hlip (s+y) s

/-- Acting with the sampled block diagonal on the moving clock gives the S198 vector residual. -/
theorem clock_potential_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N)
    (K : ℝ → E →L[ℂ] E) (sample : ZMod N → E →L[ℂ] E) (s : ℝ) (ψ : E)
    {α δ Λ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ) (hψ : ‖ψ‖ ≤ 1)
    (hper : Function.Periodic K 2) (hlip : ∀ x y, ‖K x - K y‖ ≤ α*Λ*|x-y|)
    (hsample : ∀ j, ‖sample j - K (clockPosition j)‖ ≤ α*δ) :
    ‖(WithLp.toLp 2 (fun j => clockAmplitude M s j • (sample j ψ - K s ψ)) :
      PiLp 2 (fun _ : ZMod N => E))‖ ≤ α * (δ + Λ / √(2*(M : ℝ))) := by
  have h := clock_orbit_residual hM hMN s
    (fun j => (sample j - K (clockPosition j)) ψ)
    (fun j => (K (clockPosition j) - K s) ψ) hα hδ hΛ
    (fun j => ((sample j - K (clockPosition j)).unit_le_opNorm ψ hψ).trans (hsample j))
    (fun j => ((K (clockPosition j) - K s).unit_le_opNorm ψ hψ).trans
      (periodic_short_arc K hper (α*Λ) s hlip j))
  simpa only [sub_apply, sub_add_sub_cancel] using h

/-- Integrating the transported residual over time gives the clean-orbit error budget.
The derivative hypothesis is the variation-of-constants identity for the transported orbit. -/
theorem integrated_orbit_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ℕ} {T α δ Λ : ℝ} (hT : 0 ≤ T)
    (z r : ℝ → E)
    (hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt z (r t) t)
    (hi : IntervalIntegrable r MeasureTheory.volume 0 T)
    (hr : ∀ t ∈ Set.uIoc 0 T, ‖r t‖ ≤ α * (δ + Λ/√(2*(M : ℝ)))) :
    ‖z T - z 0‖ ≤ (α*T) * (δ + Λ/√(2*(M : ℝ))) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  calc
    _ ≤ (α * (δ + Λ/√(2*(M : ℝ)))) * |T-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hr
    _ = _ := by rw [sub_zero, abs_of_nonneg hT]; ring

end

end HamTExtension

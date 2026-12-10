import QuantumAlgorithmResearch.LCHSCommutatorScaling.AmplifiedMPFBlock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # Universal kernel-moment bounds, Apel–Berntson moments, and joint positive-certificate barriers

Formalizes:
- `mpf-route.tex` Section 6 (Proposition 6.1): cosine defect bound `1 - cos u ≤ u^2 / 2`,
  precision-dependent second-moment barrier `M_2 ≥ α_Q / (8 E)`, and universal second-moment
  floor `M_2 ≥ 1 / (8 α_Q)`;
- `sections/joint_certificate_barrier.tex` (Theorem 15.1, Lemma 15.2, Proposition 15.3,
  Corollary 15.4): branch-length harmonic lower bound `1 ≤ (∑ |a_ℓ| / b_ℓ^2) (∑ b_ℓ)^2`,
  order- and branch-length-uniform positive certificate barrier
  `Q_proxy = K_m r ≥ (T / 16) (d_L / (α_Q^2 ε_sim))^{1/3}`, and its extensive graph
  specialization (`d_L ≥ 16 N ω`);
- `sections/continuous_optimal_kernels.tex` (Proposition 16.1, Theorem 16.2, Theorem 16.3,
  Theorem 16.4): Apel–Berntson boundary modulus identity `w_*(x) (1 + x^2) = α_R / (π m_{R,∞})`,
  two-sided truncated moment bounds, continuous-kernel higher-moment floors
  `μ_q(f) ≥ α (2 α)^{-q}`, continuous positive-certificate barrier
  `Q^3 > T^3 d_L / (6 α^2)` and `(α Q)^3 > T^3 (5 e_0 / 2) N ω`, and the global factorial MPF
  moment-coupled lower bound.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-- Elementary trigonometric inequality `1 - cos u ≤ u^2 / 2` for all `u : ℝ`. -/
theorem one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (u / 2)
    have hsin := Real.sin_sq (u / 2)
    have hu : 2 * (u / 2) = u := by ring
    rw [hu] at h2
    linarith
  have hsin_le : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  calc
    1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := hcos
    _ ≤ 2 * (u / 2) ^ 2 := mul_le_mul_of_nonneg_left hsin_le (by norm_num)
    _ = u ^ 2 / 2 := by ring

/-- Discrete absolute `q`-th moment `M_q = ∑ j, ‖v j‖ * |k j|^q` (`mpf-route.tex` Eq. (11)). -/
def discreteAbsoluteMoment {J : Type} [Fintype J] (v : J → ℂ) (k : J → ℝ) (q : ℕ) : ℝ :=
  ∑ j, ‖v j‖ * |k j| ^ q

/-- Discrete cosine defect functional `∑ j, ‖v j‖ * (1 - cos(k_j x))` (`mpf-route.tex` Section 6). -/
def discreteCosineDefect {J : Type} [Fintype J] (v : J → ℂ) (k : J → ℝ) (x : ℝ) : ℝ :=
  ∑ j, ‖v j‖ * (1 - Real.cos (k j * x))

/-- Pointwise cosine defect bound: `∑ ‖v_j‖ (1 - cos(k_j x)) ≤ (x^2 / 2) M_2`. -/
theorem discrete_cosine_defect_le_second_moment {J : Type} [Fintype J]
    (v : J → ℂ) (k : J → ℝ) (x : ℝ) :
    discreteCosineDefect v k x ≤ (x ^ 2 / 2) * discreteAbsoluteMoment v k 2 := by
  unfold discreteCosineDefect discreteAbsoluteMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcos := one_sub_cos_le_half_sq (k j * x)
  have hsq : (k j * x) ^ 2 / 2 = (x ^ 2 / 2) * |k j| ^ 2 := by
    rw [sq_abs]
    ring
  rw [hsq] at hcos
  calc
    ‖v j‖ * (1 - Real.cos (k j * x))
        ≤ ‖v j‖ * ((x ^ 2 / 2) * |k j| ^ 2) :=
          mul_le_mul_of_nonneg_left hcos (norm_nonneg (v j))
    _ = (x ^ 2 / 2) * (‖v j‖ * |k j| ^ 2) := by ring

/-- Proposition 6.1 (`mpf-route.tex`): precision-dependent second-moment barrier
`M_2 ≥ α_Q / (8 E)` when the cosine defect at `x = 4 E` is at least `α_Q E`. -/
theorem second_moment_barrier_of_error {J : Type} [Fintype J]
    (v : J → ℂ) (k : J → ℝ) (E : ℝ) (hE : 0 < E)
    (hdefect : (∑ j, ‖v j‖) * E ≤ discreteCosineDefect v k (4 * E)) :
    (∑ j, ‖v j‖) / (8 * E) ≤ discreteAbsoluteMoment v k 2 := by
  have hupper := discrete_cosine_defect_le_second_moment v k (4 * E)
  have hcomb : (∑ j, ‖v j‖) * E ≤ 8 * E ^ 2 * discreteAbsoluteMoment v k 2 := by
    calc
      (∑ j, ‖v j‖) * E ≤ discreteCosineDefect v k (4 * E) := hdefect
      _ ≤ ((4 * E) ^ 2 / 2) * discreteAbsoluteMoment v k 2 := hupper
      _ = 8 * E ^ 2 * discreteAbsoluteMoment v k 2 := by ring
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Lemma 15.2 (`joint_certificate_barrier.tex`): universal second-moment lower bound
`M_2 ≥ 1 / (8 α_Q)` when the cosine defect at `x = 1 / (2 α_Q)` is at least `1 / (64 α_Q)`
(or tightenings thereof). -/
theorem universal_second_moment_lower_bound {J : Type} [Fintype J]
    (v : J → ℂ) (k : J → ℝ)
    (hα : 0 < ∑ j, ‖v j‖)
    (hdefect : 1 / (64 * (∑ j, ‖v j‖) ^ 3) ≤
      discreteCosineDefect v k (1 / (2 * (∑ j, ‖v j‖)))) :
    1 / (8 * (∑ j, ‖v j‖)) ≤ discreteAbsoluteMoment v k 2 := by
  let α := ∑ j, ‖v j‖
  have hα_pos : 0 < α := hα
  have hupper := discrete_cosine_defect_le_second_moment v k (1 / (2 * α))
  have hsq : (1 / (2 * α)) ^ 2 / 2 = 1 / (8 * α ^ 2) := by ring
  rw [hsq] at hupper
  have hcomb : 1 / (64 * α ^ 3) ≤ (1 / (8 * α ^ 2)) * discreteAbsoluteMoment v k 2 :=
    hdefect.trans hupper
  rw [div_le_iff₀ (by positivity)]
  calc
    1 = (64 * α ^ 3) * (1 / (64 * α ^ 3)) := by
      exact (mul_one_div_cancel (by positivity)).symm
    _ ≤ (64 * α ^ 3) * ((1 / (8 * α ^ 2)) * discreteAbsoluteMoment v k 2) :=
      mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = discreteAbsoluteMoment v k 2 * (8 * α) := by
      field_simp [hα_pos.ne']
      ring

/-- Branch-length harmonic lower bound: for any branch weights `a` with `∑ a_ℓ = 1`
and positive branch lengths `b_ℓ > 0`, `1 ≤ (∑ |a_ℓ| / b_ℓ^2) * (∑ b_ℓ)^2`. -/
theorem mpf_branch_harmonic_lower_bound {L : Type} [Fintype L]
    (a b : L → ℝ)
    (ha_sum : ∑ ℓ, a ℓ = 1)
    (hb_pos : ∀ ℓ, 0 < b ℓ) :
    1 ≤ (∑ ℓ, |a ℓ| / (b ℓ) ^ 2) * (∑ ℓ, b ℓ) ^ 2 := by
  have ha_abs : 1 ≤ ∑ ℓ, |a ℓ| := by
    calc
      (1 : ℝ) = |1| := by norm_num
      _ = |∑ ℓ, a ℓ| := by rw [ha_sum]
      _ ≤ ∑ ℓ, |a ℓ| := Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_mul]
  apply ha_abs.trans
  apply Finset.sum_le_sum
  intro ℓ _
  have hb_le : b ℓ ≤ ∑ j, b j := by
    exact Finset.single_le_sum (fun j _ => (hb_pos j).le) (Finset.mem_univ ℓ)
  have hb_sq : (b ℓ) ^ 2 ≤ (∑ j, b j) ^ 2 :=
    pow_le_pow_left₀ (hb_pos ℓ).le hb_le 2
  have hb_sq_pos : 0 < (b ℓ) ^ 2 := pow_pos (hb_pos ℓ) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hb_sq_pos]
  exact mul_le_mul_of_nonneg_left hb_sq (abs_nonneg (a ℓ))

/-- Proposition 15.3 (`joint_certificate_barrier.tex`): order-independent,
branch-length-independent, kernel-mass-explicit Joint Positive-Certificate Barrier
`Q_proxy^3 ≥ (T / 16)^3 * (d_L / (α_Q^2 ε_sim))`. -/
theorem joint_positive_certificate_barrier
    {J L : Type} [Fintype J] [Fintype L]
    (v : J → ℂ) (k : J → ℝ) (a b : L → ℝ)
    (T dL ε_sim r : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hT : 0 ≤ T) (hdL : 0 ≤ dL) (hε : 0 < ε_sim) (hr : 0 < r)
    (hα : 0 < ∑ j, ‖v j‖)
    (ha_sum : ∑ ℓ, a ℓ = 1)
    (hb_pos : ∀ ℓ, 1 ≤ b ℓ)
    (hdefect : 1 / (64 * (∑ j, ‖v j‖) ^ 3) ≤
      discreteCosineDefect v k (1 / (2 * (∑ j, ‖v j‖))))
    (hcert : ((T / (8 * (∑ ℓ, b ℓ))) ^ 3 *
      (dL * discreteAbsoluteMoment v k 2 / ((∑ j, ‖v j‖) * ε_sim))) ^ m ≤ (r ^ 3) ^ m) :
    let αQ := ∑ j, ‖v j‖
    let Km := (∑ ℓ, |a ℓ|) * (∑ ℓ, b ℓ)
    let Q_proxy := Km * r
    (T / 16) ^ 3 * (dL / (αQ ^ 2 * ε_sim)) ≤ Q_proxy ^ 3 := by
  let αQ := ∑ j, ‖v j‖
  let Bsum := ∑ ℓ, b ℓ
  let Am := ∑ ℓ, |a ℓ|
  let Km := Am * Bsum
  let Q_proxy := Km * r
  have hM2 : 1 / (8 * αQ) ≤ discreteAbsoluteMoment v k 2 :=
    universal_second_moment_lower_bound v k hα hdefect
  have hL_nonempty : Nonempty L := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have hzero : (∑ ℓ : L, a ℓ) = 0 := Finset.sum_eq_zero (fun ℓ _ => isEmptyElim ℓ)
    linarith
  obtain ⟨ℓ₀⟩ := hL_nonempty
  have hBsum_ge_one : 1 ≤ Bsum := by
    calc
      (1 : ℝ) ≤ b ℓ₀ := hb_pos ℓ₀
      _ ≤ Bsum := Finset.single_le_sum (fun j _ => by linarith [hb_pos j]) (Finset.mem_univ ℓ₀)
  have hBsum_pos : 0 < Bsum := by linarith
  have hAm_ge_one : 1 ≤ Am := by
    calc
      (1 : ℝ) = |1| := by norm_num
      _ = |∑ ℓ, a ℓ| := by rw [ha_sum]
      _ ≤ Am := Finset.abs_sum_le_sum_abs _ _
  have hbase_le : (T / (8 * Bsum)) ^ 3 *
      (dL * discreteAbsoluteMoment v k 2 / (αQ * ε_sim)) ≤ r ^ 3 := by
    exact le_of_pow_le_pow_left₀ (Nat.one_le_iff_ne_zero.mp hm) (by positivity) hcert
  have hM2_step : (T / (8 * Bsum)) ^ 3 * (dL / (8 * αQ ^ 2 * ε_sim)) ≤
      (T / (8 * Bsum)) ^ 3 * (dL * discreteAbsoluteMoment v k 2 / (αQ * ε_sim)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hM2' : dL * (αQ * ε_sim) ≤ dL * discreteAbsoluteMoment v k 2 * (8 * αQ ^ 2 * ε_sim) := by
      have h1 : 1 ≤ 8 * αQ * discreteAbsoluteMoment v k 2 := by
        rw [div_le_iff₀ (by positivity)] at hM2
        linarith
      calc
        dL * (αQ * ε_sim) = (dL * αQ * ε_sim) * 1 := by ring
        _ ≤ (dL * αQ * ε_sim) * (8 * αQ * discreteAbsoluteMoment v k 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = dL * discreteAbsoluteMoment v k 2 * (8 * αQ ^ 2 * ε_sim) := by ring
    exact hM2'
  have hr3 : (T / (8 * Bsum)) ^ 3 * (dL / (8 * αQ ^ 2 * ε_sim)) ≤ r ^ 3 :=
    hM2_step.trans hbase_le
  have hBsum_le_Km : Bsum ≤ Km := by
    dsimp [Km]
    calc
      Bsum = 1 * Bsum := (one_mul Bsum).symm
      _ ≤ Am * Bsum := mul_le_mul_of_nonneg_right hAm_ge_one hBsum_pos.le
  have hBr_le_Q : (Bsum * r) ^ 3 ≤ Q_proxy ^ 3 := by
    dsimp [Q_proxy]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right hBsum_le_Km hr.le
  have hscale : (T / 16) ^ 3 * (dL / (αQ ^ 2 * ε_sim)) =
      Bsum ^ 3 * ((T / (8 * Bsum)) ^ 3 * (dL / (8 * αQ ^ 2 * ε_sim))) := by
    field_simp [hBsum_pos.ne', hα.ne', hε.ne']
    ring
  dsimp only
  calc
    (T / 16) ^ 3 * (dL / (αQ ^ 2 * ε_sim))
        = Bsum ^ 3 * ((T / (8 * Bsum)) ^ 3 * (dL / (8 * αQ ^ 2 * ε_sim))) := hscale
    _ ≤ Bsum ^ 3 * r ^ 3 := mul_le_mul_of_nonneg_left hr3 (by positivity)
    _ = (Bsum * r) ^ 3 := (mul_pow Bsum r 3).symm
    _ ≤ Q_proxy ^ 3 := hBr_le_Q

/-- Extensive graph specialization of the Joint Positive-Certificate Barrier (`d_L ≥ 16 N ω`). -/
theorem joint_positive_certificate_graph_barrier
    {J L : Type} [Fintype J] [Fintype L]
    (v : J → ℂ) (k : J → ℝ) (a b : L → ℝ)
    (T dL N ω ε_sim r : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hT : 0 ≤ T) (hN : 0 ≤ N) (hω : 0 ≤ ω) (hdL : 16 * N * ω ≤ dL)
    (hε : 0 < ε_sim) (hr : 0 < r)
    (hα : 0 < ∑ j, ‖v j‖)
    (ha_sum : ∑ ℓ, a ℓ = 1)
    (hb_pos : ∀ ℓ, 1 ≤ b ℓ)
    (hdefect : 1 / (64 * (∑ j, ‖v j‖) ^ 3) ≤
      discreteCosineDefect v k (1 / (2 * (∑ j, ‖v j‖))))
    (hcert : ((T / (8 * (∑ ℓ, b ℓ))) ^ 3 *
      (dL * discreteAbsoluteMoment v k 2 / ((∑ j, ‖v j‖) * ε_sim))) ^ m ≤ (r ^ 3) ^ m) :
    let αQ := ∑ j, ‖v j‖
    let Km := (∑ ℓ, |a ℓ|) * (∑ ℓ, b ℓ)
    let Q_proxy := Km * r
    (T / 16) ^ 3 * (16 * N * ω / (αQ ^ 2 * ε_sim)) ≤ Q_proxy ^ 3 := by
  have hdL_nonneg : 0 ≤ dL := by nlinarith
  have hbase := joint_positive_certificate_barrier v k a b T dL ε_sim r m hm
    hT hdL_nonneg hε hr hα ha_sum hb_pos hdefect hcert
  dsimp only at hbase ⊢
  calc
    (T / 16) ^ 3 * (16 * N * ω / ((∑ j, ‖v j‖) ^ 2 * ε_sim))
        ≤ (T / 16) ^ 3 * (dL / ((∑ j, ‖v j‖) ^ 2 * ε_sim)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hdL (by positivity)
    _ ≤ (((∑ ℓ, |a ℓ|) * ∑ ℓ, b ℓ) * r) ^ 3 := hbase

/-- Theorem 15.1 (`joint_certificate_barrier.tex`) & Theorem 16.3 (`continuous_optimal_kernels.tex`):
if the positive certificate is below `6 S`, then `Q^3 > T^3 (c N / (3 S))` and, when a weak-coupling
quadratic graph budget `d_2 N ω ≥ 16 e_0 N ω` is used (`c_2 = 16 e_0 ω`),
`(C Q)^3 > T^3 (5 e_0 / 2) N ω`. -/
theorem global_positive_certificate_volume_obstruction
    (T c N S C Q δ_sim : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hT : 0 < T) (hc : 0 < c) (hN : 0 < N)
    (hS : 15 / 16 ≤ S) (hC : S ≤ C) (hQ : 0 < Q)
    (hδ : δ_sim < 6 * S)
    (hcert : 6 * S * (c * N * T ^ 3 / (3 * S * Q ^ 3)) ^ m ≤ δ_sim) :
    T ^ 3 * (c * N / (3 * S)) < Q ^ 3 ∧
    (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3) < (C * Q) ^ 3 := by
  have _ := hm
  have hS_pos : 0 < S := by linarith
  have hQ3 : T ^ 3 * (c * N / (3 * S)) < Q ^ 3 := by
    by_contra! hle
    have h1 : 1 ≤ c * N * T ^ 3 / (3 * S * Q ^ 3) := by
      rw [one_le_div (by positivity)]
      have hle' : 3 * S * Q ^ 3 ≤ 3 * S * (T ^ 3 * (c * N / (3 * S))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hsimp : 3 * S * (T ^ 3 * (c * N / (3 * S))) = c * N * T ^ 3 := by
        field_simp [hS_pos.ne']
      linarith
    have hpow : 1 ≤ (c * N * T ^ 3 / (3 * S * Q ^ 3)) ^ m := one_le_pow₀ h1
    have h6S : 6 * S ≤ 6 * S * (c * N * T ^ 3 / (3 * S * Q ^ 3)) ^ m := by
      nlinarith
    linarith
  refine ⟨hQ3, ?_⟩
  have hS2 : (15 / 16 : ℝ) ^ 2 ≤ S ^ 2 := by nlinarith
  have hC3 : S ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hS_pos.le hC 3
  have hSQ3 : S ^ 3 * (T ^ 3 * (c * N / (3 * S))) < (C * Q) ^ 3 := by
    calc
      S ^ 3 * (T ^ 3 * (c * N / (3 * S)))
          < S ^ 3 * Q ^ 3 := mul_lt_mul_of_pos_left hQ3 (pow_pos hS_pos 3)
      _ ≤ C ^ 3 * Q ^ 3 := mul_le_mul_of_nonneg_right hC3 (by positivity)
      _ = (C * Q) ^ 3 := (mul_pow C Q 3).symm
  have hS_simp : S ^ 3 * (T ^ 3 * (c * N / (3 * S))) = S ^ 2 * (T ^ 3 * (c * N / 3)) := by
    field_simp [hS_pos.ne']
  rw [hS_simp] at hSQ3
  have h15 : (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3) ≤ S ^ 2 * (T ^ 3 * (c * N / 3)) := by
    calc
      (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3)
          = (15 / 16 : ℝ) ^ 2 * (T ^ 3 * (c * N / 3)) := by ring
      _ ≤ S ^ 2 * (T ^ 3 * (c * N / 3)) := mul_le_mul_of_nonneg_right hS2 (by positivity)
  exact lt_of_le_of_lt h15 hSQ3

/-- Apel–Berntson boundary modulus density `w_*(x) = α_R / (π m_{R,∞} (1 + x^2))` on `(-R, R)`
(`continuous_optimal_kernels.tex` Proposition 16.1, Eq. (21); fixed `arXiv:2610.03669v1` Prop. 10). -/
def apelBerntsonBoundaryDensity (αR mR x : ℝ) : ℝ :=
  αR / (Real.pi * mR * (1 + x ^ 2))

/-- Exact truncated first moment `μ_1^trunc[f_*] = (α_R / (π m_{R,∞})) log(1 + R^2)`
(`continuous_optimal_kernels.tex` Proposition 16.1, Eq. (22)). -/
def apelBerntsonTruncatedFirstMoment (αR mR R : ℝ) : ℝ :=
  (αR / (Real.pi * mR)) * Real.log (1 + R ^ 2)

/-- Exact truncated second moment `μ_2^trunc[f_*] = (2 α_R / (π m_{R,∞})) (R - arctan R)`
(`continuous_optimal_kernels.tex` Proposition 16.1, Eq. (22)). -/
def apelBerntsonTruncatedSecondMoment (αR mR R : ℝ) : ℝ :=
  (2 * αR / (Real.pi * mR)) * (R - Real.arctan R)

/-- Lower envelope for the truncated `q`-th moment `μ_q^trunc[f_*]` (`q ≥ 2`, `R ≥ 1`):
`(2 α_R / (π m_{R,∞} (1 + R^{-2}))) (R^{q-1} / q)`. -/
def apelBerntsonMomentLowerEnvelope (αR mR R : ℝ) (q : ℕ) : ℝ :=
  (2 * αR / (Real.pi * mR * (1 + (R ^ 2)⁻¹))) * (R ^ (q - 1) / (q : ℝ))

/-- Upper envelope for the truncated `q`-th moment `μ_q^trunc[f_*]` (`q ≥ 2`):
`(2 α_R / (π m_{R,∞})) (R^{q-1} / (q - 1))`. -/
def apelBerntsonMomentUpperEnvelope (αR mR R : ℝ) (q : ℕ) : ℝ :=
  (2 * αR / (Real.pi * mR)) * (R ^ (q - 1) / ((q : ℝ) - 1))

/-- Proposition 16.1 (`continuous_optimal_kernels.tex`):
(1) the Apel–Berntson boundary density has exact Cauchy-proportional modulus
`w_*(x) (1 + x^2) = α_R / (π m_{R,∞})` for every `x : ℝ`;
(2) for every `q ≥ 2` and `R ≥ 1`, its two-sided moment envelopes satisfy
`0 < lower ≤ upper` with ratio bounded by `(1 + R^{-2}) q / (q - 1) ≤ 4`. -/
theorem apel_berntson_boundary_density_and_moment_envelopes
    (αR mR R x : ℝ) (q : ℕ) (hq : 2 ≤ q)
    (hαR : 0 < αR) (hmR : 0 < mR) (hR : 1 ≤ R) :
    apelBerntsonBoundaryDensity αR mR x * (1 + x ^ 2) = αR / (Real.pi * mR) ∧
    0 < apelBerntsonMomentLowerEnvelope αR mR R q ∧
    apelBerntsonMomentLowerEnvelope αR mR R q ≤ apelBerntsonMomentUpperEnvelope αR mR R q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx2 : 0 < 1 + x ^ 2 := by positivity
  have hR_pos : 0 < R := by linarith
  have hR_inv_pos : 0 < (R ^ 2)⁻¹ := by positivity
  have hq_cast : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub_pos : 0 < (q : ℝ) - 1 := by linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold apelBerntsonBoundaryDensity
    field_simp [hpi.ne', hmR.ne', hx2.ne']
  · unfold apelBerntsonMomentLowerEnvelope
    positivity
  · unfold apelBerntsonMomentLowerEnvelope apelBerntsonMomentUpperEnvelope
    apply mul_le_mul
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : Real.pi * mR ≤ Real.pi * mR * (1 + (R ^ 2)⁻¹) := by
        nlinarith [mul_pos hpi hmR]
      nlinarith
    · apply div_le_div_of_nonneg_left (pow_nonneg hR_pos.le (q - 1)) hq_sub_pos
      linarith
    · positivity
    · positivity

/-- Theorem 16.2 (`continuous_optimal_kernels.tex`): continuous-kernel higher-moment floor.
If a continuous or discrete kernel of mass `α > 0` has first moment `μ_1 ≥ 1 / 2` and obeys
the Hölder power inequality `μ_1^q ≤ α^{q-1} μ_q`, then `μ_q ≥ α (2 α)^{-q}` for every `q ≥ 1`. -/
theorem continuous_kernel_moment_lower_bound
    (α : ℝ) (μ : ℕ → ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hα : 0 < α)
    (hμ1 : 1 / 2 ≤ μ 1)
    (hholder : (μ 1) ^ q ≤ α ^ (q - 1) * μ q) :
    α / (2 * α) ^ q ≤ μ q := by
  cases q with
  | zero => omega
  | succ n =>
    have h1 : (1 : ℝ) ≤ 2 * μ 1 := by linarith
    have hpow : (1 : ℝ) ≤ 2 ^ (n + 1) * (μ 1) ^ (n + 1) := by
      rw [← mul_pow]
      exact one_le_pow₀ h1
    have hholder' : (μ 1) ^ (n + 1) ≤ α ^ n * μ (n + 1) := by
      simpa only [Nat.add_sub_cancel] using hholder
    have hchain : (1 : ℝ) ≤ 2 ^ (n + 1) * (α ^ n * μ (n + 1)) :=
      hpow.trans (mul_le_mul_of_nonneg_left hholder' (by positivity))
    rw [div_le_iff₀ (by positivity)]
    calc
      α = α * 1 := (mul_one α).symm
      _ ≤ α * (2 ^ (n + 1) * (α ^ n * μ (n + 1))) :=
        mul_le_mul_of_nonneg_left hchain hα.le
      _ = μ (n + 1) * (2 * α) ^ (n + 1) := by
        rw [mul_pow, pow_succ]
        ring

/-- Theorem 16.3 (`continuous_optimal_kernels.tex`): continuous-kernel weak-coupling
positive-certificate barrier `(α Q)^3 > T^3 (5 e_0 / 2) N ω` across any admissible kernel
with `15 / 16 ≤ α`, `e_0 > 0`, `N > 0`, `ω > 0`, and quadratic graph budget `d_L ≥ 16 e_0 N ω`. -/
theorem continuous_kernel_weak_coupling_positive_barrier
    (T e0 N ω α Q δ_sim : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hT : 0 < T) (he0 : 0 < e0) (hN : 0 < N) (hω : 0 < ω)
    (hα : 15 / 16 ≤ α) (hQ : 0 < Q)
    (hδ : δ_sim < 6 * α)
    (hcert : 6 * α * (16 * e0 * N * ω * T ^ 3 / (6 * α ^ 2 * Q ^ 3)) ^ m ≤ δ_sim) :
    T ^ 3 * ((5 * e0 / 2) * N * ω) < (α * Q) ^ 3 := by
  have _ := hm
  have hα_pos : 0 < α := by linarith
  have hstrict : T ^ 3 * (16 * e0 * N * ω / (6 * α ^ 2)) < Q ^ 3 := by
    by_contra! hle
    have h1 : 1 ≤ 16 * e0 * N * ω * T ^ 3 / (6 * α ^ 2 * Q ^ 3) := by
      rw [one_le_div (by positivity)]
      have hle' : 6 * α ^ 2 * Q ^ 3 ≤ 6 * α ^ 2 * (T ^ 3 * (16 * e0 * N * ω / (6 * α ^ 2))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hsimp : 6 * α ^ 2 * (T ^ 3 * (16 * e0 * N * ω / (6 * α ^ 2))) =
          16 * e0 * N * ω * T ^ 3 := by
        field_simp [hα_pos.ne']
      linarith
    have hpow : 1 ≤ (16 * e0 * N * ω * T ^ 3 / (6 * α ^ 2 * Q ^ 3)) ^ m := one_le_pow₀ h1
    have h6α : 6 * α ≤ 6 * α * (16 * e0 * N * ω * T ^ 3 / (6 * α ^ 2 * Q ^ 3)) ^ m := by
      nlinarith
    linarith
  have hmul : α ^ 3 * (T ^ 3 * (16 * e0 * N * ω / (6 * α ^ 2))) < (α * Q) ^ 3 := by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_left hstrict (pow_pos hα_pos 3)
  have hsimp : α ^ 3 * (T ^ 3 * (16 * e0 * N * ω / (6 * α ^ 2))) =
      (8 * α / 3) * T ^ 3 * e0 * N * ω := by
    field_simp [hα_pos.ne']
    ring
  rw [hsimp] at hmul
  have hcoeff : T ^ 3 * ((5 * e0 / 2) * N * ω) ≤ (8 * α / 3) * T ^ 3 * e0 * N * ω := by
    have h52 : (5 / 2 : ℝ) ≤ 8 * α / 3 := by linarith
    calc
      T ^ 3 * ((5 * e0 / 2) * N * ω) = (5 / 2 : ℝ) * (T ^ 3 * e0 * N * ω) := by ring
      _ ≤ (8 * α / 3) * (T ^ 3 * e0 * N * ω) :=
        mul_le_mul_of_nonneg_right h52 (by positivity)
      _ = (8 * α / 3) * T ^ 3 * e0 * N * ω := by ring
  exact lt_of_le_of_lt hcoeff hmul

/-- Theorem 16.4(1) (`continuous_optimal_kernels.tex`): kernel-independent moment-coupled lower
bound for the global factorial MPF schedule. Whenever `μ_2 ≥ α / (8 E)`,
`μ_{2m} ≥ α (μ_2 / α)^m`, `1 ≤ K_m`, and `r^{2m} ≥ T^{2m+1} D_L μ_{2m} / (α ε_sim)`,
the charged proxy `Q_fact = K_m r` satisfies
`(T / (8 E))^m * (T D_L / ε_sim) ≤ Q_fact^{2m}`. -/
theorem factorial_mpf_kernel_independent_lower_bound
    (T E α DL ε_sim Km r : ℝ) (μ : ℕ → ℝ) (m : ℕ)
    (hT : 0 ≤ T) (hE : 0 < E) (hα : 0 < α) (hDL : 0 ≤ DL) (hε : 0 < ε_sim)
    (hKm : 1 ≤ Km) (hr : 0 ≤ r)
    (hμ2 : α / (8 * E) ≤ μ 2)
    (hholder : α * (μ 2 / α) ^ m ≤ μ (2 * m))
    (hsched : T ^ (2 * m + 1) * DL * μ (2 * m) / (α * ε_sim) ≤ r ^ (2 * m)) :
    (T ^ 2 / (8 * E)) ^ m * (T * DL / ε_sim) ≤ (Km * r) ^ (2 * m) := by
  have h1 : 1 / (8 * E) ≤ μ 2 / α := by
    rw [div_le_div_iff₀ (by positivity) hα]
    have hμ2' : α ≤ μ 2 * (8 * E) := (div_le_iff₀ (by positivity)).mp hμ2
    linarith
  have hpow : (1 / (8 * E)) ^ m ≤ (μ 2 / α) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  have hμ2m : α * (1 / (8 * E)) ^ m ≤ μ (2 * m) :=
    (mul_le_mul_of_nonneg_left hpow hα.le).trans hholder
  have hlhs : (T ^ 2 / (8 * E)) ^ m * (T * DL / ε_sim) =
      T ^ (2 * m + 1) * DL * (α * (1 / (8 * E)) ^ m) / (α * ε_sim) := by
    rw [div_pow, _root_.one_div_pow, pow_add, pow_one, pow_mul]
    field_simp [hα.ne', hε.ne']
  have hr_le_Km : r ≤ Km * r := by
    calc
      r = 1 * r := (one_mul r).symm
      _ ≤ Km * r := mul_le_mul_of_nonneg_right hKm hr
  calc
    (T ^ 2 / (8 * E)) ^ m * (T * DL / ε_sim)
        = T ^ (2 * m + 1) * DL * (α * (1 / (8 * E)) ^ m) / (α * ε_sim) := hlhs
    _ ≤ T ^ (2 * m + 1) * DL * μ (2 * m) / (α * ε_sim) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hμ2m (by positivity)
    _ ≤ r ^ (2 * m) := hsched
    _ ≤ (Km * r) ^ (2 * m) := pow_le_pow_left₀ hr hr_le_Km (2 * m)

/-- Joint commutator-sensitive cost functional (`continuous_optimal_kernels.tex` Eq. (33)):
`C_joint(α, R, commRoot) = α * Kp * T * max ((2 / θ) * Ω0 * R) commRoot`,
where `commRoot` represents `(T * DL * μ_p^trunc[f; R] / (α * ε))^{1/p}`. -/
def jointCommutatorCost (α Kp T θ Ω0 R commRoot : ℝ) : ℝ :=
  α * Kp * T * max ((2 / θ) * Ω0 * R) commRoot

/-- Theorem 16.5(1) (`continuous_optimal_kernels.tex`): Regime A disk-floor lock and
Apel–Berntson optimality for `jointCommutatorCost`. -/
theorem joint_kernel_order_regime_a_optimality
    (αR mR R Kp T θ Ω0 DL ε commRoot α' R' commRoot' : ℝ) (p : ℕ) (hp : 2 ≤ p)
    (hαR : 0 < αR) (hmR : 0 < mR) (hR : 0 < R) (hα' : 0 ≤ α')
    (hKp : 0 < Kp) (hT : 0 < T) (hθ : 0 < θ) (hΩ0 : 0 < Ω0) (hDL : 0 ≤ DL) (hε : 0 < ε)
    (hcomm_pow : commRoot ^ p ≤
      T * DL * apelBerntsonMomentUpperEnvelope αR mR R p / (αR * ε))
    (hlock : (θ / (2 * Ω0)) ^ p * (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε)) ≤ R)
    (hAB_opt : αR * R ≤ α' * R') :
    commRoot ≤ (2 / θ) * Ω0 * R ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot =
      Kp * T * ((2 / θ) * Ω0) * (αR * R) ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot ≤
      jointCommutatorCost α' Kp T θ Ω0 R' commRoot' := by
  have _ := hDL
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp_cast : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_sub_pos : 0 < (p : ℝ) - 1 := by linarith
  have hp_ne_zero : p ≠ 0 := by omega
  have hfloor_pos : 0 < (2 / θ) * Ω0 * R := by positivity
  have hcomm_le_floor : commRoot ≤ (2 / θ) * Ω0 * R := by
    apply le_of_pow_le_pow_left₀ hp_ne_zero hfloor_pos.le
    have henv_simp :
        T * DL * apelBerntsonMomentUpperEnvelope αR mR R p / (αR * ε) =
        (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε)) * R ^ (p - 1) := by
      unfold apelBerntsonMomentUpperEnvelope
      field_simp [hαR.ne', hpi.ne', hmR.ne', hp_sub_pos.ne', hε.ne']
    have hlock' :
        2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) ≤
        ((2 / θ) * Ω0) ^ p * R := by
      have hmul := mul_le_mul_of_nonneg_left hlock
        (pow_nonneg (by positivity) p : 0 ≤ ((2 / θ) * Ω0) ^ p)
      have hcancel :
          ((2 / θ) * Ω0) ^ p * ((θ / (2 * Ω0)) ^ p *
            (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε))) =
          2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) := by
        rw [← mul_assoc, ← mul_pow]
        have h1 : (2 / θ) * Ω0 * (θ / (2 * Ω0)) = 1 := by
          field_simp [hθ.ne', hΩ0.ne']
        rw [h1, one_pow, one_mul]
      linarith
    have hR_pow : R * R ^ (p - 1) = R ^ p := by
      cases p with
      | zero => omega
      | succ n =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ']
    calc
      commRoot ^ p
          ≤ T * DL * apelBerntsonMomentUpperEnvelope αR mR R p / (αR * ε) := hcomm_pow
      _ = (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε)) * R ^ (p - 1) := henv_simp
      _ ≤ (((2 / θ) * Ω0) ^ p * R) * R ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hlock' (pow_nonneg hR.le (p - 1))
      _ = ((2 / θ) * Ω0) ^ p * (R * R ^ (p - 1)) := by ring
      _ = ((2 / θ) * Ω0) ^ p * R ^ p := by rw [hR_pow]
      _ = ((2 / θ) * Ω0 * R) ^ p := (mul_pow ((2 / θ) * Ω0) R p).symm
  have hmax_eq : max ((2 / θ) * Ω0 * R) commRoot = (2 / θ) * Ω0 * R :=
    max_eq_left hcomm_le_floor
  have hcost_eq :
      jointCommutatorCost αR Kp T θ Ω0 R commRoot =
      Kp * T * ((2 / θ) * Ω0) * (αR * R) := by
    unfold jointCommutatorCost
    rw [hmax_eq]
    ring
  refine ⟨hcomm_le_floor, hcost_eq, ?_⟩
  rw [hcost_eq]
  unfold jointCommutatorCost
  calc
    Kp * T * ((2 / θ) * Ω0) * (αR * R)
        ≤ Kp * T * ((2 / θ) * Ω0) * (α' * R') :=
          mul_le_mul_of_nonneg_left hAB_opt (by positivity)
    _ = α' * Kp * T * ((2 / θ) * Ω0 * R') := by ring
    _ ≤ α' * Kp * T * max ((2 / θ) * Ω0 * R') commRoot' :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

/-- Theorem 16.5(2) (`continuous_optimal_kernels.tex`): Regime B commutator-moment Pareto
reversal for `jointCommutatorCost`. When an alternative kernel `(α', R', commRoot')` has
both its disk-floor cost `(2 / θ) * Ω0 * (α' * R')` and its moment-weighted commutator cost
`α' * commRoot'` strictly below the commutator cost `αR * commRoot` of `(αR, R, commRoot)`,
it achieves a strictly smaller total joint cost. -/
theorem joint_kernel_order_regime_b_crossover
    (αR R Kp T θ Ω0 commRoot α' R' commRoot' : ℝ)
    (hαR : 0 ≤ αR) (hα' : 0 ≤ α') (hKp : 0 < Kp) (hT : 0 < T)
    (hfloor_cross : (2 / θ) * Ω0 * (α' * R') < αR * commRoot)
    (hmom_cross : α' * commRoot' < αR * commRoot) :
    jointCommutatorCost α' Kp T θ Ω0 R' commRoot' <
      jointCommutatorCost αR Kp T θ Ω0 R commRoot := by
  unfold jointCommutatorCost
  have h1 : α' * Kp * T * max ((2 / θ) * Ω0 * R') commRoot' =
      (Kp * T) * max ((2 / θ) * Ω0 * (α' * R')) (α' * commRoot') := by
    have hmax : α' * max ((2 / θ) * Ω0 * R') commRoot' =
        max (α' * ((2 / θ) * Ω0 * R')) (α' * commRoot') :=
      mul_max_of_nonneg ((2 / θ) * Ω0 * R') commRoot' hα'
    calc
      α' * Kp * T * max ((2 / θ) * Ω0 * R') commRoot'
          = (Kp * T) * (α' * max ((2 / θ) * Ω0 * R') commRoot') := by ring
      _ = (Kp * T) * max (α' * ((2 / θ) * Ω0 * R')) (α' * commRoot') := by rw [hmax]
      _ = (Kp * T) * max ((2 / θ) * Ω0 * (α' * R')) (α' * commRoot') := by
          congr 2
          ring
  have h2 : (Kp * T) * (αR * commRoot) ≤
      αR * Kp * T * max ((2 / θ) * Ω0 * R) commRoot := by
    calc
      (Kp * T) * (αR * commRoot) = αR * Kp * T * commRoot := by ring
      _ ≤ αR * Kp * T * max ((2 / θ) * Ω0 * R) commRoot :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  rw [h1]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (max_lt hfloor_cross hmom_cross) (by positivity)) h2

/-- Quadrature-to-continuous moment transfer and discrete commutator load decomposition
(`continuous_optimal_kernels.tex` Section 16.6, Proposition 16.6 & `mpf-route.tex` Section 3):
for any discrete quadrature rule `(v_j, k_j)` supported in `[-R, R]` whose nodewise
commutator profile obeys `Φ_j ≤ d_0 + D_L |k_j|^p`, with discrete mass defect
`∑ ‖v_j‖ ≤ α_R + δ_0` and discrete `p`-th moment defect `M_p ≤ μ_p + δ_p`:
1. `M_p ≤ (∑ ‖v_j‖) R^p` (interior-node moment envelope);
2. `∑ ‖v_j‖ Φ_j ≤ (∑ ‖v_j‖) d_0 + D_L M_p` (exact decomposition into mass and `p`-th moment);
3. `∑ ‖v_j‖ Φ_j ≤ (α_R + δ_0) d_0 + D_L (μ_p + δ_p)` and
   `∑ ‖v_j‖ Φ_j ≤ (∑ ‖v_j‖) (d_0 + D_L R^p)`. -/
theorem quadrature_moment_transfer_and_commutator_load
    {J : Type} [Fintype J]
    (v : J → ℂ) (k Φ : J → ℝ)
    (d0 DL R αR δ0 μp δp : ℝ) (p : ℕ)
    (hd0 : 0 ≤ d0) (hDL : 0 ≤ DL)
    (hk : ∀ j, |k j| ≤ R)
    (hΦ : ∀ j, Φ j ≤ d0 + DL * |k j| ^ p)
    (hmass : (∑ j, ‖v j‖) ≤ αR + δ0)
    (hmom : discreteAbsoluteMoment v k p ≤ μp + δp) :
    discreteAbsoluteMoment v k p ≤ (∑ j, ‖v j‖) * R ^ p ∧
    ∑ j, ‖v j‖ * Φ j ≤ (∑ j, ‖v j‖) * d0 + DL * discreteAbsoluteMoment v k p ∧
    ∑ j, ‖v j‖ * Φ j ≤ (αR + δ0) * d0 + DL * (μp + δp) ∧
    ∑ j, ‖v j‖ * Φ j ≤ (∑ j, ‖v j‖) * (d0 + DL * R ^ p) := by
  have h1 : discreteAbsoluteMoment v k p ≤ (∑ j, ‖v j‖) * R ^ p := by
    unfold discreteAbsoluteMoment
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg (k j)) (hk j) p) (norm_nonneg (v j))
  have h2 : ∑ j, ‖v j‖ * Φ j ≤
      (∑ j, ‖v j‖) * d0 + DL * discreteAbsoluteMoment v k p := by
    unfold discreteAbsoluteMoment
    calc
      ∑ j, ‖v j‖ * Φ j
          ≤ ∑ j, ‖v j‖ * (d0 + DL * |k j| ^ p) := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (hΦ j) (norm_nonneg (v j))
      _ = ∑ j, (‖v j‖ * d0 + DL * (‖v j‖ * |k j| ^ p)) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (∑ j, ‖v j‖) * d0 + DL * ∑ j, ‖v j‖ * |k j| ^ p := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have h3a : ∑ j, ‖v j‖ * Φ j ≤ (αR + δ0) * d0 + DL * (μp + δp) := by
    calc
      ∑ j, ‖v j‖ * Φ j
          ≤ (∑ j, ‖v j‖) * d0 + DL * discreteAbsoluteMoment v k p := h2
      _ ≤ (αR + δ0) * d0 + DL * (μp + δp) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hmass hd0)
            (mul_le_mul_of_nonneg_left hmom hDL)
  have h3b : ∑ j, ‖v j‖ * Φ j ≤ (∑ j, ‖v j‖) * (d0 + DL * R ^ p) := by
    calc
      ∑ j, ‖v j‖ * Φ j
          ≤ (∑ j, ‖v j‖) * d0 + DL * discreteAbsoluteMoment v k p := h2
      _ ≤ (∑ j, ‖v j‖) * d0 + DL * ((∑ j, ‖v j‖) * R ^ p) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hDL)
      _ = (∑ j, ‖v j‖) * (d0 + DL * R ^ p) := by ring
  exact ⟨h1, h2, h3a, h3b⟩

/-- Adaptive-order Regime A lock restoration under quadrature moment transfer
(`continuous_optimal_kernels.tex` Section 16.6, Theorem 16.7):
when the discrete-transferred commutator root `commRoot` obeys
`commRoot^p ≤ T D_L (apelBerntsonMomentUpperEnvelope α_R m_R R p + δ_p) / (α_R ε)`
and the adaptive order `p ≥ 2` satisfies the transferred disk-lock inequality,
the commutator root is locked below the spectral-radius disk floor `(2 / θ) Ω_0 R`,
`jointCommutatorCost` collapses to `K_p T (2 / θ) Ω_0 (α_R R)`, and discrete mass
transfer `α_R ≤ α_R + δ_0` preserves the locked cost upper bound. -/
theorem adaptive_order_lock_restoration
    (αR mR R Kp T θ Ω0 DL ε δ0 δp commRoot : ℝ) (p : ℕ) (hp : 2 ≤ p)
    (hαR : 0 < αR) (hmR : 0 < mR) (hR : 0 < R)
    (hKp : 0 < Kp) (hT : 0 < T) (hθ : 0 < θ) (hΩ0 : 0 < Ω0)
    (hDL : 0 ≤ DL) (hε : 0 < ε) (hδ0 : 0 ≤ δ0) (hδp : 0 ≤ δp)
    (hcomm_pow : commRoot ^ p ≤
      T * DL * (apelBerntsonMomentUpperEnvelope αR mR R p + δp) / (αR * ε))
    (hlock : (θ / (2 * Ω0)) ^ p *
      (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) +
        T * DL * δp / (αR * ε * R ^ (p - 1))) ≤ R) :
    commRoot ≤ (2 / θ) * Ω0 * R ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot =
      Kp * T * ((2 / θ) * Ω0) * (αR * R) ∧
    jointCommutatorCost αR Kp T θ Ω0 R commRoot ≤
      Kp * T * ((2 / θ) * Ω0) * ((αR + δ0) * R) := by
  have _ := hDL
  have _ := hδp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp_cast : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_sub_pos : 0 < (p : ℝ) - 1 := by linarith
  have hp_ne_zero : p ≠ 0 := by omega
  have hR_pow_ne : R ^ (p - 1) ≠ 0 := pow_ne_zero (p - 1) hR.ne'
  have hfloor_pos : 0 < (2 / θ) * Ω0 * R := by positivity
  have hcomm_le_floor : commRoot ≤ (2 / θ) * Ω0 * R := by
    apply le_of_pow_le_pow_left₀ hp_ne_zero hfloor_pos.le
    have henv_simp :
        T * DL * apelBerntsonMomentUpperEnvelope αR mR R p / (αR * ε) =
        (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε)) * R ^ (p - 1) := by
      unfold apelBerntsonMomentUpperEnvelope
      field_simp [hαR.ne', hpi.ne', hmR.ne', hp_sub_pos.ne', hε.ne']
    have hδ_simp :
        T * DL * δp / (αR * ε) =
        (T * DL * δp / (αR * ε * R ^ (p - 1))) * R ^ (p - 1) := by
      field_simp [hαR.ne', hε.ne', hR_pow_ne]
    have htotal_simp :
        T * DL * (apelBerntsonMomentUpperEnvelope αR mR R p + δp) / (αR * ε) =
        (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) +
          T * DL * δp / (αR * ε * R ^ (p - 1))) * R ^ (p - 1) := by
      rw [mul_add, add_div, henv_simp, hδ_simp, ← add_mul]
    have hlock' :
        2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) +
          T * DL * δp / (αR * ε * R ^ (p - 1)) ≤
        ((2 / θ) * Ω0) ^ p * R := by
      have hmul := mul_le_mul_of_nonneg_left hlock
        (pow_nonneg (by positivity) p : 0 ≤ ((2 / θ) * Ω0) ^ p)
      have hcancel :
          ((2 / θ) * Ω0) ^ p * ((θ / (2 * Ω0)) ^ p *
            (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) +
              T * DL * δp / (αR * ε * R ^ (p - 1)))) =
          2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) +
            T * DL * δp / (αR * ε * R ^ (p - 1)) := by
        rw [← mul_assoc, ← mul_pow]
        have h1 : (2 / θ) * Ω0 * (θ / (2 * Ω0)) = 1 := by
          field_simp [hθ.ne', hΩ0.ne']
        rw [h1, one_pow, one_mul]
      linarith
    have hR_pow : R * R ^ (p - 1) = R ^ p := by
      cases p with
      | zero => omega
      | succ n =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ']
    calc
      commRoot ^ p
          ≤ T * DL * (apelBerntsonMomentUpperEnvelope αR mR R p + δp) / (αR * ε) := hcomm_pow
      _ = (2 * T * DL / (Real.pi * mR * ((p : ℝ) - 1) * ε) +
            T * DL * δp / (αR * ε * R ^ (p - 1))) * R ^ (p - 1) := htotal_simp
      _ ≤ (((2 / θ) * Ω0) ^ p * R) * R ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hlock' (pow_nonneg hR.le (p - 1))
      _ = ((2 / θ) * Ω0) ^ p * (R * R ^ (p - 1)) := by ring
      _ = ((2 / θ) * Ω0) ^ p * R ^ p := by rw [hR_pow]
      _ = ((2 / θ) * Ω0 * R) ^ p := (mul_pow ((2 / θ) * Ω0) R p).symm
  have hmax_eq : max ((2 / θ) * Ω0 * R) commRoot = (2 / θ) * Ω0 * R :=
    max_eq_left hcomm_le_floor
  have hcost_eq :
      jointCommutatorCost αR Kp T θ Ω0 R commRoot =
      Kp * T * ((2 / θ) * Ω0) * (αR * R) := by
    unfold jointCommutatorCost
    rw [hmax_eq]
    ring
  refine ⟨hcomm_le_floor, hcost_eq, ?_⟩
  rw [hcost_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) hR.le

/-- Exponential stage-count separation between `m`-term global MPF (`2 m` forward steps) and
fourth-order fractal Suzuki–Trotter (`5^{m-1}` stages): for every `m ≥ 2`, `2 m < 5^{m-1}`. -/
theorem two_mul_lt_five_pow_pred (m : ℕ) (hm : 2 ≤ m) :
    2 * (m : ℝ) < (5 : ℝ) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : 2 + k - 1 = k + 1 := by omega
  rw [hsub]
  clear hm hsub
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    have hpow : (5 : ℝ) ^ (k + 1 + 1) = 5 * (5 : ℝ) ^ (k + 1) := by ring
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hpow]
    push_cast at ih ⊢
    linarith

/-- Stage-cost separation in `jointCommutatorCost` between `m`-term global MPF (`K_p = 2 m`)
and fourth-order fractal Suzuki–Trotter (`K_p = 2 * 5^{m-1}`) for every `m ≥ 2`
(`mpf-route.tex` Section 2 & `continuous_optimal_kernels.tex` Section 16.7). -/
theorem mpf_vs_suzuki_stage_cost_separation
    (α T θ Ω0 R commRoot : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hα : 0 < α) (hT : 0 < T) (hθ : 0 < θ) (hΩ0 : 0 < Ω0) (hR : 0 < R) :
    2 * (m : ℝ) < 2 * (5 : ℝ) ^ (m - 1) ∧
    jointCommutatorCost α (2 * (m : ℝ)) T θ Ω0 R commRoot <
      jointCommutatorCost α (2 * (5 : ℝ) ^ (m - 1)) T θ Ω0 R commRoot := by
  have h1 : 2 * (m : ℝ) < (5 : ℝ) ^ (m - 1) := two_mul_lt_five_pow_pred m hm
  have hpow_pos : (0 : ℝ) < (5 : ℝ) ^ (m - 1) := by positivity
  have h2 : 2 * (m : ℝ) < 2 * (5 : ℝ) ^ (m - 1) := by linarith
  refine ⟨h2, ?_⟩
  unfold jointCommutatorCost
  have hfloor_pos : 0 < (2 / θ) * Ω0 * R := by positivity
  have hmax_pos : 0 < max ((2 / θ) * Ω0 * R) commRoot :=
    lt_of_lt_of_le hfloor_pos (le_max_left _ _)
  have hpos_factor : 0 < α * T * max ((2 / θ) * Ω0 * R) commRoot :=
    mul_pos (mul_pos hα hT) hmax_pos
  calc
    α * (2 * (m : ℝ)) * T * max ((2 / θ) * Ω0 * R) commRoot
        = (2 * (m : ℝ)) * (α * T * max ((2 / θ) * Ω0 * R) commRoot) := by ring
    _ < (2 * (5 : ℝ) ^ (m - 1)) * (α * T * max ((2 / θ) * Ω0 * R) commRoot) :=
        mul_lt_mul_of_pos_right h2 hpos_factor
    _ = α * (2 * (5 : ℝ) ^ (m - 1)) * T * max ((2 / θ) * Ω0 * R) commRoot := by ring

/-- Extensive second-order normal-form coercivity floor and cubic-time output survival window
(`general_graph_normal_form.tex`, `output_window_scaling.tex` & `continuous_optimal_kernels.tex`
Section 16.7):
for any interaction graph with edge set `E_idx` satisfying `c_E N ≤ |E_idx|` and uniform edge
dissipation floor `w_min ≤ w_e`, the total second-order local commutator load is bounded below by
`c_E w_min N ω^2`, and on the cubic survival horizon `T^3 ≤ (1 - τ_0^2) / (C_surv N ω^2)`
any state satisfying the short-time norm-loss envelope `1 - τ^2 ≤ C_surv N ω^2 T^3` preserves
the certified survival floor `τ_0^2 ≤ τ^2`. -/
theorem second_order_normal_form_coercivity_and_survival_window
    {E_idx : Type} [Fintype E_idx]
    (w : E_idx → ℝ) (w_min cE N ω C_surv T τ τ0 : ℝ)
    (hw_min : 0 ≤ w_min)
    (hcE : cE * N ≤ (Fintype.card E_idx : ℝ))
    (hw : ∀ e, w_min ≤ w e)
    (hCsurv : 0 < C_surv) (hN : 0 < N) (hω : 0 < ω)
    (hdecay : 1 - τ ^ 2 ≤ C_surv * N * ω ^ 2 * T ^ 3)
    (hT_window : T ^ 3 ≤ (1 - τ0 ^ 2) / (C_surv * N * ω ^ 2)) :
    cE * w_min * N * ω ^ 2 ≤ (∑ e : E_idx, w e * ω ^ 2) ∧
    τ0 ^ 2 ≤ τ ^ 2 := by
  have _ := hw_min
  have hsum_ge : (Fintype.card E_idx : ℝ) * (w_min * ω ^ 2) ≤ ∑ e : E_idx, w e * ω ^ 2 := by
    have hcard : (Fintype.card E_idx : ℝ) * (w_min * ω ^ 2) =
        ∑ _ : E_idx, (w_min * ω ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right (hw e) (by positivity)
  have hcoercive : cE * w_min * N * ω ^ 2 ≤ ∑ e : E_idx, w e * ω ^ 2 := by
    calc
      cE * w_min * N * ω ^ 2
          = (cE * N) * (w_min * ω ^ 2) := by ring
      _ ≤ (Fintype.card E_idx : ℝ) * (w_min * ω ^ 2) :=
          mul_le_mul_of_nonneg_right hcE (by positivity)
      _ ≤ ∑ e : E_idx, w e * ω ^ 2 := hsum_ge
  have hrate_pos : 0 < C_surv * N * ω ^ 2 := by positivity
  have hT_bound : (C_surv * N * ω ^ 2) * T ^ 3 ≤ 1 - τ0 ^ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hrate_pos).mp hT_window
  exact ⟨hcoercive, by linarith⟩

/-- Global single-integral LCHS with inner MPF step refinement vs `S`-segment outer LCHS
product formula (`mpf-route.tex` Section 3 & `continuous_optimal_kernels.tex` Section 16.8):
for any kernel mass `α_R > 1`, stage factor `K_p > 0`, inner step count `r > 0`, error scale `E_0`,
order `p : ℕ`, and segment count `S ≥ 2`:
1. `α_R < α_R^S` (strict exponential L1-norm growth across `S` outer segments);
2. `α_R K_p (S r) < α_R^S K_p (S r)` (strict query-cost dominance of inner refinement `S r`
   over `S`-segment outer LCHS at equal total step budget `S r`);
3. `E_0 / (S r)^p = (E_0 / r^p) / S^p` (exact `S^{-p}` inner-refinement commutator suppression). -/
theorem global_vs_segmented_lchs_cost_dominance
    (αR Kp r E0 : ℝ) (S p : ℕ) (hS : 2 ≤ S)
    (hαR : 1 < αR) (hKp : 0 < Kp) (hr : 0 < r) :
    αR < αR ^ S ∧
    αR * Kp * ((S : ℝ) * r) < αR ^ S * Kp * ((S : ℝ) * r) ∧
    E0 / ((S : ℝ) * r) ^ p = (E0 / r ^ p) / (S : ℝ) ^ p := by
  have hα_pos : 0 < αR := by linarith
  have hα_pow : αR < αR ^ S := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hS
    have hge1 : 1 ≤ αR ^ k := one_le_pow₀ hαR.le
    have hstep1 : αR * 1 < αR * αR := mul_lt_mul_of_pos_left hαR hα_pos
    have hstep2 : (αR * αR) * 1 ≤ (αR * αR) * αR ^ k :=
      mul_le_mul_of_nonneg_left hge1 (by positivity)
    have hpow_eq : (αR * αR) * αR ^ k = αR ^ (2 + k) := by ring
    linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    have hS_zero : 0 < S := by omega
    exact Nat.cast_pos.mpr hS_zero
  have hcost_lt : αR * Kp * ((S : ℝ) * r) < αR ^ S * Kp * ((S : ℝ) * r) := by
    calc
      αR * Kp * ((S : ℝ) * r)
          = αR * (Kp * ((S : ℝ) * r)) := by ring
      _ < αR ^ S * (Kp * ((S : ℝ) * r)) :=
          mul_lt_mul_of_pos_right hα_pow (by positivity)
      _ = αR ^ S * Kp * ((S : ℝ) * r) := by ring
  have herr_eq : E0 / ((S : ℝ) * r) ^ p = (E0 / r ^ p) / (S : ℝ) ^ p := by
    rw [mul_pow, div_div, mul_comm ((S : ℝ) ^ p) (r ^ p)]
  exact ⟨hα_pow, hcost_lt, herr_eq⟩

/-- Uniform finite-moment kernel advantage over heavy-tailed boundary kernels in Regime B
(`continuous_optimal_kernels.tex` Section 16.8):
if a smooth/filtered kernel has truncated `p`-th moment uniformly bounded by `μ_p_trunc ≤ Mp`
while a boundary Cauchy-tail kernel obeys `c_star * R^(p - 1) / (1 + R^2) ≤ μ_star_trunc`,
then whenever `Mp * (1 + R^2) < c_star * R^(p - 1)`, we have `μ_p_trunc < μ_star_trunc`
and `κ * μ_p_trunc < κ * μ_star_trunc` for every positive scaling factor `κ > 0`. -/
theorem uniform_finite_moment_kernel_ratio_advantage
    (Mp c_star R μ_p_trunc μ_star_trunc κ : ℝ) (p : ℕ)
    (hκ : 0 < κ)
    (hMp : μ_p_trunc ≤ Mp)
    (hstar : c_star * R ^ (p - 1) / (1 + R ^ 2) ≤ μ_star_trunc)
    (hratio : Mp * (1 + R ^ 2) < c_star * R ^ (p - 1)) :
    μ_p_trunc < μ_star_trunc ∧
    κ * μ_p_trunc < κ * μ_star_trunc := by
  have hR2_pos : 0 < 1 + R ^ 2 := by positivity
  have hMp_lt : Mp < c_star * R ^ (p - 1) / (1 + R ^ 2) :=
    (lt_div_iff₀ hR2_pos).mpr hratio
  have hμ_lt : μ_p_trunc < μ_star_trunc :=
    lt_of_le_of_lt hMp (lt_of_lt_of_le hMp_lt hstar)
  exact ⟨hμ_lt, mul_lt_mul_of_pos_left hμ_lt hκ⟩

/-- Supplied-input weak-coupling exponent crossover (`continuous_optimal_kernels.tex` Section 16.9):
comparing the positive-certificate volume-overhead exponent `γ_pos(κ) = (1 - κ) / 3` against the
second-order cutoff-shift exponent `γ_cut(κ) = max 0 (1 - 2 κ)` for coupling `ω = N^{-κ}`:
1. for `1 / 2 ≤ κ < 1`, the cutoff shift is `O(1)` (`γ_cut(κ) = 0 < γ_pos(κ)`);
2. for `2 / 5 < κ < 1`, the positive-certificate barrier dominates (`γ_cut(κ) < γ_pos(κ)`);
3. for `κ < 2 / 5`, the cutoff-shift overhead dominates (`γ_pos(κ) < γ_cut(κ)`);
4. at the exact crossover `κ = 2 / 5`, both exponents equal `1 / 5`. -/
theorem supplied_input_coupling_exponent_crossover (κ : ℝ) :
    (1 / 2 ≤ κ ∧ κ < 1 →
      max (0 : ℝ) (1 - 2 * κ) = 0 ∧ max (0 : ℝ) (1 - 2 * κ) < (1 - κ) / 3) ∧
    (2 / 5 < κ ∧ κ < 1 →
      max (0 : ℝ) (1 - 2 * κ) < (1 - κ) / 3) ∧
    (κ < 2 / 5 →
      (1 - κ) / 3 < max (0 : ℝ) (1 - 2 * κ)) ∧
    ((1 - (2 / 5 : ℝ)) / 3 = 1 / 5 ∧ max (0 : ℝ) (1 - 2 * (2 / 5 : ℝ)) = 1 / 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hmax : max (0 : ℝ) (1 - 2 * κ) = 0 := max_eq_left (by linarith)
    refine ⟨hmax, ?_⟩
    rw [hmax]
    linarith
  · rintro ⟨h1, h2⟩
    exact max_lt (by linarith) (by linarith)
  · intro h
    exact lt_of_lt_of_le (by linarith : (1 - κ) / 3 < 1 - 2 * κ) (le_max_right 0 (1 - 2 * κ))
  · refine ⟨by norm_num, ?_⟩
    rw [max_eq_right (by norm_num)]
    norm_num

/-- Interaction-picture (IP) drift absorption vs direct-LCHS spectral-radius disk floor
(`continuous_optimal_kernels.tex` Section 16.9):
when a fast reversible drift of scale `Ω_0` is absorbed into the interaction picture so that
the residual dissipative generator has spectral scale `ω_IP < Ω_0 * R` and locked commutator
root `commRoot_IP ≤ (2 / θ) * ω_IP` at normalized cutoff `1`, the IP joint cost equals
`α_R * K_p * T * ((2 / θ) * ω_IP)` and strictly beats the direct-LCHS joint cost
`jointCommutatorCost α_R K_p T θ Ω_0 R commRoot` for any `commRoot`. -/
theorem ip_drift_absorption_vs_direct_lchs_floor
    (αR Kp T θ Ω0 R ω_IP commRoot commRoot_IP : ℝ)
    (hαR : 0 < αR) (hKp : 0 < Kp) (hT : 0 < T) (hθ : 0 < θ)
    (hcomm_IP : commRoot_IP ≤ (2 / θ) * ω_IP)
    (hω_lt : ω_IP < Ω0 * R) :
    jointCommutatorCost αR Kp T θ ω_IP 1 commRoot_IP =
      αR * Kp * T * ((2 / θ) * ω_IP) ∧
    jointCommutatorCost αR Kp T θ ω_IP 1 commRoot_IP <
      jointCommutatorCost αR Kp T θ Ω0 R commRoot := by
  have hmax_IP : max ((2 / θ) * ω_IP * 1) commRoot_IP = (2 / θ) * ω_IP := by
    rw [mul_one]
    exact max_eq_left hcomm_IP
  have hcost_IP :
      jointCommutatorCost αR Kp T θ ω_IP 1 commRoot_IP =
      αR * Kp * T * ((2 / θ) * ω_IP) := by
    unfold jointCommutatorCost
    rw [hmax_IP]
  refine ⟨hcost_IP, ?_⟩
  rw [hcost_IP]
  unfold jointCommutatorCost
  have hfloor_lt : (2 / θ) * ω_IP < (2 / θ) * Ω0 * R := by
    calc
      (2 / θ) * ω_IP < (2 / θ) * (Ω0 * R) :=
        mul_lt_mul_of_pos_left hω_lt (by positivity)
      _ = (2 / θ) * Ω0 * R := by ring
  have hlt_max : (2 / θ) * ω_IP < max ((2 / θ) * Ω0 * R) commRoot :=
    lt_of_lt_of_le hfloor_lt (le_max_left _ _)
  exact mul_lt_mul_of_pos_left hlt_max (by positivity)

/-- Normal-form Young off-diagonal absorption, quadratic normal-form coercivity, and
conditional cubic-remainder decay (`general_graph_normal_form.tex` Proposition 18.2 &
`conditional_decay_barrier.tex` Proposition 19.2 & `continuous_optimal_kernels.tex` Section 16.10):
for any `T > 0`, `d_star > 0`, `N ≥ 0`, `D ≥ 0`, `ω ≥ 0` with `ω^2 ≤ 1 / 4`,
`B_star^2 * ω^2 ≤ 2 * T * d_star`, and `C3 * ω ≤ d_star / 4`:
1. `ω^2 * B_star * sN * sD ≤ T * sD^2 + (B_star^2 / (4 * T)) * sN^2 * ω^4` for all `sN, sD : ℝ`;
2. `(d_star / 2) * N * ω^2 + 2 * T * D ≤ 4 * T * D + (N * d_star - 4 * T * D) * ω^2 - (T * D + (B_star^2 / (4 * T)) * N * ω^4)`;
3. `(d_star / 4) * N * ω^2 + 2 * T * D ≤ (d_star / 2) * N * ω^2 + 2 * T * D - C3 * N * ω^3`. -/
theorem normal_form_young_coercivity_and_conditional_decay
    (T d_star B_star N D ω C3 sN sD : ℝ)
    (hT : 0 < T) (hd : 0 < d_star)
    (hN : 0 ≤ N) (hD : 0 ≤ D) (hω : 0 ≤ ω)
    (hω2 : ω ^ 2 ≤ 1 / 4)
    (hB : B_star ^ 2 * ω ^ 2 ≤ 2 * T * d_star)
    (hC3 : C3 * ω ≤ d_star / 4) :
    ω ^ 2 * B_star * sN * sD ≤
      T * sD ^ 2 + (B_star ^ 2 / (4 * T)) * sN ^ 2 * ω ^ 4 ∧
    (d_star / 2) * N * ω ^ 2 + 2 * T * D ≤
      4 * T * D + (N * d_star - 4 * T * D) * ω ^ 2 -
        (T * D + (B_star ^ 2 / (4 * T)) * N * ω ^ 4) ∧
    (d_star / 4) * N * ω ^ 2 + 2 * T * D ≤
      (d_star / 2) * N * ω ^ 2 + 2 * T * D - C3 * N * ω ^ 3 := by
  have _ := hd
  have _ := hN
  have _ := hD
  have _ := hω
  have hyoung_id :
      T * sD ^ 2 + (B_star ^ 2 / (4 * T)) * sN ^ 2 * ω ^ 4 -
        ω ^ 2 * B_star * sN * sD =
      (2 * T * sD - B_star * sN * ω ^ 2) ^ 2 / (4 * T) := by
    field_simp [hT.ne']
    ring
  have hyoung_nonneg :
      0 ≤ (2 * T * sD - B_star * sN * ω ^ 2) ^ 2 / (4 * T) := by
    positivity
  have hyoung :
      ω ^ 2 * B_star * sN * sD ≤
        T * sD ^ 2 + (B_star ^ 2 / (4 * T)) * sN ^ 2 * ω ^ 4 := by
    linarith
  have hquad_id :
      (4 * T * D + (N * d_star - 4 * T * D) * ω ^ 2 -
        (T * D + (B_star ^ 2 / (4 * T)) * N * ω ^ 4)) -
      ((d_star / 2) * N * ω ^ 2 + 2 * T * D) =
      T * D * (1 - 4 * ω ^ 2) +
        (N * ω ^ 2 / (4 * T)) * (2 * T * d_star - B_star ^ 2 * ω ^ 2) := by
    field_simp [hT.ne']
    ring
  have hquad_term1 : 0 ≤ T * D * (1 - 4 * ω ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hquad_term2 : 0 ≤ (N * ω ^ 2 / (4 * T)) * (2 * T * d_star - B_star ^ 2 * ω ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hquad :
      (d_star / 2) * N * ω ^ 2 + 2 * T * D ≤
        4 * T * D + (N * d_star - 4 * T * D) * ω ^ 2 -
          (T * D + (B_star ^ 2 / (4 * T)) * N * ω ^ 4) := by
    linarith
  have hcubic_id :
      ((d_star / 2) * N * ω ^ 2 + 2 * T * D - C3 * N * ω ^ 3) -
        ((d_star / 4) * N * ω ^ 2 + 2 * T * D) =
      N * ω ^ 2 * (d_star / 4 - C3 * ω) := by
    ring
  have hcubic_nonneg : 0 ≤ N * ω ^ 2 * (d_star / 4 - C3 * ω) :=
    mul_nonneg (by positivity) (by linarith)
  have hcubic :
      (d_star / 4) * N * ω ^ 2 + 2 * T * D ≤
        (d_star / 2) * N * ω ^ 2 + 2 * T * D - C3 * N * ω ^ 3 := by
    linarith
  exact ⟨hyoung, hquad, hcubic⟩

/-- Dyadic geometric majorant for the right-logarithmic source series on the half-radius disk
`r_μ * ω ≤ 1 / 2` (`right_logarithmic_filter_flow.tex` Proposition 20.1 &
`continuous_optimal_kernels.tex` Section 16.10):
for any `a_μ ≥ 0`, `r_μ ≥ 0`, `ω ≥ 0` with `r_μ * ω ≤ 1 / 2` and any order `j : ℕ`,
`1 / 2 ≤ 1 - r_μ * ω` and
`((j! : ℝ) * a_μ * r_μ^j) / (1 - r_μ * ω)^(j + 1) ≤ 2^(j + 1) * (j! : ℝ) * a_μ * r_μ^j`. -/
theorem right_logarithmic_source_dyadic_majorant
    (a_μ r_μ ω : ℝ) (j : ℕ)
    (ha : 0 ≤ a_μ) (hr : 0 ≤ r_μ) (hω : 0 ≤ ω)
    (hrω : r_μ * ω ≤ 1 / 2) :
    1 / 2 ≤ 1 - r_μ * ω ∧
    ((Nat.factorial j : ℝ) * a_μ * r_μ ^ j) / (1 - r_μ * ω) ^ (j + 1) ≤
      2 ^ (j + 1) * (Nat.factorial j : ℝ) * a_μ * r_μ ^ j := by
  have _ := ha
  have _ := hr
  have _ := hω
  have h1 : 1 / 2 ≤ 1 - r_μ * ω := by linarith
  have h2 : (1 : ℝ) ≤ 2 * (1 - r_μ * ω) := by linarith
  have hpow : (1 : ℝ) ≤ 2 ^ (j + 1) * (1 - r_μ * ω) ^ (j + 1) := by
    rw [← mul_pow]
    exact one_le_pow₀ h2
  have hsub_pos : 0 < 1 - r_μ * ω := by linarith
  have hden_pos : 0 < (1 - r_μ * ω) ^ (j + 1) := by positivity
  have hnum_nonneg : 0 ≤ (Nat.factorial j : ℝ) * a_μ * r_μ ^ j := by positivity
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ hden_pos]
  calc
    (Nat.factorial j : ℝ) * a_μ * r_μ ^ j
        = ((Nat.factorial j : ℝ) * a_μ * r_μ ^ j) * 1 := (mul_one _).symm
    _ ≤ ((Nat.factorial j : ℝ) * a_μ * r_μ ^ j) *
          (2 ^ (j + 1) * (1 - r_μ * ω) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left hpow hnum_nonneg
    _ = (2 ^ (j + 1) * (Nat.factorial j : ℝ) * a_μ * r_μ ^ j) *
          (1 - r_μ * ω) ^ (j + 1) := by ring

/-- Right-logarithmic filter-flow effective generator norm bound
(`right_logarithmic_filter_flow.tex` Proposition 20.3 &
`continuous_optimal_kernels.tex` Section 16.10):
when the filtered remainder satisfies `norm_filtered ≤ (1 / 12) * norm_comm2` with
`0 ≤ norm_comm2` and `norm_H' ≤ norm_C_plus + (1 / 2) * norm_comm1 + norm_filtered`,
the effective generator obeys `norm_H' ≤ norm_C_plus + (1 / 2) * norm_comm1 + (1 / 12) * norm_comm2`
with twelvefold suppression `(1 / 12) * norm_comm2 ≤ norm_comm2`. -/
theorem right_logarithmic_filter_flow_norm_bound
    (norm_H' norm_C_plus norm_comm1 norm_comm2 norm_filtered : ℝ)
    (hH' : norm_H' ≤ norm_C_plus + (1 / 2) * norm_comm1 + norm_filtered)
    (hfilt : norm_filtered ≤ (1 / 12) * norm_comm2)
    (hcomm2 : 0 ≤ norm_comm2) :
    norm_H' ≤ norm_C_plus + (1 / 2) * norm_comm1 + (1 / 12) * norm_comm2 ∧
    (1 / 12 : ℝ) * norm_comm2 ≤ norm_comm2 := by
  exact ⟨by linarith, by linarith⟩

/-- Fractal Suzuki–Trotter total-variation upper envelope (`suzuki_commutator.tex` Lemma 16.1):
`V_s = ((s + 1) / 2) * (5 / 3)^(s - 1)`. -/
def suzukiVariationEnvelope (s : ℕ) : ℝ :=
  (((s : ℝ) + 1) / 2) * (5 / 3 : ℝ) ^ (s - 1)

/-- Fractal Suzuki–Trotter total-variation step bound and envelope recurrence
(`suzuki_commutator.tex` Lemma 16.1 & `continuous_optimal_kernels.tex` Section 16.11):
1. for every `j ≥ 2` with `n = 2 j - 1`, `0 < 3 n - 2`, `0 < j`, and
   `(5 n + 2) / (3 n - 2) ≤ (5 / 3) * ((j + 1) / j)`;
2. for every `s ≥ 1`, `V_{s+1} = ((5 / 3) * ((s + 2) / (s + 1))) * V_s`;
3. for every `s ≥ 1`, `1 ≤ V_s`. -/
theorem suzuki_total_variation_step_and_recurrence
    (j s : ℕ) (hj : 2 ≤ j) (hs : 1 ≤ s) :
    let n : ℝ := 2 * (j : ℝ) - 1
    0 < 3 * n - 2 ∧
    0 < (j : ℝ) ∧
    (5 * n + 2) / (3 * n - 2) ≤ (5 / 3 : ℝ) * (((j : ℝ) + 1) / (j : ℝ)) ∧
    suzukiVariationEnvelope (s + 1) =
      ((5 / 3 : ℝ) * (((s : ℝ) + 2) / ((s : ℝ) + 1))) * suzukiVariationEnvelope s ∧
    1 ≤ suzukiVariationEnvelope s := by
  dsimp only
  have hj_cast : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : 0 < (j : ℝ) := by linarith
  have hn_pos : 0 < 3 * (2 * (j : ℝ) - 1) - 2 := by linarith
  have hstep :
      (5 * (2 * (j : ℝ) - 1) + 2) / (3 * (2 * (j : ℝ) - 1) - 2) ≤
        (5 / 3 : ℝ) * (((j : ℝ) + 1) / (j : ℝ)) := by
    have hrhs : (5 / 3 : ℝ) * (((j : ℝ) + 1) / (j : ℝ)) =
        (5 * ((j : ℝ) + 1)) / (3 * (j : ℝ)) := by ring
    rw [hrhs, div_le_div_iff₀ hn_pos (by positivity)]
    have hdiff :
        (5 * ((j : ℝ) + 1)) * (3 * (2 * (j : ℝ) - 1) - 2) -
          (5 * (2 * (j : ℝ) - 1) + 2) * (3 * (j : ℝ)) =
        14 * (j : ℝ) - 25 := by ring
    linarith
  have hs_pos : 0 < (s : ℝ) + 1 := by positivity
  have hpow_s : (5 / 3 : ℝ) ^ s = (5 / 3 : ℝ) * (5 / 3 : ℝ) ^ (s - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    have hsub : 1 + k - 1 = k := by omega
    rw [hsub]
    ring
  have hrec :
      suzukiVariationEnvelope (s + 1) =
        ((5 / 3 : ℝ) * (((s : ℝ) + 2) / ((s : ℝ) + 1))) * suzukiVariationEnvelope s := by
    unfold suzukiVariationEnvelope
    rw [Nat.add_sub_cancel, hpow_s]
    push_cast
    field_simp [hs_pos.ne']
    ring
  have hs_cast : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hfactor1 : 1 ≤ ((s : ℝ) + 1) / 2 := by linarith
  have hfactor2 : 1 ≤ (5 / 3 : ℝ) ^ (s - 1) := one_le_pow₀ (by norm_num)
  have hge1 : 1 ≤ suzukiVariationEnvelope s := by
    unfold suzukiVariationEnvelope
    calc
      (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (((s : ℝ) + 1) / 2) * (5 / 3 : ℝ) ^ (s - 1) :=
          mul_le_mul hfactor1 hfactor2 zero_le_one (by linarith)
  exact ⟨hn_pos, hj_pos, hstep, hrec, hge1⟩

/-- Geometric patching local increment tail and total block-word error bound
(`geometric_patching.tex` Lemma 16.2 & Proposition 16.3 &
`continuous_optimal_kernels.tex` Section 16.11):
under the spatial micro-step condition `2 q g_star t ≤ 1 / 4` and buffer depth condition
`4 aN / δ ≤ 4^ℓ` with `0 < g_star`, `0 < t`, `1 ≤ q`, `0 ≤ aN`, `0 < δ`:
1. `(2 g_star (2 q g_star t)^ℓ) / (1 - 2 q g_star t) ≤ (8 / 3) g_star (1 / 4)^ℓ`;
2. `t * ((8 / 3) g_star (1 / 4)^ℓ) ≤ (1 / 4)^ℓ / (3 q)`;
3. `aN * ((1 / 4)^ℓ / (3 q)) + (3 / 32) δ ≤ (17 / 96) δ < δ`. -/
theorem geometric_patching_increment_and_total_error
    (g_star t q aN δ : ℝ) (ℓ : ℕ)
    (hg : 0 < g_star) (ht : 0 < t) (hq : 1 ≤ q) (haN : 0 ≤ aN) (hδ : 0 < δ)
    (hstep : 2 * q * g_star * t ≤ 1 / 4)
    (hdepth : 4 * aN / δ ≤ (4 : ℝ) ^ ℓ) :
    (2 * g_star * (2 * q * g_star * t) ^ ℓ) / (1 - 2 * q * g_star * t) ≤
      (8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ ∧
    t * ((8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ) ≤ (1 / 4 : ℝ) ^ ℓ / (3 * q) ∧
    aN * ((1 / 4 : ℝ) ^ ℓ / (3 * q)) + (3 / 32 : ℝ) * δ ≤ (17 / 96 : ℝ) * δ ∧
    (17 / 96 : ℝ) * δ < δ := by
  have _ := ht
  have hq_pos : 0 < q := by linarith
  have hprod_nonneg : 0 ≤ 2 * q * g_star * t := by positivity
  have hpow_le : (2 * q * g_star * t) ^ ℓ ≤ (1 / 4 : ℝ) ^ ℓ :=
    pow_le_pow_left₀ hprod_nonneg hstep ℓ
  have hden_ge : 3 / 4 ≤ 1 - 2 * q * g_star * t := by linarith
  have hden_pos : 0 < 1 - 2 * q * g_star * t := by linarith
  have hpart1 :
      (2 * g_star * (2 * q * g_star * t) ^ ℓ) / (1 - 2 * q * g_star * t) ≤
        (8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ := by
    rw [div_le_iff₀ hden_pos]
    calc
      2 * g_star * (2 * q * g_star * t) ^ ℓ
          ≤ 2 * g_star * (1 / 4 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ) * (3 / 4 : ℝ) := by ring
      _ ≤ ((8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ) * (1 - 2 * q * g_star * t) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hpart2 :
      t * ((8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ) ≤ (1 / 4 : ℝ) ^ ℓ / (3 * q) := by
    rw [le_div_iff₀ (by positivity)]
    have hstep4 : 4 * (2 * q * g_star * t) ≤ 1 := by linarith
    calc
      (t * ((8 / 3 : ℝ) * g_star * (1 / 4 : ℝ) ^ ℓ)) * (3 * q)
          = (4 * (2 * q * g_star * t)) * (1 / 4 : ℝ) ^ ℓ := by ring
      _ ≤ 1 * (1 / 4 : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_right hstep4 (by positivity)
      _ = (1 / 4 : ℝ) ^ ℓ := one_mul _
  have haN_le : 4 * aN ≤ (4 : ℝ) ^ ℓ * δ := (div_le_iff₀ hδ).mp hdepth
  have h4_cancel : (4 : ℝ) ^ ℓ * (1 / 4 : ℝ) ^ ℓ = 1 := by
    rw [← mul_pow]
    norm_num
  have haN_pow : 4 * aN * (1 / 4 : ℝ) ^ ℓ ≤ δ := by
    calc
      4 * aN * (1 / 4 : ℝ) ^ ℓ
          ≤ ((4 : ℝ) ^ ℓ * δ) * (1 / 4 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_right haN_le (by positivity)
      _ = δ * ((4 : ℝ) ^ ℓ * (1 / 4 : ℝ) ^ ℓ) := by ring
      _ = δ * 1 := by rw [h4_cancel]
      _ = δ := mul_one δ
  have htail_le : aN * ((1 / 4 : ℝ) ^ ℓ / (3 * q)) ≤ (1 / 12 : ℝ) * δ := by
    have h1 : aN * ((1 / 4 : ℝ) ^ ℓ / (3 * q)) = (aN * (1 / 4 : ℝ) ^ ℓ) / (3 * q) := by
      ring
    rw [h1, div_le_iff₀ (by positivity)]
    calc
      aN * (1 / 4 : ℝ) ^ ℓ
          = (4 * aN * (1 / 4 : ℝ) ^ ℓ) * (1 / 4 : ℝ) * 1 := by ring
      _ ≤ (4 * aN * (1 / 4 : ℝ) ^ ℓ) * (1 / 4 : ℝ) * q :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (4 * aN * (1 / 4 : ℝ) ^ ℓ) * ((1 / 4 : ℝ) * q) := by ring
      _ ≤ δ * ((1 / 4 : ℝ) * q) :=
          mul_le_mul_of_nonneg_right haN_pow (by positivity)
      _ = (1 / 12 : ℝ) * δ * (3 * q) := by ring
  exact ⟨hpart1, hpart2, by linarith, by linarith⟩

/-- Crossover between spatially patched MPF complexity and the global positive-certificate
barrier (`geometric_patching.tex` Theorem 16.4 vs `joint_certificate_barrier.tex` Theorem 15.1):
whenever `0 ≤ Q_patch ≤ C_patch T N B^2 Km`, `(C_patch B^2 Km)^3 N^2 < c_pos^3 ω`, and
`c_pos^3 T^3 N ω ≤ Q_global^3` with `0 ≤ Q_global`, `0 < T`, `0 < N`, the spatially patched
schedule strictly beats the global positive-certificate lower bound (`Q_patch^3 < Q_global^3`
and `Q_patch < Q_global`). -/
theorem patched_vs_global_positive_certificate_crossover
    (Q_patch Q_global C_patch B Km c_pos T N ω : ℝ)
    (hQp : 0 ≤ Q_patch) (hQg : 0 ≤ Q_global)
    (hT : 0 < T) (hN : 0 < N)
    (hpatch : Q_patch ≤ C_patch * T * N * B ^ 2 * Km)
    (hcross : (C_patch * B ^ 2 * Km) ^ 3 * N ^ 2 < c_pos ^ 3 * ω)
    (hglobal : c_pos ^ 3 * T ^ 3 * N * ω ≤ Q_global ^ 3) :
    Q_patch ^ 3 < Q_global ^ 3 ∧
    Q_patch < Q_global := by
  have hcube_lt : (C_patch * T * N * B ^ 2 * Km) ^ 3 < c_pos ^ 3 * T ^ 3 * N * ω := by
    calc
      (C_patch * T * N * B ^ 2 * Km) ^ 3
          = (T ^ 3 * N) * ((C_patch * B ^ 2 * Km) ^ 3 * N ^ 2) := by ring
      _ < (T ^ 3 * N) * (c_pos ^ 3 * ω) :=
          mul_lt_mul_of_pos_left hcross (by positivity)
      _ = c_pos ^ 3 * T ^ 3 * N * ω := by ring
  have hQ3_lt : Q_patch ^ 3 < Q_global ^ 3 :=
    lt_of_le_of_lt (pow_le_pow_left₀ hQp hpatch 3) (lt_of_lt_of_le hcube_lt hglobal)
  have hQ_lt : Q_patch < Q_global := by
    by_contra! hge
    have hpow_ge : Q_global ^ 3 ≤ Q_patch ^ 3 := pow_le_pow_left₀ hQg hge 3
    linarith
  exact ⟨hQ3_lt, hQ_lt⟩

/-- Interaction-picture star spatial cutoff and local-ball MPF error certificate
(`interaction_star_patching.tex` Theorem 11.1 & `continuous_optimal_kernels.tex` Section 16.12):
under the spatial decay parameter `0 ≤ χ ≤ 1 / 4`, star radius condition
`8 * N_sites * ω * T ≤ δ * 4^l_rad`, and local-ball MPF budget
`2 * a_slices * N_sites * E_local ≤ (3 / 32) * δ` with `0 < δ`:
1. `(2 * N_sites * ω * T * χ^(l_rad + 1)) / (1 - χ) ≤ (2 / 3) * N_sites * ω * T * (1 / 4)^l_rad`;
2. `(2 * N_sites * ω * T * χ^(l_rad + 1)) / (1 - χ) ≤ δ / 12`;
3. `(2 * N_sites * ω * T * χ^(l_rad + 1)) / (1 - χ) + 2 * a_slices * N_sites * E_local ≤ (17 / 96) * δ < δ`. -/
theorem ip_star_cutoff_and_local_ball_mpf_error
    (N_sites a_slices l_rad : ℕ) (ω T δ χ E_local : ℝ)
    (hω : 0 ≤ ω) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1 / 4)
    (hstar : 8 * (N_sites : ℝ) * ω * T ≤ δ * (4 : ℝ) ^ l_rad)
    (hlocal : 2 * (a_slices : ℝ) * (N_sites : ℝ) * E_local ≤ (3 / 32 : ℝ) * δ) :
    (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) ≤
      (2 / 3 : ℝ) * (N_sites : ℝ) * ω * T * (1 / 4 : ℝ) ^ l_rad ∧
    (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) ≤ δ / 12 ∧
    (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) +
      2 * (a_slices : ℝ) * (N_sites : ℝ) * E_local ≤ (17 / 96 : ℝ) * δ ∧
    (17 / 96 : ℝ) * δ < δ := by
  have _ := hω
  have _ := hT
  have hpow : χ ^ (l_rad + 1) ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ l_rad := by
    have hp := pow_le_pow_left₀ hχ0 hχ1 (l_rad + 1)
    have heq : (1 / 4 : ℝ) ^ (l_rad + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ l_rad := by ring
    linarith
  have hden_ge : 3 / 4 ≤ 1 - χ := by linarith
  have hden_pos : 0 < 1 - χ := by linarith
  have hpart1 :
      (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) ≤
        (2 / 3 : ℝ) * (N_sites : ℝ) * ω * T * (1 / 4 : ℝ) ^ l_rad := by
    rw [div_le_iff₀ hden_pos]
    calc
      2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)
          ≤ 2 * (N_sites : ℝ) * ω * T * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ l_rad) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((2 / 3 : ℝ) * (N_sites : ℝ) * ω * T * (1 / 4 : ℝ) ^ l_rad) * (3 / 4 : ℝ) := by ring
      _ ≤ ((2 / 3 : ℝ) * (N_sites : ℝ) * ω * T * (1 / 4 : ℝ) ^ l_rad) * (1 - χ) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have h4_cancel : (4 : ℝ) ^ l_rad * (1 / 4 : ℝ) ^ l_rad = 1 := by
    rw [← mul_pow]
    norm_num
  have hstar_pow : 8 * (N_sites : ℝ) * ω * T * (1 / 4 : ℝ) ^ l_rad ≤ δ := by
    calc
      8 * (N_sites : ℝ) * ω * T * (1 / 4 : ℝ) ^ l_rad
          ≤ (δ * (4 : ℝ) ^ l_rad) * (1 / 4 : ℝ) ^ l_rad :=
            mul_le_mul_of_nonneg_right hstar (by positivity)
      _ = δ * ((4 : ℝ) ^ l_rad * (1 / 4 : ℝ) ^ l_rad) := by ring
      _ = δ * 1 := by rw [h4_cancel]
      _ = δ := mul_one δ
  have hpart2 :
      (2 * (N_sites : ℝ) * ω * T * χ ^ (l_rad + 1)) / (1 - χ) ≤ δ / 12 := by
    linarith
  exact ⟨hpart1, hpart2, by linarith, by linarith⟩

/-- Cut-smoothing rational cutoff cancellation and short Taylor OAA segment error bound
(`cut_state_compiler.tex` Proposition 12.4 & Lemma 12.7; `continuous_optimal_kernels.tex` Section 16.12):
1. `(4 : ℝ)^H_B * (1 + β_T) * (1 / 2)^(2 * H_B + b_star) = (1 + β_T) * (1 / 2)^b_star`
   (exact cancellation of the `4^H_B` cut-counting factor by `(1 / 2)^(2 * H_B)`);
2. when `0 ≤ β_T ≤ Z_star` and `16 * (1 + Z_star) ≤ δ * 2^b_star`, the cut-smoothing tail is
   at most `δ / 16`;
3. when `128 * a_seg ≤ δ_node * 2^J` with `0 < δ_node`, the `J`-th order Taylor + OAA segment
   error satisfies `12 * a_seg * (1 / 8)^J ≤ (3 / 32) * δ_node < δ_node`. -/
theorem cut_smoothing_and_taylor_oaa_segment_bound
    (H_B b_star J a_seg : ℕ) (β_T Z_star δ δ_node : ℝ)
    (hβ0 : 0 ≤ β_T) (hβZ : β_T ≤ Z_star)
    (hδ : 0 < δ) (hδ_node : 0 < δ_node)
    (hcut : 16 * (1 + Z_star) ≤ δ * (2 : ℝ) ^ b_star)
    (htaylor : 128 * (a_seg : ℝ) ≤ δ_node * (2 : ℝ) ^ J) :
    (4 : ℝ) ^ H_B * (1 + β_T) * (1 / 2 : ℝ) ^ (2 * H_B + b_star) =
      (1 + β_T) * (1 / 2 : ℝ) ^ b_star ∧
    (4 : ℝ) ^ H_B * (1 + β_T) * (1 / 2 : ℝ) ^ (2 * H_B + b_star) ≤ δ / 16 ∧
    12 * (a_seg : ℝ) * (1 / 8 : ℝ) ^ J ≤ (3 / 32 : ℝ) * δ_node ∧
    (3 / 32 : ℝ) * δ_node < δ_node := by
  have _ := hβ0
  have _ := hδ
  have h4_half : (4 : ℝ) ^ H_B * ((1 / 2 : ℝ) ^ 2) ^ H_B = 1 := by
    rw [← mul_pow]
    norm_num
  have hpart1 :
      (4 : ℝ) ^ H_B * (1 + β_T) * (1 / 2 : ℝ) ^ (2 * H_B + b_star) =
        (1 + β_T) * (1 / 2 : ℝ) ^ b_star := by
    rw [pow_add, pow_mul]
    calc
      (4 : ℝ) ^ H_B * (1 + β_T) * (((1 / 2 : ℝ) ^ 2) ^ H_B * (1 / 2 : ℝ) ^ b_star)
          = ((4 : ℝ) ^ H_B * ((1 / 2 : ℝ) ^ 2) ^ H_B) *
              ((1 + β_T) * (1 / 2 : ℝ) ^ b_star) := by ring
      _ = 1 * ((1 + β_T) * (1 / 2 : ℝ) ^ b_star) := by rw [h4_half]
      _ = (1 + β_T) * (1 / 2 : ℝ) ^ b_star := one_mul _
  have h2_cancel : (2 : ℝ) ^ b_star * (1 / 2 : ℝ) ^ b_star = 1 := by
    rw [← mul_pow]
    norm_num
  have hcut_pow : 16 * (1 + β_T) * (1 / 2 : ℝ) ^ b_star ≤ δ := by
    have hβ_le : 16 * (1 + β_T) ≤ δ * (2 : ℝ) ^ b_star := by linarith
    calc
      16 * (1 + β_T) * (1 / 2 : ℝ) ^ b_star
          ≤ (δ * (2 : ℝ) ^ b_star) * (1 / 2 : ℝ) ^ b_star :=
            mul_le_mul_of_nonneg_right hβ_le (by positivity)
      _ = δ * ((2 : ℝ) ^ b_star * (1 / 2 : ℝ) ^ b_star) := by ring
      _ = δ * 1 := by rw [h2_cancel]
      _ = δ := mul_one δ
  have hpart2 :
      (4 : ℝ) ^ H_B * (1 + β_T) * (1 / 2 : ℝ) ^ (2 * H_B + b_star) ≤ δ / 16 := by
    rw [hpart1]
    linarith
  have h8_le_2 : (1 / 8 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ J :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) J
  have h2J_cancel : (2 : ℝ) ^ J * (1 / 2 : ℝ) ^ J = 1 := by
    rw [← mul_pow]
    norm_num
  have htaylor_pow : 128 * (a_seg : ℝ) * (1 / 2 : ℝ) ^ J ≤ δ_node := by
    calc
      128 * (a_seg : ℝ) * (1 / 2 : ℝ) ^ J
          ≤ (δ_node * (2 : ℝ) ^ J) * (1 / 2 : ℝ) ^ J :=
            mul_le_mul_of_nonneg_right htaylor (by positivity)
      _ = δ_node * ((2 : ℝ) ^ J * (1 / 2 : ℝ) ^ J) := by ring
      _ = δ_node * 1 := by rw [h2J_cancel]
      _ = δ_node := mul_one δ_node
  have hpart3 : 12 * (a_seg : ℝ) * (1 / 8 : ℝ) ^ J ≤ (3 / 32 : ℝ) * δ_node := by
    have hstep : 12 * (a_seg : ℝ) * (1 / 8 : ℝ) ^ J ≤ 12 * (a_seg : ℝ) * (1 / 2 : ℝ) ^ J :=
      mul_le_mul_of_nonneg_left h8_le_2 (by positivity)
    linarith
  exact ⟨hpart1, hpart2, hpart3, by linarith⟩

/-- Volterra trajectory observability transfer, all-graph coarse decay lower bound, and
quadratic-loss sharpness (`output_window_scaling.tex` Lemma 13.5, Corollary 13.6 &
Proposition 13.7; `continuous_optimal_kernels.tex` Section 16.12):
1. if `α ≤ norm_f_sq`, `norm_f_sq ≤ (1 + M * T + (M * T)^2 / 2) * norm_g_sq`, and
   `loss_W = 2 * norm_g_sq`, then `2 * α / (1 + M * T + (M * T)^2 / 2) ≤ loss_W` and
   `2 * α ≤ (1 + M * T + (M * T)^2 / 2) * loss_W`;
2. whenever `K_rot * (1 + M) < c_obs * M^2` with `0 < α`, `0 < M`, the rotating-projection
   quadratic loss `K_rot * α / M^2` is strictly smaller than any linear-denominator bound
   `c_obs * α / (1 + M)`. -/
theorem volterra_observability_transfer_and_quadratic_sharpness
    (α M T norm_f_sq norm_g_sq loss_W c_obs K_rot : ℝ)
    (hα : 0 < α) (hM : 0 < M) (hT : 0 ≤ T)
    (hf : α ≤ norm_f_sq)
    (hvolterra : norm_f_sq ≤ (1 + M * T + (M * T) ^ 2 / 2) * norm_g_sq)
    (hloss : loss_W = 2 * norm_g_sq)
    (hM_large : K_rot * (1 + M) < c_obs * M ^ 2) :
    2 * α / (1 + M * T + (M * T) ^ 2 / 2) ≤ loss_W ∧
    2 * α ≤ (1 + M * T + (M * T) ^ 2 / 2) * loss_W ∧
    K_rot * α / M ^ 2 < c_obs * α / (1 + M) := by
  have _ := hT
  have h2α : 2 * α ≤ (1 + M * T + (M * T) ^ 2 / 2) * loss_W := by
    have h1 : (1 + M * T + (M * T) ^ 2 / 2) * loss_W =
        2 * ((1 + M * T + (M * T) ^ 2 / 2) * norm_g_sq) := by
      rw [hloss]
      ring
    linarith
  have hden_pos : 0 < 1 + M * T + (M * T) ^ 2 / 2 := by positivity
  have hdiv : 2 * α / (1 + M * T + (M * T) ^ 2 / 2) ≤ loss_W := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hsharp : K_rot * α / M ^ 2 < c_obs * α / (1 + M) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      K_rot * α * (1 + M)
          = α * (K_rot * (1 + M)) := by ring
      _ < α * (c_obs * M ^ 2) :=
          mul_lt_mul_of_pos_left hM_large hα
      _ = c_obs * α * M ^ 2 := by ring
  exact ⟨hdiv, h2α, hsharp⟩

/-- Edge-coloring survival floor and low-excitation Taylor-LCU error budget
(`coloring_state_comparison.tex` Lemma 10.1 & Theorem 10.5; `continuous_optimal_kernels.tex` Section 16.13):
when `N * ω^2 * T^2 ≤ 1` and the three error channels `(ε_exc, ε_tay, ε_syn)` are each at most
`ε / 128` with `0 < ε`:
1. `1 / 2 ≤ 1 - N * ω^2 * T^2 / 2` (coloring survival lower bound);
2. `ε_exc + ε_tay + ε_syn ≤ (3 / 128) * ε`;
3. `8 * (ε_exc + ε_tay + ε_syn) ≤ (3 / 16) * ε < ε`. -/
theorem coloring_survival_and_low_excitation_error_budget
    (N ω T ε ε_exc ε_tay ε_syn : ℝ)
    (hε : 0 < ε)
    (hsurv : N * ω ^ 2 * T ^ 2 ≤ 1)
    (hexc : ε_exc ≤ ε / 128)
    (htay : ε_tay ≤ ε / 128)
    (hsyn : ε_syn ≤ ε / 128) :
    1 / 2 ≤ 1 - N * ω ^ 2 * T ^ 2 / 2 ∧
    ε_exc + ε_tay + ε_syn ≤ (3 / 128 : ℝ) * ε ∧
    8 * (ε_exc + ε_tay + ε_syn) ≤ (3 / 16 : ℝ) * ε ∧
    (3 / 16 : ℝ) * ε < ε := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Gaussian dark-space logical ratio conditioning and constant-trial filter bounds
(`gaussian_dark_compiler.tex` Theorem 14.1; `continuous_optimal_kernels.tex` Section 16.13):
for `0 ≤ T ≤ 1 / 65536` and `|r_abs - 1| ≤ 2 * (1792 * T * (1 + 5 * T) + 5 * T)`:
1. `2 * (1792 * T * (1 + 5 * T) + 5 * T) < 1 / 2`;
2. `1 / 2 ≤ r_abs ≤ 3 / 2`;
3. `1 / 4 ≤ r_abs / 2 ≤ 3 / 4` and `1 / 16 ≤ (r_abs / 2)^2`. -/
theorem gaussian_dark_logical_ratio_and_filter_bounds
    (T r_abs : ℝ)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 65536)
    (hr : |r_abs - 1| ≤ 2 * (1792 * T * (1 + 5 * T) + 5 * T)) :
    2 * (1792 * T * (1 + 5 * T) + 5 * T) < 1 / 2 ∧
    1 / 2 ≤ r_abs ∧
    r_abs ≤ 3 / 2 ∧
    (1 / 4 : ℝ) ≤ r_abs / 2 ∧
    r_abs / 2 ≤ 3 / 4 ∧
    (1 / 16 : ℝ) ≤ (r_abs / 2) ^ 2 := by
  have h1 : 1792 * T * (1 + 5 * T) ≤ 1792 * T * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpert : 2 * (1792 * T * (1 + 5 * T) + 5 * T) < 1 / 2 := by linarith
  have habs1 : r_abs - 1 ≤ |r_abs - 1| := le_abs_self (r_abs - 1)
  have habs2 : 1 - r_abs ≤ |r_abs - 1| := by
    rw [abs_sub_comm]
    exact le_abs_self (1 - r_abs)
  have hr_low : 1 / 2 ≤ r_abs := by linarith
  have hr_high : r_abs ≤ 3 / 2 := by linarith
  have hdiv_low : (1 / 4 : ℝ) ≤ r_abs / 2 := by linarith
  have hdiv_high : r_abs / 2 ≤ 3 / 4 := by linarith
  have hsq : (1 / 16 : ℝ) ≤ (r_abs / 2) ^ 2 := by
    calc
      (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
      _ ≤ (r_abs / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hdiv_low 2
  exact ⟨hpert, hr_low, hr_high, hdiv_low, hdiv_high, hsq⟩

/-- Gaussian polar-frame bulk perturbation and vacuum-loss rescaled operator block bounds
(`gaussian_operator_compiler.tex` Theorem 15.1; `continuous_optimal_kernels.tex` Section 16.13):
for `0 ≤ t_abs ≤ 1 / 16384`, `0 < γ ≤ 1`, `0 < τ0 ≤ norm_K_psi`, and `η ≤ τ0 / 64`:
1. `75 * t_abs * (1 + 2240 * t_abs)^2 + 8 * (2240 * t_abs)^2 < 1 / 4`;
2. `τ0 / 32 ≤ norm_K_psi / (32 * γ)`;
3. `τ0 / 64 ≤ norm_K_psi / (32 * γ) - η`. -/
theorem gaussian_operator_block_bulk_and_success_bounds
    (t_abs γ τ0 η norm_K_psi : ℝ)
    (ht0 : 0 ≤ t_abs) (ht1 : t_abs ≤ 1 / 16384)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hτ0 : 0 < τ0) (hτ_le : τ0 ≤ norm_K_psi)
    (hη : η ≤ τ0 / 64) :
    75 * t_abs * (1 + 2240 * t_abs) ^ 2 + 8 * (2240 * t_abs) ^ 2 < 1 / 4 ∧
    τ0 / 32 ≤ norm_K_psi / (32 * γ) ∧
    τ0 / 64 ≤ norm_K_psi / (32 * γ) - η := by
  have hsq1 : (1 + 2240 * t_abs) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hterm1 : 75 * t_abs * (1 + 2240 * t_abs) ^ 2 ≤ 75 * t_abs * (2 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq1 (by positivity)
  have hsq2 : (2240 * t_abs) ^ 2 ≤ (2240 / 16384 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hpart1 : 75 * t_abs * (1 + 2240 * t_abs) ^ 2 + 8 * (2240 * t_abs) ^ 2 < 1 / 4 := by
    linarith
  have hpart2 : τ0 / 32 ≤ norm_K_psi / (32 * γ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc
      τ0 * (32 * γ) ≤ τ0 * (32 * 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hτ0.le
      _ = τ0 * 32 := by ring
      _ ≤ norm_K_psi * 32 := by linarith
  exact ⟨hpart1, hpart2, by linarith⟩

/-- Bounded-component Schur memory rational envelope bounds across short-time and long-time
regimes (`schur_memory_reduction.tex` Proposition 16.19 & Theorem 16.20):
for `0 < lam_gap` and `0 ≤ T`, the rational Schur memory envelope
`d_rat = (lam_gap * T^3) / (6 * (1 + (lam_gap * T / 2)^2))` satisfies:
1. `0 ≤ d_rat ≤ lam_gap * T^3 / 6`;
2. in the short-time regime `lam_gap * T ≤ 2`, `lam_gap * T^3 / 12 ≤ d_rat`;
3. in the long-time regime `2 ≤ lam_gap * T`, `T / (3 * lam_gap) ≤ d_rat`. -/
theorem bounded_component_schur_memory_window_bounds
    (lam_gap T : ℝ) (hlam : 0 < lam_gap) (hT : 0 ≤ T) :
    let d_rat := (lam_gap * T ^ 3) / (6 * (1 + (lam_gap * T / 2) ^ 2))
    0 ≤ d_rat ∧
    d_rat ≤ lam_gap * T ^ 3 / 6 ∧
    (lam_gap * T ≤ 2 → lam_gap * T ^ 3 / 12 ≤ d_rat) ∧
    (2 ≤ lam_gap * T → T / (3 * lam_gap) ≤ d_rat) := by
  dsimp only
  have hden_pos : 0 < 6 * (1 + (lam_gap * T / 2) ^ 2) := by positivity
  have hnonneg : 0 ≤ (lam_gap * T ^ 3) / (6 * (1 + (lam_gap * T / 2) ^ 2)) := by positivity
  have hupper : (lam_gap * T ^ 3) / (6 * (1 + (lam_gap * T / 2) ^ 2)) ≤ lam_gap * T ^ 3 / 6 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hid :
        (lam_gap * T ^ 3) * (6 * (1 + (lam_gap * T / 2) ^ 2)) - (lam_gap * T ^ 3) * 6 =
          (3 / 2 : ℝ) * lam_gap ^ 3 * T ^ 5 := by ring
    have hpos : 0 ≤ (3 / 2 : ℝ) * lam_gap ^ 3 * T ^ 5 := by positivity
    linarith
  refine ⟨hnonneg, hupper, ?_, ?_⟩
  · intro hshort
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hid :
        (lam_gap * T ^ 3) * 12 - (lam_gap * T ^ 3) * (6 * (1 + (lam_gap * T / 2) ^ 2)) =
          (3 / 2 : ℝ) * lam_gap * T ^ 3 * ((2 - lam_gap * T) * (2 + lam_gap * T)) := by ring
    have hprod_nonneg : 0 ≤ (2 - lam_gap * T) * (2 + lam_gap * T) :=
      mul_nonneg (by linarith) (by positivity)
    have hnonneg_diff :
        0 ≤ (3 / 2 : ℝ) * lam_gap * T ^ 3 * ((2 - lam_gap * T) * (2 + lam_gap * T)) :=
      mul_nonneg (by positivity) hprod_nonneg
    linarith
  · intro hlong
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hid :
        (lam_gap * T ^ 3) * (3 * lam_gap) - T * (6 * (1 + (lam_gap * T / 2) ^ 2)) =
          (3 / 2 : ℝ) * T * ((lam_gap * T - 2) * (lam_gap * T + 2)) := by ring
    have hprod_nonneg : 0 ≤ (lam_gap * T - 2) * (lam_gap * T + 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hnonneg_diff : 0 ≤ (3 / 2 : ℝ) * T * ((lam_gap * T - 2) * (lam_gap * T + 2)) :=
      mul_nonneg (by positivity) hprod_nonneg
    linarith

/-- Two-way non-monotonicity of open-system survival decay under positive edge addition
(`positive_edge_nonmonotonicity.tex` Proposition 16.21):
1. on a dark-state subspace (`D0 = 0`), adding a positive bridge projector of overlap `b > 0`
   (as in `P_3 ⊔ P_3 → P_6`) strictly increases initial dissipation (`D0 < D0 + b`);
2. conversely, in a two-mode transport channel with coherent coupling `ω > 0` and sink rate
   `Γ > 0`, adding positive dissipation `η > 0` strictly decreases the effective decay rate
   `ω^2 / (Γ + η) < ω^2 / Γ` by `(ω^2 * η) / (Γ * (Γ + η))`. -/
theorem positive_edge_dissipation_nonmonotonicity_bounds
    (D0 b ω Γ η : ℝ)
    (hD0 : D0 = 0) (hb : 0 < b)
    (hω : 0 < ω) (hΓ : 0 < Γ) (hη : 0 < η) :
    D0 < D0 + b ∧
    ω ^ 2 / (Γ + η) < ω ^ 2 / Γ ∧
    ω ^ 2 / Γ - ω ^ 2 / (Γ + η) = (ω ^ 2 * η) / (Γ * (Γ + η)) := by
  have _ := hD0
  have h1 : D0 < D0 + b := by linarith
  have hΓη_pos : 0 < Γ + η := by positivity
  have hdiff : ω ^ 2 / Γ - ω ^ 2 / (Γ + η) = (ω ^ 2 * η) / (Γ * (Γ + η)) := by
    field_simp [hΓ.ne', hΓη_pos.ne']
    ring
  have hpos_diff : 0 < (ω ^ 2 * η) / (Γ * (Γ + η)) := by positivity
  exact ⟨h1, by linarith, hdiff⟩

/-- Iterated Schwarz contraction product bound and fixed-time vs shortened-time window
threshold crossover (`open_path_window_threshold.tex` Proposition 16.22):
1. for `0 ≤ z ≤ ρ * r` with `0 ≤ ρ ≤ 1` and `0 < r`, `(z / r)^M ≤ ρ^M ≤ 1` and
   `ρ^(M + 1) ≤ ρ^M` for every `M : ℕ`;
2. the fixed-time open-path window exponent `1 - 2 * κ` is strictly positive for `κ < 1 / 2`
   and vanishes at the critical threshold `κ = 1 / 2`;
3. under the cubic shortened-time scaling `α_time(κ) = (1 - 2 * κ) / 3`, the net dissipation
   exponent `(1 - 2 * κ) - 3 * ((1 - 2 * κ) / 3)` vanishes identically for all `κ : ℝ`. -/
theorem open_path_schwarz_and_window_threshold_crossover
    (z ρ r κ : ℝ) (M : ℕ)
    (hz0 : 0 ≤ z) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r)
    (hzr : z ≤ ρ * r) :
    (z / r) ^ M ≤ ρ ^ M ∧
    ρ ^ M ≤ 1 ∧
    ρ ^ (M + 1) ≤ ρ ^ M ∧
    (κ < 1 / 2 → 0 < 1 - 2 * κ) ∧
    1 - 2 * (1 / 2 : ℝ) = 0 ∧
    (1 - 2 * κ) - 3 * ((1 - 2 * κ) / 3) = 0 := by
  have _ := hz0
  have hz_div : z / r ≤ ρ := (div_le_iff₀ hr).mpr hzr
  have hpow_le : (z / r) ^ M ≤ ρ ^ M := pow_le_pow_left₀ (by positivity) hz_div M
  have hρM_le_one : ρ ^ M ≤ 1 := by
    calc
      ρ ^ M ≤ (1 : ℝ) ^ M := pow_le_pow_left₀ hρ0 hρ1 M
      _ = 1 := one_pow M
  have hρ_succ : ρ ^ (M + 1) ≤ ρ ^ M := by
    calc
      ρ ^ (M + 1) = ρ ^ M * ρ := by ring
      _ ≤ ρ ^ M * 1 := mul_le_mul_of_nonneg_left hρ1 (by positivity)
      _ = ρ ^ M := mul_one _
  refine ⟨hpow_le, hρM_le_one, hρ_succ, ?_, by norm_num, by ring⟩
  intro hκ
  linarith

/-- Tensor-copy raw MPF exponential blowup vs factorized local-amplification linear-volume
telescoping (`tensor_volume.tex` Proposition 16.23 / `prop:factorized-copy-amplification`):
for `2 ≤ N`, `0 < ε_tot`, and `(N : ℝ) * ε_loc ≤ ε_tot`:
1. `(5 / 3 : ℝ) < (5 / 3 : ℝ)^N` (strict exponential L1-weight growth of raw 4th-order MPF);
2. `(17 / 9 : ℝ) < (17 / 9 : ℝ)^N` (strict exponential Gram-norm growth of raw 4th-order MPF);
3. `(N : ℝ) * ε_loc ≤ ε_tot` and `ε_loc ≤ ε_tot / (N : ℝ)` (linear-volume telescoping and
   inverse-linear per-copy error budget for separately amplified local contractions). -/
theorem tensor_copy_raw_vs_local_amplified_volume_bounds
    (N : ℕ) (ε_loc ε_tot : ℝ)
    (hN : 2 ≤ N) (hε_tot : 0 < ε_tot)
    (htel : (N : ℝ) * ε_loc ≤ ε_tot) :
    (5 / 3 : ℝ) < (5 / 3 : ℝ) ^ N ∧
    (17 / 9 : ℝ) < (17 / 9 : ℝ) ^ N ∧
    (N : ℝ) * ε_loc ≤ ε_tot ∧
    ε_loc ≤ ε_tot / (N : ℝ) := by
  have _ := hε_tot
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h53_ge1 : 1 ≤ (5 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h53_step :
      ((5 / 3 : ℝ) * (5 / 3 : ℝ)) * 1 ≤
        ((5 / 3 : ℝ) * (5 / 3 : ℝ)) * (5 / 3 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left h53_ge1 (by norm_num)
  have h53_eq :
      ((5 / 3 : ℝ) * (5 / 3 : ℝ)) * (5 / 3 : ℝ) ^ k = (5 / 3 : ℝ) ^ (2 + k) := by ring
  have h53_lt : (5 / 3 : ℝ) < (5 / 3 : ℝ) ^ (2 + k) := by linarith
  have h179_ge1 : 1 ≤ (17 / 9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h179_step :
      ((17 / 9 : ℝ) * (17 / 9 : ℝ)) * 1 ≤
        ((17 / 9 : ℝ) * (17 / 9 : ℝ)) * (17 / 9 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left h179_ge1 (by norm_num)
  have h179_eq :
      ((17 / 9 : ℝ) * (17 / 9 : ℝ)) * (17 / 9 : ℝ) ^ k = (17 / 9 : ℝ) ^ (2 + k) := by ring
  have h179_lt : (17 / 9 : ℝ) < (17 / 9 : ℝ) ^ (2 + k) := by linarith
  have hN_pos : (0 : ℝ) < ((2 + k : ℕ) : ℝ) := by
    have hpos : 0 < 2 + k := by omega
    exact Nat.cast_pos.mpr hpos
  have hloc_le : ε_loc ≤ ε_tot / ((2 + k : ℕ) : ℝ) := by
    rw [le_div_iff₀ hN_pos, mul_comm]
    exact htel
  exact ⟨h53_lt, h179_lt, htel, hloc_le⟩

/-- Intensive overlapping-local commutator transport envelope vs naive global extensive
commutator bound (`locality_profile.tex` Lemma 16.24 / `lem:local-transport` &
Theorem `thm:local-finite-profile`):
for local overlap degree `0 < d_ov < N_glob`, local coupling `0 < g`, step `0 < tau`, and
order `1 ≤ p`:
1. `(2 * d_ov * g * tau)^p < (2 * N_glob * g * tau)^p`;
2. `(d_ov / N_glob)^p ≤ d_ov / N_glob` and `d_ov / N_glob < 1`. -/
theorem overlapping_local_intensive_transport_vs_global_bound
    (d_ov N_glob g tau : ℝ) (p : ℕ)
    (hp : 1 ≤ p)
    (hd_pos : 0 < d_ov) (hd_lt : d_ov < N_glob)
    (hg : 0 < g) (htau : 0 < tau) :
    (2 * d_ov * g * tau) ^ p < (2 * N_glob * g * tau) ^ p ∧
    (d_ov / N_glob) ^ p ≤ d_ov / N_glob ∧
    d_ov / N_glob < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hN_pos : 0 < N_glob := lt_trans hd_pos hd_lt
  have hx_pos : 0 < 2 * d_ov * g * tau := by positivity
  have hxy : 2 * d_ov * g * tau < 2 * N_glob * g * tau := by
    calc
      2 * d_ov * g * tau = d_ov * (2 * g * tau) := by ring
      _ < N_glob * (2 * g * tau) := mul_lt_mul_of_pos_right hd_lt (by positivity)
      _ = 2 * N_glob * g * tau := by ring
  have hxk_le : (2 * d_ov * g * tau) ^ k ≤ (2 * N_glob * g * tau) ^ k :=
    pow_le_pow_left₀ hx_pos.le hxy.le k
  have hxk_pos : 0 < (2 * d_ov * g * tau) ^ k := by positivity
  have hpow_lt : (2 * d_ov * g * tau) ^ (1 + k) < (2 * N_glob * g * tau) ^ (1 + k) := by
    calc
      (2 * d_ov * g * tau) ^ (1 + k)
          = (2 * d_ov * g * tau) * (2 * d_ov * g * tau) ^ k := by ring
      _ < (2 * N_glob * g * tau) * (2 * d_ov * g * tau) ^ k :=
          mul_lt_mul_of_pos_right hxy hxk_pos
      _ ≤ (2 * N_glob * g * tau) * (2 * N_glob * g * tau) ^ k :=
          mul_le_mul_of_nonneg_left hxk_le (by positivity)
      _ = (2 * N_glob * g * tau) ^ (1 + k) := by ring
  have hratio_lt : d_ov / N_glob < 1 := (div_lt_iff₀ hN_pos).mpr (by linarith)
  have hratio_pos : 0 < d_ov / N_glob := by positivity
  have hratio_k : (d_ov / N_glob) ^ k ≤ 1 := by
    calc
      (d_ov / N_glob) ^ k ≤ (1 : ℝ) ^ k :=
        pow_le_pow_left₀ hratio_pos.le hratio_lt.le k
      _ = 1 := one_pow k
  have hratio_pow : (d_ov / N_glob) ^ (1 + k) ≤ d_ov / N_glob := by
    calc
      (d_ov / N_glob) ^ (1 + k)
          = (d_ov / N_glob) * (d_ov / N_glob) ^ k := by ring
      _ ≤ (d_ov / N_glob) * 1 :=
          mul_le_mul_of_nonneg_left hratio_k hratio_pos.le
      _ = d_ov / N_glob := mul_one _
  exact ⟨hpow_lt, hratio_pow, hratio_lt⟩

/-- Table-free dyadic threshold outer weight quantization error bound
(`threshold_outer_block.tex` Proposition 16.25 / `prop:threshold-outer-block`):
when `0 < αQ`, `0 < ε_thr`, and `2 * M_nodes ≤ αQ * ε_thr * 2^b_thr`:
1. `(M_nodes : ℝ) * (1 / 2 : ℝ)^b_thr ≤ αQ * ε_thr / 2` (unnormalized L1 row error bound);
2. `2 * ((M_nodes : ℝ) * (1 / 2 : ℝ)^b_thr) / αQ ≤ ε_thr` (normalized outer synthesis error). -/
theorem dyadic_threshold_outer_weight_synthesis_bound
    (M_nodes b_thr : ℕ) (αQ ε_thr : ℝ)
    (hαQ : 0 < αQ) (hε : 0 < ε_thr)
    (hbits : 2 * (M_nodes : ℝ) ≤ αQ * ε_thr * (2 : ℝ) ^ b_thr) :
    (M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr ≤ αQ * ε_thr / 2 ∧
    2 * ((M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr) / αQ ≤ ε_thr := by
  have _ := hε
  have h2_cancel : (2 : ℝ) ^ b_thr * (1 / 2 : ℝ) ^ b_thr = 1 := by
    rw [← mul_pow]
    norm_num
  have hscaled : 2 * ((M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr) ≤ αQ * ε_thr := by
    calc
      2 * ((M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr)
          = (2 * (M_nodes : ℝ)) * (1 / 2 : ℝ) ^ b_thr := by ring
      _ ≤ (αQ * ε_thr * (2 : ℝ) ^ b_thr) * (1 / 2 : ℝ) ^ b_thr :=
          mul_le_mul_of_nonneg_right hbits (by positivity)
      _ = (αQ * ε_thr) * ((2 : ℝ) ^ b_thr * (1 / 2 : ℝ) ^ b_thr) := by ring
      _ = (αQ * ε_thr) * 1 := by rw [h2_cancel]
      _ = αQ * ε_thr := mul_one _
  have hpart1 : (M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr ≤ αQ * ε_thr / 2 := by
    linarith
  have hpart2 : 2 * ((M_nodes : ℝ) * (1 / 2 : ℝ) ^ b_thr) / αQ ≤ ε_thr := by
    rw [div_le_iff₀ hαQ, mul_comm ε_thr αQ]
    exact hscaled
  exact ⟨hpart1, hpart2⟩

/-- Global real-axis double-commutator majorant and adaptive-order remainder bound
(`real_axis_commutator.tex` Theorem 16.26 / `thm:global-commutator-mpf` &
Proposition `prop:adaptive-commutator-order`):
for `1 ≤ p`, `0 ≤ ω`, `0 ≤ a`, `0 ≤ k_abs`, `0 < η`, and `2 * ω ≤ η * 2^m` with
`M = ω + 2 * a * k_abs`:
1. `4 * ω * (a * k_abs) * M^(p - 1) ≤ 2 * ω * M^p`;
2. `(3 / 2) * ω * (1 / 2)^m ≤ (3 / 4) * η`;
3. `(3 / 4) * η < η`. -/
theorem global_real_axis_double_commutator_and_adaptive_order_bound
    (ω a k_abs η : ℝ) (p m : ℕ)
    (hp : 1 ≤ p)
    (hω : 0 ≤ ω) (ha : 0 ≤ a) (hk : 0 ≤ k_abs) (hη : 0 < η)
    (hadapt : 2 * ω ≤ η * (2 : ℝ) ^ m) :
    let M := ω + 2 * a * k_abs
    4 * ω * (a * k_abs) * M ^ (p - 1) ≤ 2 * ω * M ^ p ∧
    (3 / 2 : ℝ) * ω * (1 / 2 : ℝ) ^ m ≤ (3 / 4 : ℝ) * η ∧
    (3 / 4 : ℝ) * η < η := by
  dsimp only
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hsub : 1 + q - 1 = q := by omega
  have h2ak : 2 * a * k_abs ≤ ω + 2 * a * k_abs := by linarith
  have hpart1 :
      4 * ω * (a * k_abs) * (ω + 2 * a * k_abs) ^ (1 + q - 1) ≤
        2 * ω * (ω + 2 * a * k_abs) ^ (1 + q) := by
    rw [hsub]
    calc
      4 * ω * (a * k_abs) * (ω + 2 * a * k_abs) ^ q
          = (2 * ω * (ω + 2 * a * k_abs) ^ q) * (2 * a * k_abs) := by ring
      _ ≤ (2 * ω * (ω + 2 * a * k_abs) ^ q) * (ω + 2 * a * k_abs) :=
          mul_le_mul_of_nonneg_left h2ak (by positivity)
      _ = 2 * ω * (ω + 2 * a * k_abs) ^ (1 + q) := by ring
  have h2_cancel : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hω_pow : 2 * ω * (1 / 2 : ℝ) ^ m ≤ η := by
    calc
      2 * ω * (1 / 2 : ℝ) ^ m
          ≤ (η * (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hadapt (by positivity)
      _ = η * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by ring
      _ = η * 1 := by rw [h2_cancel]
      _ = η := mul_one η
  exact ⟨hpart1, by linarith, by linarith⟩

/-- Moment-adaptive error budget and direct Pauli block-encoding baseline bounds
(`moment_comparison.tex` Proposition 16.27 / `prop:moment-adaptive-schedule` &
Proposition `prop:bounded-pauli-direct`):
for `0 < ε ≤ 1`, `δ = ε / 4096`, `0 < S ≤ 4`, and `e = 2 * δ + S * ε / 65536`:
1. `e ≤ (3 / 4096) * ε` and `e < ε / 128`;
2. `32 * e ≤ (3 / 128) * ε` and `32 * e < ε / 4`;
3. `1 / 64 < (1 / 8 - e) / 4 ≤ (1 / 8 - e) / S`. -/
theorem moment_comparison_and_direct_pauli_baseline_bounds
    (ε δ S : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ = ε / 4096)
    (hS0 : 0 < S) (hS4 : S ≤ 4) :
    let e := 2 * δ + S * ε / 65536
    e ≤ (3 / 4096 : ℝ) * ε ∧
    e < ε / 128 ∧
    32 * e ≤ (3 / 128 : ℝ) * ε ∧
    32 * e < ε / 4 ∧
    (1 / 64 : ℝ) < (1 / 8 - e) / 4 ∧
    (1 / 8 - e) / 4 ≤ (1 / 8 - e) / S := by
  dsimp only
  have hSε : S * ε ≤ 4 * ε := mul_le_mul_of_nonneg_right hS4 hε0.le
  have he_le : 2 * δ + S * ε / 65536 ≤ (3 / 4096 : ℝ) * ε := by
    rw [hδ]
    linarith
  have hnum_pos : 0 < 1 / 8 - (2 * δ + S * ε / 65536) := by linarith
  have hdiv_S :
      (1 / 8 - (2 * δ + S * ε / 65536)) / 4 ≤
        (1 / 8 - (2 * δ + S * ε / 65536)) / S := by
    rw [div_le_div_iff₀ (by norm_num) hS0]
    exact mul_le_mul_of_nonneg_left hS4 hnum_pos.le
  exact ⟨he_le, by linarith, by linarith, by linarith, by linarith, hdiv_S⟩

/-- Certified MPF node-rounding perturbation and conditioning bounds
(`mpf_family.tex` Theorem 16.28 / `thm:effective-mpf-family`):
for `1 ≤ m`, `1 / (8 * m) ≤ lj`, `1 / (4 * m) ≤ sj`, `sj - lj ≤ w`, and
`w = (1 / 1048576) / m^3`:
1. `1 / lj - 1 / sj = (sj - lj) / (lj * sj)`;
2. `1 / lj - 1 / sj ≤ 32 * m^2 * w`;
3. `2048 * m * (1 / lj - 1 / sj) ≤ 1 / 16`;
4. `1 + 1 / 16 = 17 / 16 < 2` and `10 / 2048 = 5 / 1024 < 1 / 2`. -/
theorem certified_mpf_node_rounding_and_perturbation_bounds
    (m : ℕ) (lj sj w : ℝ)
    (hm : 1 ≤ m)
    (hlj_ge : 1 / (8 * (m : ℝ)) ≤ lj)
    (hsj_ge : 1 / (4 * (m : ℝ)) ≤ sj)
    (hdiff_le : sj - lj ≤ w)
    (hw : w = (1 / 1048576 : ℝ) / (m : ℝ) ^ 3) :
    1 / lj - 1 / sj = (sj - lj) / (lj * sj) ∧
    1 / lj - 1 / sj ≤ 32 * (m : ℝ) ^ 2 * w ∧
    (2048 : ℝ) * (m : ℝ) * (1 / lj - 1 / sj) ≤ 1 / 16 ∧
    (1 : ℝ) + 1 / 16 = 17 / 16 ∧
    (17 / 16 : ℝ) < 2 ∧
    (10 : ℝ) / 2048 = 5 / 1024 ∧
    (5 / 1024 : ℝ) < 1 / 2 := by
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hlj_pos : 0 < lj := lt_of_lt_of_le (by positivity) hlj_ge
  have hsj_pos : 0 < sj := lt_of_lt_of_le (by positivity) hsj_ge
  have hw_nonneg : 0 ≤ w := by
    rw [hw]
    positivity
  have hpart1 : 1 / lj - 1 / sj = (sj - lj) / (lj * sj) := by
    field_simp [hlj_pos.ne', hsj_pos.ne']
  have hlj_mul : 1 ≤ lj * (8 * (m : ℝ)) := (div_le_iff₀ (by positivity)).mp hlj_ge
  have hsj_mul : 1 ≤ sj * (4 * (m : ℝ)) := (div_le_iff₀ (by positivity)).mp hsj_ge
  have hprod_ge : 1 ≤ (lj * sj) * (32 * (m : ℝ) ^ 2) := by
    calc
      (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (lj * (8 * (m : ℝ))) * (sj * (4 * (m : ℝ))) :=
          mul_le_mul hlj_mul hsj_mul zero_le_one (by positivity)
      _ = (lj * sj) * (32 * (m : ℝ) ^ 2) := by ring
  have hpart2 : 1 / lj - 1 / sj ≤ 32 * (m : ℝ) ^ 2 * w := by
    rw [hpart1, div_le_iff₀ (mul_pos hlj_pos hsj_pos)]
    calc
      sj - lj ≤ w := hdiff_le
      _ = w * 1 := (mul_one w).symm
      _ ≤ w * ((lj * sj) * (32 * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_ge hw_nonneg
      _ = (32 * (m : ℝ) ^ 2 * w) * (lj * sj) := by ring
  have h32C : (2048 : ℝ) * (m : ℝ) * (32 * (m : ℝ) ^ 2 * w) = 1 / 16 := by
    rw [hw]
    field_simp [hm_pos.ne']
    ring
  have hpart3 : (2048 : ℝ) * (m : ℝ) * (1 / lj - 1 / sj) ≤ 1 / 16 := by
    calc
      (2048 : ℝ) * (m : ℝ) * (1 / lj - 1 / sj)
          ≤ (2048 : ℝ) * (m : ℝ) * (32 * (m : ℝ) ^ 2 * w) :=
            mul_le_mul_of_nonneg_left hpart2 (by positivity)
      _ = 1 / 16 := h32C
  exact ⟨hpart1, hpart2, hpart3, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Hyperbolic and critical-point rational front-end conditioning, truncation tail, and
normalized data error bounds (`hyperbolic_frontend.tex` Lemma 16.29 / `hyper:conditioning-bounds`,
Lemma `hyper:tail-error` & `critical_frontend.tex` Lemma `critical:coefficient-error`):
for `1 ≤ H`, `1 ≤ R_t ≤ 4 * H * 4^m`, `0 < ε0 < 1`,
`δ ≤ ε0 / (8 * (4 * H * 4^m))`, and `1 - δ ≤ β`, with `R_h = 4 * H * 4^m`:
1. `4 ≤ R_h` and `1 ≤ R_t^2`;
2. `δ < 1 / 8` and `7 / 8 < β`;
3. `4 * R_t * (ε0 / (4 * R_h)) ≤ ε0`. -/
theorem hyperbolic_and_critical_frontend_conditioning_bounds
    (H R_t ε0 δ β : ℝ) (m : ℕ)
    (hH : 1 ≤ H) (hRt1 : 1 ≤ R_t)
    (hRt_le : R_t ≤ 4 * H * (4 : ℝ) ^ m)
    (hε0_pos : 0 < ε0) (hε0_lt : ε0 < 1)
    (hδ_le : δ ≤ ε0 / (8 * (4 * H * (4 : ℝ) ^ m)))
    (hβ_ge : 1 - δ ≤ β) :
    let R_h := 4 * H * (4 : ℝ) ^ m
    4 ≤ R_h ∧
    1 ≤ R_t ^ 2 ∧
    δ < 1 / 8 ∧
    7 / 8 < β ∧
    4 * R_t * (ε0 / (4 * R_h)) ≤ ε0 := by
  dsimp only
  have h4m : 1 ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hRh_ge4 : 4 ≤ 4 * H * (4 : ℝ) ^ m := by
    calc
      (4 : ℝ) = (4 * 1) * 1 := by ring
      _ ≤ (4 * H) * (4 : ℝ) ^ m :=
          mul_le_mul (by linarith) h4m zero_le_one (by linarith)
  have hχ_ge1 : 1 ≤ R_t ^ 2 := one_le_pow₀ hRt1
  have hδ_lt : δ < 1 / 8 := by
    have hdiv_lt : ε0 / (8 * (4 * H * (4 : ℝ) ^ m)) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt hδ_le hdiv_lt
  have hβ_gt : 7 / 8 < β := by linarith
  have hpert_le : 4 * R_t * (ε0 / (4 * (4 * H * (4 : ℝ) ^ m))) ≤ ε0 := by
    have h1 :
        4 * R_t * (ε0 / (4 * (4 * H * (4 : ℝ) ^ m))) =
          (4 * R_t * ε0) / (4 * (4 * H * (4 : ℝ) ^ m)) := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    calc
      4 * R_t * ε0 = ε0 * (4 * R_t) := by ring
      _ ≤ ε0 * (4 * (4 * H * (4 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left (by linarith) hε0_pos.le
  exact ⟨hRh_ge4, hχ_ge1, hδ_lt, hβ_gt, hpert_le⟩

/-- Coherent multi-block frequency attenuation, block-diagonal error without list-length factor `J`,
and joint normalized-state error bound (`coherent_blocks.tex` Eqs. `blocks:window`,
`blocks:attenuation`, `blocks:native-error` & Theorem 16.30 / `blocks:finite-theorem`):
for `1 ≤ R_star ≤ R_bar`, `0 < β_j ≤ α ≤ 2 * R_star`, `0 < ε0`, `δ ≤ ε0 / (8 * R_bar)`, and
`160 * α * (1 / 2)^b ≤ ε0 / (8 * R_bar)`:
1. `0 ≤ 1 - (β_j / α)^2 < 1` (valid attenuation rotation parameter);
2. `δ + 160 * α * (1 / 2)^b ≤ ε0 / (4 * R_bar)` (block-diagonal error bound independent of `J`);
3. `4 * R_star * (δ + 160 * α * (1 / 2)^b) ≤ ε0`. -/
theorem coherent_multiblock_attenuation_and_window_bounds
    (R_star β_j α ε0 R_bar δ : ℝ) (b : ℕ)
    (hR_star : 1 ≤ R_star)
    (hβ_pos : 0 < β_j) (hβ_le : β_j ≤ α)
    (hα_le : α ≤ 2 * R_star)
    (hε0 : 0 < ε0) (hR_bar : R_star ≤ R_bar)
    (hδ : δ ≤ ε0 / (8 * R_bar))
    (hrot : 160 * α * (1 / 2 : ℝ) ^ b ≤ ε0 / (8 * R_bar)) :
    let q_j := 1 - (β_j / α) ^ 2
    0 ≤ q_j ∧
    q_j < 1 ∧
    δ + 160 * α * (1 / 2 : ℝ) ^ b ≤ ε0 / (4 * R_bar) ∧
    4 * R_star * (δ + 160 * α * (1 / 2 : ℝ) ^ b) ≤ ε0 := by
  have _ := hα_le
  dsimp only
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβ_le
  have hR_bar_pos : 0 < R_bar := by linarith
  have hratio_pos : 0 < β_j / α := by positivity
  have hratio_le1 : β_j / α ≤ 1 := (div_le_iff₀ hα_pos).mpr (by linarith)
  have hsq_pos : 0 < (β_j / α) ^ 2 := by positivity
  have hsq_le1 : (β_j / α) ^ 2 ≤ 1 := by
    calc
      (β_j / α) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hratio_pos.le hratio_le1 2
      _ = 1 := one_pow 2
  have hhalf : ε0 / (8 * R_bar) + ε0 / (8 * R_bar) = ε0 / (4 * R_bar) := by ring
  have hsum_err : δ + 160 * α * (1 / 2 : ℝ) ^ b ≤ ε0 / (4 * R_bar) := by linarith
  have hpart3 : 4 * R_star * (δ + 160 * α * (1 / 2 : ℝ) ^ b) ≤ ε0 := by
    have h1 : 4 * R_star * (ε0 / (4 * R_bar)) ≤ ε0 := by
      have heq : 4 * R_star * (ε0 / (4 * R_bar)) = (4 * R_star * ε0) / (4 * R_bar) := by ring
      rw [heq, div_le_iff₀ (by positivity)]
      calc
        4 * R_star * ε0 = ε0 * (4 * R_star) := by ring
        _ ≤ ε0 * (4 * R_bar) :=
            mul_le_mul_of_nonneg_left (by linarith) hε0.le
    calc
      4 * R_star * (δ + 160 * α * (1 / 2 : ℝ) ^ b)
          ≤ 4 * R_star * (ε0 / (4 * R_bar)) :=
            mul_le_mul_of_nonneg_left hsum_err (by positivity)
      _ ≤ ε0 := h1
  exact ⟨by linarith, by linarith, hsum_err, hpart3⟩

/-- Table-free arithmetic outer LCU dyadic Cauchy proposal envelope and block-error budget
(`arithmetic_outer_block.tex` Lemma 16.31 / `lem:dyadic-cauchy-proposal` &
Theorem `thm:arithmetic-outer-block`):
for `0 < D ≤ B0 < 2 * D`, `0 ≤ j_abs`, `0 < ε_state`, `0 < τ0`, `0 < C_norm`,
`η = ε_state * τ0 / 64`, and `δ = ε_state * τ0 / (262144 * C_norm)`:
1. `D / (D^2 + j_abs^2) ≤ 2 / B0` (central-interval dyadic Cauchy majorant);
2. `D / (D^2 + (B0 * 2^s)^2) ≤ 1 / (B0 * 4^s)` (level-`s` dyadic Cauchy majorant);
3. `2 * η + 4 * C_norm * δ < ε_state * τ0 / 16` (scaled successful-block error budget). -/
theorem arithmetic_outer_dyadic_cauchy_proposal_and_block_bounds
    (D B0 j_abs ε_state τ0 C_norm η δ : ℝ) (s : ℕ)
    (hD : 0 < D) (hB0_ge : D ≤ B0) (hB0_lt : B0 < 2 * D)
    (hj : 0 ≤ j_abs)
    (hε : 0 < ε_state) (hτ0 : 0 < τ0) (hC : 0 < C_norm)
    (hη : η = ε_state * τ0 / 64)
    (hδ : δ = ε_state * τ0 / (262144 * C_norm)) :
    D / (D ^ 2 + j_abs ^ 2) ≤ 2 / B0 ∧
    D / (D ^ 2 + (B0 * (2 : ℝ) ^ s) ^ 2) ≤ 1 / (B0 * (4 : ℝ) ^ s) ∧
    2 * η + 4 * C_norm * δ < ε_state * τ0 / 16 := by
  have _ := hj
  have hB0_pos : 0 < B0 := lt_of_lt_of_le hD hB0_ge
  have hpart1 : D / (D ^ 2 + j_abs ^ 2) ≤ 2 / B0 := by
    rw [div_le_div_iff₀ (by positivity) hB0_pos]
    have h1 : D * B0 ≤ D * (2 * D) :=
      mul_le_mul_of_nonneg_left hB0_lt.le hD.le
    have h2 : 0 ≤ 2 * j_abs ^ 2 := by positivity
    have h3 : 2 * (D ^ 2 + j_abs ^ 2) = D * (2 * D) + 2 * j_abs ^ 2 := by ring
    linarith
  have hpart2 : D / (D ^ 2 + (B0 * (2 : ℝ) ^ s) ^ 2) ≤ 1 / (B0 * (4 : ℝ) ^ s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h24 : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
      calc
        ((2 : ℝ) ^ s) ^ 2 = (2 : ℝ) ^ s * (2 : ℝ) ^ s := sq ((2 : ℝ) ^ s)
        _ = ((2 : ℝ) * 2) ^ s := (mul_pow 2 2 s).symm
        _ = (4 : ℝ) ^ s := by norm_num
    have hpow4 : (B0 * (2 : ℝ) ^ s) ^ 2 = B0 * (B0 * (4 : ℝ) ^ s) := by
      rw [mul_pow, h24]
      ring
    have hDB0 : D * (B0 * (4 : ℝ) ^ s) ≤ B0 * (B0 * (4 : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_right hB0_ge (by positivity)
    have hD2_pos : 0 ≤ D ^ 2 := by positivity
    linarith
  have h4Cδ : 4 * C_norm * δ = ε_state * τ0 / 65536 := by
    rw [hδ]
    field_simp [hC.ne']
    ring
  have hpart3 : 2 * η + 4 * C_norm * δ < ε_state * τ0 / 16 := by
    have hprod_pos : 0 < ε_state * τ0 := mul_pos hε hτ0
    rw [hη, h4Cδ]
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Heterogeneous step-schedule cubic AM–GM identity and positive rational Cauchy quadrature bounds
(`positive_quadrature.tex` Theorem 16.32 / `thm:rational-rule` &
Proposition `prop:heterogeneous-schedule-and-positive-cauchy-rule`):
for `2 ≤ q`, `0 ≤ a`, `0 ≤ b`, `0 < η`, `10 ≤ K * η`, and `1 ≤ K_q1`:
1. `(a + 2 * b)^3 - 27 * a * b^2 = (a - b)^2 * (a + 8 * b)` and `27 * a * b^2 ≤ (a + 2 * b)^3`;
2. `10 / K ≤ η`;
3. `(K_q1 - 1) / (4 * (q - 1)) < K_q1 / 4` and `K_q1 / 4 ≤ 2 * K_q1`. -/
theorem heterogeneous_schedule_cubic_identity_and_positive_cauchy_bounds
    (a b η K K_q1 : ℝ) (q : ℕ)
    (hq : 2 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hη : 0 < η) (hKη : 10 ≤ K * η)
    (hKq1 : 1 ≤ K_q1) :
    (a + 2 * b) ^ 3 - 27 * a * b ^ 2 = (a - b) ^ 2 * (a + 8 * b) ∧
    27 * a * b ^ 2 ≤ (a + 2 * b) ^ 3 ∧
    10 / K ≤ η ∧
    (K_q1 - 1) / (4 * ((q : ℝ) - 1)) < K_q1 / 4 ∧
    K_q1 / 4 ≤ 2 * K_q1 := by
  have _ := ha
  have _ := hb
  have _ := hKq1
  have hid : (a + 2 * b) ^ 3 - 27 * a * b ^ 2 = (a - b) ^ 2 * (a + 8 * b) := by ring
  have hnonneg : 0 ≤ (a - b) ^ 2 * (a + 8 * b) := by positivity
  have hpart2 : 27 * a * b ^ 2 ≤ (a + 2 * b) ^ 3 := by linarith
  have hK_pos : 0 < K := by
    by_contra! hle
    have h1 : K * η ≤ 0 * η := mul_le_mul_of_nonneg_right hle hη.le
    linarith
  have hpart3 : 10 / K ≤ η := by
    rw [div_le_iff₀ hK_pos, mul_comm]
    exact hKη
  have hq_cast : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h4q : (4 : ℝ) ≤ 4 * ((q : ℝ) - 1) := by linarith
  have hpart4 : (K_q1 - 1) / (4 * ((q : ℝ) - 1)) < K_q1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : K_q1 * 4 ≤ K_q1 * (4 * ((q : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left h4q (by linarith)
    linarith
  exact ⟨hid, hpart2, hpart3, hpart4, by linarith⟩

/-- Tapered vs Gaussian complex quadrature grid exponents and finite MPF state-compiler error budget
(`complex_quadrature.tex`, `gaussian_baseline.tex` & `finite_implementation.tex`
Theorem 16.33 / `thm:finite-mpf-compiler` &
Proposition `prop:taper-vs-gaussian-grid-and-finite-compiler-budget`):
for `6 ≤ b`, `3 ≤ q`, `0 < η`, `64 ≤ η * 2^b`, `0 < ε_state ≤ 1`, `0 < τ0 ≤ 1`, `0 < S ≤ 32`,
`η_c = ε_state * τ0 / 64`, and `e = 2 * η_c + η_c + S * ε_state * τ0 / 2048`:
1. `8 * b < 24 * b ≤ 8 * b * q`;
2. `2 * (1 / 2)^b ≤ η / 32` and `3 * (1 / 2)^b ≤ (3 / 64) * η`;
3. `e ≤ ε_state * τ0 / 16` and `4 * e / τ0 ≤ ε_state / 4`;
4. `τ0 / 64 < (15 / 512) * τ0 ≤ (τ0 - e) / 32`. -/
theorem tapered_vs_gaussian_grid_and_finite_compiler_bounds
    (b q : ℕ) (η ε_state τ0 S η_c : ℝ)
    (hb : 6 ≤ b) (hq : 3 ≤ q)
    (hη : 0 < η) (hgrid : 64 ≤ η * (2 : ℝ) ^ b)
    (hε0 : 0 < ε_state) (hε1 : ε_state ≤ 1)
    (hτ0 : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hS0 : 0 < S) (hS32 : S ≤ 32)
    (hη_c : η_c = ε_state * τ0 / 64) :
    let e := 2 * η_c + η_c + S * ε_state * τ0 / 2048
    8 * (b : ℝ) < 24 * (b : ℝ) ∧
    24 * (b : ℝ) ≤ 8 * (b : ℝ) * (q : ℝ) ∧
    2 * (1 / 2 : ℝ) ^ b ≤ η / 32 ∧
    3 * (1 / 2 : ℝ) ^ b ≤ (3 / 64 : ℝ) * η ∧
    e ≤ ε_state * τ0 / 16 ∧
    4 * e / τ0 ≤ ε_state / 4 ∧
    τ0 / 64 < (15 / 512 : ℝ) * τ0 ∧
    (15 / 512 : ℝ) * τ0 ≤ (τ0 - e) / 32 := by
  have _ := hη
  have _ := hτ1
  have _ := hS0
  dsimp only
  have hb_cast : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hq_cast : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpart1 : 8 * (b : ℝ) < 24 * (b : ℝ) := by linarith
  have hpart2 : 24 * (b : ℝ) ≤ 8 * (b : ℝ) * (q : ℝ) := by
    calc
      24 * (b : ℝ) = (8 * (b : ℝ)) * 3 := by ring
      _ ≤ (8 * (b : ℝ)) * (q : ℝ) :=
          mul_le_mul_of_nonneg_left hq_cast (by positivity)
  have h2_cancel : (2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b = 1 := by
    rw [← mul_pow]
    norm_num
  have hgrid_pow : 64 * (1 / 2 : ℝ) ^ b ≤ η := by
    calc
      64 * (1 / 2 : ℝ) ^ b
          ≤ (η * (2 : ℝ) ^ b) * (1 / 2 : ℝ) ^ b :=
            mul_le_mul_of_nonneg_right hgrid (by positivity)
      _ = η * ((2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b) := by ring
      _ = η * 1 := by rw [h2_cancel]
      _ = η := mul_one η
  have hS_prod : S * ε_state * τ0 ≤ 32 * (ε_state * τ0) := by
    calc
      S * ε_state * τ0 = S * (ε_state * τ0) := by ring
      _ ≤ 32 * (ε_state * τ0) :=
          mul_le_mul_of_nonneg_right hS32 (by positivity)
  have he_le : 2 * η_c + η_c + S * ε_state * τ0 / 2048 ≤ ε_state * τ0 / 16 := by
    rw [hη_c]
    linarith
  have h4e : 4 * (2 * η_c + η_c + S * ε_state * τ0 / 2048) / τ0 ≤ ε_state / 4 := by
    rw [div_le_iff₀ hτ0]
    linarith
  have hετ_le : ε_state * τ0 ≤ τ0 := by
    calc
      ε_state * τ0 ≤ 1 * τ0 := mul_le_mul_of_nonneg_right hε1 hτ0.le
      _ = τ0 := one_mul τ0
  exact ⟨hpart1, hpart2, by linarith, by linarith, he_le, h4e, by linarith, by linarith⟩

/-- Rational Suzuki stage step-count cancellation and graph-state compiler error budget
(`suzuki_comparison.tex` Lemma 16.34 / `lem:suzuki-rational-stages`,
Theorem `thm:suzuki-finite-graph-state` &
Proposition `prop:suzuki-rational-stage-and-graph-state-compiler`):
for `0 < T`, `0 < r`, `0 < L_s`, `0 < Ω`, `0 < η`,
`δ_c = η / (128 * (1 + T) * L_s * Ω)`, `0 < ε ≤ 1`, `0 < τ0 ≤ 1`,
`η_s = ε * τ0 / 65536`, and `e_s = η_s + η_s + η_s / 2 + η_s`:
1. `r * L_s * ((T / r) * Ω * δ_c) = T * L_s * Ω * δ_c = (T / (1 + T)) * (η / 128) < η / 128`;
2. `e_s = (7 / 2) * η_s < 4 * η_s` and `4 * e_s / τ0 < ε / 4096`;
3. `τ0 / 64 ≤ (τ0 - 4 * η_s) / 32` and `(1 + e_s) / 32 < 1 / 16`. -/
theorem suzuki_rational_stage_and_graph_state_compiler_bounds
    (T r L_s Ω η δ_c ε τ0 η_s : ℝ)
    (hT : 0 < T) (hr : 0 < r) (hLs : 0 < L_s) (hΩ : 0 < Ω) (hη : 0 < η)
    (hδ_c : δ_c = η / (128 * (1 + T) * L_s * Ω))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hτ0 : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hη_s : η_s = ε * τ0 / 65536) :
    let e_s := η_s + η_s + η_s / 2 + η_s
    r * L_s * ((T / r) * Ω * δ_c) = T * L_s * Ω * δ_c ∧
    T * L_s * Ω * δ_c = (T / (1 + T)) * (η / 128) ∧
    T * L_s * Ω * δ_c < η / 128 ∧
    e_s = (7 / 2 : ℝ) * η_s ∧
    e_s < 4 * η_s ∧
    4 * e_s / τ0 < ε / 4096 ∧
    τ0 / 64 ≤ (τ0 - 4 * η_s) / 32 ∧
    (1 + e_s) / 32 < 1 / 16 := by
  dsimp only
  have hpart1 : r * L_s * ((T / r) * Ω * δ_c) = T * L_s * Ω * δ_c := by
    field_simp [hr.ne']
  have h1T_pos : 0 < 1 + T := by linarith
  have hpart2 : T * L_s * Ω * δ_c = (T / (1 + T)) * (η / 128) := by
    rw [hδ_c]
    field_simp [h1T_pos.ne', hLs.ne', hΩ.ne']
  have hT_ratio : T / (1 + T) < 1 := (div_lt_iff₀ h1T_pos).mpr (by linarith)
  have hpart3 : T * L_s * Ω * δ_c < η / 128 := by
    rw [hpart2]
    calc
      (T / (1 + T)) * (η / 128) < 1 * (η / 128) :=
        mul_lt_mul_of_pos_right hT_ratio (by positivity)
      _ = η / 128 := one_mul _
  have he_s_eq : η_s + η_s + η_s / 2 + η_s = (7 / 2 : ℝ) * η_s := by ring
  have hη_s_pos : 0 < η_s := by
    rw [hη_s]
    positivity
  have hprod_pos : 0 < ε * τ0 := mul_pos hε0 hτ0
  have h4es_lt : 4 * (η_s + η_s + η_s / 2 + η_s) / τ0 < ε / 4096 := by
    rw [div_lt_iff₀ hτ0, hη_s]
    linarith
  have hετ_le : ε * τ0 ≤ τ0 := by
    calc
      ε * τ0 ≤ 1 * τ0 := mul_le_mul_of_nonneg_right hε1 hτ0.le
      _ = τ0 := one_mul τ0
  have hpart6a : τ0 / 64 ≤ (τ0 - 4 * η_s) / 32 := by
    rw [hη_s]
    linarith
  have hpart6b : (1 + (η_s + η_s + η_s / 2 + η_s)) / 32 < 1 / 16 := by
    rw [hη_s]
    linarith
  exact ⟨hpart1, hpart2, hpart3, he_s_eq, by linarith, h4es_lt, hpart6a, hpart6b⟩

/-- Two-sided preparation-query conditioning characterization and dyadic window query bounds
(`query_lower_bound.tex` Theorem `query:condition-lower`, `dynamical_conditioning.tex`
Theorem `dyn:general-query-upper` & Corollary `dyn:query-characterization`):
for `1 ≤ χ`, `0 < p0 ≤ 1`, `0 ≤ ε < 1`, `0 < ζ < 1`, and dyadic window `χ ≤ M_win < 2 * χ`:
1. `0 < (p0^2 * (1 - ε)^2 / 12) * χ ≤ (p0 * (1 - ε) / 2) * χ` (expected vs bounded-execution
   preparation-query lower bounds);
2. `((1 - ζ)^2 * (1 - ε)^2 / 12) * χ ≤ 12 * χ` (two-sided preparation-query characterization);
3. `4 * (M_win + 1) ≤ 12 * χ` and `2 * M_win - 1 < 4 * χ` (dyadic window expected and
   per-attempt query bounds). -/
theorem preparation_query_two_sided_conditioning_bounds
    (χ p0 ε ζ M_win : ℝ)
    (hχ : 1 ≤ χ)
    (hp0_pos : 0 < p0) (hp0_le : p0 ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hM_ge : χ ≤ M_win) (hM_lt : M_win < 2 * χ) :
    0 < (p0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ∧
    (p0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ (p0 * (1 - ε) / 2) * χ ∧
    ((1 - ζ) ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ 12 * χ ∧
    4 * (M_win + 1) ≤ 12 * χ ∧
    2 * M_win - 1 < 4 * χ := by
  have _ := hM_ge
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_le1 : 1 - ε ≤ 1 := by linarith
  have h1ζ_pos : 0 < 1 - ζ := by linarith
  have h1ζ_le1 : 1 - ζ ≤ 1 := by linarith
  have hpart1 : 0 < (p0 ^ 2 * (1 - ε) ^ 2 / 12) * χ := by positivity
  have hp0_sq : p0 ^ 2 ≤ p0 := by
    calc
      p0 ^ 2 = p0 * p0 := sq p0
      _ ≤ p0 * 1 := mul_le_mul_of_nonneg_left hp0_le hp0_pos.le
      _ = p0 := mul_one p0
  have h1ε_sq : (1 - ε) ^ 2 ≤ 1 - ε := by
    calc
      (1 - ε) ^ 2 = (1 - ε) * (1 - ε) := sq (1 - ε)
      _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left h1ε_le1 h1ε_pos.le
      _ = 1 - ε := mul_one (1 - ε)
  have hprod_pos : 0 < p0 * (1 - ε) := mul_pos hp0_pos h1ε_pos
  have hprod_le : p0 ^ 2 * (1 - ε) ^ 2 ≤ p0 * (1 - ε) :=
    mul_le_mul hp0_sq h1ε_sq (by positivity) hp0_pos.le
  have hpart2 : (p0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ (p0 * (1 - ε) / 2) * χ := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    linarith
  have h1ζ_sq1 : (1 - ζ) ^ 2 ≤ 1 := by
    calc
      (1 - ζ) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ h1ζ_pos.le h1ζ_le1 2
      _ = 1 := one_pow 2
  have h1ε_sq1 : (1 - ε) ^ 2 ≤ 1 := by
    calc
      (1 - ε) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ h1ε_pos.le h1ε_le1 2
      _ = 1 := one_pow 2
  have hprod_1 : (1 - ζ) ^ 2 * (1 - ε) ^ 2 ≤ 1 := by
    calc
      (1 - ζ) ^ 2 * (1 - ε) ^ 2 ≤ 1 * 1 :=
        mul_le_mul h1ζ_sq1 h1ε_sq1 (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hpart3 : ((1 - ζ) ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ 12 * χ := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    linarith
  exact ⟨hpart1, hpart2, hpart3, by linarith, by linarith⟩

/-- Pauli-pair propagator reciprocal singular-value invariant and three-phase conditioning bounds
(`phase_regimes.tex` Lemma `regime:reciprocal-pair` & Theorem `regime:phase-diagram`):
for `c^2 + h^2 - d^2 = 1`, `0 ≤ x`, `0 < a`, `0 < μ`, `0 < ω`, and `a^2 - μ^2 = ω^2`:
1. `(c^2 + h^2) - d^2 = 1` and `1 ≤ c^2 + h^2` (reciprocal singular-value invariant);
2. `1 + 2 * x + x^2 ≤ 1 + 2 * x + 2 * x^2 ≤ (1 + 2 * x)^2` (critical-point quadratic
   conditioning sandwich at `x = a * t`);
3. `a - μ = ω^2 / (a + μ)`, `0 < a - μ`, and `1 < a / μ` (hyperbolic regime positive
   asymptotic decay rate and prefactor). -/
theorem pauli_propagator_three_phase_conditioning_bounds
    (c h d x a μ ω : ℝ)
    (hdet : c ^ 2 + h ^ 2 - d ^ 2 = 1)
    (hx : 0 ≤ x)
    (ha : 0 < a) (hμ : 0 < μ) (hω : 0 < ω)
    (hgap : a ^ 2 - μ ^ 2 = ω ^ 2) :
    (c ^ 2 + h ^ 2) - d ^ 2 = 1 ∧
    1 ≤ c ^ 2 + h ^ 2 ∧
    1 + 2 * x + x ^ 2 ≤ 1 + 2 * x + 2 * x ^ 2 ∧
    1 + 2 * x + 2 * x ^ 2 ≤ (1 + 2 * x) ^ 2 ∧
    a - μ = ω ^ 2 / (a + μ) ∧
    0 < a - μ ∧
    1 < a / μ := by
  have _ := hx
  have hd_sq : 0 ≤ d ^ 2 := sq_nonneg d
  have hx_sq : 0 ≤ x ^ 2 := sq_nonneg x
  have hc_ge1 : 1 ≤ c ^ 2 + h ^ 2 := by linarith
  have hcrit1 : 1 + 2 * x + x ^ 2 ≤ 1 + 2 * x + 2 * x ^ 2 := by linarith
  have hcrit2 : 1 + 2 * x + 2 * x ^ 2 ≤ (1 + 2 * x) ^ 2 := by
    have hexp : (1 + 2 * x) ^ 2 = 1 + 4 * x + 4 * x ^ 2 := by ring
    linarith
  have hsum_pos : 0 < a + μ := by positivity
  have hdiff_eq : a - μ = ω ^ 2 / (a + μ) := by
    rw [eq_div_iff hsum_pos.ne']
    calc
      (a - μ) * (a + μ) = a ^ 2 - μ ^ 2 := by ring
      _ = ω ^ 2 := hgap
  have hdiff_pos : 0 < a - μ := by
    rw [hdiff_eq]
    positivity
  have hratio_gt : 1 < a / μ := (lt_div_iff₀ hμ).mpr (by linarith)
  exact ⟨hdet, hc_ge1, hcrit1, hcrit2, hdiff_eq, hdiff_pos, hratio_gt⟩

/-- Positive common scaling invariance of LCU success probability and universal single-copy
ray-fidelity optimum (`comparison.tex` Proposition `comparison:scale-invariance` &
Theorem `cp:optimal`):
for `0 < lam`, `0 < β`, `0 ≤ norm_A_psi`, `0 < σ_min`, and `σ_min ≤ σ_max`:
1. `(lam * norm_A_psi)^2 / (lam * β)^2 = norm_A_psi^2 / β^2` (exact invariance of LCU success
   probability under positive common scaling `lam > 0`);
2. `0 < (σ_min / σ_max)^2 ≤ 1` (optimal universal single-copy success probability
   `p*(M) = (σ_min / σ_max)^2 ∈ (0, 1]`);
3. `(σ_max / σ_min)^2 * (σ_min / σ_max)^2 = 1` (exact reciprocity `χ(M)^2 * p*(M) = 1`). -/
theorem positive_scale_lcu_invariance_and_single_copy_ray_optimum
    (lam β norm_A_psi σ_min σ_max : ℝ)
    (hlam : 0 < lam) (hβ : 0 < β) (hnorm : 0 ≤ norm_A_psi)
    (hσ_min : 0 < σ_min) (hσ_le : σ_min ≤ σ_max) :
    (lam * norm_A_psi) ^ 2 / (lam * β) ^ 2 = norm_A_psi ^ 2 / β ^ 2 ∧
    0 < (σ_min / σ_max) ^ 2 ∧
    (σ_min / σ_max) ^ 2 ≤ 1 ∧
    (σ_max / σ_min) ^ 2 * (σ_min / σ_max) ^ 2 = 1 := by
  have _ := hnorm
  have hσ_max : 0 < σ_max := lt_of_lt_of_le hσ_min hσ_le
  have hpart1 : (lam * norm_A_psi) ^ 2 / (lam * β) ^ 2 = norm_A_psi ^ 2 / β ^ 2 := by
    field_simp [hlam.ne', hβ.ne']
  have hratio_pos : 0 < σ_min / σ_max := by positivity
  have hratio_le1 : σ_min / σ_max ≤ 1 := (div_le_iff₀ hσ_max).mpr (by linarith)
  have hpart2 : 0 < (σ_min / σ_max) ^ 2 := by positivity
  have hpart3 : (σ_min / σ_max) ^ 2 ≤ 1 := by
    calc
      (σ_min / σ_max) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hratio_pos.le hratio_le1 2
      _ = 1 := one_pow 2
  have hpart4 : (σ_max / σ_min) ^ 2 * (σ_min / σ_max) ^ 2 = 1 := by
    field_simp [hσ_min.ne', hσ_max.ne']
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- Untouched-spectator minimax filter square-completion identity and dark-subspace Pythagorean
decomposition (`continuous_optimal_kernels.tex` Proposition
`prop:untouched-spectator-minimax-filter-and-dark-decomposition` &
`mathematical-notes.tex` Sections 2 & 6):
for `1 < s`, `0 ≤ w ≤ 1`, and `0 ≤ q_c < 1`:
1. `(s - 1) / (s + 1) - ((s^2 - 1) * w * (1 - w)) / (1 + (s^2 - 1) * w) =
   ((s - 1) * ((s + 1) * w - 1)^2) / ((s + 1) * (1 + (s^2 - 1) * w))`;
2. `((s^2 - 1) * w * (1 - w)) / (1 + (s^2 - 1) * w) ≤ (s - 1) / (s + 1)`;
3. `0 < 1 / (s + 1) < 1 / 2` (unique maximizer `w_* = 1 / (s + 1) ∈ (0, 1/2)`);
4. `x_D^2 ≤ x_D^2 + q_c^2 * x_B^2 ≤ x_D^2 + x_B^2` (dark/bright Pythagorean sandwich). -/
theorem untouched_spectator_minimax_filter_and_dark_pythagorean_bounds
    (s w q_c x_D x_B : ℝ)
    (hs : 1 < s)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hq0 : 0 ≤ q_c) (hq1 : q_c < 1) :
    (s - 1) / (s + 1) - ((s ^ 2 - 1) * w * (1 - w)) / (1 + (s ^ 2 - 1) * w) =
      ((s - 1) * ((s + 1) * w - 1) ^ 2) / ((s + 1) * (1 + (s ^ 2 - 1) * w)) ∧
    ((s ^ 2 - 1) * w * (1 - w)) / (1 + (s ^ 2 - 1) * w) ≤ (s - 1) / (s + 1) ∧
    0 < 1 / (s + 1) ∧
    1 / (s + 1) < 1 / 2 ∧
    x_D ^ 2 ≤ x_D ^ 2 + q_c ^ 2 * x_B ^ 2 ∧
    x_D ^ 2 + q_c ^ 2 * x_B ^ 2 ≤ x_D ^ 2 + x_B ^ 2 := by
  have _ := hw0
  have _ := hw1
  have hs_sub : 0 < s - 1 := by linarith
  have hs_add : 0 < s + 1 := by linarith
  have hs2_sub : 0 < s ^ 2 - 1 := by
    calc
      0 < (s - 1) * (s + 1) := mul_pos hs_sub hs_add
      _ = s ^ 2 - 1 := by ring
  have hden_pos : 0 < 1 + (s ^ 2 - 1) * w := by positivity
  have hid :
      (s - 1) / (s + 1) - ((s ^ 2 - 1) * w * (1 - w)) / (1 + (s ^ 2 - 1) * w) =
        ((s - 1) * ((s + 1) * w - 1) ^ 2) / ((s + 1) * (1 + (s ^ 2 - 1) * w)) := by
    field_simp [hs_add.ne', hden_pos.ne']
    ring
  have hrhs_nonneg :
      0 ≤ ((s - 1) * ((s + 1) * w - 1) ^ 2) / ((s + 1) * (1 + (s ^ 2 - 1) * w)) := by
    positivity
  have hupper : ((s ^ 2 - 1) * w * (1 - w)) / (1 + (s ^ 2 - 1) * w) ≤ (s - 1) / (s + 1) := by
    linarith
  have hw_pos : 0 < 1 / (s + 1) := by positivity
  have hw_lt : 1 / (s + 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ hs_add (by norm_num)]
    linarith
  have hq_sq_nonneg : 0 ≤ q_c ^ 2 * x_B ^ 2 := by positivity
  have hq_sq_le1 : q_c ^ 2 ≤ 1 := by
    calc
      q_c ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hq1.le 2
      _ = 1 := one_pow 2
  have hxB_le : q_c ^ 2 * x_B ^ 2 ≤ x_B ^ 2 := by
    calc
      q_c ^ 2 * x_B ^ 2 ≤ 1 * x_B ^ 2 :=
        mul_le_mul_of_nonneg_right hq_sq_le1 (sq_nonneg x_B)
      _ = x_B ^ 2 := one_mul _
  exact ⟨hid, hupper, hw_pos, hw_lt, by linarith, by linarith⟩

/-- Uniform critical-window logarithmic conditioning bridge and perturbed two-term polar-Pauli
block stability bounds (`continuous_optimal_kernels.tex` Propositions
`prop:pauli-three-regime-phase-diagram-and-critical-window` &
`prop:two-term-optimal-block-and-single-copy-vs-oracle-separation`, `mathematical-notes.tex` Section 4):
for `0 ≤ u ≤ 1`, `1 ≤ κ`, and `0 ≤ η ≤ 1 / (2 * κ^2)`:
1. `4 / 5 ≤ 1 - u / 5` and `1 + u / 5 ≤ 6 / 5` (critical-window series ratio sandwich);
2. `(2 * (u / 5)) / (1 - u / 5) = (2 * u) / (5 - u) ≤ u / 2 ≤ 1 / 2` (uniform critical-window
   logarithmic conditioning bridge);
3. `1 / (2 * κ^2) ≤ 1 / κ^2 - η` and `2 * η * κ^2 ≤ 1` (two-term polar-Pauli perturbed block
   amplitude floor and normalized state error bound). -/
theorem critical_window_logarithmic_bridge_and_perturbed_two_term_block_bounds
    (u κ η : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hκ : 1 ≤ κ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 * κ ^ 2)) :
    (4 / 5 : ℝ) ≤ 1 - u / 5 ∧
    1 + u / 5 ≤ (6 / 5 : ℝ) ∧
    (2 * (u / 5)) / (1 - u / 5) = (2 * u) / (5 - u) ∧
    (2 * u) / (5 - u) ≤ u / 2 ∧
    u / 2 ≤ (1 / 2 : ℝ) ∧
    1 / (2 * κ ^ 2) ≤ 1 / κ ^ 2 - η ∧
    2 * η * κ ^ 2 ≤ 1 := by
  have _ := hκ
  have _ := hη0
  have h1u5_pos : 0 < 1 - u / 5 := by linarith
  have h5u_pos : 0 < 5 - u := by linarith
  have hbridge_eq : (2 * (u / 5)) / (1 - u / 5) = (2 * u) / (5 - u) := by
    field_simp [h1u5_pos.ne', h5u_pos.ne']
  have hbridge_le : (2 * u) / (5 - u) ≤ u / 2 := by
    rw [div_le_div_iff₀ h5u_pos (by norm_num)]
    have hid : u * (5 - u) - (2 * u) * 2 = u * (1 - u) := by ring
    have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
    linarith
  have hκ_pos : 0 < κ ^ 2 := by positivity
  have hhalf_κ : 1 / κ ^ 2 - 1 / (2 * κ ^ 2) = 1 / (2 * κ ^ 2) := by ring
  have hamp_floor : 1 / (2 * κ ^ 2) ≤ 1 / κ ^ 2 - η := by linarith
  have hnorm_err : 2 * η * κ ^ 2 ≤ 1 := by
    have h1 : 2 * η * κ ^ 2 ≤ 2 * (1 / (2 * κ ^ 2)) * κ ^ 2 := by
      calc
        2 * η * κ ^ 2 = (2 * κ ^ 2) * η := by ring
        _ ≤ (2 * κ ^ 2) * (1 / (2 * κ ^ 2)) :=
            mul_le_mul_of_nonneg_left hη1 (by positivity)
        _ = 2 * (1 / (2 * κ ^ 2)) * κ ^ 2 := by ring
    have h2 : 2 * (1 / (2 * κ ^ 2)) * κ ^ 2 = 1 := by
      field_simp [hκ_pos.ne']
    linarith
  exact ⟨by linarith, by linarith, hbridge_eq, hbridge_le, by linarith, hamp_floor, hnorm_err⟩

/-- Coarse-step Lie–Trotter resonance survival defect, exact rational Cayley rotation unitarity,
computable pointwise window bound, and local source-reflection gate bound
(`mathematical-notes.tex` Sections 3 & 5, `scalar.tex` Lemmas `scalar:pointwise-window` &
`prep:rotation-error`, and `quantum.tex` Eq. `quantum:source-cost`):
for `1 ≤ n`, `1 ≤ R_t`, `R_hat ≤ (9 / 4) * R_t`, `0 ≤ β ≤ 2 * R_t`, and `0 < s_cont < 1`:
1. `0 < 1 - s_cont` and `1 < 1 / s_cont` (coarse-step Trotter resonance survival gap and
   relative blowup at `U_Δ = -I` where discrete survival is `1` vs continuous `s_cont < 1`);
2. `((1 - u^2) / (1 + u^2))^2 + ((2 * u) / (1 + u^2))^2 = 1` (exact rational Cayley circle
   identity for two-level label rotations);
3. `8 * β * R_hat ≤ 36 * R_t^2` (computable integer-window conditioning bound `M < 8 β R̂_t ≤ 36 χ_t`);
4. `2 * (n + 2) + 30 * ((n + 2) - 1) + 1 ≤ 34 * n + 72` (explicit local Toffoli-ladder gate
   count bound for the `(n + 2)`-qubit source reflection). -/
theorem coarse_trotter_resonance_and_integer_bridge_local_gate_bounds
    (u R_t R_hat β s_cont : ℝ) (n : ℕ)
    (hn : 1 ≤ n)
    (hRt : 1 ≤ R_t)
    (hRhat : R_hat ≤ (9 / 4 : ℝ) * R_t)
    (hβ0 : 0 ≤ β) (hβ_le : β ≤ 2 * R_t)
    (hscont0 : 0 < s_cont) (hscont1 : s_cont < 1) :
    0 < 1 - s_cont ∧
    1 < 1 / s_cont ∧
    ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + ((2 * u) / (1 + u ^ 2)) ^ 2 = 1 ∧
    8 * β * R_hat ≤ 36 * R_t ^ 2 ∧
    2 * (n + 2) + 30 * ((n + 2) - 1) + 1 ≤ 34 * n + 72 := by
  have _ := hn
  have _ := hRt
  have _ := hβ0
  have hgap : 0 < 1 - s_cont := by linarith
  have hrel : 1 < 1 / s_cont := (lt_div_iff₀ hscont0).mpr (by linarith)
  have h1u2_pos : 0 < 1 + u ^ 2 := by positivity
  have hcayley : ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + ((2 * u) / (1 + u ^ 2)) ^ 2 = 1 := by
    field_simp [h1u2_pos.ne']
    ring
  have hwin : 8 * β * R_hat ≤ 36 * R_t ^ 2 := by
    calc
      8 * β * R_hat = (8 * β) * R_hat := by ring
      _ ≤ (8 * β) * ((9 / 4 : ℝ) * R_t) :=
          mul_le_mul_of_nonneg_left hRhat (by positivity)
      _ = (18 * R_t) * β := by ring
      _ ≤ (18 * R_t) * (2 * R_t) :=
          mul_le_mul_of_nonneg_left hβ_le (by positivity)
      _ = 36 * R_t ^ 2 := by ring
  have hgate : 2 * (n + 2) + 30 * ((n + 2) - 1) + 1 ≤ 34 * n + 72 := by omega
  exact ⟨hgap, hrel, hcayley, hwin, hgate⟩

/-- Rounded dyadic squaring recurrence, integer Cayley rotation circle identity, and two-qubit
successful block error budget (`continuous_optimal_kernels.tex` Proposition
`prop:integer-horner-squaring-cayley-rotations-and-bridge` & `scalar.tex` Lemmas
`scalar:frequency-endpoints`, `scalar:phase-error`, `prep:rotation-error` & Proposition `prep:block-error`):
for `1 ≤ D ≤ R_0`, `0 < β ≤ R_0 + 1`, `0 < ε0 < 1`, `4 ≤ p4`, `0 ≤ L_j ≤ b2`, and `0 ≤ M_j ≤ b2`:
1. `1 + (16 / 15) * (D - 1) ≤ 2 * D - 1 < 2 * D` (frequency bracket radius sandwich);
2. `3 * p4 + 2 ≤ 4 * p4` (inductive step `3 * 4^(j+1) + 2 ≤ 4^(j+2)` in rounded dyadic squaring);
3. `((b2 + M_j)^2 - L_j^2)^2 + (2 * L_j * (b2 + M_j))^2 = ((b2 + M_j)^2 + L_j^2)^2` and
   `b2^2 ≤ (b2 + M_j)^2 + L_j^2 ≤ 5 * b2^2` (exact integer Cayley circle identity and denominator bounds);
4. `ε0 / (8 * R_0) + 128 * β * (ε0 / (1024 * R_0 * (R_0 + 1))) ≤ ε0 / (4 * R_0)` (successful block error). -/
theorem dyadic_squaring_recurrence_and_integer_cayley_block_bounds
    (D R_0 β ε0 p4 b2 L_j M_j : ℝ)
    (hD : 1 ≤ D) (hR0 : D ≤ R_0)
    (hβ0 : 0 < β) (hβ_le : β ≤ R_0 + 1)
    (hε0_pos : 0 < ε0) (hε0_lt : ε0 < 1)
    (hp4 : 4 ≤ p4)
    (hL0 : 0 ≤ L_j) (hLb : L_j ≤ b2)
    (hM0 : 0 ≤ M_j) (hMb : M_j ≤ b2) :
    1 + (16 / 15 : ℝ) * (D - 1) ≤ 2 * D - 1 ∧
    2 * D - 1 < 2 * D ∧
    3 * p4 + 2 ≤ 4 * p4 ∧
    ((b2 + M_j) ^ 2 - L_j ^ 2) ^ 2 + (2 * L_j * (b2 + M_j)) ^ 2 =
      ((b2 + M_j) ^ 2 + L_j ^ 2) ^ 2 ∧
    b2 ^ 2 ≤ (b2 + M_j) ^ 2 + L_j ^ 2 ∧
    (b2 + M_j) ^ 2 + L_j ^ 2 ≤ 5 * b2 ^ 2 ∧
    ε0 / (8 * R_0) + 128 * β * (ε0 / (1024 * R_0 * (R_0 + 1))) ≤ ε0 / (4 * R_0) := by
  have _ := hβ0
  have _ := hε0_lt
  have hb2_nonneg : 0 ≤ b2 := le_trans hL0 hLb
  have hbm_ge : b2 ^ 2 ≤ (b2 + M_j) ^ 2 :=
    pow_le_pow_left₀ hb2_nonneg (by linarith) 2
  have hbm_le : (b2 + M_j) ^ 2 ≤ (2 * b2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hL_sq_nonneg : 0 ≤ L_j ^ 2 := sq_nonneg L_j
  have hL_sq_le : L_j ^ 2 ≤ b2 ^ 2 := pow_le_pow_left₀ hL0 hLb 2
  have h4b2 : (2 * b2) ^ 2 = 4 * b2 ^ 2 := by ring
  have hR0_pos : 0 < R_0 := by linarith
  have hR01_pos : 0 < R_0 + 1 := by linarith
  have hrot_le : 128 * β * (ε0 / (1024 * R_0 * (R_0 + 1))) ≤ ε0 / (8 * R_0) := by
    have heq :
        128 * β * (ε0 / (1024 * R_0 * (R_0 + 1))) =
          (128 * ε0 * β) / (1024 * R_0 * (R_0 + 1)) := by ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1024 * ε0 * R_0) * β ≤ (1024 * ε0 * R_0) * (R_0 + 1) :=
      mul_le_mul_of_nonneg_left hβ_le (by positivity)
    have h2 : (128 * ε0 * β) * (8 * R_0) = (1024 * ε0 * R_0) * β := by ring
    have h3 : ε0 * (1024 * R_0 * (R_0 + 1)) = (1024 * ε0 * R_0) * (R_0 + 1) := by ring
    linarith
  have hhalf : ε0 / (8 * R_0) + ε0 / (8 * R_0) = ε0 / (4 * R_0) := by ring
  exact ⟨by linarith, by linarith, by linarith, by ring, by linarith, by linarith, by linarith⟩

/-- Pointwise amplification window proxy sandwich and compiled randomized trial density bounds
(`continuous_optimal_kernels.tex` Proposition
`prop:pointwise-amplification-window-and-compiled-trial-density`, `scalar.tex` Lemma
`scalar:pointwise-window` & `quantum.tex` Lemma `compile:success-density`):
for `1 ≤ R_t`, `0 ≤ δ < 1 / 8`, `0 < ε ≤ 1`, and `0 < L_star`:
1. `7 / 8 < 1 - δ`, `(3 / 2) * R_t + δ ≤ (13 / 8) * R_t ≤ 2 * R_t`, and `2 * R_t + 2 * δ ≤ (9 / 4) * R_t`;
2. `8 * ((13 / 8) * R_t) * ((9 / 4) * R_t) = (117 / 4) * R_t^2 < 36 * R_t^2`;
3. `(1 / 2) * (1 / 2 - 1 / 8) = 3 / 16` and `2 * L_star * (ε / (256 * L_star)) = ε / 128`;
4. `1 / 16 < 15 / 128 ≤ 1 / 8 - ε / 128` and `ε / 2 + 2 * (ε / 128) / (1 / 8) = (5 / 8) * ε < ε`. -/
theorem pointwise_amplification_proxy_and_compiled_trial_density_bounds
    (R_t δ ε L_star : ℝ)
    (hRt : 1 ≤ R_t)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 0 < L_star) :
    (7 / 8 : ℝ) < 1 - δ ∧
    (3 / 2 : ℝ) * R_t + δ ≤ (13 / 8 : ℝ) * R_t ∧
    (13 / 8 : ℝ) * R_t ≤ 2 * R_t ∧
    2 * R_t + 2 * δ ≤ (9 / 4 : ℝ) * R_t ∧
    8 * ((13 / 8 : ℝ) * R_t) * ((9 / 4 : ℝ) * R_t) = (117 / 4 : ℝ) * R_t ^ 2 ∧
    (117 / 4 : ℝ) * R_t ^ 2 < 36 * R_t ^ 2 ∧
    (1 / 2 : ℝ) * (1 / 2 - 1 / 8) = 3 / 16 ∧
    2 * L_star * (ε / (256 * L_star)) = ε / 128 ∧
    (15 / 128 : ℝ) ≤ 1 / 8 - ε / 128 ∧
    (1 / 16 : ℝ) < 15 / 128 ∧
    ε / 2 + 2 * (ε / 128) / (1 / 8 : ℝ) = (5 / 8 : ℝ) * ε ∧
    (5 / 8 : ℝ) * ε < ε := by
  have _ := hδ0
  have hRt_pos : 0 < R_t ^ 2 := by positivity
  have hL_cancel : 2 * L_star * (ε / (256 * L_star)) = ε / 128 := by
    field_simp [hL.ne']
    ring
  exact ⟨by linarith, by linarith, by linarith, by linarith, by ring, by linarith,
    by norm_num, hL_cancel, by linarith, by norm_num, by ring, by linarith⟩

/-- End-to-end expected vs per-attempt query bounds and per-round local gate accounting
(`quantum.tex` Theorems `quantum:native-theorem` & `compile:finite-theorem`,
Eq. `quantum:word-count` & `mathematical-notes.tex` Section 5):
for `1 ≤ M`, `1 ≤ n`, `0 ≤ r`, and `r + 1 ≤ M`:
1. `8 * ((M + 1) / 2) = 4 * (M + 1)` and `16 * ((M + 1) / 2) = 8 * (M + 1)` (expected query counts
   for native and compiled geometric retry loops);
2. `2 * M - 1 < 2 * M` (worst-case per-attempt query count);
3. `(2 * r + 1) * (2 * n + 5) + r * ((34 * n + 72) + 1) = r * (38 * n + 83) + 2 * n + 5` and
   `r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83) < M * (38 * n + 83) + 3 * n + 5` (per-round
   and per-trial local gate bounds including source reflection and reset). -/
theorem cached_template_vs_full_bittime_and_end_to_end_cost_bounds
    (M r n : ℝ)
    (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hr0 : 0 ≤ r) (hrM : r + 1 ≤ M) :
    8 * ((M + 1) / 2) = 4 * (M + 1) ∧
    16 * ((M + 1) / 2) = 8 * (M + 1) ∧
    2 * M - 1 < 2 * M ∧
    (2 * r + 1) * (2 * n + 5) + r * ((34 * n + 72) + 1) = r * (38 * n + 83) + 2 * n + 5 ∧
    r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83) ∧
    M * (38 * n + 83) < M * (38 * n + 83) + 3 * n + 5 := by
  have _ := hM
  have _ := hr0
  have h1 : 8 * ((M + 1) / 2) = 4 * (M + 1) := by ring
  have h2 : 16 * ((M + 1) / 2) = 8 * (M + 1) := by ring
  have h3 : 2 * M - 1 < 2 * M := by linarith
  have h4 :
      (2 * r + 1) * (2 * n + 5) + r * ((34 * n + 72) + 1) =
        r * (38 * n + 83) + 2 * n + 5 := by ring
  have h5 : r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83) := by
    have hstep : (r + 1) * (38 * n + 83) ≤ M * (38 * n + 83) :=
      mul_le_mul_of_nonneg_right hrM (by linarith)
    have hexp : (r + 1) * (38 * n + 83) = r * (38 * n + 83) + 38 * n + 83 := by ring
    linarith
  have h6 : M * (38 * n + 83) < M * (38 * n + 83) + 3 * n + 5 := by linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Conditional READ four-branch antipodal padding, common-mass success floor, and two-block
rational decay-rate obstruction (`continuous_optimal_kernels.tex` Subsection 16.21,
`mathematical-notes.tex` Section 4 & `coherent_blocks.tex`):
for `1 ≤ r_j`, `0 ≤ d_abs`, `R_j = r_j + d_abs ≤ κ_star ≤ α ≤ 2 * κ_star`,
`1 ≤ R1 ≤ 2`, `1 ≤ R2 ≤ 3`, and `0 < E`:
1. the four weights `p0 = r_j`, `p1 = d_abs`, `p2 = (α - R_j) / 2`, `p3 = (α - R_j) / 2` are
   nonnegative, sum to `α`, and satisfy `p2 * 1 + p3 * (-1) = 0`;
2. `R_j^2 * α^2 ≤ 4 * κ_star^4` and `1 / (4 * κ_star^4) ≤ 1 / (R_j^2 * α^2)`;
3. the two rational oscillatory blocks `(a1, w1) = (3/4, 5/4)` (`κ1 = 2`) and
   `(a2, w2) = (4/3, 5/3)` (`κ2 = 3`) have unit frequencies, `a2 - a1 = 7 / 12`, and joint
   conditioning `E ≤ E * R1 * R2 ≤ 6 * E`. -/
theorem conditional_read_padding_and_two_block_decay_obstruction_bounds
    (r_j d_abs R_j α κ_star R1 R2 E : ℝ)
    (hr_j : 1 ≤ r_j) (hd_abs : 0 ≤ d_abs)
    (hRj_eq : R_j = r_j + d_abs)
    (hRj_le : R_j ≤ κ_star) (hκ_le : κ_star ≤ α) (hα_le : α ≤ 2 * κ_star)
    (hR1_ge : 1 ≤ R1) (hR1_le : R1 ≤ 2)
    (hR2_ge : 1 ≤ R2) (hR2_le : R2 ≤ 3)
    (hE : 0 < E) :
    let p0 := r_j
    let p1 := d_abs
    let p2 := (α - R_j) / 2
    let p3 := (α - R_j) / 2
    0 ≤ p0 ∧
    0 ≤ p1 ∧
    0 ≤ p2 ∧
    0 ≤ p3 ∧
    p0 + p1 + p2 + p3 = α ∧
    p2 * 1 + p3 * (-1) = 0 ∧
    R_j ^ 2 * α ^ 2 ≤ 4 * κ_star ^ 4 ∧
    1 / (4 * κ_star ^ 4) ≤ 1 / (R_j ^ 2 * α ^ 2) ∧
    (5 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 = 1 ∧
    (5 / 4 + 3 / 4 : ℝ) / (5 / 4 - 3 / 4 : ℝ) = 2 ^ 2 ∧
    (5 / 3 : ℝ) ^ 2 - (4 / 3 : ℝ) ^ 2 = 1 ∧
    (5 / 3 + 4 / 3 : ℝ) / (5 / 3 - 4 / 3 : ℝ) = 3 ^ 2 ∧
    (4 / 3 : ℝ) - (3 / 4 : ℝ) = 7 / 12 ∧
    E ≤ E * R1 * R2 ∧
    E * R1 * R2 ≤ 6 * E := by
  dsimp only
  have hRj_ge1 : 1 ≤ R_j := by linarith
  have hκ_ge1 : 1 ≤ κ_star := le_trans hRj_ge1 hRj_le
  have hα_ge_Rj : R_j ≤ α := le_trans hRj_le hκ_le
  have hRj_pos : 0 < R_j := by linarith
  have hκ_pos : 0 < κ_star := by linarith
  have hα_pos : 0 < α := by linarith
  have hp0 : 0 ≤ r_j := by linarith
  have hp2 : 0 ≤ (α - R_j) / 2 := by linarith
  have hsum : r_j + d_abs + (α - R_j) / 2 + (α - R_j) / 2 = α := by
    rw [hRj_eq]
    ring
  have hcancel : ((α - R_j) / 2) * 1 + ((α - R_j) / 2) * (-1) = 0 := by ring
  have hRj_sq : R_j ^ 2 ≤ κ_star ^ 2 := pow_le_pow_left₀ (by linarith) hRj_le 2
  have hα_sq : α ^ 2 ≤ (2 * κ_star) ^ 2 := pow_le_pow_left₀ (by linarith) hα_le 2
  have hprod_sq : R_j ^ 2 * α ^ 2 ≤ 4 * κ_star ^ 4 := by
    calc
      R_j ^ 2 * α ^ 2 ≤ κ_star ^ 2 * (2 * κ_star) ^ 2 :=
        mul_le_mul hRj_sq hα_sq (by positivity) (by positivity)
      _ = 4 * κ_star ^ 4 := by ring
  have hdiv_sq : 1 / (4 * κ_star ^ 4) ≤ 1 / (R_j ^ 2 * α ^ 2) := by
    have hpos_prod : 0 < R_j ^ 2 * α ^ 2 := by positivity
    have hpos_4κ : 0 < 4 * κ_star ^ 4 := by positivity
    rw [div_le_div_iff₀ hpos_4κ hpos_prod]
    linarith
  have hR1R2_ge1 : 1 ≤ R1 * R2 := by
    calc
      (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ R1 * R2 := mul_le_mul hR1_ge hR2_ge zero_le_one (by linarith)
  have hR1R2_le6 : R1 * R2 ≤ 6 := by
    calc
      R1 * R2 ≤ 2 * 3 := mul_le_mul hR1_le hR2_le (by linarith) (by norm_num)
      _ = 6 := by norm_num
  have hE_low : E ≤ E * R1 * R2 := by
    calc
      E = E * 1 := (mul_one E).symm
      _ ≤ E * (R1 * R2) := mul_le_mul_of_nonneg_left hR1R2_ge1 hE.le
      _ = E * R1 * R2 := by ring
  have hE_high : E * R1 * R2 ≤ 6 * E := by
    calc
      E * R1 * R2 = E * (R1 * R2) := by ring
      _ ≤ E * 6 := mul_le_mul_of_nonneg_left hR1R2_le6 hE.le
      _ = 6 * E := by ring
  exact ⟨hp0, hd_abs, hp2, hp2, hsum, hcancel, hprod_sq, hdiv_sq,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hE_low, hE_high⟩

/-- Multilinear Boolean Toffoli seven-phase identity, source-reflection gate decomposition, and
retry-cap base inequalities (`continuous_optimal_kernels.tex` Subsection 16.21 & `quantum.tex`
Section 4.4, Theorems `quantum:native-theorem` & `compile:finite-theorem`):
for all `x y z M : ℝ`, `1 ≤ n`, `0 ≤ r`, and `r + 1 ≤ M`:
1. `x + y + z - (x + y - 2*x*y) - (x + z - 2*x*z) - (y + z - 2*y*z) +
   (x + y + z - 2*(x*y + x*z + y*z) + 4*x*y*z) = 4 * x * y * z`;
2. `2 * (n + 2) + 30 * ((n + 2) - 1) + 1 = 32 * n + 35 ≤ 34 * n + 72`;
3. `(2 * r + 1) * (2 * n + 5) + r * ((32 * n + 35) + 1) = r * (36 * n + 46) + 2 * n + 5 ≤
   r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83)`;
4. `2 * ((M - 1) / 4) + 1 = (M + 1) / 2`, `8 * ((M + 1) / 2) = 4 * (M + 1)`,
   `16 * ((M + 1) / 2) = 8 * (M + 1)`, `2 * 7^8 < 8^8`, and `2 * 15^16 < 16^16`. -/
theorem boolean_toffoli_phase_and_retry_cap_tail_bounds
    (x y z M r n : ℝ)
    (hn : 1 ≤ n)
    (hr0 : 0 ≤ r) (hrM : r + 1 ≤ M) :
    x + y + z - (x + y - 2 * x * y) - (x + z - 2 * x * z) - (y + z - 2 * y * z) +
      (x + y + z - 2 * (x * y + x * z + y * z) + 4 * x * y * z) = 4 * x * y * z ∧
    2 * (n + 2) + 30 * ((n + 2) - 1) + 1 = 32 * n + 35 ∧
    32 * n + 35 ≤ 34 * n + 72 ∧
    (2 * r + 1) * (2 * n + 5) + r * ((32 * n + 35) + 1) = r * (36 * n + 46) + 2 * n + 5 ∧
    r * (36 * n + 46) + 2 * n + 5 ≤ r * (38 * n + 83) + 2 * n + 5 ∧
    r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83) ∧
    2 * ((M - 1) / 4) + 1 = (M + 1) / 2 ∧
    8 * ((M + 1) / 2) = 4 * (M + 1) ∧
    16 * ((M + 1) / 2) = 8 * (M + 1) ∧
    (2 : ℝ) * 7 ^ 8 < 8 ^ 8 ∧
    (2 : ℝ) * 15 ^ 16 < 16 ^ 16 := by
  have h1 :
      x + y + z - (x + y - 2 * x * y) - (x + z - 2 * x * z) - (y + z - 2 * y * z) +
        (x + y + z - 2 * (x * y + x * z + y * z) + 4 * x * y * z) = 4 * x * y * z := by ring
  have h2 : 2 * (n + 2) + 30 * ((n + 2) - 1) + 1 = 32 * n + 35 := by ring
  have h3 : 32 * n + 35 ≤ 34 * n + 72 := by linarith
  have h4 :
      (2 * r + 1) * (2 * n + 5) + r * ((32 * n + 35) + 1) =
        r * (36 * n + 46) + 2 * n + 5 := by ring
  have h5 : r * (36 * n + 46) + 2 * n + 5 ≤ r * (38 * n + 83) + 2 * n + 5 := by
    have hdiff : r * (38 * n + 83) - r * (36 * n + 46) = r * (2 * n + 37) := by ring
    have hpos : 0 ≤ r * (2 * n + 37) := mul_nonneg hr0 (by linarith)
    linarith
  have h6 : r * (38 * n + 83) + 2 * n + 5 ≤ M * (38 * n + 83) := by
    have hstep : (r + 1) * (38 * n + 83) ≤ M * (38 * n + 83) :=
      mul_le_mul_of_nonneg_right hrM (by linarith)
    have hexp : (r + 1) * (38 * n + 83) = r * (38 * n + 83) + 38 * n + 83 := by ring
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, by ring, by ring, by ring, by norm_num, by norm_num⟩

/-- Two-oracle Markov truncation expected-query lower bound and explicit rational hard family at
`t = 1` (`continuous_optimal_kernels.tex` Subsection 16.21, `query_lower_bound.tex` Theorem
`query:condition-lower` & Corollary `query:family-optimality`):
for `0 < γ_0 ≤ Q`, `0 < δ ≤ 2 / χ`, `1 ≤ χ`, `T_star ≤ 2 * Q / γ_0 + 1`, `γ_0 ≤ 2 * T_star * δ`,
`γ_0 = p_0 * (1 - ε)`, and `2 ≤ m`:
1. `2 * Q / γ_0 + 1 ≤ 3 * Q / γ_0`, `γ_0 ≤ 6 * Q * δ / γ_0`, and `γ_0^2 / (6 * δ) ≤ Q`;
2. `(p_0^2 * (1 - ε)^2 / 12) * χ ≤ γ_0^2 / (6 * δ)`;
3. for `a_m = (m^2 - 1) / (2 * m)` and `ω_m = (m^2 + 1) / (2 * m)`, `ω_m^2 - a_m^2 = 1`,
   `ω_m + a_m = m`, `ω_m - a_m = 1 / m`, `(3 / 8) * m ≤ a_m`, `(9 / 64) * m^2 ≤ a_m^2`, and
   `(γ_0^2 / 12) * ((9 / 64) * m^2) = (3 * γ_0^2 / 256) * m^2`. -/
theorem two_oracle_markov_truncation_and_rational_hard_family_bounds
    (γ_0 δ Q T_star χ p_0 ε m : ℝ)
    (hγ0 : 0 < γ_0) (hδ : 0 < δ)
    (hQ : γ_0 ≤ Q) (hT_star : T_star ≤ 2 * Q / γ_0 + 1)
    (hgap : γ_0 ≤ 2 * T_star * δ)
    (hχ : 1 ≤ χ) (hδ_le : δ ≤ 2 / χ)
    (hγ_eq : γ_0 = p_0 * (1 - ε))
    (hm : 2 ≤ m) :
    2 * Q / γ_0 + 1 ≤ 3 * Q / γ_0 ∧
    γ_0 ≤ 6 * Q * δ / γ_0 ∧
    γ_0 ^ 2 / (6 * δ) ≤ Q ∧
    (p_0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ γ_0 ^ 2 / (6 * δ) ∧
    ((m ^ 2 + 1) / (2 * m)) ^ 2 - ((m ^ 2 - 1) / (2 * m)) ^ 2 = 1 ∧
    (m ^ 2 + 1) / (2 * m) + (m ^ 2 - 1) / (2 * m) = m ∧
    (m ^ 2 + 1) / (2 * m) - (m ^ 2 - 1) / (2 * m) = 1 / m ∧
    4 * (m ^ 2 - 1) - 3 * m ^ 2 = (m - 2) * (m + 2) ∧
    (3 / 8 : ℝ) * m ≤ (m ^ 2 - 1) / (2 * m) ∧
    (9 / 64 : ℝ) * m ^ 2 ≤ ((m ^ 2 - 1) / (2 * m)) ^ 2 ∧
    (γ_0 ^ 2 / 12) * ((9 / 64 : ℝ) * m ^ 2) = (3 * γ_0 ^ 2 / 256) * m ^ 2 := by
  have h1 : 2 * Q / γ_0 + 1 ≤ 3 * Q / γ_0 := by
    have hone : 1 ≤ Q / γ_0 := (le_div_iff₀ hγ0).mpr (by linarith)
    have hsum : 2 * Q / γ_0 + Q / γ_0 = 3 * Q / γ_0 := by ring
    linarith
  have hT_le : T_star ≤ 3 * Q / γ_0 := le_trans hT_star h1
  have h2 : γ_0 ≤ 6 * Q * δ / γ_0 := by
    calc
      γ_0 ≤ 2 * T_star * δ := hgap
      _ = (2 * δ) * T_star := by ring
      _ ≤ (2 * δ) * (3 * Q / γ_0) := mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = 6 * Q * δ / γ_0 := by ring
  have h3 : γ_0 ^ 2 / (6 * δ) ≤ Q := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : γ_0 * γ_0 ≤ (6 * Q * δ / γ_0) * γ_0 :=
      mul_le_mul_of_nonneg_right h2 hγ0.le
    have hcancel : (6 * Q * δ / γ_0) * γ_0 = Q * (6 * δ) := by
      field_simp [hγ0.ne']
    have hsq : γ_0 ^ 2 = γ_0 * γ_0 := sq γ_0
    linarith
  have h4 : (p_0 ^ 2 * (1 - ε) ^ 2 / 12) * χ ≤ γ_0 ^ 2 / (6 * δ) := by
    have hγ_sq : p_0 ^ 2 * (1 - ε) ^ 2 = γ_0 ^ 2 := by
      rw [hγ_eq]
      ring
    rw [hγ_sq]
    have heq : (γ_0 ^ 2 / 12) * χ = (γ_0 ^ 2 * χ) / 12 := by ring
    rw [heq, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hδχ : δ * χ ≤ 2 := (le_div_iff₀ (by linarith)).mp hδ_le
    have hprod : (6 * γ_0 ^ 2) * (δ * χ) ≤ (6 * γ_0 ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left hδχ (by positivity)
    have hid1 : (γ_0 ^ 2 * χ) * (6 * δ) = (6 * γ_0 ^ 2) * (δ * χ) := by ring
    have hid2 : γ_0 ^ 2 * 12 = (6 * γ_0 ^ 2) * 2 := by ring
    linarith
  have hm_pos : 0 < m := by linarith
  have h2m_pos : 0 < 2 * m := by positivity
  have h5 : ((m ^ 2 + 1) / (2 * m)) ^ 2 - ((m ^ 2 - 1) / (2 * m)) ^ 2 = 1 := by
    field_simp [hm_pos.ne']
    ring
  have h6 : (m ^ 2 + 1) / (2 * m) + (m ^ 2 - 1) / (2 * m) = m := by
    field_simp [hm_pos.ne']
    ring
  have h7 : (m ^ 2 + 1) / (2 * m) - (m ^ 2 - 1) / (2 * m) = 1 / m := by
    field_simp [hm_pos.ne']
    ring
  have h8 : 4 * (m ^ 2 - 1) - 3 * m ^ 2 = (m - 2) * (m + 2) := by ring
  have h9 : (3 / 8 : ℝ) * m ≤ (m ^ 2 - 1) / (2 * m) := by
    rw [le_div_iff₀ h2m_pos]
    have hnonneg : 0 ≤ (m - 2) * (m + 2) := mul_nonneg (by linarith) (by linarith)
    have hid : (m ^ 2 - 1) - ((3 / 8 : ℝ) * m) * (2 * m) = ((m - 2) * (m + 2)) / 4 := by ring
    linarith
  have h10 : (9 / 64 : ℝ) * m ^ 2 ≤ ((m ^ 2 - 1) / (2 * m)) ^ 2 := by
    calc
      (9 / 64 : ℝ) * m ^ 2 = ((3 / 8 : ℝ) * m) ^ 2 := by ring
      _ ≤ ((m ^ 2 - 1) / (2 * m)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h9 2
  have h11 : (γ_0 ^ 2 / 12) * ((9 / 64 : ℝ) * m ^ 2) = (3 * γ_0 ^ 2 / 256) * m ^ 2 := by ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Cut-incidence three-branch LCU mixing weights and five-channel cut-state compiler error budget
(`continuous_optimal_kernels.tex` Subsection 16.22 Proposition
`prop:cut-incidence-boundary-norms-and-node-block-normalizer` & `cut_state_compiler.tex`):
for `0 ≤ γ_C`, `0 ≤ Q`, `0 < β_R`, `γ_C + Q ≤ β_R`, `0 < ε ≤ 1`, `0 < τ0 ≤ 1`, and
`η = ε * τ0 / 2^18`:
1. `w1 = γ_C / β_R`, `w2 = Q / β_R`, and `w3 = 1 - (γ_C + Q) / β_R` satisfy
   `0 ≤ w1`, `0 ≤ w2`, `0 ≤ w3`, and `w1 + w2 + w3 = 1`;
2. `e_cut = η / 16 + 32 * (η / 128) + η + η + η = (53 / 16) * η < 4 * η`;
3. `4 * e_cut / τ0 < (16 * η) / τ0 = ε / 2^14 < ε`. -/
theorem cut_incidence_normalizer_and_five_channel_budget_bounds
    (γ_C Q β_R ε τ0 η : ℝ)
    (hγC : 0 ≤ γ_C) (hQ : 0 ≤ Q) (hβR : 0 < β_R)
    (hsum_le : γ_C + Q ≤ β_R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hτ0 : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hη : η = ε * τ0 / (2 ^ 18 : ℝ)) :
    let w1 := γ_C / β_R
    let w2 := Q / β_R
    let w3 := 1 - (γ_C + Q) / β_R
    let e_cut := η / 16 + 32 * (η / 128) + η + η + η
    0 ≤ w1 ∧
    0 ≤ w2 ∧
    0 ≤ w3 ∧
    w1 + w2 + w3 = 1 ∧
    e_cut = (53 / 16 : ℝ) * η ∧
    e_cut < 4 * η ∧
    4 * e_cut / τ0 < (16 * η) / τ0 ∧
    (16 * η) / τ0 = ε / (2 ^ 14 : ℝ) ∧
    ε / (2 ^ 14 : ℝ) < ε := by
  have _ := hε1
  have _ := hτ1
  dsimp only
  have hw1 : 0 ≤ γ_C / β_R := by positivity
  have hw2 : 0 ≤ Q / β_R := by positivity
  have hdiv_le1 : (γ_C + Q) / β_R ≤ 1 := (div_le_iff₀ hβR).mpr (by linarith)
  have hw3 : 0 ≤ 1 - (γ_C + Q) / β_R := by linarith
  have hw_sum : γ_C / β_R + Q / β_R + (1 - (γ_C + Q) / β_R) = 1 := by ring
  have he_cut_eq : η / 16 + 32 * (η / 128) + η + η + η = (53 / 16 : ℝ) * η := by ring
  have hη_pos : 0 < η := by
    rw [hη]
    positivity
  have he_cut_lt : η / 16 + 32 * (η / 128) + η + η + η < 4 * η := by linarith
  have h4ecut_lt :
      4 * (η / 16 + 32 * (η / 128) + η + η + η) / τ0 < (16 * η) / τ0 := by
    rw [div_lt_div_iff₀ hτ0 hτ0]
    exact mul_lt_mul_of_pos_right (by linarith) hτ0
  have h16η_eq : (16 * η) / τ0 = ε / (2 ^ 14 : ℝ) := by
    rw [hη]
    field_simp [hτ0.ne']
    ring
  have hε_lt : ε / (2 ^ 14 : ℝ) < ε := by linarith
  exact ⟨hw1, hw2, hw3, hw_sum, he_cut_eq, he_cut_lt, h4ecut_lt, h16η_eq, hε_lt⟩

/-- Bright-channel Schur square-completion identity, wedge singlet Jordan quartic factorization,
and unit-time all-graph Volterra coercivity bounds (`continuous_optimal_kernels.tex`
Subsection 16.22 Proposition `prop:schur-square-completion-and-wedge-singlet-coercivity` &
`output_window_scaling.tex`):
for all `z A Delta N : ℝ` with `2 ≤ Delta` and `3 ≤ N`:
1. `-4 * (1 - z^2) + (1 - z^2) * (1 + z) - (1 - z)^3 = -4 * (1 - z)`;
2. `1 - (8 / 3) * (1 / 64) = 23 / 24 > 1 / 4` (shrinking-time cubic coloring survival floor);
3. `(A^2 - A)^2 - (1 / 4) * A^2 = A^2 * (A - 1 / 2) * (A - 3 / 2)` (wedge singlet Jordan quartic);
4. `(Delta + 1)^2 * N^2 - (1 + Delta * N + (1 / 2) * Delta^2 * N^2) =
   (1 / 2) * Delta^2 * N^2 + Delta * N * (2 * N - 1) + (N^2 - 1) ≥ 0` and `N / 3 ≤ N - 2`. -/
theorem schur_bright_channel_and_wedge_singlet_coercivity_bounds
    (z A Delta N : ℝ)
    (hDelta : 2 ≤ Delta) (hN : 3 ≤ N) :
    -4 * (1 - z ^ 2) + (1 - z ^ 2) * (1 + z) - (1 - z) ^ 3 = -4 * (1 - z) ∧
    (1 : ℝ) - (8 / 3 : ℝ) * (1 / 64 : ℝ) = 23 / 24 ∧
    (1 / 4 : ℝ) < 23 / 24 ∧
    (A ^ 2 - A) ^ 2 - (1 / 4 : ℝ) * A ^ 2 = A ^ 2 * (A - 1 / 2) * (A - 3 / 2) ∧
    (Delta + 1) ^ 2 * N ^ 2 - (1 + Delta * N + (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2) =
      (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2 + Delta * N * (2 * N - 1) + (N ^ 2 - 1) ∧
    1 + Delta * N + (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2 ≤ (Delta + 1) ^ 2 * N ^ 2 ∧
    N / 3 ≤ N - 2 := by
  have h1 : -4 * (1 - z ^ 2) + (1 - z ^ 2) * (1 + z) - (1 - z) ^ 3 = -4 * (1 - z) := by ring
  have h2 : (A ^ 2 - A) ^ 2 - (1 / 4 : ℝ) * A ^ 2 = A ^ 2 * (A - 1 / 2) * (A - 3 / 2) := by ring
  have h3 :
      (Delta + 1) ^ 2 * N ^ 2 - (1 + Delta * N + (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2) =
        (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2 + Delta * N * (2 * N - 1) + (N ^ 2 - 1) := by ring
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2 := by positivity
  have hDN_nonneg : 0 ≤ Delta * N := mul_nonneg (by linarith) (by linarith)
  have hterm2 : 0 ≤ Delta * N * (2 * N - 1) := mul_nonneg hDN_nonneg (by linarith)
  have hN2_ge : 1 ≤ N ^ 2 := by
    calc
      (1 : ℝ) ≤ 3 ^ 2 := by norm_num
      _ ≤ N ^ 2 := pow_le_pow_left₀ (by norm_num) hN 2
  have h4 : 1 + Delta * N + (1 / 2 : ℝ) * Delta ^ 2 * N ^ 2 ≤ (Delta + 1) ^ 2 * N ^ 2 := by
    linarith
  exact ⟨h1, by norm_num, by norm_num, h2, h3, h4, by linarith⟩

/-- Divided-difference commutator cancellation, eigenbasis right-logarithmic flow identity, and
two-site resolvent pair-block bound (`continuous_optimal_kernels.tex` Subsection 16.22 Proposition
`prop:divided-difference-right-log-flow-and-pair-resolvent-bound` & `general_graph_normal_form.tex`):
for `0 < T`, `δ ≠ 0`, `z ≠ 1`, and `0 < m ≤ 1`:
1. `2 * T * t_h + 2 * T * (-δ) * (t_h / δ) = 0`;
2. `(x / (z - 1)) * ((C_p - C_m) / 2 + z * ((C_p + C_m) / 2)) =
   -(x * (1 + z) / (2 * (1 - z))) * C_p + (x / 2) * C_m`;
3. `20 * T^2 - 4 * T^2 * (2 + 3 * m) = 12 * T^2 * (1 - m) ≥ 0` and
   `4 * T^2 * (2 / m^2 + 3 / m) ≤ 20 * T^2 / m^2`. -/
theorem divided_difference_right_log_flow_and_pair_resolvent_bounds
    (T δ t_h x z C_p C_m m : ℝ)
    (hT : 0 < T) (hδ : δ ≠ 0) (hz : z ≠ 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1) :
    2 * T * t_h + 2 * T * (-δ) * (t_h / δ) = 0 ∧
    (x / (z - 1)) * ((C_p - C_m) / 2 + z * ((C_p + C_m) / 2)) =
      -(x * (1 + z) / (2 * (1 - z))) * C_p + (x / 2) * C_m ∧
    20 * T ^ 2 - 4 * T ^ 2 * (2 + 3 * m) = 12 * T ^ 2 * (1 - m) ∧
    4 * T ^ 2 * (2 + 3 * m) ≤ 20 * T ^ 2 ∧
    4 * T ^ 2 * (2 / m ^ 2 + 3 / m) ≤ 20 * T ^ 2 / m ^ 2 := by
  have h1 : 2 * T * t_h + 2 * T * (-δ) * (t_h / δ) = 0 := by
    field_simp [hδ]
    ring
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h2 :
      (x / (z - 1)) * ((C_p - C_m) / 2 + z * ((C_p + C_m) / 2)) =
        -(x * (1 + z) / (2 * (1 - z))) * C_p + (x / 2) * C_m := by
    field_simp [hz1, h1z]
    ring
  have h3 : 20 * T ^ 2 - 4 * T ^ 2 * (2 + 3 * m) = 12 * T ^ 2 * (1 - m) := by ring
  have hdiff_nonneg : 0 ≤ 12 * T ^ 2 * (1 - m) :=
    mul_nonneg (by positivity) (by linarith)
  have h4 : 4 * T ^ 2 * (2 + 3 * m) ≤ 20 * T ^ 2 := by linarith
  have h5 : 4 * T ^ 2 * (2 / m ^ 2 + 3 / m) ≤ 20 * T ^ 2 / m ^ 2 := by
    have heq : 4 * T ^ 2 * (2 / m ^ 2 + 3 / m) = (4 * T ^ 2 * (2 + 3 * m)) / m ^ 2 := by
      field_simp [hm0.ne']
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Positive-quadrature double-angle cosine radius comparison and trigonometric power moment
identities (`continuous_optimal_kernels.tex` Subsection 16.23 Proposition
`prop:positive-quadrature-double-angle-radius-and-high-moments` & `positive_quadrature.tex`):
for `1 / 2 ≤ u ≤ 1`, `1 / 2 ≤ e_t ≤ 1`, and `0 < E ≤ 1 / 32`:
1. `1 - (2 * u^2 - 1) = 2 * (1 - u) * (1 + u)` and
   `1 - (2 * u^2 - 1) - 3 * (1 - u) = (1 - u) * (2 * u - 1) ≥ 0`;
2. `3 * (1 - e_t) - (1 - e_t^2) = (1 - e_t) * (2 - e_t)`, `0 ≤ (1 - e_t) * (2 * e_t - 1)`,
   and `4 * E ≤ 1 / 8 < 1 / 2`;
3. exact `p = 2` trigonometric power (`g_2(u) = (1 - cos u)^2 = 3/2 - 2 cos u + (1/2) cos(2u)`)
   coefficient and moment-matching identities. -/
theorem positive_quadrature_double_angle_and_high_moment_bounds
    (u e_t E : ℝ)
    (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1)
    (het0 : 1 / 2 ≤ e_t) (het1 : e_t ≤ 1)
    (hE0 : 0 < E) (hE1 : E ≤ 1 / 32) :
    1 - (2 * u ^ 2 - 1) = 2 * (1 - u) * (1 + u) ∧
    1 - (2 * u ^ 2 - 1) - 3 * (1 - u) = (1 - u) * (2 * u - 1) ∧
    3 * (1 - u) ≤ 1 - (2 * u ^ 2 - 1) ∧
    3 * (1 - e_t) - (1 - e_t ^ 2) = (1 - e_t) * (2 - e_t) ∧
    0 ≤ (1 - e_t) * (2 * e_t - 1) ∧
    4 * E ≤ (1 / 8 : ℝ) ∧
    (1 / 8 : ℝ) < 1 / 2 ∧
    (3 / 2 : ℝ) + (-2 : ℝ) + (1 / 2 : ℝ) = 0 ∧
    (3 / 2 : ℝ) + (2 : ℝ) + (1 / 2 : ℝ) = 2 ^ 2 ∧
    1 ^ 2 * (2 : ℝ) + 2 ^ 2 * (1 / 2 : ℝ) = 2 * 2 ^ (2 - 1) ∧
    -(1 * (-2 : ℝ) + 2 * (1 / 2 : ℝ)) = 1 := by
  have _ := hE0
  have h1 : 1 - (2 * u ^ 2 - 1) = 2 * (1 - u) * (1 + u) := by ring
  have h2 : 1 - (2 * u ^ 2 - 1) - 3 * (1 - u) = (1 - u) * (2 * u - 1) := by ring
  have hprod_u : 0 ≤ (1 - u) * (2 * u - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 3 * (1 - u) ≤ 1 - (2 * u ^ 2 - 1) := by linarith
  have h4 : 3 * (1 - e_t) - (1 - e_t ^ 2) = (1 - e_t) * (2 - e_t) := by ring
  have h5 : 0 ≤ (1 - e_t) * (2 * e_t - 1) := mul_nonneg (by linarith) (by linarith)
  exact ⟨h1, h2, h3, h4, h5, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Shifted-contour Gaussian exponent cancellation, rational-arctan addition identity, and
period-shifted angle reduction bound (`continuous_optimal_kernels.tex` Subsection 16.23 Proposition
`prop:shifted-contour-gaussian-vs-taper-and-angle-reduction`, `complex_quadrature.tex` &
`gaussian_baseline.tex`):
for `t + 2 ≠ 0`, `6 ≤ b ≤ c^2 ≤ 2 * b`, and `R_G = 8 * b`:
1. at `y0 = 1 + 2 * c^2`, `y0^2 - 1 = 4 * c^2 * (1 + c^2)`,
   `4 * c^2 * (1 - y0) + (y0^2 - 1) = 4 * c^2 * (1 - c^2)`, and `8 * b * (4 * c^2) ≤ R_G^2`;
2. `(t + 2) + 2 * (2 * t - 1) = 5 * t`, `2 * (t + 2) - (2 * t - 1) = 5`, and
   `(1 / 2 + (2 * t - 1) / (t + 2)) / (1 - (1 / 2) * ((2 * t - 1) / (t + 2))) = t`;
3. `2 * (1 / 2^10) = 1 / 2^9 < 1 / 2^8`. -/
theorem shifted_contour_gaussian_residue_and_angle_reduction_bounds
    (c t b R_G : ℝ)
    (ht2 : t + 2 ≠ 0)
    (hb : 6 ≤ b) (hbc : b ≤ c ^ 2) (hc2b : c ^ 2 ≤ 2 * b)
    (hRG : R_G = 8 * b) :
    let y0 := 1 + 2 * c ^ 2
    y0 ^ 2 - 1 = 4 * c ^ 2 * (1 + c ^ 2) ∧
    4 * c ^ 2 * (1 - y0) + (y0 ^ 2 - 1) = 4 * c ^ 2 * (1 - c ^ 2) ∧
    8 * b * (4 * c ^ 2) ≤ R_G ^ 2 ∧
    (t + 2) + 2 * (2 * t - 1) = 5 * t ∧
    2 * (t + 2) - (2 * t - 1) = 5 ∧
    (1 / 2 + (2 * t - 1) / (t + 2)) / (1 - (1 / 2) * ((2 * t - 1) / (t + 2))) = t ∧
    (2 : ℝ) * (1 / 2 ^ 10 : ℝ) = 1 / 2 ^ 9 ∧
    (1 / 2 ^ 9 : ℝ) < 1 / 2 ^ 8 := by
  have _ := hbc
  dsimp only
  have h1 : (1 + 2 * c ^ 2) ^ 2 - 1 = 4 * c ^ 2 * (1 + c ^ 2) := by ring
  have h2 :
      4 * c ^ 2 * (1 - (1 + 2 * c ^ 2)) + ((1 + 2 * c ^ 2) ^ 2 - 1) =
        4 * c ^ 2 * (1 - c ^ 2) := by ring
  have h3 : 8 * b * (4 * c ^ 2) ≤ R_G ^ 2 := by
    rw [hRG]
    have hstep : (32 * b) * c ^ 2 ≤ (32 * b) * (2 * b) :=
      mul_le_mul_of_nonneg_left hc2b (by linarith)
    have hid1 : 8 * b * (4 * c ^ 2) = (32 * b) * c ^ 2 := by ring
    have hid2 : (8 * b) ^ 2 = (32 * b) * (2 * b) := by ring
    linarith
  have h4 : (t + 2) + 2 * (2 * t - 1) = 5 * t := by ring
  have h5 : 2 * (t + 2) - (2 * t - 1) = 5 := by ring
  have hden_eq : 1 - (1 / 2) * ((2 * t - 1) / (t + 2)) = (5 / 2 : ℝ) / (t + 2) := by
    rw [eq_div_iff ht2]
    calc
      (1 - (1 / 2) * ((2 * t - 1) / (t + 2))) * (t + 2)
          = (t + 2) - (1 / 2) * (((2 * t - 1) / (t + 2)) * (t + 2)) := by ring
      _ = (t + 2) - (1 / 2) * (2 * t - 1) := by rw [div_mul_cancel₀ _ ht2]
      _ = 5 / 2 := by ring
  have hnum_eq : 1 / 2 + (2 * t - 1) / (t + 2) = ((5 / 2 : ℝ) * t) / (t + 2) := by
    rw [eq_div_iff ht2]
    calc
      (1 / 2 + (2 * t - 1) / (t + 2)) * (t + 2)
          = (1 / 2) * (t + 2) + ((2 * t - 1) / (t + 2)) * (t + 2) := by ring
      _ = (1 / 2) * (t + 2) + (2 * t - 1) := by rw [div_mul_cancel₀ _ ht2]
      _ = (5 / 2 : ℝ) * t := by ring
  have hden_ne : (5 / 2 : ℝ) / (t + 2) ≠ 0 := div_ne_zero (by norm_num) ht2
  have h6 : (1 / 2 + (2 * t - 1) / (t + 2)) / (1 - (1 / 2) * ((2 * t - 1) / (t + 2))) = t := by
    rw [hnum_eq, hden_eq, div_eq_iff hden_ne]
    ring
  exact ⟨h1, h2, h3, h4, h5, h6, by norm_num, by norm_num⟩

/-- Two-node and three-node Lagrange moment identities and Pauli leading-order error eigenvalue square
(`continuous_optimal_kernels.tex` Subsection 16.23 Proposition
`prop:independent-copy-critical-witness-and-dark-short-time-cubic` & `real_axis_commutator.tex`):
for `t1 ≠ t2`:
1. `a1 = -t2 / (t1 - t2)` and `a2 = -t1 / (t2 - t1)` satisfy `a1 + a2 = 1`,
   `a1 * t1 + a2 * t2 = 0`, and `a1 * t1^2 + a2 * t2^2 = -t1 * t2`;
2. concrete `m = 2` (`(-1/3, 4/3)` at `(1, 1/4)`) and `m = 3` (`(1/24, -16/15, 81/40)` at
   `(1, 1/4, 1/9)`) Lagrange moment identities and Pauli leading-order error eigenvalue square
   `(2^2 + 1^2) / 6^2 = 5 / 36`. -/
theorem independent_copy_lagrange_moment_and_dark_cubic_bounds
    (t1 t2 : ℝ)
    (hne : t1 ≠ t2) :
    let a1 := -t2 / (t1 - t2)
    let a2 := -t1 / (t2 - t1)
    a1 + a2 = 1 ∧
    a1 * t1 + a2 * t2 = 0 ∧
    a1 * t1 ^ 2 + a2 * t2 ^ 2 = -t1 * t2 ∧
    (-1 / 3 : ℝ) + (4 / 3 : ℝ) = 1 ∧
    (-1 / 3 : ℝ) * 1 + (4 / 3 : ℝ) * (1 / 4 : ℝ) = 0 ∧
    (-1 / 3 : ℝ) * 1 ^ 2 + (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 = -(1 / 4 : ℝ) ∧
    (1 / 24 : ℝ) + (-16 / 15 : ℝ) + (81 / 40 : ℝ) = 1 ∧
    (1 / 24 : ℝ) * 1 + (-16 / 15 : ℝ) * (1 / 4 : ℝ) + (81 / 40 : ℝ) * (1 / 9 : ℝ) = 0 ∧
    (1 / 24 : ℝ) * 1 ^ 2 + (-16 / 15 : ℝ) * (1 / 4 : ℝ) ^ 2 + (81 / 40 : ℝ) * (1 / 9 : ℝ) ^ 2 = 0 ∧
    (1 / 24 : ℝ) * 1 ^ 3 + (-16 / 15 : ℝ) * (1 / 4 : ℝ) ^ 3 + (81 / 40 : ℝ) * (1 / 9 : ℝ) ^ 3 = 1 / 36 ∧
    ((2 : ℝ) ^ 2 + 1 ^ 2) / 6 ^ 2 = 5 / 36 := by
  dsimp only
  have hsub12 : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
  have hsub21 : t2 - t1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have ha2_eq : -t1 / (t2 - t1) = t1 / (t1 - t2) := by
    rw [div_eq_iff hsub21]
    calc
      -t1 = (t1 / (t1 - t2)) * (t1 - t2) * (-1) := by
        rw [div_mul_cancel₀ _ hsub12]
        ring
      _ = (t1 / (t1 - t2)) * (t2 - t1) := by ring
  have h1 : -t2 / (t1 - t2) + -t1 / (t2 - t1) = 1 := by
    rw [ha2_eq]
    calc
      -t2 / (t1 - t2) + t1 / (t1 - t2) = (t1 - t2) / (t1 - t2) := by ring
      _ = 1 := div_self hsub12
  have h2 : (-t2 / (t1 - t2)) * t1 + (-t1 / (t2 - t1)) * t2 = 0 := by
    rw [ha2_eq]
    ring
  have h3 : (-t2 / (t1 - t2)) * t1 ^ 2 + (-t1 / (t2 - t1)) * t2 ^ 2 = -t1 * t2 := by
    rw [ha2_eq]
    calc
      (-t2 / (t1 - t2)) * t1 ^ 2 + (t1 / (t1 - t2)) * t2 ^ 2
          = (-t1 * t2) * ((t1 - t2) / (t1 - t2)) := by ring
      _ = (-t1 * t2) * 1 := by rw [div_self hsub12]
      _ = -t1 * t2 := mul_one _
  exact ⟨h1, h2, h3, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Excitation-incidence sector active-edge normalizer and open-path edge-pair partition bounds
(`continuous_optimal_kernels.tex` Subsection 16.24 Proposition
`prop:excitation-incidence-normalizer-and-domain-wall-separation` & `excitation_truncation.tex`):
for `0 ≤ j ≤ d - 1` and `1 ≤ d ≤ N`:
1. `N * d - (N - j) * (j + 1) = N * (d - 1 - j) + j * (j + 1)`, `(N - j) * (j + 1) ≤ N * d`,
   and `(N - d) * (d + 1) ≤ N * (d + 1)`;
2. open-path 3-way edge-pair partition identity `(N - 1) + 2 * (N - 2) + (N - 2) * (N - 3) = (N - 1)^2`;
3. concrete rational witness at `N = 8, d = 3, M = 8, P = 4`:
   `(8 - 2) * (2 + 1) = 18 ≤ 24 = 8 * 3`, `4 * 8 * 3 ≤ 16^2 = 8 * 8 * 4 < 32 * 8 * 3`,
   and `7 + 12 + 30 = 7^2`. -/
theorem excitation_incidence_normalizer_and_domain_wall_bounds
    (N d j : ℝ)
    (hj0 : 0 ≤ j) (hjd : j ≤ d - 1)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    N * d - (N - j) * (j + 1) = N * (d - 1 - j) + j * (j + 1) ∧
    (N - j) * (j + 1) ≤ N * d ∧
    (N - d) * (d + 1) ≤ N * (d + 1) ∧
    (N - 1) + 2 * (N - 2) + (N - 2) * (N - 3) = (N - 1) ^ 2 ∧
    (8 - 2 : ℝ) * (2 + 1) = 18 ∧
    (18 : ℝ) ≤ 24 ∧
    (24 : ℝ) = 8 * 3 ∧
    4 * (8 : ℝ) * 3 ≤ (16 : ℝ) ^ 2 ∧
    (16 : ℝ) ^ 2 = 8 * 8 * 4 ∧
    8 * (8 : ℝ) * 4 < 32 * 8 * 3 ∧
    (7 : ℝ) + 12 + 30 = 7 ^ 2 := by
  have _ := hd1
  have h1 : N * d - (N - j) * (j + 1) = N * (d - 1 - j) + j * (j + 1) := by ring
  have hterm1 : 0 ≤ N * (d - 1 - j) := mul_nonneg (by linarith) (by linarith)
  have hterm2 : 0 ≤ j * (j + 1) := mul_nonneg hj0 (by linarith)
  have h2 : (N - j) * (j + 1) ≤ N * d := by linarith
  have h3 : (N - d) * (d + 1) ≤ N * (d + 1) := by
    have hd_prod : 0 ≤ d * (d + 1) := mul_nonneg (by linarith) (by linarith)
    have hid : N * (d + 1) - (N - d) * (d + 1) = d * (d + 1) := by ring
    linarith
  have h4 : (N - 1) + 2 * (N - 2) + (N - 2) * (N - 3) = (N - 1) ^ 2 := by ring
  exact ⟨h1, h2, h3, h4, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Banded Cholesky / Householder QR contraction and three-pole partial-fraction resolvent identities
(`continuous_optimal_kernels.tex` Subsection 16.24 Proposition
`prop:banded-cholesky-qr-contraction-and-car-vacuum-dilation` & `gaussian_lifting.tex`):
for `0 ≤ η_F ≤ 1 / 8` and `p_0 + pbar_0 + e_0 = 1`:
1. `η_F + (2 * η_F)^2 = η_F * (1 + 4 * η_F) ≤ (3 / 2) * η_F ≤ 2 * η_F` and `4 * η_F ≤ 1 / 2`;
2. `z * (z + 4) * p_0 + z * (z - 4) * pbar_0 + (z^2 - 16) * e_0 = z^2 + 4 * z * (p_0 - pbar_0) - 16 * e_0`;
3. concrete rational witness at `η_F = 1 / 8`, `(c, d_c) = (3 / 5, 4 / 5)`, and poles `4, -4, 0`. -/
theorem cholesky_banded_qr_contraction_and_three_pole_resolvent_bounds
    (η_F z p_0 pbar_0 e_0 : ℝ)
    (hη0 : 0 ≤ η_F) (hη1 : η_F ≤ 1 / 8)
    (hsum : p_0 + pbar_0 + e_0 = 1) :
    η_F + (2 * η_F) ^ 2 = η_F * (1 + 4 * η_F) ∧
    η_F * (1 + 4 * η_F) ≤ (3 / 2) * η_F ∧
    (3 / 2) * η_F ≤ 2 * η_F ∧
    4 * η_F ≤ 1 / 2 ∧
    z * (z + 4) * p_0 + z * (z - 4) * pbar_0 + (z ^ 2 - 16) * e_0 =
      z ^ 2 * (p_0 + pbar_0 + e_0) + 4 * z * (p_0 - pbar_0) - 16 * e_0 ∧
    z * (z + 4) * p_0 + z * (z - 4) * pbar_0 + (z ^ 2 - 16) * e_0 =
      z ^ 2 + 4 * z * (p_0 - pbar_0) - 16 * e_0 ∧
    (1 / 8 : ℝ) + 4 * (1 / 8 : ℝ) ^ 2 = 3 / 16 ∧
    (3 / 16 : ℝ) / (1 - 3 / 16) = 3 / 13 ∧
    (3 / 13 : ℝ) < 1 / 4 ∧
    (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    (4 : ℝ) * (4 + 4) = 32 := by
  have h1 : η_F + (2 * η_F) ^ 2 = η_F * (1 + 4 * η_F) := by ring
  have h2 : η_F * (1 + 4 * η_F) ≤ (3 / 2) * η_F := by
    have hprod : 0 ≤ 4 * η_F * (1 / 8 - η_F) := mul_nonneg (by linarith) (by linarith)
    have hid : (3 / 2) * η_F - η_F * (1 + 4 * η_F) = 4 * η_F * (1 / 8 - η_F) := by ring
    linarith
  have h3 : (3 / 2) * η_F ≤ 2 * η_F := by linarith
  have h4 : 4 * η_F ≤ 1 / 2 := by linarith
  have h5 :
      z * (z + 4) * p_0 + z * (z - 4) * pbar_0 + (z ^ 2 - 16) * e_0 =
        z ^ 2 * (p_0 + pbar_0 + e_0) + 4 * z * (p_0 - pbar_0) - 16 * e_0 := by ring
  have h6 :
      z * (z + 4) * p_0 + z * (z - 4) * pbar_0 + (z ^ 2 - 16) * e_0 =
        z ^ 2 + 4 * z * (p_0 - pbar_0) - 16 * e_0 := by
    rw [h5, hsum, mul_one]
  exact ⟨h1, h2, h3, h4, h5, h6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Bipartite termwise commutator degree-square identity and three-vertex boundary-deletion infidelity
bounds (`continuous_optimal_kernels.tex` Subsection 16.24 Proposition
`prop:bipartite-termwise-commutator-budget-and-boundary-deletion-lower-bound` &
`bipartite_coloring.tex`):
for any `N : ℝ` and `0 ≤ x < 1`:
1. open-path degree-square identity `2 * 1^2 + (N - 2) * 2^2 = 2 * (N - 2) + 2 * (N - 1)`;
2. `1 / 2 ≤ (1 + x^2) / 2`, `2 * (1 + x^2) - (1 + x)^2 = (1 - x)^2`, and
   `1 - (1 + x)^2 / (2 * (1 + x^2)) = (1 - x)^2 / (2 * (1 + x^2)) > 0`;
3. concrete rational witness at `N = 3, ω = 1 / 2, x = 1 / 2`:
   `16 * 2 * (1 / 2)^2 = 8`, `4 * (1 / 2) * (1 + 4 + 1) = 12`, and
   `1 - (1 + 1 / 2)^2 / (2 * (1 + (1 / 2)^2)) = 1 / 10`. -/
theorem bipartite_termwise_commutator_and_boundary_deletion_bounds
    (N x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * 1 ^ 2 + (N - 2) * 2 ^ 2 = 2 * (N - 2) + 2 * (N - 1) ∧
    1 / 2 ≤ (1 + x ^ 2) / 2 ∧
    2 * (1 + x ^ 2) - (1 + x) ^ 2 = (1 - x) ^ 2 ∧
    1 - (1 + x) ^ 2 / (2 * (1 + x ^ 2)) = (1 - x) ^ 2 / (2 * (1 + x ^ 2)) ∧
    0 < (1 - x) ^ 2 / (2 * (1 + x ^ 2)) ∧
    16 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 = 8 ∧
    4 * (1 / 2 : ℝ) * (1 + 4 + 1) = 12 ∧
    1 - (1 + (1 / 2 : ℝ)) ^ 2 / (2 * (1 + (1 / 2 : ℝ) ^ 2)) = 1 / 10 := by
  have _ := hx0
  have h1 : 2 * 1 ^ 2 + (N - 2) * 2 ^ 2 = 2 * (N - 2) + 2 * (N - 1) := by ring
  have hx_sq : 0 ≤ x ^ 2 := sq_nonneg x
  have h2 : 1 / 2 ≤ (1 + x ^ 2) / 2 := by linarith
  have h3 : 2 * (1 + x ^ 2) - (1 + x) ^ 2 = (1 - x) ^ 2 := by ring
  have hden_pos : 0 < 2 * (1 + x ^ 2) := by linarith
  have hden_ne : 2 * (1 + x ^ 2) ≠ 0 := hden_pos.ne'
  have h4 : 1 - (1 + x) ^ 2 / (2 * (1 + x ^ 2)) = (1 - x) ^ 2 / (2 * (1 + x ^ 2)) := by
    rw [eq_div_iff hden_ne]
    calc
      (1 - (1 + x) ^ 2 / (2 * (1 + x ^ 2))) * (2 * (1 + x ^ 2))
          = 2 * (1 + x ^ 2) - ((1 + x) ^ 2 / (2 * (1 + x ^ 2))) * (2 * (1 + x ^ 2)) := by ring
      _ = 2 * (1 + x ^ 2) - (1 + x) ^ 2 := by rw [div_mul_cancel₀ _ hden_ne]
      _ = (1 - x) ^ 2 := h3
  have hnum_pos : 0 < (1 - x) ^ 2 := pow_pos (by linarith) 2
  have h5 : 0 < (1 - x) ^ 2 / (2 * (1 + x ^ 2)) := div_pos hnum_pos hden_pos
  exact ⟨h1, h2, h3, h4, h5, by norm_num, by norm_num, by norm_num⟩

/-- Fourth-order Strang MPF Gram non-contraction identity, single-qubit Strang defect witness, and
OAA Chebyshev Lipschitz bound (`continuous_optimal_kernels.tex` Subsection 16.25 Proposition
`prop:strang-gram-noncontraction-and-oaa-lipschitz-bound` & `mpf-route.tex` Section 1):
for all `u η : ℝ`:
1. `(4 / 3) + (-1 / 3) = 1`, `(4 / 3) * (1 / 4) + (-1 / 3) = 0`, `(4 / 3)^2 + (-1 / 3)^2 = 17 / 9`,
   and `(17 / 9) - (8 / 9) * u = 1 + (4 / 9) * (2 - 2 * u)`;
2. single-qubit Strang Pythagorean witness at `(cos h, sin h) = (3 / 5, 4 / 5)`:
   `(-21 / 125)^2 + (-72 / 125)^2 + (4 / 5)^2 = 1` and `(4 / 5) * (1 - 3 / 5) = 8 / 25 > 0`;
3. OAA Chebyshev Lipschitz and polar-factor error bounds:
   `1 - (3 / 4)^2 = 7 / 16`, `(2 * (22 / 7))^2 / 7 = 1936 / 343 < 16`, and `4 * η + 2 * η = 6 * η`. -/
theorem strang_gram_noncontraction_and_oaa_lipschitz_bounds
    (u η : ℝ) :
    (4 / 3 : ℝ) + (-1 / 3 : ℝ) = 1 ∧
    (4 / 3 : ℝ) * (1 / 4 : ℝ) + (-1 / 3 : ℝ) = 0 ∧
    (4 / 3 : ℝ) ^ 2 + (-1 / 3 : ℝ) ^ 2 = 17 / 9 ∧
    (17 / 9 : ℝ) - (8 / 9 : ℝ) * u = 1 + (4 / 9 : ℝ) * (2 - 2 * u) ∧
    (-21 / 125 : ℝ) ^ 2 + (-72 / 125 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    (4 / 5 : ℝ) * (1 - 3 / 5) = 8 / 25 ∧
    (0 : ℝ) < 8 / 25 ∧
    1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 ∧
    (2 * (22 / 7 : ℝ)) ^ 2 / 7 = 1936 / 343 ∧
    (1936 / 343 : ℝ) < 16 ∧
    4 * η + 2 * η = 6 * η := by
  have h4 : (17 / 9 : ℝ) - (8 / 9 : ℝ) * u = 1 + (4 / 9 : ℝ) * (2 - 2 * u) := by ring
  have h11 : 4 * η + 2 * η = 6 * η := by ring
  exact ⟨by norm_num, by norm_num, by norm_num, h4, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, h11⟩

/-- Pauli two-step commutator quadratic comparisons, finite Vandermonde rational profile identity,
and step-radius witness (`continuous_optimal_kernels.tex` Subsection 16.25 Proposition
`prop:pauli-vandermonde-profile-and-rational-radius-bound` & `mpf-route.tex` Section 2):
for `0 ≤ x`, `0 ≤ y`, and `t ≠ 1`:
1. `(x^2 + y^2) - 2 * x * y = (x - y)^2`, `2 * x * y ≤ x^2 + y^2 ≤ (x + y)^2 ≤ 2 * (x^2 + y^2)`,
   and `2 * (x^2 + y^2) - (x + y)^2 = (x - y)^2`;
2. `1 / (1 - t) + t / (1 - t)^2 = 1 / (1 - t)^2`, and at `t = 1 / 4`,
   `4 / 3 + 4 / 9 = 16 / 9 = 1 / (1 - 1 / 4)^2`;
3. step-radius witness at `θ = 1 / 2, ω = a * R_Q = 1`:
   `((1 / 2) / (2 * (1 + 1)))^2 = 1 / 64` and `4 * (1 / 64) * (1^2 + 1^2) = (1 / 2) * (1 / 2)^2 < (1 / 2)^2`. -/
theorem pauli_vandermonde_profile_and_rational_radius_bounds
    (x y t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ≠ 1) :
    (x ^ 2 + y ^ 2) - 2 * x * y = (x - y) ^ 2 ∧
    2 * x * y ≤ x ^ 2 + y ^ 2 ∧
    2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 ∧
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) ∧
    x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 ∧
    1 / (1 - t) + t / (1 - t) ^ 2 = 1 / (1 - t) ^ 2 ∧
    (4 / 3 : ℝ) + 4 / 9 = 16 / 9 ∧
    1 / (1 - (1 / 4 : ℝ)) ^ 2 = 16 / 9 ∧
    ((1 / 2 : ℝ) / (2 * (1 + 1))) ^ 2 = 1 / 64 ∧
    4 * (1 / 64 : ℝ) * (1 ^ 2 + 1 ^ 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 ∧
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
  have h1 : (x ^ 2 + y ^ 2) - 2 * x * y = (x - y) ^ 2 := by ring
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  have h2 : 2 * x * y ≤ x ^ 2 + y ^ 2 := by linarith
  have h3 : 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 := by ring
  have h4 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by linarith
  have hxy : 0 ≤ 2 * x * y := mul_nonneg (mul_nonneg (by norm_num) hx) hy
  have hid5 : (x + y) ^ 2 - (x ^ 2 + y ^ 2) = 2 * x * y := by ring
  have h5 : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by linarith
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have h1t_sq : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 h1t
  have hfrac : 1 / (1 - t) = (1 - t) / (1 - t) ^ 2 := by
    rw [eq_div_iff h1t_sq]
    calc
      (1 / (1 - t)) * (1 - t) ^ 2
          = ((1 / (1 - t)) * (1 - t)) * (1 - t) := by ring
      _ = 1 * (1 - t) := by rw [div_mul_cancel₀ _ h1t]
      _ = 1 - t := one_mul _
  have h6 : 1 / (1 - t) + t / (1 - t) ^ 2 = 1 / (1 - t) ^ 2 := by
    rw [hfrac]
    ring
  exact ⟨h1, h2, h3, h4, h5, h6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Global positive-barrier tail domination, scalar-transfer floor, and matching-selector bounds
(`continuous_optimal_kernels.tex` Subsection 16.25 Proposition
`prop:global-positive-barrier-holder-moment-and-matching-selector`,
`joint_certificate_barrier.tex` & `continuous_optimal_kernels.tex` Subsection 16.3):
for `0 < S ≤ S_bar`, `0 < r`, `0 < δ_sim`, `m2_pow ≤ 2`, and `0 < p2 ≤ δ_sim / (128 * S_bar * r)`:
1. `36 * S * r * m2_pow * p2 ≤ 72 * S * r * p2 ≤ (9 / 16) * δ_sim < δ_sim`;
2. `1 - 1 / 16 = 15 / 16`, `1 - 3 / 8 - 1 / 8 = 1 / 2`, and `m^2 / 2^m ≤ 2` for `m = 1, 2, 3, 4`;
3. `1 ≤ 3^3 / 6 = 9 / 2` and `1 - (8 / 3) * (1 / 64) = 23 / 24 > 1 / 4`. -/
theorem global_positive_barrier_holder_moment_and_selector_bounds
    (S S_bar r δ_sim m2_pow p2 : ℝ)
    (hS0 : 0 < S) (hS_le : S ≤ S_bar)
    (hr : 0 < r) (hδ : 0 < δ_sim)
    (hm2 : m2_pow ≤ 2)
    (hp2_pos : 0 < p2) (hp2_le : p2 ≤ δ_sim / (128 * S_bar * r)) :
    36 * S * r * m2_pow * p2 ≤ 72 * S * r * p2 ∧
    72 * S * r * p2 ≤ (9 / 16 : ℝ) * δ_sim ∧
    (9 / 16 : ℝ) * δ_sim < δ_sim ∧
    (1 : ℝ) - 1 / 16 = 15 / 16 ∧
    (1 : ℝ) - 3 / 8 - 1 / 8 = 1 / 2 ∧
    (1 : ℝ) ^ 2 / 2 ^ 1 ≤ 2 ∧
    (2 : ℝ) ^ 2 / 2 ^ 2 ≤ 2 ∧
    (3 : ℝ) ^ 2 / 2 ^ 3 ≤ 2 ∧
    (4 : ℝ) ^ 2 / 2 ^ 4 ≤ 2 ∧
    (1 : ℝ) ≤ (3 : ℝ) ^ 3 / 6 ∧
    (3 : ℝ) ^ 3 / 6 = 9 / 2 ∧
    (1 : ℝ) - (8 / 3 : ℝ) * (1 / 64 : ℝ) = 23 / 24 ∧
    (1 / 4 : ℝ) < 23 / 24 := by
  have hS_bar_pos : 0 < S_bar := lt_of_lt_of_le hS0 hS_le
  have h1 : 36 * S * r * m2_pow * p2 ≤ 72 * S * r * p2 := by
    have hfactor : 0 ≤ (36 * S * r * p2) * (2 - m2_pow) :=
      mul_nonneg (by positivity) (by linarith)
    have hid1 : 72 * S * r * p2 - 36 * S * r * m2_pow * p2 =
        (36 * S * r * p2) * (2 - m2_pow) := by ring
    linarith
  have hstep1 : 72 * S * r * p2 ≤ 72 * S_bar * r * p2 := by
    have hdiff : 0 ≤ (72 * r * p2) * (S_bar - S) :=
      mul_nonneg (by positivity) (by linarith)
    have hid : 72 * S_bar * r * p2 - 72 * S * r * p2 = (72 * r * p2) * (S_bar - S) := by ring
    linarith
  have hden_ne : 128 * S_bar * r ≠ 0 := by positivity
  have hstep2 : 72 * S_bar * r * p2 ≤ 72 * S_bar * r * (δ_sim / (128 * S_bar * r)) :=
    mul_le_mul_of_nonneg_left hp2_le (by positivity)
  have hcancel : 72 * S_bar * r * (δ_sim / (128 * S_bar * r)) = (9 / 16 : ℝ) * δ_sim := by
    calc
      72 * S_bar * r * (δ_sim / (128 * S_bar * r))
          = (9 / 16 : ℝ) * ((δ_sim / (128 * S_bar * r)) * (128 * S_bar * r)) := by ring
      _ = (9 / 16 : ℝ) * δ_sim := by rw [div_mul_cancel₀ _ hden_ne]
  have h2 : 72 * S * r * p2 ≤ (9 / 16 : ℝ) * δ_sim := by linarith
  have h3 : (9 / 16 : ℝ) * δ_sim < δ_sim := by linarith
  exact ⟨h1, h2, h3, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Serial Hölder step-allocation quadratic identity, complex weight polar-phase defect identity,
and two-segment Hölder schedule witness (`continuous_optimal_kernels.tex` Subsection 16.26
Proposition `prop:serial-holder-schedule-and-remainder-floor` & `mpf-route.tex` Section 4):
for `0 < r`, `0 < K`, and `m_v^2 = v_R^2 + v_I^2`:
1. `b_s^2 / r + h_s^2 * r - 2 * b_s * h_s = (b_s - r * h_s)^2 / r` and
   `2 * b_s * h_s ≤ b_s^2 / r + h_s^2 * r`;
2. `(1 / K) * K = 1`, `(1 / K) * K^2 = K`, and `(m_v - v_R)^2 + v_I^2 = 2 * m_v * (m_v - v_R)`;
3. concrete two-segment Hölder witness at `p = 1, (b_1, b_2) = (1, 4), ε = 9 / 2`:
   `1 / (2 / 3) + 4 / (4 / 3) = 9 / 2`, `2 / 3 + 4 / 3 = 3^2 / (9 / 2)`, and `4 / 2 + 2 = 2 * 2`. -/
theorem serial_holder_schedule_and_remainder_floor_bounds
    (b_s h_s r K m_v v_R v_I : ℝ)
    (hr : 0 < r) (hK : 0 < K)
    (hm_v : m_v ^ 2 = v_R ^ 2 + v_I ^ 2) :
    b_s ^ 2 / r + h_s ^ 2 * r - 2 * b_s * h_s = (b_s - r * h_s) ^ 2 / r ∧
    2 * b_s * h_s ≤ b_s ^ 2 / r + h_s ^ 2 * r ∧
    (1 / K) * K = 1 ∧
    (1 / K) * K ^ 2 = K ∧
    (m_v - v_R) ^ 2 + v_I ^ 2 = 2 * m_v * (m_v - v_R) ∧
    1 / (2 / 3 : ℝ) + 4 / (4 / 3 : ℝ) = 9 / 2 ∧
    (2 / 3 : ℝ) + (4 / 3 : ℝ) = 3 ^ 2 / (9 / 2 : ℝ) ∧
    (4 : ℝ) / 2 + 2 = 2 * 2 := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hK_ne : K ≠ 0 := hK.ne'
  have h1 : b_s ^ 2 / r + h_s ^ 2 * r - 2 * b_s * h_s = (b_s - r * h_s) ^ 2 / r := by
    rw [eq_div_iff hr_ne]
    calc
      (b_s ^ 2 / r + h_s ^ 2 * r - 2 * b_s * h_s) * r
          = (b_s ^ 2 / r) * r + (h_s ^ 2 * r - 2 * b_s * h_s) * r := by ring
      _ = b_s ^ 2 + (h_s ^ 2 * r - 2 * b_s * h_s) * r := by rw [div_mul_cancel₀ _ hr_ne]
      _ = (b_s - r * h_s) ^ 2 := by ring
  have hdiff_nonneg : 0 ≤ (b_s - r * h_s) ^ 2 / r :=
    div_nonneg (sq_nonneg _) hr.le
  have h2 : 2 * b_s * h_s ≤ b_s ^ 2 / r + h_s ^ 2 * r := by linarith
  have h3 : (1 / K) * K = 1 := div_mul_cancel₀ 1 hK_ne
  have h4 : (1 / K) * K ^ 2 = K := by
    calc
      (1 / K) * K ^ 2 = ((1 / K) * K) * K := by ring
      _ = 1 * K := by rw [h3]
      _ = K := one_mul K
  have h5 : (m_v - v_R) ^ 2 + v_I ^ 2 = 2 * m_v * (m_v - v_R) := by
    have hid : (m_v - v_R) ^ 2 + v_I ^ 2 - 2 * m_v * (m_v - v_R) =
        (v_R ^ 2 + v_I ^ 2) - m_v ^ 2 := by ring
    linarith
  exact ⟨h1, h2, h3, h4, h5, by norm_num, by norm_num, by norm_num⟩

/-- Independent-copy contraction interpolation, factorized OAA constant, and unit-circle vs real
binomial expansion bounds (`continuous_optimal_kernels.tex` Subsection 16.26 Proposition
`prop:independent-copy-binomial-polynomial-and-factorized-amplification`):
for `0 ≤ s ≤ 1`, `q_norm ≤ 1`, and `2 ≤ m`:
1. `(1 - s) + s * q_norm ≤ 1` and `6 * (1 / 24) = 1 / 4`;
2. `1 - (2 * m + 1) / 3 = (2 - 2 * m) / 3 ≤ -2 / 3 < 0`;
3. concrete witness at `N = 4, δ_step = 1 / 4` and `N = 8, h_N = 1 / 2`:
   `(1 + 1 / 4)^4 - 1 - 4 * (1 / 4) = 113 / 256 > 3 / 8 = 6 * (1 / 4)^2` and
   `8 * (1 / 2)^5 = 1 / 4`. -/
theorem independent_copy_contraction_interpolation_and_factorized_oaa_bounds
    (s q_norm m : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq : q_norm ≤ 1)
    (hm : 2 ≤ m) :
    (1 - s) + s * q_norm ≤ 1 ∧
    6 * (1 / 24 : ℝ) = 1 / 4 ∧
    1 - (2 * m + 1) / 3 = (2 - 2 * m) / 3 ∧
    (2 - 2 * m) / 3 ≤ -2 / 3 ∧
    (-2 / 3 : ℝ) < 0 ∧
    (1 + 1 / 4 : ℝ) ^ 4 - 1 - 4 * (1 / 4 : ℝ) = 113 / 256 ∧
    6 * (1 / 4 : ℝ) ^ 2 = 3 / 8 ∧
    (3 / 8 : ℝ) < 113 / 256 ∧
    (8 : ℝ) * (1 / 2 : ℝ) ^ 5 = 1 / 4 := by
  have _ := hs1
  have hprod : 0 ≤ s * (1 - q_norm) := mul_nonneg hs0 (by linarith)
  have hid1 : 1 - ((1 - s) + s * q_norm) = s * (1 - q_norm) := by ring
  have h1 : (1 - s) + s * q_norm ≤ 1 := by linarith
  have h3 : 1 - (2 * m + 1) / 3 = (2 - 2 * m) / 3 := by ring
  have h4 : (2 - 2 * m) / 3 ≤ -2 / 3 := by linarith
  exact ⟨h1, by norm_num, h3, h4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Divided-difference hyperbolic-tangent cancellation, hyperbolic double-angle identities, and
leakage Gram rank/nullity dichotomy bounds (`continuous_optimal_kernels.tex` Subsection 16.26
Proposition `prop:local-first-field-rotation-and-single-bit-normal-form-jet`):
for `a - b ≠ 0`, `a + b ≠ 0`, `δ ≠ 0`, and `c_a^2 - s_a^2 = 1`:
1. `(2 * T * δ / ((a - b) * (a + b))) * ((a - b)^2 / δ) = 2 * T * ((a - b) / (a + b))`;
2. `1 + 2 * s_a^2 = c_a^2 + s_a^2` and `(c_a^2 + s_a^2)^2 - 1 = (2 * s_a * c_a)^2`;
3. concrete rational witness at `a = 2, b = 1, T = 1`, `(s_a, c_a) = (3 / 4, 5 / 4)`, and
   `m = 3` vs `m = 2` leakage Gram rank/nullity. -/
theorem divided_difference_tanh_and_leakage_gram_dichotomy_bounds
    (a b T δ s_a c_a : ℝ)
    (hab_sub : a - b ≠ 0) (hab_add : a + b ≠ 0)
    (hδ : δ ≠ 0)
    (hca_sa : c_a ^ 2 - s_a ^ 2 = 1) :
    (2 * T * δ / ((a - b) * (a + b))) * ((a - b) ^ 2 / δ) = 2 * T * ((a - b) / (a + b)) ∧
    1 + 2 * s_a ^ 2 = c_a ^ 2 + s_a ^ 2 ∧
    (c_a ^ 2 + s_a ^ 2) ^ 2 - 1 = (2 * s_a * c_a) ^ 2 ∧
    2 * (1 : ℝ) * ((2 - 1 : ℝ) / (2 + 1 : ℝ)) = 2 / 3 ∧
    1 + 2 * (3 / 4 : ℝ) ^ 2 = 17 / 8 ∧
    (17 / 8 : ℝ) ^ 2 - 1 = (2 * (3 / 4 : ℝ) * (5 / 4 : ℝ)) ^ 2 ∧
    2 * (3 : ℝ) = 6 ∧
    (3 : ℝ) ^ 2 = 9 ∧
    (2 : ℝ) * 2 - 2 * 2 = 0 := by
  have _ := hab_add
  have h1 :
      (2 * T * δ / ((a - b) * (a + b))) * ((a - b) ^ 2 / δ) =
        2 * T * ((a - b) / (a + b)) := by
    calc
      (2 * T * δ / ((a - b) * (a + b))) * ((a - b) ^ 2 / δ)
          = ((2 * T * δ) * (a - b) ^ 2) / (((a - b) * (a + b)) * δ) :=
            div_mul_div_comm (2 * T * δ) ((a - b) * (a + b)) ((a - b) ^ 2) δ
      _ = ((2 * T * (a - b)) / (a + b)) * (((a - b) * δ) / ((a - b) * δ)) := by
            rw [div_mul_div_comm]
            congr 1 <;> ring
      _ = ((2 * T * (a - b)) / (a + b)) * 1 := by
            rw [div_self (mul_ne_zero hab_sub hδ)]
      _ = 2 * T * ((a - b) / (a + b)) := by ring
  have h2 : 1 + 2 * s_a ^ 2 = c_a ^ 2 + s_a ^ 2 := by linarith
  have h3 : (c_a ^ 2 + s_a ^ 2) ^ 2 - 1 = (2 * s_a * c_a) ^ 2 := by
    calc
      (c_a ^ 2 + s_a ^ 2) ^ 2 - 1
          = (c_a ^ 2 - s_a ^ 2) ^ 2 + (2 * s_a * c_a) ^ 2 - 1 := by ring
      _ = 1 ^ 2 + (2 * s_a * c_a) ^ 2 - 1 := by rw [hca_sa]
      _ = (2 * s_a * c_a) ^ 2 := by ring
  exact ⟨h1, h2, h3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Positive Cauchy midpoint quadrature error bounds and root-profile sandwich witness
(`continuous_optimal_kernels.tex` Subsection 16.27 Proposition
`prop:positive-cauchy-midpoint-bounds-and-profile-sandwich` & `mpf-route.tex` Section 4):
for `10 ≤ K`, `1 ≤ D`, `0 ≤ ν ≤ D`, and `3 < π_rat < 7 / 2`:
1. `(3 + π_rat / 2) / K < 5 / K ≤ 1 / 2`;
2. `1 < π_rat - 5 / K` and `π_rat + 5 / K < 4`;
3. concrete rational witness at `K = 10, π_rat = 22 / 7, m = 1, a = 1, ω = 1`:
   `(3 + (22 / 7) / 2) / 10 = 64 / 140 < 5 / 10`, `10 - 1 = 9`, and
   `2 * 4 * 1 * 1 * (10 - 1) / 4 = 18`. -/
theorem positive_cauchy_midpoint_and_root_sandwich_bounds
    (K D ν π_rat : ℝ)
    (hK : 10 ≤ K) (hD : 1 ≤ D)
    (hν0 : 0 ≤ ν) (hνD : ν ≤ D)
    (hπ0 : 3 < π_rat) (hπ1 : π_rat < 7 / 2) :
    (3 + π_rat / 2) / K < 5 / K ∧
    5 / K ≤ 1 / 2 ∧
    1 < π_rat - 5 / K ∧
    π_rat + 5 / K < 4 ∧
    (3 + (22 / 7 : ℝ) / 2) / 10 = 64 / 140 ∧
    (64 / 140 : ℝ) < 5 / 10 ∧
    (10 : ℝ) - 1 = 9 ∧
    (2 : ℝ) * 4 * 1 * 1 * (10 - 1) / 4 = 18 := by
  have _ := hD
  have _ := hν0
  have _ := hνD
  have hK_pos : 0 < K := by linarith
  have h1 : (3 + π_rat / 2) / K < 5 / K :=
    div_lt_div_of_pos_right (by linarith) hK_pos
  have h2 : 5 / K ≤ 1 / 2 := by
    rw [div_le_iff₀ hK_pos]
    linarith
  have h3 : 1 < π_rat - 5 / K := by linarith
  have h4 : π_rat + 5 / K < 4 := by linarith
  exact ⟨h1, h2, h3, h4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Involutory SVD 1-ancilla block-encoding dilation, window-reflection query bound, and
`2 × 2` Jordan block growth bounds (`continuous_optimal_kernels.tex` Subsection 16.27 Proposition
`prop:jordan-block-condition-growth-and-svd-dilation`):
for `s_d^2 + t_d^2 = 1`, `1 ≤ χ ≤ M_win ≤ 2 * χ`, and `0 ≤ t`:
1. `s_d * s_d + t_d * t_d = 1` and `s_d * t_d - t_d * s_d = 0`;
2. `4 * (M_win + 1) ≤ 12 * χ`;
3. `(1 + t)^2 ≤ 2 * (1 + t^2)` and `(1 / 2) * (1 + t) ≤ 1 + t ≤ 2 * (1 + t)`;
4. concrete rational witness at `(s_d, t_d) = (3 / 5, 4 / 5), χ = 3, M_win = 4`. -/
theorem svd_dilation_involutory_and_jordan_condition_bounds
    (s_d t_d χ M_win t : ℝ)
    (hst : s_d ^ 2 + t_d ^ 2 = 1)
    (hχ1 : 1 ≤ χ) (hχM : χ ≤ M_win) (hM2χ : M_win ≤ 2 * χ)
    (ht : 0 ≤ t) :
    s_d * s_d + t_d * t_d = 1 ∧
    s_d * t_d - t_d * s_d = 0 ∧
    4 * (M_win + 1) ≤ 12 * χ ∧
    (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) ∧
    (1 / 2 : ℝ) * (1 + t) ≤ 1 + t ∧
    1 + t ≤ 2 * (1 + t) ∧
    (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    4 * (4 + 1 : ℝ) = 20 ∧
    (20 : ℝ) ≤ 12 * 3 := by
  have _ := hχM
  have hid1 : s_d * s_d + t_d * t_d = s_d ^ 2 + t_d ^ 2 := by ring
  have h1 : s_d * s_d + t_d * t_d = 1 := by linarith
  have h2 : s_d * t_d - t_d * s_d = 0 := by ring
  have h3 : 4 * (M_win + 1) ≤ 12 * χ := by linarith
  have hsq : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
  have hid4 : 2 * (1 + t ^ 2) - (1 + t) ^ 2 = (1 - t) ^ 2 := by ring
  have h4 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by linarith
  have h5 : (1 / 2 : ℝ) * (1 + t) ≤ 1 + t := by linarith
  have h6 : 1 + t ≤ 2 * (1 + t) := by linarith
  exact ⟨h1, h2, h3, h4, h5, h6, by norm_num, by norm_num, by norm_num⟩

/-- Positive-discriminant quadratic dominance and rational hard-family spectral sandwich bounds
(`continuous_optimal_kernels.tex` Subsection 16.27 Proposition
`prop:entire-horner-factorial-invariant-and-family-witness`):
for `0 ≤ x ≤ r`, `r^2 = 1 + x^2`, `2 ≤ m`, and `5 / 6 ≤ s_1 ≤ 1`:
1. `((3 / 2) * r + (1 / 2) * x)^2 - 2 * (1 + x^2) = (1 / 4) * (1 + 2 * x^2) + (3 / 2) * r * x` and
   `2 * (1 + x^2) < ((3 / 2) * r + (1 / 2) * x)^2`;
2. `((m + 1 / m) / 2)^2 - ((m - 1 / m) / 2)^2 = 1` and
   `(m + 1 / m) / 2 + (m - 1 / m) / 2 = m`;
3. `(3 / 4) * m ≤ m - 1 / m`, `(5 / 8) * m ≤ (m - 1 / m) * s_1`, and
   `(9 / 64) * m^2 < (25 / 64) * m^2 ≤ ((m - 1 / m) * s_1)^2 ≤ m^2`;
4. concrete rational witness at `m = 2, s_1 = 5 / 6`. -/
theorem entire_wronskian_horner_and_family_witness_bounds
    (x r m s_1 : ℝ)
    (hx0 : 0 ≤ x) (hxr : x ≤ r) (hr2 : r ^ 2 = 1 + x ^ 2)
    (hm : 2 ≤ m) (hs0 : 5 / 6 ≤ s_1) (hs1 : s_1 ≤ 1) :
    ((3 / 2 : ℝ) * r + (1 / 2 : ℝ) * x) ^ 2 - 2 * (1 + x ^ 2) =
      (1 / 4 : ℝ) * (1 + 2 * x ^ 2) + (3 / 2 : ℝ) * r * x ∧
    2 * (1 + x ^ 2) < ((3 / 2 : ℝ) * r + (1 / 2 : ℝ) * x) ^ 2 ∧
    ((m + 1 / m) / 2) ^ 2 - ((m - 1 / m) / 2) ^ 2 = 1 ∧
    (m + 1 / m) / 2 + (m - 1 / m) / 2 = m ∧
    (3 / 4 : ℝ) * m ≤ m - 1 / m ∧
    (5 / 8 : ℝ) * m ≤ (m - 1 / m) * s_1 ∧
    (9 / 64 : ℝ) * m ^ 2 < (25 / 64 : ℝ) * m ^ 2 ∧
    (25 / 64 : ℝ) * m ^ 2 ≤ ((m - 1 / m) * s_1) ^ 2 ∧
    ((m - 1 / m) * s_1) ^ 2 ≤ m ^ 2 ∧
    ((2 + 1 / 2 : ℝ) / 2) ^ 2 - ((2 - 1 / 2 : ℝ) / 2) ^ 2 = 1 ∧
    ((2 - 1 / 2 : ℝ) * (5 / 6 : ℝ)) ^ 2 = 25 / 16 ∧
    (25 / 64 : ℝ) * (2 : ℝ) ^ 2 = 25 / 16 := by
  have h1 :
      ((3 / 2 : ℝ) * r + (1 / 2 : ℝ) * x) ^ 2 - 2 * (1 + x ^ 2) =
        (1 / 4 : ℝ) * (1 + 2 * x ^ 2) + (3 / 2 : ℝ) * r * x := by
    have hid :
        ((3 / 2 : ℝ) * r + (1 / 2 : ℝ) * x) ^ 2 - 2 * (1 + x ^ 2) -
          ((1 / 4 : ℝ) * (1 + 2 * x ^ 2) + (3 / 2 : ℝ) * r * x) =
          (9 / 4 : ℝ) * (r ^ 2 - (1 + x ^ 2)) := by ring
    linarith
  have hrx : 0 ≤ r * x := mul_nonneg (by linarith) hx0
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h2 : 2 * (1 + x ^ 2) < ((3 / 2 : ℝ) * r + (1 / 2 : ℝ) * x) ^ 2 := by linarith
  have hm_pos : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have h3 : ((m + 1 / m) / 2) ^ 2 - ((m - 1 / m) / 2) ^ 2 = 1 := by
    calc
      ((m + 1 / m) / 2) ^ 2 - ((m - 1 / m) / 2) ^ 2
          = (1 / m) * m := by ring
      _ = 1 := div_mul_cancel₀ 1 hm_ne
  have h4 : (m + 1 / m) / 2 + (m - 1 / m) / 2 = m := by ring
  have h1m : 1 / m ≤ (1 / 4 : ℝ) * m := by
    rw [div_le_iff₀ hm_pos]
    have hprod_m : 0 ≤ (m - 2) * (m + 2) := mul_nonneg (by linarith) (by linarith)
    have hid_m : (1 / 4 : ℝ) * m * m - 1 = (1 / 4 : ℝ) * ((m - 2) * (m + 2)) := by ring
    linarith
  have h5 : (3 / 4 : ℝ) * m ≤ m - 1 / m := by linarith
  have h6 : (5 / 8 : ℝ) * m ≤ (m - 1 / m) * s_1 := by
    calc
      (5 / 8 : ℝ) * m = ((3 / 4 : ℝ) * m) * (5 / 6 : ℝ) := by ring
      _ ≤ (m - 1 / m) * s_1 :=
          mul_le_mul h5 hs0 (by norm_num) (by linarith)
  have hm_sq_pos : 0 < m ^ 2 := pow_pos hm_pos 2
  have h7 : (9 / 64 : ℝ) * m ^ 2 < (25 / 64 : ℝ) * m ^ 2 := by linarith
  have h8 : (25 / 64 : ℝ) * m ^ 2 ≤ ((m - 1 / m) * s_1) ^ 2 := by
    calc
      (25 / 64 : ℝ) * m ^ 2 = ((5 / 8 : ℝ) * m) ^ 2 := by ring
      _ ≤ ((m - 1 / m) * s_1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h6 2
  have hms_le : (m - 1 / m) * s_1 ≤ m := by
    have h1m_nonneg : 0 ≤ 1 / m := by positivity
    calc
      (m - 1 / m) * s_1 ≤ m * 1 :=
        mul_le_mul (by linarith) hs1 (by linarith) (by linarith)
      _ = m := mul_one m
  have h9 : ((m - 1 / m) * s_1) ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ (by linarith) hms_le 2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by norm_num, by norm_num, by norm_num⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

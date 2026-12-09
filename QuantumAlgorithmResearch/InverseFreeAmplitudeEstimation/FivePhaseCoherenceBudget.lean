import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseCombinedSuccess
set_option backward.isDefEq.respectTransparency false
/-! # A precision-aware finite coherence cutoff

The level is chosen from known delta and tau before all oracle calls. Using a
maximum in the denominator also handles exact calibration delta = 0, without
interpreting a division by zero as an infinite coherent depth.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def fiveCoherenceMesh (delta tau : ℝ) : ℝ :=
  max (4*delta^2) (8*tau/Real.pi)
noncomputable def fiveCoherenceLevel (delta tau : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (1/fiveCoherenceMesh delta tau))

/-- The chosen denominator is positive even at zero calibration error. -/
theorem five_coherence_mesh_bounds (delta tau : ℝ)
    (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1/32) (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    0 < fiveCoherenceMesh delta tau ∧ fiveCoherenceMesh delta tau ≤ 1 := by
  have hd2 : delta^2 ≤ (1/32 : ℝ)^2 := (sq_le_sq₀ hd0 (by norm_num)).mpr hd1
  refine ⟨lt_of_lt_of_le (by positivity : 0 < 8*tau/Real.pi) (le_max_right _ _), ?_⟩
  apply max_le
  · nlinarith
  · apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_gt_three]

/-- The dyadic floor lies within a factor two of the admissible maximum depth. -/
theorem five_coherence_floor (delta tau : ℝ)
    (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1/32) (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let h := fiveCoherenceMesh delta tau
    let q := (2 : ℝ)^(fiveCoherenceLevel delta tau)
    q*h ≤ 1 ∧ 1 < 2*q*h := by
  have hm := five_coherence_mesh_bounds delta tau hd0 hd1 ht0 ht1
  let h := fiveCoherenceMesh delta tau
  have hp : 0 < 1/h := one_div_pos.mpr hm.1
  have hone : 1 ≤ 1/h := (le_div_iff₀ hm.1).mpr (by simpa only [one_mul] using hm.2)
  have hl : 0 ≤ Real.logb 2 (1/h) := Real.logb_nonneg (by norm_num) hone
  have hlo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.floor_le hl)
  rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hp] at hlo
  have hhi := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (Nat.lt_floor_add_one (Real.logb 2 (1/h)))
  rw [Real.rpow_logb (by norm_num) (by norm_num) hp,
    Real.rpow_add_one (by norm_num), Real.rpow_natCast] at hhi
  dsimp only
  change (2 : ℝ)^(Nat.floor (Real.logb 2 (1/h)))*h ≤ 1 ∧
    1 < 2*(2 : ℝ)^(Nat.floor (Real.logb 2 (1/h)))*h
  exact ⟨(le_div_iff₀ hm.1).mp hlo, by
    have hh := (div_lt_iff₀ hm.1).mp hhi
    nlinarith⟩

/-- Both windows and the reciprocal-depth cost bound follow from this one chosen level. -/
theorem five_coherence_windows (delta tau : ℝ)
    (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1/32) (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let q := (2 : ℝ)^(fiveCoherenceLevel delta tau)
    q*delta^2 ≤ 1/4 ∧ q*tau ≤ Real.pi/8 ∧ q ≤ 1/tau ∧
      1/q ≤ 8*delta^2+6*tau := by
  let h := fiveCoherenceMesh delta tau
  let q := (2 : ℝ)^(fiveCoherenceLevel delta tau)
  have hq : 0 < q := by positivity
  have hb := five_coherence_floor delta tau hd0 hd1 ht0 ht1
  change q*h ≤ 1 ∧ 1 < 2*q*h at hb
  have hd := mul_le_mul_of_nonneg_left (le_max_left (4*delta^2) (8*tau/Real.pi)) hq.le
  have ht := mul_le_mul_of_nonneg_left (le_max_right (4*delta^2) (8*tau/Real.pi)) hq.le
  change q*(4*delta^2) ≤ q*h at hd
  change q*(8*tau/Real.pi) ≤ q*h at ht
  have hwindow : q*tau ≤ Real.pi/8 := by
    have he : q*(8*tau/Real.pi) = (8*q*tau)/Real.pi := by ring
    rw [he] at ht
    have hh := (div_le_iff₀ Real.pi_pos).mp (ht.trans hb.1)
    nlinarith
  have hm : h ≤ 4*delta^2+3*tau := by
    apply max_le
    · linarith
    · have hpi : 8*tau/Real.pi ≤ 3*tau := by
        apply (div_le_iff₀ Real.pi_pos).mpr
        nlinarith [mul_pos ht0 (show 0 < Real.pi-3 by linarith [Real.pi_gt_three])]
      nlinarith [sq_nonneg delta]
  have hqtop : q ≤ 1/tau := by
    apply (le_div_iff₀ ht0).mpr
    linarith [Real.pi_lt_four]
  have hinv : 1/q ≤ 8*delta^2+6*tau := by
    apply (div_le_iff₀ hq).mpr
    have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*q)
    nlinarith [hb.2]
  exact ⟨by nlinarith [hb.1], hwindow, hqtop, hinv⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

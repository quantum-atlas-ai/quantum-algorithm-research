import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChartContraction
/-!
# Actual guarded refinement in the affine row chart

The executable classical update reads the anchor, coordinate, previous point,
and report.  Neither the unknown isometry nor its inverse is an argument of
`guardedStep` or `iterate`.  The accuracy hypothesis concerns an actual unit
report and the normalized forward image of the actual previous iterate.
The phase in that hypothesis is used only in the proof.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Total report decoding on every classical input, including failed reports. -/
noncomputable def guardedStep (ell : E →L[ℂ] ℂ) (h x report : E) : E := by
  classical
  exact if 1/2 ≤ ‖ell report‖ then
    if ‖(x+h-chart ell report)-h‖ ≤ 1/4 then
      x+h-chart ell report else h
  else h

/-- The deterministic geometric error budget. -/
noncomputable def radius (j : ℕ) : ℝ := (1/2:ℝ)^j / 16

/-- Actual feedback from the preceding guarded output, starting at the anchor. -/
noncomputable def iterate (ell : E →L[ℂ] ℂ) (h : E)
    (reports : ℕ → E) : ℕ → E
  | 0 => h
  | j+1 => guardedStep ell h (iterate ell h reports j) (reports j)

/-- Arbitrary failed reports still leave the decoder in its declared chart ball. -/
theorem guardedStep_invariant (ell : E →L[ℂ] ℂ) (h x report : E)
    (hh : ell h = 1) (hx : ell x = 1) (hball : ‖x-h‖ ≤ 1/4) :
    ell (guardedStep ell h x report) = 1 ∧
      ‖guardedStep ell h x report-h‖ ≤ 1/4 := by
  classical
  have hquarter : (0 : ℝ) ≤ 1/4 := (norm_nonneg (x-h)).trans hball
  unfold guardedStep
  split_ifs with hden hcandidate
  · have hne : ell report ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hden
      norm_num at hden
    constructor
    · rw [map_sub, map_add, hx, hh, chart_coord ell report hne]
      norm_num
    · exact hcandidate
  · exact ⟨hh, by simpa only [sub_self, norm_zero] using hquarter⟩
  · exact ⟨hh, by simpa only [sub_self, norm_zero] using hquarter⟩

omit [NormedSpace ℂ E] in
private theorem norm_le_of_ball (h x : E) (hnh : ‖h‖ = 1)
    (hball : ‖x-h‖ ≤ 1/4) : ‖x‖ ≤ 5/4 := by
  calc
    ‖x‖ = ‖(x-h)+h‖ := by rw [sub_add_cancel]
    _ ≤ ‖x-h‖ + ‖h‖ := norm_add_le _ _
    _ ≤ 5/4 := by rw [hnh]; linarith

/-- Actual phase-accurate unit reports pass both guards and halve the error. -/
theorem guardedStep_halves (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma r : ℝ) (x report : E)
    (hell : ‖ell‖ ≤ 1) (hh : ell h = 1) (hnh : ‖h‖ = 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1/16)
    (hx : ell x = 1) (hball : ‖x-h‖ ≤ 1/4)
    (hxerror : ‖x-fixed ell h R‖ ≤ r) (hreport : ‖report‖ = 1)
    (haccuracy : ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖z • report-normalized (R x)‖ ≤ r/32) :
    1/2 ≤ ‖ell report‖ ∧
      guardedStep ell h x report = x+h-chart ell report ∧
      ‖guardedStep ell h x report-fixed ell h R‖ ≤ r/2 := by
  classical
  obtain ⟨z, hz, haccuracy⟩ := haccuracy
  have hz0 : z ≠ 0 := by
    intro heq
    simp only [heq, norm_zero] at hz
    norm_num at hz
  have hnx : ‖x‖ ≤ 5/4 := norm_le_of_ball h x hnh hball
  have hRxnorm : ‖R x‖ = ‖x‖ := R.norm_map x
  have hRxupper : ‖R x‖ ≤ 5/4 := by rwa [hRxnorm]
  have hRxpositive : 0 < ‖R x‖ := by
    rw [hRxnorm]
    have hone := one_le_norm_of_coord ell x hell hx
    linarith
  have hRxne : R x ≠ 0 := norm_pos_iff.mp hRxpositive
  have hRxnormne : ‖R x‖ ≠ 0 := ne_of_gt hRxpositive
  have hden : 3/4 ≤ ‖ell (R x)‖ :=
    chart_denominator ell x (R x) gamma hell hx hnx hg0 hg1 (hR x)
  have hnormalized_coord_eq :
      ‖ell (normalized (R x))‖ = ‖R x‖⁻¹ * ‖ell (R x)‖ := by
    rw [normalized, map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (R x))]
  have hnormalized_coord_mul :
      ‖ell (normalized (R x))‖ * ‖R x‖ = ‖ell (R x)‖ := by
    rw [hnormalized_coord_eq]
    field_simp [hRxnormne]
  have hnormalized_coord : 3/5 ≤ ‖ell (normalized (R x))‖ := by
    have hmul := mul_le_mul_of_nonneg_left hRxupper
      (norm_nonneg (ell (normalized (R x))))
    rw [hnormalized_coord_mul] at hmul
    nlinarith
  have hell_bound (w : E) : ‖ell w‖ ≤ ‖w‖ := by
    calc
      ‖ell w‖ ≤ ‖ell‖ * ‖w‖ := ell.le_opNorm w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hell (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hcoordinate_error :
      ‖ell (normalized (R x))-ell (z • report)‖ ≤ r/32 := by
    calc
      ‖ell (normalized (R x))-ell (z • report)‖ =
          ‖ell (normalized (R x)-z • report)‖ := by rw [map_sub]
      _ ≤ ‖normalized (R x)-z • report‖ := hell_bound _
      _ = ‖z • report-normalized (R x)‖ := norm_sub_rev _ _
      _ ≤ r/32 := haccuracy
  have hguard_phase : 1/2 ≤ ‖ell (z • report)‖ := by
    have hnormdiff := norm_sub_norm_le
      (ell (normalized (R x))) (ell (z • report))
    nlinarith
  have hphase_coord : ‖ell (z • report)‖ = ‖ell report‖ := by
    rw [map_smul, norm_smul, hz, one_mul]
  have hguard : 1/2 ≤ ‖ell report‖ := by
    rw [← hphase_coord]
    exact hguard_phase
  have hphase_norm : ‖z • report‖ = 1 := by
    rw [norm_smul, hz, hreport, one_mul]
  have hchart_noise : ‖chart ell (R x)-chart ell report‖ ≤ 6*(r/32) := by
    have hstable := chart_stability ell (normalized (R x)) (z • report)
      hell (le_of_eq hphase_norm) (by linarith) hguard_phase
    rw [chart_normalized ell (R x) hRxne, chart_smul ell report z hz0] at hstable
    calc
      ‖chart ell (R x)-chart ell report‖ ≤
          6*‖normalized (R x)-z • report‖ := hstable
      _ = 6*‖z • report-normalized (R x)‖ := by rw [norm_sub_rev]
      _ ≤ 6*(r/32) := mul_le_mul_of_nonneg_left haccuracy (by norm_num)
  have hcandidate_noise :
      ‖(x+h-chart ell report)-step ell h R x‖ ≤ 6*(r/32) := by
    calc
      ‖(x+h-chart ell report)-step ell h R x‖ =
          ‖chart ell (R x)-chart ell report‖ := by
        congr 1
        unfold step
        abel
      _ ≤ 6*(r/32) := hchart_noise
  have hstep_ball : ‖step ell h R x-h‖ ≤ 1/16 :=
    step_maps_ball ell h R gamma x hell hh hnh hg0 hg1 hR hx hball
  have hcandidate_ball : ‖(x+h-chart ell report)-h‖ ≤ 1/4 := by
    calc
      ‖(x+h-chart ell report)-h‖ =
          ‖((x+h-chart ell report)-step ell h R x)+(step ell h R x-h)‖ := by
        congr 1
        abel
      _ ≤ ‖(x+h-chart ell report)-step ell h R x‖ +
          ‖step ell h R x-h‖ := norm_add_le _ _
      _ ≤ 6*(r/32)+1/16 := add_le_add hcandidate_noise hstep_ball
      _ ≤ 1/4 := by linarith
  have hnoreset : guardedStep ell h x report = x+h-chart ell report := by
    simp only [guardedStep, if_pos hguard, if_pos hcandidate_ball]
  have hfixed := fixed_properties ell h R gamma hell hh hnh hg0 hg1 hR
  have hfixednorm : ‖fixed ell h R‖ ≤ 5/4 := by
    calc
      ‖fixed ell h R‖ = ‖(fixed ell h R-h)+h‖ := by rw [sub_add_cancel]
      _ ≤ ‖fixed ell h R-h‖ + ‖h‖ := norm_add_le _ _
      _ ≤ 5/4 := by rw [hnh]; nlinarith [hfixed.2.1]
  have hcontract := step_contraction ell h R gamma x (fixed ell h R)
    hell hg0 hg1 hR hx hfixed.1 hnx hfixednorm
  rw [hfixed.2.2] at hcontract
  have hstep_error : ‖step ell h R x-fixed ell h R‖ ≤ 8*gamma*r :=
    hcontract.trans (mul_le_mul_of_nonneg_left hxerror (by positivity))
  have hgamma_r : gamma*r ≤ (1/128)*r := mul_le_mul_of_nonneg_right hg1 hr0
  refine ⟨hguard, hnoreset, ?_⟩
  rw [hnoreset]
  calc
    ‖(x+h-chart ell report)-fixed ell h R‖ =
        ‖((x+h-chart ell report)-step ell h R x)+
          (step ell h R x-fixed ell h R)‖ := by
      congr 1
      abel
    _ ≤ ‖(x+h-chart ell report)-step ell h R x‖ +
        ‖step ell h R x-fixed ell h R‖ := norm_add_le _ _
    _ ≤ 6*(r/32)+8*gamma*r := add_le_add hcandidate_noise hstep_error
    _ ≤ r/2 := by nlinarith

private theorem radius_nonneg (j : ℕ) : 0 ≤ radius j := by
  unfold radius
  positivity

private theorem radius_le (j : ℕ) : radius j ≤ 1/16 := by
  have hp : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold radius
  linarith

private theorem radius_succ (j : ℕ) : radius (j+1) = radius j/2 := by
  unfold radius
  rw [pow_succ]
  ring

/-- Every actual guarded iterate obeys the geometric error invariant. -/
theorem iterate_bound (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma : ℝ) (reports : ℕ → E)
    (hell : ‖ell‖ ≤ 1) (hh : ell h = 1) (hnh : ‖h‖ = 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖)
    (hreport : ∀ j, ‖reports j‖ = 1)
    (haccuracy : ∀ j, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖z • reports j-normalized (R (iterate ell h reports j))‖ ≤ radius j/32)
    (j : ℕ) :
    ell (iterate ell h reports j) = 1 ∧
      ‖iterate ell h reports j-h‖ ≤ 1/4 ∧
      ‖iterate ell h reports j-fixed ell h R‖ ≤ radius j := by
  induction j with
  | zero =>
      have hfixed := fixed_properties ell h R gamma hell hh hnh hg0 hg1 hR
      have hinitial : ‖h-fixed ell h R‖ ≤ 1/16 := by
        calc
          ‖h-fixed ell h R‖ = ‖fixed ell h R-h‖ := norm_sub_rev _ _
          _ ≤ 6*gamma := hfixed.2.1
          _ ≤ 1/16 := by nlinarith
      refine ⟨?_, ?_, ?_⟩
      · simpa only [iterate] using hh
      · simp only [iterate, sub_self, norm_zero]
        norm_num
      · simpa only [iterate, radius, pow_zero, one_div] using hinitial
  | succ j ih =>
      have hhalf := (guardedStep_halves ell h R gamma (radius j)
        (iterate ell h reports j) (reports j) hell hh hnh hg0 hg1 hR
        (radius_nonneg j) (radius_le j) ih.1 ih.2.1 ih.2.2
        (hreport j) (haccuracy j)).2.2
      have hinvariant := guardedStep_invariant ell h (iterate ell h reports j)
        (reports j) hh ih.1 ih.2.1
      refine ⟨?_, ?_, ?_⟩
      · simpa only [iterate] using hinvariant.1
      · simpa only [iterate] using hinvariant.2
      · simpa only [iterate, radius_succ] using hhalf

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart

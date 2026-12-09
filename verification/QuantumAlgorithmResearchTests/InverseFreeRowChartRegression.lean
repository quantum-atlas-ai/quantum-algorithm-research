import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChartRefinement
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit false
set_option warningAsError true

open scoped ComplexConjugate InnerProductSpace
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart

-- All thirteen complete frozen theorem types, including the literal universe
-- and binder order. Each consumer uses the declaration itself with @.
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (y : E) (hy : ell y ≠ 0) :
    ell (chart ell y) = 1 := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_coord E _ _ ell y hy

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (y : E) (z : ℂ) (hz : z ≠ 0) :
    chart ell (z • y) = chart ell y := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_smul E _ _ ell y z hz

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (x : E)
    (hell : ‖ell‖ ≤ 1) (hx : ell x = 1) : 1 ≤ ‖x‖ := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.one_le_norm_of_coord E _ _ ell x hell hx

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (hx : x ≠ 0) : ‖normalized x‖ = 1 := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.normalized_norm E _ _ x hx

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (x : E) (hx : x ≠ 0) :
    chart ell (normalized x) = chart ell x := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_normalized E _ _ ell x hx

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (x y : E) (gamma : ℝ)
    (hell : ‖ell‖ ≤ 1) (hx : ell x = 1) (hnx : ‖x‖ ≤ 5/4)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (herror : ‖y-x‖ ≤ gamma * ‖x‖) : 3/4 ≤ ‖ell y‖ := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_denominator E _ _ ell x y gamma hell hx hnx hg0 hg1 herror

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (u v : E)
    (hell : ‖ell‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu : 1/2 ≤ ‖ell u‖) (hdenv : 1/2 ≤ ‖ell v‖) :
    ‖chart ell u-chart ell v‖ ≤ 6 * ‖u-v‖ := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_stability E _ _ ell u v hell hv hu hdenv

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma : ℝ) (x y : E)
    (hell : ‖ell‖ ≤ 1) (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖)
    (hx : ell x = 1) (hy : ell y = 1)
    (hnx : ‖x‖ ≤ 5/4) (hny : ‖y‖ ≤ 5/4) :
    ‖step ell h R x-step ell h R y‖ ≤ 8*gamma*‖x-y‖ := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.step_contraction E _ _ ell h R gamma x y hell hg0 hg1 hR hx hy hnx hny

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma : ℝ)
    (hell : ‖ell‖ ≤ 1) (hh : ell h = 1) (hnh : ‖h‖ = 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖) :
    ell (fixed ell h R) = 1 ∧ ‖fixed ell h R-h‖ ≤ 6*gamma ∧
      step ell h R (fixed ell h R) = fixed ell h R := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.fixed_properties E _ _ ell h R gamma hell hh hnh hg0 hg1 hR

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma : ℝ) (x : E)
    (hell : ‖ell‖ ≤ 1) (hh : ell h = 1) (hnh : ‖h‖ = 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖)
    (hx : ell x = 1) (hball : ‖x-h‖ ≤ 1/4) :
    ‖step ell h R x-h‖ ≤ 1/16 := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.step_maps_ball E _ _ ell h R gamma x hell hh hnh hg0 hg1 hR hx hball

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (h x report : E)
    (hh : ell h = 1) (hx : ell x = 1) (hball : ‖x-h‖ ≤ 1/4) :
    ell (guardedStep ell h x report) = 1 ∧
      ‖guardedStep ell h x report-h‖ ≤ 1/4 := by
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.guardedStep_invariant E _ _ ell h x report hh hx hball

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (h : E)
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
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.guardedStep_halves E _ _ ell h R gamma r x report hell hh hnh hg0 hg1 hR hr0 hr1 hx hball hxerror hreport haccuracy

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ell : E →L[ℂ] ℂ) (h : E)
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
  exact @QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.iterate_bound E _ _ ell h R gamma reports hell hh hnh hg0 hg1 hR hreport haccuracy j

-- The coordinate is an actual Hilbert inner product, not the sup norm on
-- functions. These hypotheses are exactly a unit anchor and the source bound.
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h : H) (hh : ‖h‖ = 1) (R : H ≃ₗᵢ[ℂ] H) (gamma : ℝ)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : H, ‖R z-z‖ ≤ gamma*‖z‖) :
    (innerSL ℂ h) (fixed (innerSL ℂ h) h R) = 1 ∧
      ‖fixed (innerSL ℂ h) h R-h‖ ≤ 6*gamma ∧
      step (innerSL ℂ h) h R (fixed (innerSL ℂ h) h R) =
        fixed (innerSL ℂ h) h R := by
  apply fixed_properties (innerSL ℂ h) h R gamma
  · rw [innerSL_apply_norm, hh]
  · simp [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, hh]
  · exact hh
  · exact hg0
  · exact hg1
  · exact hR

section ActualHilbertPlane

private abbrev Plane := EuclideanSpace ℂ (Fin 2)
private noncomputable def anchor : Plane := !₂[1, 0]
private noncomputable def coord : Plane →L[ℂ] ℂ := innerSL ℂ anchor

private theorem coord_apply (x : Plane) : coord x = x 0 := by
  simp [coord, anchor, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]

private theorem anchor_norm : ‖anchor‖ = 1 := by
  simp [anchor, EuclideanSpace.norm_eq, Fin.sum_univ_two]

example : ‖coord‖ = 1 := by rw [coord, innerSL_apply_norm, anchor_norm]

example : normalized (0 : Plane) = 0 := by simp [normalized]

example : chart coord (0 : Plane) = 0 := by simp [chart]

-- A genuinely imaginary report phase cancels in the actual chart.
example : chart coord (Complex.I • anchor) = anchor := by
  rw [chart_smul coord anchor Complex.I Complex.I_ne_zero]
  simp [chart, coord_apply, anchor]

-- The zero and orthogonal-report paths fail the denominator guard.
example : guardedStep coord anchor anchor (0 : Plane) = anchor := by
  simp [guardedStep]

example : guardedStep coord anchor anchor (!₂[0, Complex.I] : Plane) = anchor := by
  simp [guardedStep, coord_apply]

-- This report passes the denominator guard but its actual chart candidate
-- is anchor - i*e1/2, so it fails the ball guard.
example : guardedStep coord anchor anchor (!₂[1, Complex.I / 2] : Plane) = anchor := by
  have hchart : chart coord (!₂[1, Complex.I / 2] : Plane) =
      (!₂[1, Complex.I / 2] : Plane) := by
    simp [chart, coord_apply]
  have hnorm : ‖(anchor+anchor-(!₂[1, Complex.I / 2] : Plane))-anchor‖ = 1/2 := by
    have hfour : Real.sqrt (4:ℝ) = 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num), Real.sqrt_nonneg (4:ℝ)]
    rw [EuclideanSpace.norm_eq]
    norm_num [anchor, Fin.sum_univ_two, Complex.norm_div, hfour]
  norm_num [guardedStep, coord_apply, hchart, hnorm]

private theorem phase_guard_accept :
    guardedStep coord anchor anchor (Complex.I • anchor) = anchor := by
  have hchart : chart coord (Complex.I • anchor) = anchor := by
    rw [chart_smul coord anchor Complex.I Complex.I_ne_zero]
    simp [chart, coord_apply, anchor]
  have hden : 1/2 ≤ ‖coord (Complex.I • anchor)‖ := by norm_num [coord_apply, anchor]
  rw [guardedStep, ite_eq_left hden, hchart]
  simp

example : guardedStep coord anchor anchor (Complex.I • anchor) = anchor := phase_guard_accept

example : radius 0 = (1:ℝ)/16 := by norm_num [radius]

example (reports : ℕ → Plane) : iterate coord anchor reports 0 = anchor := rfl

example : fixed coord anchor (LinearIsometryEquiv.refl ℂ Plane) = anchor := by
  change chart coord anchor = anchor
  simp [chart, coord_apply, anchor]

private theorem constant_phase_iterate (j : ℕ) :
    iterate coord anchor (fun _ => Complex.I • anchor) j = anchor := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate, ih]
    exact phase_guard_accept

-- Complete exact-forward iteration with nontrivial report phases, at all j.
example (j : ℕ) :
    coord (iterate coord anchor (fun _ => Complex.I • anchor) j) = 1 ∧
      ‖iterate coord anchor (fun _ => Complex.I • anchor) j-anchor‖ ≤ 1/4 ∧
      ‖iterate coord anchor (fun _ => Complex.I • anchor) j-
        fixed coord anchor (LinearIsometryEquiv.refl ℂ Plane)‖ ≤ radius j := by
  apply iterate_bound coord anchor (LinearIsometryEquiv.refl ℂ Plane) 0
    (fun _ => Complex.I • anchor)
  · rw [coord, innerSL_apply_norm, anchor_norm]
  · simp [coord_apply, anchor]
  · exact anchor_norm
  · norm_num
  · norm_num
  · intro z
    simp
  · intro k
    simp [norm_smul, anchor_norm]
  · intro k
    refine ⟨-Complex.I, by simp, ?_⟩
    rw [constant_phase_iterate]
    simp [normalized, anchor_norm, smul_smul, radius]
    positivity

-- A concrete nonidentity complex unitary, whose near-identity hypothesis is
-- proved from rational arithmetic rather than passed in as a certificate.
private noncomputable def nearPhase : ℂ := ⟨262143/262145, 1024/262145⟩

private theorem nearPhase_unit : ‖nearPhase‖ = 1 := by
  rw [Complex.norm_def]
  norm_num [nearPhase, Complex.normSq_apply]

private theorem nearPhase_inverse : starRingEnd ℂ nearPhase * nearPhase = 1 := by
  apply Complex.ext <;> norm_num [nearPhase, Complex.mul_re, Complex.mul_im]

private theorem nearPhase_close : ‖nearPhase-1‖ ≤ (1:ℝ)/128 := by
  have hs : ‖nearPhase-1‖ ^ 2 ≤ ((1:ℝ)/128)^2 := by
    rw [Complex.sq_norm]
    norm_num [nearPhase, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [norm_nonneg (nearPhase-1)]

private noncomputable def nearRotation : Plane ≃ₗᵢ[ℂ] Plane where
  toFun x := !₂[nearPhase*x 0, x 1]
  invFun x := !₂[starRingEnd ℂ nearPhase*x 0, x 1]
  left_inv x := by
    ext i
    fin_cases i
    · simp [← mul_assoc, nearPhase_inverse]
    · simp
  right_inv x := by
    ext i
    fin_cases i
    · simp [← mul_assoc, mul_comm nearPhase (starRingEnd ℂ nearPhase),
        nearPhase_inverse]
    · simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [smul_eq_mul, mul_left_comm]
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, nearPhase_unit]

private theorem first_vector_norm (a : ℂ) : ‖(!₂[a, 0] : Plane)‖ = ‖a‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem nearRotation_error (x : Plane) :
    ‖nearRotation x-x‖ ≤ (1:ℝ)/128*‖x‖ := by
  have heq : nearRotation x-x = (!₂[(nearPhase-1)*x 0, 0] : Plane) := by
    ext i
    fin_cases i <;> simp [nearRotation, sub_mul]
  rw [heq, first_vector_norm, norm_mul]
  calc
    ‖nearPhase-1‖*‖x 0‖ ≤ ((1:ℝ)/128)*‖x 0‖ :=
      mul_le_mul_of_nonneg_right nearPhase_close (norm_nonneg _)
    _ ≤ ((1:ℝ)/128)*‖x‖ :=
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (by norm_num)

private noncomputable def obliqueAnchor : Plane := !₂[3/5, 4/5]
private noncomputable def obliqueCoord : Plane →L[ℂ] ℂ := innerSL ℂ obliqueAnchor

private theorem oblique_norm : ‖obliqueAnchor‖ = 1 := by
  norm_num [obliqueAnchor, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Complex.norm_div]

private theorem oblique_coord : obliqueCoord obliqueAnchor = 1 := by
  simp [obliqueCoord, innerSL_apply_apply, inner_self_eq_norm_sq_to_K, oblique_norm]

example : nearRotation obliqueAnchor ≠ obliqueAnchor := by
  intro heq
  have him := congrArg (fun x : Plane => (x 0).im) heq
  norm_num [nearRotation, nearPhase, obliqueAnchor, Complex.mul_im] at him

example : obliqueCoord (fixed obliqueCoord obliqueAnchor nearRotation) = 1 ∧
    ‖fixed obliqueCoord obliqueAnchor nearRotation-obliqueAnchor‖ ≤ 6*((1:ℝ)/128) ∧
    step obliqueCoord obliqueAnchor nearRotation
      (fixed obliqueCoord obliqueAnchor nearRotation) =
        fixed obliqueCoord obliqueAnchor nearRotation := by
  exact fixed_properties obliqueCoord obliqueAnchor nearRotation ((1:ℝ)/128)
    (by rw [obliqueCoord, innerSL_apply_norm, oblique_norm])
    oblique_coord oblique_norm (by norm_num) (by norm_num) nearRotation_error

example : ‖step obliqueCoord obliqueAnchor nearRotation obliqueAnchor-
    obliqueAnchor‖ ≤ (1:ℝ)/16 := by
  exact step_maps_ball obliqueCoord obliqueAnchor nearRotation ((1:ℝ)/128)
    obliqueAnchor (by rw [obliqueCoord, innerSL_apply_norm, oblique_norm])
    oblique_coord oblique_norm (by norm_num) (by norm_num) nearRotation_error
    oblique_coord (by simp)

-- The report here is the actual normalized forward image, not an assumed
-- accuracy certificate. It closes the guards and halves the target error.
example :
    1/2 ≤ ‖obliqueCoord (normalized (nearRotation obliqueAnchor))‖ ∧
      guardedStep obliqueCoord obliqueAnchor obliqueAnchor
        (normalized (nearRotation obliqueAnchor)) =
        obliqueAnchor+obliqueAnchor-
          chart obliqueCoord (normalized (nearRotation obliqueAnchor)) ∧
      ‖guardedStep obliqueCoord obliqueAnchor obliqueAnchor
          (normalized (nearRotation obliqueAnchor))-
        fixed obliqueCoord obliqueAnchor nearRotation‖ ≤ ((1:ℝ)/16)/2 := by
  apply guardedStep_halves obliqueCoord obliqueAnchor nearRotation ((1:ℝ)/128)
    ((1:ℝ)/16) obliqueAnchor (normalized (nearRotation obliqueAnchor))
  · rw [obliqueCoord, innerSL_apply_norm, oblique_norm]
  · exact oblique_coord
  · exact oblique_norm
  · norm_num
  · norm_num
  · exact nearRotation_error
  · norm_num
  · norm_num
  · exact oblique_coord
  · simp
  · have h := (fixed_properties obliqueCoord obliqueAnchor nearRotation ((1:ℝ)/128)
      (by rw [obliqueCoord, innerSL_apply_norm, oblique_norm])
      oblique_coord oblique_norm (by norm_num) (by norm_num) nearRotation_error).2.1
    rw [norm_sub_rev]
    linarith
  · apply normalized_norm
    intro hz
    have hn := nearRotation.norm_map obliqueAnchor
    rw [hz, norm_zero, oblique_norm] at hn
    norm_num at hn
  · refine ⟨1, by simp, ?_⟩
    norm_num


-- A recursively generated nonidentity trajectory: every report is the exact
-- normalized forward image of the preceding actual guarded state. This is a
-- deterministic consumer, not a claim that the probabilistic learner is built.
private noncomputable def exactForwardStates : ℕ → Plane
  | 0 => obliqueAnchor
  | j+1 => guardedStep obliqueCoord obliqueAnchor (exactForwardStates j)
      (normalized (nearRotation (exactForwardStates j)))

private noncomputable def exactForwardReports (j : ℕ) : Plane :=
  normalized (nearRotation (exactForwardStates j))

private theorem exactForward_invariant (j : ℕ) :
    obliqueCoord (exactForwardStates j) = 1 ∧
      ‖exactForwardStates j-obliqueAnchor‖ ≤ (1:ℝ)/4 := by
  induction j with
  | zero => exact ⟨oblique_coord, by simp [exactForwardStates]⟩
  | succ j ih =>
      exact guardedStep_invariant obliqueCoord obliqueAnchor (exactForwardStates j)
        (exactForwardReports j) oblique_coord ih.1 ih.2

private theorem exactForward_iterate (j : ℕ) :
    iterate obliqueCoord obliqueAnchor exactForwardReports j = exactForwardStates j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterate, ih, exactForwardStates, exactForwardReports]

private theorem exactForward_report_unit (j : ℕ) : ‖exactForwardReports j‖ = 1 := by
  apply normalized_norm
  intro hz
  have hx : exactForwardStates j = 0 := nearRotation.injective (by simpa using hz)
  have hc := (exactForward_invariant j).1
  rw [hx, map_zero] at hc
  norm_num at hc

example (j : ℕ) :
    obliqueCoord (iterate obliqueCoord obliqueAnchor exactForwardReports j) = 1 ∧
      ‖iterate obliqueCoord obliqueAnchor exactForwardReports j-obliqueAnchor‖ ≤ (1:ℝ)/4 ∧
      ‖iterate obliqueCoord obliqueAnchor exactForwardReports j-
        fixed obliqueCoord obliqueAnchor nearRotation‖ ≤ radius j := by
  apply iterate_bound obliqueCoord obliqueAnchor nearRotation ((1:ℝ)/128)
    exactForwardReports
  · rw [obliqueCoord, innerSL_apply_norm, oblique_norm]
  · exact oblique_coord
  · exact oblique_norm
  · norm_num
  · norm_num
  · exact nearRotation_error
  · exact exactForward_report_unit
  · intro k
    refine ⟨1, by simp, ?_⟩
    rw [exactForward_iterate]
    simp only [exactForwardReports, one_smul, sub_self, norm_zero]
    unfold radius
    positivity

end ActualHilbertPlane

#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_coord
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_smul
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.one_le_norm_of_coord
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.normalized_norm
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_normalized
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_denominator
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.chart_stability
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.step_contraction
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.fixed_properties
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.step_maps_ball
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.guardedStep_invariant
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.guardedStep_halves
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart.iterate_bound

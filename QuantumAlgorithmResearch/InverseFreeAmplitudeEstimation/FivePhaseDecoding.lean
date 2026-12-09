import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseSchedule
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseVisibility
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Phase decoding from the actual damped five-phase record

Positive radial scaling is used only in the analysis. The decoder reads the
observed Boolean record and never receives the unknown visibility. All powers
refer to the same complex signal; the complete physical law is G36/G37's new
five-phase experiment, not the older four-pulse program.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Positive rescaling preserves the total branch-cut convention, including zero. -/
theorem ramsey_atan2_pos_scale (c s t : ℝ) (ht : 0 < t) :
    ramseyAtan2 (t * c) (t * s) = ramseyAtan2 c s := by
  have he : (⟨t * c, t * s⟩ : ℂ) = (t : ℂ) * (⟨c, s⟩ : ℂ) := by
    apply Complex.ext <;> simp
  simp only [ramseyAtan2, he, Complex.arg_real_mul _ ht]

/-- Unknown positive visibility is eliminated analytically, not supplied to the decoder. -/
theorem ramsey_atan2_damped_accuracy (c s theta r : ℝ) (hr : 3/4 ≤ r)
    (hc : |c - r * Real.cos theta| ≤ 1/16)
    (hs : |s - r * Real.sin theta| ≤ 1/16) :
    ∃ k : ℤ, |ramseyAtan2 c s + 2 * Real.pi * (k : ℝ) - theta| ≤ Real.pi/8 := by
  have hr0 : 0 < r := by linarith
  have hdiv (x y : ℝ) (h : |x - r * y| ≤ 1/16) : |x/r - y| ≤ 1/8 := by
    have he : x/r - y = (x - r*y)/r := by field_simp
    rw [he, abs_div, abs_of_pos hr0]
    apply (div_le_iff₀ hr0).mpr
    exact h.trans (by linarith)
  have hscaled := ramsey_atan2_accuracy (c/r) (s/r) theta
    (hdiv c _ hc) (hdiv s _ hs)
  have he : ramseyAtan2 (c/r) (s/r) = ramseyAtan2 c s := by
    have ec : (1/r)*c = c/r := by ring
    have es : (1/r)*s = s/r := by ring
    simpa only [ec, es] using
      ramsey_atan2_pos_scale c s (1/r) (by positivity)
  simpa only [he] using hscaled

/-- Polar coordinates of every natural power, without choosing a power's principal branch. -/
theorem five_signal_power_parts (z : ℂ) (q : ℕ) :
    (z^q).re = ‖z^q‖ * Real.cos ((q : ℝ) * z.arg) ∧
    (z^q).im = ‖z^q‖ * Real.sin ((q : ℝ) * z.arg) := by
  have h := congrArg (fun w : ℂ => w^q) (Complex.norm_mul_cos_add_sin_mul_I z)
  rw [mul_pow, Complex.cos_add_sin_mul_I_pow] at h
  have hcast : (q : ℂ) * (z.arg : ℂ) = (((q : ℝ) * z.arg : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, zero_add, add_zero, sub_zero, mul_one] at hre him
  exact ⟨by simpa only [norm_pow] using hre.symm,
    by simpa only [norm_pow] using him.symm⟩

/-- Damped coordinates suffice for alias-consistent recovery of the original signal phase. -/
theorem five_damped_unwrap_accuracy (c s : ℕ → ℝ) (z : ℂ) (L : ℕ)
    (harg : |z.arg| ≤ Real.pi/4)
    (hrad : ∀ j ≤ L, 3/4 ≤ ‖z^(2^j)‖)
    (hc : ∀ j ≤ L, |c j - (z^(2^j)).re| ≤ 1/16)
    (hs : ∀ j ≤ L, |s j - (z^(2^j)).im| ≤ 1/16) :
    |ramseyPhaseUnwrap c s L - z.arg| ≤ Real.pi / (8 * (2 : ℝ)^L) := by
  apply ramsey_phase_unwrap_accuracy c s z.arg L harg
  intro j hj
  have hp := five_signal_power_parts z (2^j)
  have hcast : ((2^j : ℕ) : ℝ) = (2 : ℝ)^j := by norm_cast
  rw [hcast] at hp
  apply ramsey_atan2_damped_accuracy (c j) (s j) ((2 : ℝ)^j * z.arg)
    ‖z^(2^j)‖ (hrad j hj)
  · simpa only [hp.1] using hc j hj
  · simpa only [hp.2] using hs j hj

/-- The actual bit record is the only input of the multiscale phase decoder. -/
noncomputable def fiveScheduledEstimate (L : ℕ) (omega : RamseyScheduleRecord L) : ℝ :=
  ramseyPhaseUnwrap (ramseyScheduleMean L omega false) (ramseyScheduleMean L omega true) L

private theorem five_schedule_mean_at {L j : ℕ} (omega : RamseyScheduleRecord L)
    (axis : Bool) (hj : j ≤ L) :
    ramseyScheduleMean L omega axis j =
      fiveEmpiricalMean (omega (⟨j, by omega⟩, axis)) := by
  simp only [ramseyScheduleMean, dif_pos hj]
  rfl

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The same actual record now recovers phase, not merely its damped quadratures. -/
theorem five_scheduled_phase_success {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ)
    (L : ℕ) (hwindow : (2 : ℝ)^L * δ^2 ≤ 1/4)
    (harg : |((B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)).arg| ≤ Real.pi/4) :
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
    23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |fiveScheduledEstimate L omega - z.arg| ≤ Real.pi/(8*(2 : ℝ)^L)),
      fiveScheduledMass B U U0 p m zero hpm L omega := by
  let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
    star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
  have ht := five_scheduled_signal_success B U U0 hB hU hU0 p m zero hpm L
  refine ht.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro omega ho
    have hg := (Finset.mem_filter.mp ho).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change |ramseyPhaseUnwrap _ _ L - z.arg| ≤ _
    apply five_damped_unwrap_accuracy _ _ z L harg
    · intro j hj
      have hp : (2 : ℝ)^j ≤ (2 : ℝ)^L := pow_le_pow_right₀ (by norm_num) hj
      have hv := (five_basis_visibility_power B U U0 hB hU hU0 p m δ hclose (2^j)).1
      change 1 - ((2^j : ℕ) : ℝ) * δ^2 ≤ ‖z^(2^j)‖ at hv
      push_cast at hv
      nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg δ)]
    · intro j hj
      rw [five_schedule_mean_at omega false hj]
      simpa only [fivePhaseQuadrature, Bool.false_eq_true, if_false] using
        (hg (⟨j, by omega⟩, false)).le
    · intro j hj
      rw [five_schedule_mean_at omega true hj]
      simpa only [fivePhaseQuadrature, if_true] using
        (hg (⟨j, by omega⟩, true)).le
  · intro omega _ _
    exact five_fresh_mass_nonneg _ _ _ _ _ _ _ _ _ _

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

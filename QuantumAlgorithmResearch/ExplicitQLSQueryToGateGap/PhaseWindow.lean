module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BatchedLookupRichardson
public import Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

Connect the exact QPE output law to the saturated folded count used by the
one-sided estimator. Both Grover phase signs pass the same readout predicate.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open scoped Classical
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.PhaseWindow

/-- The ideal QPE outcome passes the estimator's folded-angle test. -/
def good {M : ℕ} (θ : ℝ) (y : Fin M) : Prop :=
  |foldedAngle y - θ| ≤ Real.pi / M

/-- Folding a point in the unit interval preserves the good circular window
around either sign of a phase in the lower half interval. -/
theorem fold_good_unit (s t d x : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hd : d ≤ 1 / 2)
    (hx : x = s ∨ x = -s) (h : phaseDistance x t ≤ d) :
    |min t (1 - t) - s| ≤ d := by
  let n := ⌊x - t + 1 / 2⌋
  change |x - t - (n : ℝ)| ≤ d at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hxlo : -1 / 2 ≤ x := by rcases hx with rfl | rfl <;> linarith
  have hxhi : x ≤ 1 / 2 := by rcases hx with rfl | rfl <;> linarith
  have hnl : (-2 : ℤ) < n := by exact_mod_cast (show (-2 : ℝ) < (n : ℝ) by linarith)
  have hnu : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
  have hn : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  have hmin₁ := min_le_left t (1 - t)
  have hmin₂ := min_le_right t (1 - t)
  rcases hn with hn | hn | hn <;> rcases hx with hx | hx
  all_goals
    rw [hn, hx] at hlo hhi
    norm_num at hlo hhi
    apply abs_le.mpr
    refine ⟨?_, by linarith⟩
    have hmin : s - d ≤ min t (1 - t) := le_min (by linarith) (by linarith)
    linarith

/-- The integer fold used by the decoder is the angular rescaling of the unit-circle fold. -/
theorem foldedAngle_eq_fold {M : ℕ} (y : Fin M) :
    foldedAngle y = Real.pi * min (y.val / (M : ℝ)) (1 - y.val / (M : ℝ)) := by
  have hM : 0 < M := Nat.zero_lt_of_lt y.isLt
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold foldedAngle
  rw [Nat.cast_min, Nat.cast_sub y.isLt.le,
    mul_min_of_nonneg (a := Real.pi / (M : ℝ)) _ _ (by positivity),
    mul_min_of_nonneg (a := Real.pi) _ _ Real.pi_pos.le]
  congr 1 <;> field_simp [hm]

/-- Every good circular outcome for either Grover phase sign passes the
controller's exact folded-count test. -/
theorem phaseDistance_imp_good {M : ℕ} (hM : 2 ≤ M) (y : Fin M) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi / 2) (hφ : φ = θ / Real.pi ∨ φ = -(θ / Real.pi))
    (hw : phaseDistance φ (y.val / (M : ℝ)) ≤ 1 / (M : ℝ)) :
    good θ y := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have ht : (y.val : ℝ) < M := by exact_mod_cast y.isLt
  have hf := fold_good_unit (θ / Real.pi) (y.val / (M : ℝ)) (1 / (M : ℝ)) φ
    (by positivity) (by apply (div_le_iff₀ Real.pi_pos).2; linarith)
    (by positivity) (by apply (div_lt_iff₀ hm).2; rwa [one_mul])
    (by apply (div_le_iff₀ hm).2; linarith) hφ hw
  have hrescale : Real.pi * (θ / Real.pi) = θ := by field_simp
  unfold good
  rw [foldedAngle_eq_fold, ← hrescale, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  calc
    _ ≤ Real.pi * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hf Real.pi_pos.le
    _ = _ := by ring

/-- The exact phase kernel places at least `8/π²` mass inside the decoder's good event. -/
theorem decoder_kernel_mass (M : ℕ) (hM : 2 ≤ M) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi / 2) (hφ : φ = θ / Real.pi ∨ φ = -(θ / Real.pi)) :
    8 / Real.pi ^ 2 ≤ ∑ z ∈ Finset.univ.filter (good θ), ‖qpeKernel M φ z‖ ^ 2 := by
  apply (offgrid_phase_window_probability M φ hM).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      phaseDistance_imp_good hM y θ φ hθ0 hθπ hφ (Finset.mem_filter.mp hy).2⟩
  · exact fun z _ _ => sq_nonneg ‖qpeKernel M φ z‖

/-- The joint QPE state of a normalized orthogonal combination of Grover phase
eigenvectors has the same good folded-window guarantee for the actual readout. -/
theorem decoder_actual_mass {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : ℕ) (hM : 2 ≤ M) (U : Matrix I I ℂ) (v : J → QState I) (c : J → ℂ)
    (φ : J → ℝ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi / 2)
    (hφ : ∀ j, φ j = θ / Real.pi ∨ φ j = -(θ / Real.pi))
    (hc : ∑ j, ‖c j‖ ^ 2 = 1)
    (hv : ∀ j k, Inner (v j) (v k) = if j = k then 1 else 0)
    (heig : ∀ j, ApplyGate U (v j) = Complex.exp (2 * Real.pi * Complex.I * φ j) • v j) :
    8 / Real.pi ^ 2 ≤
      ∑ z ∈ Finset.univ.filter (good θ), MarginalProbLeft (qpeOutput M U (∑ j, c j • v j)) {z} := by
  classical
  have hs := (offgrid_qpe_eigen_and_spectral_law M U (0 : QState I) 0 (by omega)).2 J v c φ hv heig
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    8 / Real.pi ^ 2 = (∑ j, ‖c j‖ ^ 2) * (8 / Real.pi ^ 2) := by rw [hc, one_mul]
    _ = ∑ j, ‖c j‖ ^ 2 * (8 / Real.pi ^ 2) := by rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (decoder_kernel_mass M hM θ (φ j) hθ0 hθπ (hφ j)) (sq_nonneg _)

end ExplicitQLS.PhaseWindow

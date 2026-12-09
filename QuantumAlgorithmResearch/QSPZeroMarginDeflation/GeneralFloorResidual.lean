module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorSemantics
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorCost
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianFFTAccuracy
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Accuracy of the same four-FFT producer for the original general input.
All Hermitian data, floor gap, Fourier errors and scale identities are derived.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Explicit analytic budgets imply the original-input residual of this output.
This is a kernel consumed by the tolerance-only endpoint; no factor or
profile-accuracy certificate is an input premise. -/
theorem general_floor_residual_bound
    (d k : ℕ) (p : Fin (d + 1) → ℂ) (η α r τ : ℝ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hgap : α ≤ η / generalFloorScale p)
    (hr : 1 < r) (hr2 : r ≤ 2)
    (hbudget : Real.cosh ((d : ℝ) * Real.log r) - 1 ≤ α / 2)
    (hk : 1 ≤ k) (hfit : 2 * d < 2 ^ k) (hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hthreshold : 4 * (Real.log (2 / α) + Real.pi / 2) /
      ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ) :
    let M := generalFloorScale p
    let Δ := 2 * (d + 1 : ℕ) * τ
    (generalFloorOutput p η k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤ M * Δ * (2 + Δ) + η ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z - 1‖ ≤ M * Δ * (2 + Δ) + η) := by
  classical
  let M := generalFloorScale p
  let Δ := 2 * (d + 1 : ℕ) * τ
  let a := generalFloorProfile p η
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have ha0 : (a 0).im = 0 := general_floor_profile_dc_real p η
  have hmass : hermitianProfileMass a ≤ 1 := general_floor_profile_mass p η hη.le hη1
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (complexLaurentEval a z).re := by
    intro z hz
    exact hgap.trans (((general_floor_profile_bounds p η hη hη1 hP).2.2 z hz).1)
  obtain ⟨_R, _hd, _hre, _him, _hn, _hc, _herr, _hout, hactual⟩ :=
    hermitian_profile_fft_accuracy d k a α r τ ha0 hα hα1 hr hr2 hmass hcircle
      hbudget hk hfit hτ hτhalf hthreshold
  have hpadding : d + 1 ≤ 2 ^ k := by omega
  have hout := general_floor_output_correct d k p η hpadding
  have hqnorm (z : ℂ) : ‖(generalFloorOutput p η k).eval z‖ ^ 2 =
      M * ‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 := by
    rw [hout, eval_mul, eval_C, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hM.le]
  refine ⟨(general_floor_run_cost d k p η).2.2.2.2, ?_⟩
  intro z hz
  have hprofile : M * (complexLaurentEval a z).re = 1 + η - ‖(generalFloorInput p).eval z‖ ^ 2 := by
    rw [general_floor_profile_circle p η z hz, Complex.ofReal_re]
    exact mul_div_cancel₀ _ hM.ne'
  have he := (hactual z hz).2
  change |‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re| ≤ Δ * (2 + Δ) at he
  have hid : circleResidual (generalFloorInput p) (generalFloorOutput p η k) z =
      |M * (‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re) + η| := by
    unfold circleResidual
    rw [hqnorm]
    congr 1
    nlinarith [hprofile]
  have hb : circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤
      M * Δ * (2 + Δ) + η := by
    rw [hid]
    calc
      _ ≤ |M * (‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re)| + |η| := abs_add_le _ _
      _ = M * |‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re| + η := by
        rw [abs_mul, abs_of_nonneg hM.le, abs_of_nonneg hη.le]
      _ ≤ M * (Δ * (2 + Δ)) + η := add_le_add (mul_le_mul_of_nonneg_left he hM.le) (le_refl η)
      _ = _ := by ring
  exact ⟨hb, (circleCompletion_unitarity_defect_eq_residual _ _ _).trans_le hb⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

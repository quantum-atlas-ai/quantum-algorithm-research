module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianLogModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralProfileFactor
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralProfileAnnulus
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # The actual Hermitian profile half-log series on the entire closed disk

The contour coefficients are identified with the Fourier coefficients of the
principal log of the supplied Laurent profile.  The proved even-annulus bound
supplies geometric coefficient decay and closed-disk continuity.  The Cauchy
series and the profile Schwarz representation identify the exponential on the
open disk, then continuity supplies every boundary point. No coefficient tail
or unknown factor is supplied as an input certificate, and no principal log of
the outer polynomial is substituted.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial
open scoped Classical BigOperators
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Actual contour coefficients are the weighted circle averages of the
principal logarithm of the same supplied profile. -/
theorem hermitianLogCoefficient_eq_circleAverage {m : ℕ}
    (c : Fin (m + 1) → ℂ) (n : ℕ) :
    hermitianLogCoefficient c n = Real.circleAverage
      (fun z => z ^ (-(n : ℤ)) * Complex.log (complexLaurentEval c z)) 0 1 := by
  rw [Real.circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
  unfold hermitianLogCoefficient
  congr 1
  apply circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 1)
  intro z hz
  have hz1 : ‖z‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
  simp only [sub_zero, smul_eq_mul]
  rw [← zpow_neg_one, ← mul_assoc, ← zpow_add₀ hz0]
  rw [show -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(n : ℤ)) by omega]

/-- The actual natural-frequency Cauchy coefficients are the same actual
Fourier coefficients, without requiring a decay hypothesis for this identity. -/
theorem hermitianLogCoefficient_eq_fourierCoeff {m : ℕ}
    (c : Fin (m + 1) → ℂ) (n : ℕ) :
    hermitianLogCoefficient c n = fourierCoeff (T := 2 * Real.pi)
      (fun θ : AddCircle (2 * Real.pi) => Complex.log (complexLaurentEval c (θ.toCircle : ℂ)))
      (n : ℤ) := by
  rw [hermitianLogCoefficient_eq_circleAverage]
  exact (canonicalComplement_fourierCoeff_eq_circleAverage
    (fun z => Complex.log (complexLaurentEval c z)) n).symm

private theorem hermitian_positive_series_cauchy {m : ℕ}
    (c : Fin (m + 1) → ℂ)
    (hi : CircleIntegrable (fun u => Complex.log (complexLaurentEval c u)) 0 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => hermitianLogCoefficient c n * z ^ n)
      (Real.circleAverage
        (fun u : ℂ => u / (u - z) * Complex.log (complexLaurentEval c u)) 0 1) := by
  have hs := hasSum_cauchyPowerSeries_integral hi hz
  have hterm (n : ℕ) :
      hermitianLogCoefficient c n * z ^ n =
        cauchyPowerSeries (fun u => Complex.log (complexLaurentEval c u)) 0 1 n (fun _ => z) := by
    rw [cauchyPowerSeries_apply, hermitianLogCoefficient]
    simp only [smul_eq_mul, sub_zero]
    calc
      _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          (z ^ n * ∮ u in C(0, 1),
            u ^ (-((n + 1 : ℕ) : ℤ)) * Complex.log (complexLaurentEval c u)) := by ring
      _ = _ := by
        rw [← circleIntegral.integral_const_mul]
        congr 1
        apply circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 1)
        intro u hu
        simp only [zpow_neg, zpow_natCast, div_pow, pow_succ]
        ring
  have hvalue : Real.circleAverage
      (fun u : ℂ => u / (u - z) * Complex.log (complexLaurentEval c u)) 0 1 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ u in C(0, 1), (u - (0 + z))⁻¹ • Complex.log (complexLaurentEval c u) := by
    rw [Real.circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
    simp only [sub_zero, zero_add, smul_eq_mul]
    congr 1
    apply circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 1)
    intro u hu
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu1]; norm_num)
    simp only [div_eq_mul_inv]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  rw [hvalue]
  simpa only [← hterm] using hs

private theorem hermitian_series_eq_half_circleAverage {m : ℕ}
    (c : Fin (m + 1) → ℂ)
    (hSc : ContinuousOn (fun u => Complex.log (complexLaurentEval c u))
      (Metric.sphere (0 : ℂ) 1))
    (w : ℂ) (hw : ‖w‖ < 1) :
    hermitianLogSeries c w = Real.circleAverage
      (fun u : ℂ => (u + w) / (u - w) * Complex.log (complexLaurentEval c u) / 2) 0 1 := by
  let C : ℂ → ℂ := fun u => u / (u - w)
  have hden (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) 1) : u - w ≠ 0 := by
    intro he
    have he' : u = w := sub_eq_zero.mp he
    have hu' : ‖u‖ = 1 := by simpa using hu
    rw [he'] at hu'
    linarith
  have hCc : ContinuousOn C (Metric.sphere (0 : ℂ) 1) := by
    dsimp [C]
    exact continuousOn_id.div (continuousOn_id.sub continuousOn_const) hden
  have hiS : CircleIntegrable (fun u => Complex.log (complexLaurentEval c u)) 0 1 :=
    hSc.circleIntegrable (by norm_num)
  have hiCS : CircleIntegrable
      (fun u => C u * Complex.log (complexLaurentEval c u)) 0 1 :=
    (hCc.mul hSc).circleIntegrable (by norm_num)
  have hzero : hermitianLogCoefficient c 0 =
      Real.circleAverage (fun u => Complex.log (complexLaurentEval c u)) 0 1 := by
    simp [hermitianLogCoefficient_eq_circleAverage]
  have hsum := (hermitian_positive_series_cauchy c hiS w hw).tsum_eq
  calc
    hermitianLogSeries c w =
        Real.circleAverage (fun u => C u * Complex.log (complexLaurentEval c u)) 0 1 -
          Real.circleAverage (fun u => Complex.log (complexLaurentEval c u)) 0 1 / 2 := by
      rw [hermitianLogSeries, hsum, hzero]
    _ = Real.circleAverage (fun u =>
        C u * Complex.log (complexLaurentEval c u) -
          (2 : ℂ)⁻¹ • Complex.log (complexLaurentEval c u)) 0 1 := by
      have hsub := Real.circleAverage_fun_sub
        (f₁ := fun u => C u * Complex.log (complexLaurentEval c u))
        (f₂ := fun u => (2 : ℂ)⁻¹ • Complex.log (complexLaurentEval c u))
        hiCS hiS.const_smul
      have hmul : Real.circleAverage
          (fun u => (2 : ℂ)⁻¹ • Complex.log (complexLaurentEval c u)) 0 1 =
          (2 : ℂ)⁻¹ • Real.circleAverage (fun u => Complex.log (complexLaurentEval c u)) 0 1 :=
        Real.circleAverage_fun_smul
      rw [hmul] at hsub
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hsub.symm
    _ = _ := by
      apply Real.circleAverage_congr_sphere
      intro u hu
      dsimp [C]
      field_simp [hden u (by simpa using hu)]; ring

private theorem hermitian_series_eq_schwarz_integral {m : ℕ}
    (c : Fin (m + 1) → ℂ)
    (hSc : ContinuousOn (fun u => Complex.log (complexLaurentEval c u))
      (Metric.sphere (0 : ℂ) 1))
    (hreal : ∀ u : ℂ, ‖u‖ = 1 → Complex.log (complexLaurentEval c u) =
      ((Real.log (complexLaurentEval c u).re : ℝ) : ℂ))
    (w : ℂ) (hw : ‖w‖ < 1) :
    hermitianLogSeries c w =
      (1 / (4 * Real.pi) : ℝ) •
        (∫ θ : ℝ in 0..2 * Real.pi,
          (Complex.exp (θ * Complex.I) + w) / (Complex.exp (θ * Complex.I) - w) *
            ((Real.log (complexLaurentEval c (Complex.exp (θ * Complex.I))).re : ℝ) : ℂ)) := by
  rw [hermitian_series_eq_half_circleAverage c hSc w hw, Real.circleAverage_def]
  have hfun :
      (fun θ : ℝ =>
        (circleMap 0 1 θ + w) / (circleMap 0 1 θ - w) *
          Complex.log (complexLaurentEval c (circleMap 0 1 θ)) / 2) =
      (fun θ : ℝ => (1 / 2 : ℝ) •
        ((Complex.exp (θ * Complex.I) + w) / (Complex.exp (θ * Complex.I) - w) *
          ((Real.log (complexLaurentEval c (Complex.exp (θ * Complex.I))).re : ℝ) : ℂ))) := by
    funext θ
    simp only [circleMap, Complex.ofReal_one, one_mul, zero_add]
    rw [hreal _ (Complex.norm_exp_ofReal_mul_I θ)]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  rw [hfun, intervalIntegral.integral_smul, smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero]; ring

/-- G37: the actual Hermitian profile half-log series exponentiates on the whole closed
unit disk to a true finite-degree normalized outer factor.  Continuity at
circle points is derived from the proved even-budget Fourier decay. -/
theorem hermitian_profile_log_series_exp :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℂ) (α r : ℝ),
      (c 0).im = 0 → 0 < α → α ≤ 1 → 1 < r →
      hermitianProfileMass c ≤ 1 →
      (∀ z : ℂ, ‖z‖ = 1 → α ≤ (complexLaurentEval c z).re) →
      Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2 →
      ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
        0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries c z) = R.eval z) := by
  intro m c α r hzero hα hαone hr hmass hcircle hbudget
  obtain ⟨R, hdegree, hRre, hRim, hRclosed, hRcircle, hRschwarz⟩ :=
    hermitian_profile_schwarz m c α hzero hα hcircle
  have hlog := hermitian_profile_log_analytic m c α r hα hαone hr hmass hcircle hbudget
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hinv : r⁻¹ ≤ 1 := ((inv_lt_one₀ hr0).mpr hr).le
  have hSc : ContinuousOn (fun u => Complex.log (complexLaurentEval c u))
      (Metric.sphere (0 : ℂ) 1) := by
    intro u hu
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have huS : r⁻¹ ≤ ‖u‖ ∧ ‖u‖ ≤ r := by rw [hu1]; exact ⟨hinv, hr.le⟩
    exact (hlog.1 u huS).continuousAt.continuousWithinAt
  have hreal : ∀ u : ℂ, ‖u‖ = 1 → Complex.log (complexLaurentEval c u) =
      ((Real.log (complexLaurentEval c u).re : ℝ) : ℂ) := by
    intro u hu
    have hre : (complexLaurentEval c u).re = ‖R.eval u‖ ^ 2 := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hRcircle u hu)
    calc
      Complex.log (complexLaurentEval c u) = Complex.log ((‖R.eval u‖ ^ 2 : ℝ) : ℂ) :=
        congrArg Complex.log (hRcircle u hu)
      _ = ((Real.log (‖R.eval u‖ ^ 2) : ℝ) : ℂ) :=
        (Complex.ofReal_log (sq_nonneg ‖R.eval u‖)).symm
      _ = ((Real.log (complexLaurentEval c u).re : ℝ) : ℂ) := by rw [hre]
  have heq : Set.EqOn (fun w => Complex.exp (hermitianLogSeries c w))
      (fun w => R.eval w) (Metric.ball 0 1) := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa using hw
    dsimp only
    rw [hermitian_series_eq_schwarz_integral c hSc hreal w hwn]
    exact (hRschwarz w hwn).symm
  have hdecay := hermitian_profile_fourier_decay m c α r hα hαone hr hmass hcircle hbudget
  have hcoeff (n : ℕ) : ‖hermitianLogCoefficient c n‖ ≤
      (Real.log (2 / α) + Real.pi / 2) / r ^ n := by
    rw [hermitianLogCoefficient_eq_fourierCoeff]
    simpa only [Int.natAbs_natCast] using hdecay.1 (n : ℤ)
  have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
    ((inv_lt_one₀ hr0).mpr hr)).mul_left (Real.log (2 / α) + Real.pi / 2)
  have hseries : ContinuousOn (hermitianLogSeries c) (Metric.closedBall 0 1) := by
    unfold hermitianLogSeries
    apply ContinuousOn.sub ?_ continuousOn_const
    apply continuousOn_tsum (fun n => continuousOn_const.mul (continuousOn_id.pow n)) hgeom
    intro n w hw
    have hwn : ‖w‖ ≤ 1 := by simpa using hw
    have hpow : ‖w ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hwn
    calc
      ‖hermitianLogCoefficient c n * w ^ n‖ ≤ ‖hermitianLogCoefficient c n‖ := by
        rw [norm_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
          (norm_nonneg (hermitianLogCoefficient c n))
      _ ≤ (Real.log (2 / α) + Real.pi / 2) / r ^ n := hcoeff n
      _ = (Real.log (2 / α) + Real.pi / 2) * (r⁻¹) ^ n := by
        rw [div_eq_mul_inv, inv_pow]
  have hclosedEq := heq.of_subset_closure hseries.cexp R.continuous.continuousOn
    Metric.ball_subset_closedBall
    (by rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)])
  refine ⟨R, hdegree, hRre, hRim, hRclosed, hRcircle, ?_⟩
  intro z hz
  exact hclosedEq (by simpa using hz)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

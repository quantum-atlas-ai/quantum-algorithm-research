module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWCanonicalGaugeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianLogSeries
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
/-! Original-input reflection locks the same canonical series exponential.
This finite strict specialization supplies true reference data, not a phase algorithm. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped ComplexConjugate
open MeasureTheory

theorem rhw_gauge_average_conj (f : ℂ → ℂ) :
    Real.circleAverage (fun z => conj (f z)) 0 1=conj (Real.circleAverage f 0 1) := by
  simp [Real.circleAverage,intervalIntegral,Complex.real_smul,integral_conj,map_ofNat]

theorem rhw_gauge_average_real_of_reflection (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖=1 → conj (f z)=f z⁻¹) :
    (Real.circleAverage f 0 1).im=0 := by
  have he : conj (Real.circleAverage f 0 1)=Real.circleAverage f 0 1 := by
    rw [← rhw_gauge_average_conj,← Real.circleAverage_zero_one_congr_inv (f:=f)]
    apply Real.circleAverage_congr_sphere
    intro z hz
    apply hf z
    simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  linarith only [hi]
theorem rhw_gauge_weighted_average_real (f : ℂ → ℂ) (n : ℤ)
    (hre : ∀ z : ℂ, ‖z‖=1 → (f z).im=0)
    (hinv : ∀ z : ℂ, ‖z‖=1 → f z⁻¹=f z) :
    (Real.circleAverage (fun z => z^(-n)*f z) 0 1).im=0 := by
  apply rhw_gauge_average_real_of_reflection
  intro z hz
  rw [map_mul,map_zpow₀,Complex.conj_eq_iff_im.mpr (hre z hz),← Complex.inv_eq_conj hz,hinv z hz]

theorem rhw_gauge_log_coefficient_real_of_reflection {m : ℕ} (c : Fin (m+1) → ℂ) (n : ℕ)
    (hre : ∀ z : ℂ, ‖z‖=1 → (Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.complexLaurentEval c z)).im=0)
    (hinv : ∀ z : ℂ, ‖z‖=1 → Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.complexLaurentEval c z⁻¹)=Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.complexLaurentEval c z)) :
    (QuantumAlgorithmResearch.QSPZeroMarginDeflation.hermitianLogCoefficient c n).im=0 := by
  rw [QuantumAlgorithmResearch.QSPZeroMarginDeflation.hermitianLogCoefficient_eq_circleAverage]
  exact rhw_gauge_weighted_average_real _ (n:ℤ) hre hinv
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_gauge_original_polynomial_reflection {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0) (z : ℂ) :
    (generalFloorInput p).eval (conj z) = -conj ((generalFloorInput p).eval z) := by
  simp only [generalFloorInput,laurentCoefficientPolynomial_eval,map_sum,map_mul,map_pow]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hc : conj (p i) = -p i := by
    apply Complex.ext <;> simp [hp i]
  rw [hc]
  ring

theorem rhw_gauge_original_profile_inversion {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0) (η : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    complexLaurentEval (generalFloorProfile p η) z⁻¹=complexLaurentEval (generalFloorProfile p η) z := by
  have hzi : ‖z⁻¹‖=1 := by simp [hz]
  rw [general_floor_profile_circle p η z⁻¹ hzi,general_floor_profile_circle p η z hz]
  have he : ‖(generalFloorInput p).eval z⁻¹‖=‖(generalFloorInput p).eval z‖ := by
    rw [Complex.inv_eq_conj hz,rhw_gauge_original_polynomial_reflection p hp z]
    simp
  rw [he]

theorem rhw_gauge_original_log_coefficients_real {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0)
    (hstrict : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) (n : ℕ) :
    (hermitianLogCoefficient (generalFloorProfile p 0) n).im=0 := by
  apply rhw_gauge_log_coefficient_real_of_reflection
  · intro z hz
    rw [general_floor_profile_circle p 0 z hz]
    have hM : 0<generalFloorScale p := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le p)
    have hpos : 0<(1+0-‖(generalFloorInput p).eval z‖^2)/generalFloorScale p := by
      apply div_pos _ hM
      have hs := hstrict z hz
      have hn := norm_nonneg ((generalFloorInput p).eval z)
      nlinarith only [hs,hn]
    rw [←Complex.ofReal_log hpos.le]
    rfl
  · intro z hz
    rw [rhw_gauge_original_profile_inversion p hp 0 z hz]
theorem rhw_gauge_original_series_reflection {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0)
    (hstrict : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) (z : ℂ) :
    hermitianLogSeries (generalFloorProfile p 0) (conj z)=conj (hermitianLogSeries (generalFloorProfile p 0) z) := by
  have hr (n : ℕ) : conj (hermitianLogCoefficient (generalFloorProfile p 0) n)=hermitianLogCoefficient (generalFloorProfile p 0) n :=
    Complex.conj_eq_iff_im.mpr (rhw_gauge_original_log_coefficients_real p hp hstrict n)
  simp only [hermitianLogSeries,map_sub,map_div₀,map_ofNat,Complex.conj_tsum,map_mul,map_pow,hr]

theorem rhw_gauge_same_factor_reflection {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0)
    (hstrict : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1)
    (R : Polynomial ℂ) (hR : strictRatioOuterSpec p R) (z : ℂ) (hz : ‖z‖≤1) :
    R.eval (conj z)=conj (R.eval z) := by
  have he := hR.2.2.2.2.2
  have hzc : ‖conj z‖≤1 := by simpa only [Complex.norm_conj] using hz
  calc
    _ = Complex.exp (hermitianLogSeries (generalFloorProfile p 0) (conj z)) := (he _ hzc).symm
    _ = Complex.exp (conj (hermitianLogSeries (generalFloorProfile p 0) z)) := congrArg Complex.exp (rhw_gauge_original_series_reflection p hp hstrict z)
    _ = conj (Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z)) := Complex.exp_conj _
    _ = _ := congrArg conj (he z hz)
theorem rhw_gauge_same_factor_coefficients_real {d : ℕ} (p : Fin (d+1) → ℂ)
    (hp : ∀ i, (p i).re=0)
    (hstrict : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1)
    (R : Polynomial ℂ) (hR : strictRatioOuterSpec p R) (n : ℕ) :
    (R.coeff n).im=0 := by
  have he : R.map (starRingEnd ℂ)=R := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite ((fun x : ℝ => (x:ℂ)) '' Set.Ioo (-1:ℝ) 1) :=
      (Set.Ioo_infinite (by norm_num : (-1:ℝ)<1)).image Complex.ofReal_injective.injOn
    apply hinf.mono
    rintro z ⟨x,hx,rfl⟩
    have hn : ‖(x:ℂ)‖≤1 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩
    change (R.map (starRingEnd ℂ)).eval (x:ℂ)=R.eval (x:ℂ)
    rw [Polynomial.eval_map]
    calc
      _ = conj (R.eval (x:ℂ)) := by simpa only [Complex.conj_ofReal] using Polynomial.eval₂_at_apply (p:=R) (starRingEnd ℂ) (x:ℂ)
      _ = R.eval (x:ℂ) := by simpa only [Complex.conj_ofReal] using (rhw_gauge_same_factor_reflection p hp hstrict R hR (x:ℂ) hn).symm
  have hc := congrArg (fun P : Polynomial ℂ => P.coeff n) he
  change (R.map (starRingEnd ℂ)).coeff n=R.coeff n at hc
  rw [Polynomial.coeff_map] at hc
  exact Complex.conj_eq_iff_im.mp hc

/-- Complete original frozen G571. -/
theorem rhw_original_profile_reflection_certificate : ∀ (d : ℕ) (p : Fin (d+1) → ℂ),
  (∀ i : Fin (d+1), (p i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) →
  (∀ z : ℂ, (generalFloorInput p).eval (conj z)= -conj ((generalFloorInput p).eval z)) ∧
  (∀ (η : ℝ) (z : ℂ), ‖z‖=1 →
    complexLaurentEval (generalFloorProfile p η) z⁻¹=complexLaurentEval (generalFloorProfile p η) z) ∧
  (∀ n : ℕ, (hermitianLogCoefficient (generalFloorProfile p 0) n).im=0) := by
  intro d p hp hstrict
  exact ⟨rhw_gauge_original_polynomial_reflection p hp,
    fun η z hz => rhw_gauge_original_profile_inversion p hp η z hz,
    rhw_gauge_original_log_coefficients_real p hp hstrict⟩

/-- Complete original frozen G572. -/
theorem rhw_same_canonical_gauge_certificate : ∀ (d : ℕ) (p : Fin (d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (d+1), (p i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) →
  strictRatioOuterSpec p R →
  R.map (starRingEnd ℂ)=R ∧ (∀ n : ℕ, (R.coeff n).im=0) ∧
  (∀ z : ℂ, ‖z‖≤1 → R.eval (conj z)=conj (R.eval z)) := by
  intro d p R hp hstrict hR
  have hm : R.map (starRingEnd ℂ)=R := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map]
    exact Complex.conj_eq_iff_im.mpr (rhw_gauge_same_factor_coefficients_real p hp hstrict R hR n)
  exact ⟨hm,rhw_gauge_same_factor_coefficients_real p hp hstrict R hR,
    fun z hz => rhw_gauge_same_factor_reflection p hp hstrict R hR z hz⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

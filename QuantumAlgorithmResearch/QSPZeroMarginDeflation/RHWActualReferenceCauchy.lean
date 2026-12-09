import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferenceDecomposition
import Mathlib.Analysis.Complex.MeanValue
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
theorem rhw_reference_original_reference_disk_nonzero {n : ℕ} (p : Fin (n+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec p R) (z : ℂ) (hz : ‖z‖≤1) :
    (rhwSuffixReferenceFactor p R).eval z≠0 := by
  rw [rhwSuffixReferenceFactor,eval_mul,eval_C]
  have hM : 0<generalFloorScale p := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le p)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hM)))
    (hR.2.2.2.1 z hz)

theorem rhw_reference_actual_rational_weighted_mean (U Q : Polynomial ℂ)
    (hQ : ∀ z : ℂ, ‖z‖≤1 → Q.eval z≠0) (m : ℕ) :
    Real.circleAverage (fun z => z^m*U.eval z/Q.eval z) 0 1=
      if m=0 then U.eval 0/Q.eval 0 else 0 := by
  have hz : ∀ z∈closure (Metric.ball (0:ℂ) 1), Q.eval z≠0 := by
    intro z hz
    rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)] at hz
    exact hQ z (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)
  have hf : DiffContOnCl ℂ (fun z : ℂ => z^m*U.eval z/Q.eval z) (Metric.ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    refine ⟨?_, ?_⟩
    · exact ((differentiable_id.pow m).mul U.differentiable).differentiableOn.div
        Q.differentiable.differentiableOn (fun z hz' => hz z (subset_closure hz'))
    · exact ((continuous_id.pow m).mul U.differentiable.continuous).continuousOn.div
        Q.differentiable.continuous.continuousOn hz
  have hmean := hf.circleAverage
  by_cases hm : m=0
  · simpa [hm] using hmean
  · simpa [hm] using hmean

theorem rhw_reference_actual_same_reference_weighted_mean {n : ℕ} (p : Fin (n+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec p R) (U : Polynomial ℂ) (m : ℕ) :
    Real.circleAverage (fun z => z^m*U.eval z/(rhwSuffixReferenceFactor p R).eval z) 0 1=
      if m=0 then U.eval 0/(rhwSuffixReferenceFactor p R).eval 0 else 0 :=
  rhw_reference_actual_rational_weighted_mean U _ (rhw_reference_original_reference_disk_nonzero p R hR) m
local instance : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩

theorem rhw_reference_actual_integer_fourier_circle_mean (f : ℂ → ℂ) (n : ℤ) :
    fourierCoeff (T:=2*Real.pi) (fun θ => f (θ.toCircle:ℂ)) n=
      Real.circleAverage (fun z => z^(-n)*f z) 0 1 := by
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc (θ : ℝ) : (AddCircle.toCircle (θ:AddCircle (2*Real.pi)):ℂ)=Complex.exp (θ*Complex.I) := by
    rw [←fourier_one,fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,Real.circleAverage]
  simp only [zero_add,one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [smul_eq_mul,fourier_coe_apply,circleMap,zero_add,Complex.ofReal_one,one_mul]
  rw [hc,←Complex.exp_int_mul]
  congr 1
  congr 1
  push_cast
  field_simp
theorem rhw_reference_actual_conjugate_fourier_circle_mean (f : ℂ → ℂ) (n : ℤ) :
    conj (fourierCoeff (T:=2*Real.pi) (fun θ => f (θ.toCircle:ℂ)) n)=
      Real.circleAverage (fun z => z^n*conj (f z)) 0 1 := by
  rw [rhw_reference_actual_integer_fourier_circle_mean,←rhw_gauge_average_conj]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
  change conj (z^(-n)*f z)=z^n*conj (f z)
  rw [map_mul,map_zpow₀,←Complex.inv_eq_conj hz1]
  simp only [inv_zpow,zpow_neg,inv_inv]
theorem rhw_reference_actual_laurent_ratio_conjugate (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (z : ℂ) (hz : ‖z‖=1) :
    conj (strictRatioLaurentFunction d β R z)=
      z^d*conj ((generalFloorInput β).eval z)/(rhwSuffixReferenceFactor β R).eval z := by
  have hr : conj ((R.map (starRingEnd ℂ)).eval z⁻¹)=R.eval z := by
    have he : (R.map (starRingEnd ℂ)).eval (conj z)=conj (R.eval z) := by
      rw [eval_map,eval₂_at_apply]
    rw [←Complex.inv_eq_conj hz] at he
    have hc := congrArg (starRingEnd ℂ) he
    simpa only [Complex.conj_conj] using hc
  have hp : conj (z^(-(d:ℤ)))=z^d := by
    rw [zpow_neg,zpow_natCast,map_inv₀,map_pow,←Complex.inv_eq_conj hz,inv_pow,inv_inv]
  rw [strictRatioLaurentFunction,map_mul,hp,strictRatioFFTFunction,map_div₀,map_mul,Complex.conj_ofReal,hr]
  simp only [rhwSuffixReferenceFactor,eval_mul,eval_C]
  ring

theorem rhw_reference_actual_weighted_laurent_conjugate (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (n : ℕ) (hn : d<n) (z : ℂ) (hz : ‖z‖=1) :
    z^n*conj (strictRatioLaurentFunction d β R z)=
      z^(n-d)*(conjRevN (2*d) (generalFloorInput β)).eval z/(rhwSuffixReferenceFactor β R).eval z := by
  have hP := (rhw_original_reference_pair_certificate d β R hR).2.1
  rw [rhw_reference_actual_laurent_ratio_conjugate d β R z hz,conjRevN_eval_circle (2*d) (generalFloorInput β) hP z hz]
  have he : (n-d)+2*d=n+d := by omega
  calc
    _ = z^(n+d)*conj ((generalFloorInput β).eval z)/(rhwSuffixReferenceFactor β R).eval z := by rw [pow_add]; ring
    _ = _ := by rw [←he,pow_add]; ring

theorem rhw_reference_actual_true_laurent_above_bandwidth_zero (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (n : ℕ) (hn : d<n) :
    strictRatioLaurentFourier d β R (n:ℤ)=0 := by
  have he : conj (strictRatioLaurentFourier d β R (n:ℤ))=0 := by
    rw [strictRatioLaurentFourier,rhw_reference_actual_conjugate_fourier_circle_mean]
    calc
      _ = Real.circleAverage (fun z => z^(n-d)*(conjRevN (2*d) (generalFloorInput β)).eval z/
          (rhwSuffixReferenceFactor β R).eval z) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
        change z^(n:ℤ)*conj (strictRatioLaurentFunction d β R z)=_
        rw [zpow_natCast]
        exact rhw_reference_actual_weighted_laurent_conjugate d β R hR n hn z hz1
      _ = 0 := by
        have h := rhw_reference_actual_same_reference_weighted_mean β R hR (conjRevN (2*d) (generalFloorInput β)) (n-d)
        have hm : n-d≠0 := by omega
        simpa only [if_neg hm] using h
  have hc := congrArg (starRingEnd ℂ) he
  simpa only [Complex.conj_conj,map_zero] using hc
theorem rhw_reference_actual_laurent_weighted_circle_integrable (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (n : ℤ) :
    CircleIntegrable (fun z => z^n*strictRatioLaurentFunction d β R z) 0 1 := by
  let Q := rhwSuffixReferenceFactor β R
  let P := generalFloorInput β
  let g := fun z : ℂ => z^n*(z^(-(d:ℤ))*P.eval z/conj (Q.eval z))
  have hc : ContinuousOn g (Metric.sphere (0:ℂ) 1) := by
    intro z hz
    have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hqn : Q.eval z≠0 := rhw_reference_original_reference_disk_nonzero β R hR z hz1.le
    have hqcn : conj (Q.eval z)≠0 := by
      intro he
      apply hqn
      have hh := congrArg (starRingEnd ℂ) he
      simpa only [Complex.conj_conj,map_zero] using hh
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_zpow₀ z n (Or.inl hz0)).mul
      (((continuousAt_zpow₀ z (-(d:ℤ)) (Or.inl hz0)).mul P.continuous.continuousAt).div
        (Complex.continuous_conj.continuousAt.comp Q.continuous.continuousAt) hqcn)
  have hf : ContinuousOn (fun z => z^n*strictRatioLaurentFunction d β R z) (Metric.sphere (0:ℂ) 1) := by
    apply hc.congr
    intro z hz
    have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hh := congrArg (starRingEnd ℂ) (rhw_reference_actual_laurent_ratio_conjugate d β R z hz1)
    have he : strictRatioLaurentFunction d β R z=z^(-(d:ℤ))*P.eval z/conj (Q.eval z) := by
      simpa only [Complex.conj_conj,map_div₀,map_mul,map_pow,←Complex.inv_eq_conj hz1,
        inv_pow,zpow_neg,zpow_natCast] using hh
    change z^n*strictRatioLaurentFunction d β R z=z^n*(z^(-(d:ℤ))*P.eval z/conj (Q.eval z))
    rw [he]
  exact hf.circleIntegrable (by norm_num)

/-- Complete original frozen G581. -/
theorem rhw_actual_reference_cauchy_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  let Q := rhwSuffixReferenceFactor β R
  (∀ z : ℂ, ‖z‖≤1 → Q.eval z≠0) ∧
  (∀ (U : Polynomial ℂ) (m : ℕ),
    Real.circleAverage (fun z => z^m*U.eval z/Q.eval z) 0 1=
      if m=0 then U.eval 0/Q.eval 0 else 0) := by
  intro d β R hR
  exact ⟨rhw_reference_original_reference_disk_nonzero β R hR,
    fun U m => rhw_reference_actual_same_reference_weighted_mean β R hR U m⟩

/-- Complete original frozen G582. -/
theorem rhw_actual_reference_fourier_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  (∀ n : ℤ, strictRatioLaurentFourier d β R n=
    Real.circleAverage (fun z => z^(-n)*strictRatioLaurentFunction d β R z) 0 1) ∧
  (∀ n : ℤ, conj (strictRatioLaurentFourier d β R n)=
    Real.circleAverage (fun z => z^n*conj (strictRatioLaurentFunction d β R z)) 0 1) ∧
  (∀ n : ℤ, CircleIntegrable (fun z => z^n*strictRatioLaurentFunction d β R z) 0 1) := by
  intro d β R hR
  exact ⟨fun n => rhw_reference_actual_integer_fourier_circle_mean (strictRatioLaurentFunction d β R) n,
    fun n => rhw_reference_actual_conjugate_fourier_circle_mean (strictRatioLaurentFunction d β R) n,
    rhw_reference_actual_laurent_weighted_circle_integrable d β R hR⟩

/-- Complete original frozen G583. -/
theorem rhw_actual_reference_support_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ n : ℕ, d<n → strictRatioLaurentFourier d β R (n:ℤ)=0 := by
  intro d β R hR n hn
  exact rhw_reference_actual_true_laurent_above_bandwidth_zero d β R hR n hn

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

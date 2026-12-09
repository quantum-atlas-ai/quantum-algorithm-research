module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.MeasureSpace

@[expose] public section

/-!
# Relative derivative bound for a finite mixture of sech pulses

Includes the dimensionless CKG convolved clock by taking k = 2π and
the shift law N(0,1/8). No differentiability of the shift law is needed.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def sechShiftMixture (μ : Measure ℝ) (k t : ℝ) : ℝ :=
  ∫ s, 2/Real.cosh (k*(t-s)) ∂μ

/-- A finite positive mixture retains the relative derivative bound of the
individual translated densities, and its derivative is continuous. -/
theorem sechShiftMixture_regular (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) (hk : 0 ≤ k) :
    ContDiff ℝ 1 (sechShiftMixture μ k) ∧
      ∀ t, |deriv (sechShiftMixture μ k) t| ≤ k*sechShiftMixture μ k t := by
  let P := fun (t s : ℝ) => 2/Real.cosh (k*(t-s))
  let D := fun (t s : ℝ) => -(k*Real.tanh (k*(t-s)))*P t s
  have hP0 (t s : ℝ) : 0 ≤ P t s := by dsimp [P]; positivity
  have hPub (t s : ℝ) : P t s ≤ 2 := by
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    linarith [Real.one_le_cosh (k*(t-s))]
  have hPs (t : ℝ) : Continuous (P t) :=
    continuous_const.div (by fun_prop) (fun _ => (Real.cosh_pos _).ne')
  have htanh : Continuous (fun y : ℝ => Real.tanh y) := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
  have hDs (t : ℝ) : Continuous (D t) := by
    dsimp only [D]; exact (continuous_const.mul (htanh.comp (by fun_prop))).neg.mul (hPs t)
  have hDt (s : ℝ) : Continuous (fun t => D t s) := by
    dsimp only [D]
    apply Continuous.mul
    · exact (continuous_const.mul (htanh.comp (by fun_prop))).neg
    · exact continuous_const.div (by fun_prop) (fun _ => (Real.cosh_pos _).ne')
  have hD (t s : ℝ) : |D t s| ≤ k*P t s := by
    dsimp only [D]
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hk, abs_of_nonneg (hP0 t s)]
    exact mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one (k*(t-s))).le hk)
      (hP0 t s)
  have hDb (t s : ℝ) : ‖D t s‖ ≤ 2*k := by
    rw [Real.norm_eq_abs]
    exact (hD t s).trans (by nlinarith [mul_le_mul_of_nonneg_left (hPub t s) hk])
  have hPi (t : ℝ) : Integrable (P t) μ := Integrable.of_bound (C := 2)
    (hPs t).aestronglyMeasurable (ae_of_all μ fun s => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hP0 t s)] using hPub t s)
  have hder (t s : ℝ) : HasDerivAt (fun t' => P t' s) (D t s) t := by
    have hy := (((hasDerivAt_id t).sub_const s).const_mul k).cosh
    have h := (hasDerivAt_const t (2:ℝ)).div hy (Real.cosh_pos _).ne'
    convert h using 1
    · funext u
      simp [P]
    · simp only [D, P, Real.tanh_eq_sinh_div_cosh, id_eq]
      field_simp [(Real.cosh_pos (k*(t-s))).ne']
      ring
  have hmix (t : ℝ) :
      Integrable (D t) μ ∧ HasDerivAt (sechShiftMixture μ k) (∫ s, D t s ∂μ) t := by
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F := P) (F' := D)
      (bound := fun _ => 2*k) univ_mem (Eventually.of_forall fun v => (hPs v).aestronglyMeasurable)
      (hPi t) (hDs t).aestronglyMeasurable (ae_of_all μ fun s v _ => hDb v s)
      (integrable_const _) (ae_of_all μ fun s v _ => hder v s)
  have heq : deriv (sechShiftMixture μ k) = fun t => ∫ s, D t s ∂μ :=
    funext fun t => (hmix t).2.deriv
  constructor
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hmix t).2.differentiableAt, ?_⟩
    rw [heq]
    exact continuous_of_dominated (fun t => (hDs t).aestronglyMeasurable)
      (fun t => ae_of_all μ fun s => hDb t s) (integrable_const _) (ae_of_all μ hDt)
  · intro t
    rw [heq]
    change |∫ s, D t s ∂μ| ≤ k * ∫ s, P t s ∂μ
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((hPi t).const_mul k)
      (ae_of_all μ fun s => by simpa only [Real.norm_eq_abs] using hD t s)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

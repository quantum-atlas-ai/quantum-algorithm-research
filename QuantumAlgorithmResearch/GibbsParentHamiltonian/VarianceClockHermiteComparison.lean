import QuantumAlgorithmResearch.GibbsParentHamiltonian.TwoPointHermiteRemainder
import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockCubicExact

/-! The signed error of the actual dimensionless Gaussian--sech probability rule.
Positive fourth derivative gives a one-sided bound; a fourth-derivative majorant
also dominates the signed error, with no absolute envelope under the integral. -/
open MeasureTheory Set
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Continuous clock average minus its variance-matched two-node rule. -/
noncomputable def varianceClockHermiteDefect (f : ℝ → ℝ) : ℝ :=
  (∫ u, f u ∂physicalConvolvedTimeLaw 1) -
    (f varianceClockRadius + f (-varianceClockRadius))/2

private theorem clockHermite_integrable (f : ℝ → ℝ) :
    Integrable (hermiteClockCubic f varianceClockRadius) (physicalConvolvedTimeLaw 1) := by
  letI := physicalConvolvedTimeLaw_probability (β:=1) (by norm_num)
  let p := hermiteClockCoeffs f varianceClockRadius
  have h1 : Integrable (fun t : ℝ => t) (physicalConvolvedTimeLaw 1) := by
    simpa using varianceClock_unit_pow_integrable 1
  exact (((integrable_const p.1).add (h1.const_mul p.2.1)).add
    ((varianceClock_unit_pow_integrable 2).const_mul p.2.2.1)).add
      ((varianceClock_unit_pow_integrable 3).const_mul p.2.2.2)

theorem varianceClockHermiteDefect_eq_integral (f : ℝ → ℝ)
    (hf : Integrable f (physicalConvolvedTimeLaw 1)) :
    varianceClockHermiteDefect f =
      ∫ u, f u - hermiteClockCubic f varianceClockRadius u ∂physicalConvolvedTimeLaw 1 := by
  let p := hermiteClockCoeffs f varianceClockRadius
  have hp : (hermiteClockCubic f varianceClockRadius varianceClockRadius +
      hermiteClockCubic f varianceClockRadius (-varianceClockRadius))/2 =
      ∫ u, hermiteClockCubic f varianceClockRadius u ∂physicalConvolvedTimeLaw 1 :=
    varianceClock_cubic_exact p.1 p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨ha,hb,_,_⟩ := hermiteClockCubic_spec f varianceClockRadius_pos
  rw [ha,hb] at hp
  rw [varianceClockHermiteDefect, integral_sub hf (clockHermite_integrable f),hp]

/-- Four-convex observables have nonnegative signed error for the physical two-node rule. -/
theorem varianceClockHermiteDefect_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hi : Integrable f (physicalConvolvedTimeLaw 1)) (h4 : ∀ u, 0 ≤ iteratedDeriv 4 f u) :
    0 ≤ varianceClockHermiteDefect f := by
  rw [varianceClockHermiteDefect_eq_integral f hi]
  apply integral_nonneg
  intro u
  obtain ⟨y,_,hy⟩ := hermiteClockCubic_remainder hf varianceClockRadius_pos u
  change 0 ≤ f u - hermiteClockCubic f varianceClockRadius u
  rw [hy]
  exact mul_nonneg (div_nonneg (h4 y) (by norm_num)) (sq_nonneg _)

/-- A majorant for the absolute fourth derivative yields its *signed quadrature
error* as bound. The majorant's value or curvature of lower orders is immaterial. -/
theorem varianceClockHermiteDefect_abs_le_majorant {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    (hfi : Integrable f (physicalConvolvedTimeLaw 1)) (hgi : Integrable g (physicalConvolvedTimeLaw 1))
    (hd : ∀ u, |iteratedDeriv 4 f u| ≤ iteratedDeriv 4 g u) :
    |varianceClockHermiteDefect f| ≤ varianceClockHermiteDefect g := by
  have hp : 0 ≤ varianceClockHermiteDefect (fun u => g u + f u) := by
    apply varianceClockHermiteDefect_nonneg (hg.add hf) (hgi.add hfi)
    intro u
    rw [iteratedDeriv_fun_add hg.contDiffAt hf.contDiffAt]
    linarith [(abs_le.mp (hd u)).1]
  have hm : 0 ≤ varianceClockHermiteDefect (fun u => g u - f u) := by
    apply varianceClockHermiteDefect_nonneg (hg.sub hf) (hgi.sub hfi)
    intro u
    rw [iteratedDeriv_fun_sub hg.contDiffAt hf.contDiffAt]
    linarith [(abs_le.mp (hd u)).2]
  rw [abs_le]
  simp only [varianceClockHermiteDefect,integral_add hgi hfi,integral_sub hgi hfi] at hp hm ⊢
  constructor <;> linarith

/-- Direct weighted remainder: only the hull of ±sqrt(3)/4 and each sampled
time needs to be bounded, and the polynomial factor vanishes at both nodes. -/
theorem varianceClockHermiteDefect_abs_le_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hi : Integrable f (physicalConvolvedTimeLaw 1)) (B : ℝ → ℝ)
    (hb : ∀ u y, y ∈ Icc (min (-varianceClockRadius) u) (max varianceClockRadius u) →
      |iteratedDeriv 4 f y| ≤ B u)
    (hbi : Integrable (fun u => B u/24*(u^2-varianceClockRadius^2)^2) (physicalConvolvedTimeLaw 1)) :
    |varianceClockHermiteDefect f| ≤
      ∫ u, B u/24*(u^2-varianceClockRadius^2)^2 ∂physicalConvolvedTimeLaw 1 := by
  rw [varianceClockHermiteDefect_eq_integral f hi]
  calc
    _ ≤ ∫ u, |f u-hermiteClockCubic f varianceClockRadius u| ∂physicalConvolvedTimeLaw 1 :=
      abs_integral_le_integral_abs
    _ ≤ _ := integral_mono (hi.sub (clockHermite_integrable f)).abs hbi
      (fun u => hermiteClockCubic_error_le hf varianceClockRadius_pos u (B u) (hb u))

#print axioms varianceClockHermiteDefect_abs_le_majorant
end QuantumAlgorithmResearch.GibbsParentHamiltonian

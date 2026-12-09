import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockFourthMoment
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Polynomial.Degree.Support

/-! An explicit strictly positive three-node Gaussian quadrature for the true
dimensionless convolution law. This concerns parent time only. -/
open Set MeasureTheory Polynomial
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def threeGaussRadius : ℝ := Real.sqrt (29/48)
noncomputable def threeGaussWeight : Fin 3 → ℝ := ![20/29,9/58,9/58]
noncomputable def threeGaussNode : Fin 3 → ℝ := ![0,threeGaussRadius,-threeGaussRadius]
noncomputable def threeGaussRule (f : ℝ → ℝ) : ℝ :=
  (20/29)*f 0 + (9/58)*(f threeGaussRadius + f (-threeGaussRadius))

theorem threeGaussRadius_pos : 0 < threeGaussRadius := by unfold threeGaussRadius; positivity
theorem threeGaussRadius_sq : threeGaussRadius^2 = 29/48 := Real.sq_sqrt (by norm_num)
theorem threeGaussWeight_probability : (∀ i, 0 < threeGaussWeight i) ∧
    ∑ i, threeGaussWeight i = 1 := by
  constructor
  · intro i; fin_cases i <;> norm_num [threeGaussWeight]
  · norm_num [threeGaussWeight, Fin.sum_univ_three, Matrix.cons_val_two]
theorem threeGaussRule_eq_sum (f : ℝ → ℝ) :
    threeGaussRule f = ∑ i, threeGaussWeight i*f (threeGaussNode i) := by
  simp [threeGaussRule,threeGaussWeight,threeGaussNode,Fin.sum_univ_three,Matrix.cons_val_two]
  ring

theorem varianceClock_unit_fifth : (∫ u : ℝ, u^5 ∂physicalConvolvedTimeLaw 1) = 0 := by
  have h := integral_unitParentClock_neg (fun u : ℝ => u^5)
  simp only [show ∀ u : ℝ, (-u)^5 = -(u^5) by intro u; ring,integral_neg] at h
  linarith

theorem threeGaussRule_moments (k : ℕ) (hk : k ≤ 5) :
    threeGaussRule (fun u => u^k) = ∫ u : ℝ, u^k ∂physicalConvolvedTimeLaw 1 := by
  letI := physicalConvolvedTimeLaw_probability (β:=1) (by norm_num)
  have hr4 : threeGaussRadius^4 = (29/48:ℝ)^2 := by
    rw [show threeGaussRadius^4=(threeGaussRadius^2)^2 by ring,threeGaussRadius_sq]
  interval_cases k <;>
    norm_num [threeGaussRule,threeGaussRadius_sq,hr4,varianceClock_unit_mean,
      varianceClock_unit_second,varianceClock_unit_third,varianceClock_unit_fourth,varianceClock_unit_fifth] <;> ring

theorem threeGaussRule_finset_exact {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hfi : ∀ i ∈ s, Integrable (f i) (physicalConvolvedTimeLaw 1))
    (hf : ∀ i ∈ s, threeGaussRule (f i) = ∫ u,f i u ∂physicalConvolvedTimeLaw 1) :
    threeGaussRule (fun u => ∑ i ∈ s,f i u) =
      ∫ u, ∑ i ∈ s, f i u ∂physicalConvolvedTimeLaw 1 := by
  rw [integral_finsetSum s hfi]
  have hlin : threeGaussRule (fun u => ∑ i ∈ s,f i u) = ∑ i ∈ s, threeGaussRule (f i) := by
    simp only [threeGaussRule,Finset.mul_sum,← Finset.sum_add_distrib]
  exact hlin.trans (Finset.sum_congr rfl hf)

private theorem threeGaussRule_monomial (c : ℝ) (k : ℕ) (hk : k ≤ 5) :
    threeGaussRule (fun u => c*u^k) = ∫ u : ℝ, c*u^k ∂physicalConvolvedTimeLaw 1 := by
  rw [integral_const_mul, ← threeGaussRule_moments k hk]
  unfold threeGaussRule
  ring

/-- Exact on every polynomial of degree at most five, including the zero polynomial. -/
theorem threeGaussRule_polynomial (p : ℝ[X]) (hdeg : p.natDegree ≤ 5) :
    threeGaussRule p.eval = ∫ u, p.eval u ∂physicalConvolvedTimeLaw 1 := by
  have hp : p.eval = fun u => ∑ i ∈ Finset.range 6,p.coeff i * u^i := by
    funext u
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n:=6) (by omega)]
    simp [eval_finsetSum]
  rw [hp]
  apply threeGaussRule_finset_exact
  · intro i _; exact (varianceClock_unit_pow_integrable i).const_mul _
  · intro i hi; exact threeGaussRule_monomial _ i (by have := Finset.mem_range.mp hi; omega)

/-- The Taylor-five control variate used in the high-temperature physical bound. -/
theorem threeGaussRule_taylor_five (f : ℝ → ℝ) :
    threeGaussRule (taylorWithinEval f 5 univ 0) =
      ∫ u, taylorWithinEval f 5 univ 0 u ∂physicalConvolvedTimeLaw 1 := by
  have hT : taylorWithinEval f 5 univ 0 =
      fun u => ∑ i ∈ Finset.range 6, (((i.factorial:ℝ)⁻¹ * iteratedDeriv i f 0) * u^i) := by
    funext u
    rw [taylor_within_apply]
    simp only [sub_zero,iteratedDerivWithin_univ,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hT]
  apply threeGaussRule_finset_exact
  · intro i _; exact (varianceClock_unit_pow_integrable i).const_mul _
  · intro i hi; exact threeGaussRule_monomial _ i (by have := Finset.mem_range.mp hi; omega)
#print axioms threeGaussRule_polynomial
end QuantumAlgorithmResearch.GibbsParentHamiltonian

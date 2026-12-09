import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockHermiteComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockSymbol
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! The exact fourth physical clock moment from its characteristic function. -/
open MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private noncomputable def clockG (x : ℝ) := Real.exp (-(x^2)/16)
private noncomputable def clockC (x : ℝ) := Real.cosh ((1/4)*x)
private noncomputable def clockS (x : ℝ) := fullClockSymbol 1 x

private theorem DG (x : ℝ) : deriv clockG x = (-x/8)*clockG x := by
  unfold clockG
  simp (disch := fun_prop) [deriv_fun_pow,deriv_div_const]
  ring

private theorem D4G : iteratedDeriv 4 clockG 0 = 3/64 := by
  have hgc : ContDiff ℝ ∞ clockG := by unfold clockG; fun_prop
  have hd (x : ℝ) : DifferentiableAt ℝ clockG x := hgc.differentiable (by simp) x
  have h1 : deriv clockG = fun x => (-x/8)*clockG x := funext DG
  have h2 : deriv (deriv clockG) = fun x => (x^2/64-1/8)*clockG x := by
    rw [h1]; funext x
    simp (disch := first | fun_prop | exact hd _) [deriv_fun_mul, deriv_div_const,DG]; ring
  have h3 : deriv (deriv (deriv clockG)) = fun x => (-(x^3)/512+3*x/64)*clockG x := by
    rw [h2]; funext x
    simp (disch := first | fun_prop | exact hd _) [deriv_fun_mul, deriv_div_const,deriv_fun_pow,DG]; ring
  change iteratedDeriv (3+1) clockG 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,h3]
  simp (disch := first | fun_prop | exact hd _) [deriv_fun_mul,deriv_fun_add,
    deriv_div_const,deriv_fun_pow,clockG]
  norm_num

private theorem DC (k : ℕ) :
    iteratedDeriv k clockC 0 = (1/4 : ℝ)^k * iteratedDeriv k Real.cosh 0 := by
  change iteratedDeriv k (fun u : ℝ => Real.cosh ((1/4)*u)) 0 = _
  rw [iteratedDeriv_comp_const_mul Real.contDiff_cosh]
  simp

private theorem DSfour (h2 : iteratedDeriv 2 clockS 0 = -(3/16)) :
    iteratedDeriv 4 clockS 0 = 29/256 := by
  have hsc : ContDiff ℝ 4 clockS := by
    unfold clockS fullClockSymbol
    apply ContDiff.div (by fun_prop) (by fun_prop)
    exact fun x => (Real.cosh_pos _).ne'
  have hcc : ContDiff ℝ 4 clockC := by unfold clockC; fun_prop
  have hprod : (fun x => clockS x * clockC x) = clockG := by
    funext x
    simp only [clockS,fullClockSymbol,one_pow,one_mul,clockC,clockG]
    rw [show (1/4:ℝ)*x=x/4 by ring,div_mul_cancel₀ _ (Real.cosh_pos _).ne']
  have h := congrArg (fun F : ℝ → ℝ => iteratedDeriv 4 F 0) hprod
  change iteratedDeriv 4 (fun x => clockS x * clockC x) 0 = iteratedDeriv 4 clockG 0 at h
  rw [D4G,iteratedDeriv_fun_mul hsc.contDiffAt hcc.contDiffAt] at h
  have hc1 : iteratedDeriv 1 clockC 0 = 0 := by rw [DC]; simp [iteratedDeriv_one,Real.deriv_cosh]
  have hc2 : iteratedDeriv 2 clockC 0 = 1/16 := by
    rw [DC,show iteratedDeriv 2 Real.cosh = Real.cosh from Real.iteratedDeriv_even_cosh 1]; norm_num
  have hc3 : iteratedDeriv 3 clockC 0 = 0 := by
    rw [DC,show iteratedDeriv 3 Real.cosh = Real.sinh from Real.iteratedDeriv_odd_cosh 1]; simp
  have hc4 : iteratedDeriv 4 clockC 0 = 1/256 := by
    rw [DC,show iteratedDeriv 4 Real.cosh = Real.cosh from Real.iteratedDeriv_even_cosh 2]; norm_num
  have hc0 : clockC 0 = 1 := by simp [clockC]
  have hs0 : clockS 0 = 1 := by simp [clockS,fullClockSymbol]
  norm_num [Finset.sum_range_succ,Nat.choose,hc1,hc2,hc3,hc4,hc0,hs0,h2] at h
  linarith

private theorem iteratedDeriv_ofReal_clock (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun x => (f x : ℂ)) = fun x => Complex.ofReal (iteratedDeriv n f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast (WithTop.coe_lt_top n : (n : ℕ∞) < ⊤)) x).hasDerivAt.ofReal_comp).deriv

private theorem clock_memLp {n : ℕ} (hn : n ≠ 0) :
    MemLp (id : ℝ → ℝ) n (physicalConvolvedTimeLaw 1) := by
  apply (integrable_norm_rpow_iff (aestronglyMeasurable_id) (by exact_mod_cast hn) (by simp)).mp
  have h := (varianceClock_exp_abs_moment n (c:=0) (by positivity)).1
  simpa [Real.norm_eq_abs] using h

/-- The dimensionless sum clock has fourth moment 29/256, under the same
normalization that gives second moment 3/16. -/
theorem varianceClock_unit_fourth :
    (∫ x : ℝ, x^4 ∂physicalConvolvedTimeLaw 1) = 29/256 := by
  let μ := physicalConvolvedTimeLaw 1
  letI := physicalConvolvedTimeLaw_probability (β:=1) (by norm_num)
  have hs : ContDiff ℝ ∞ clockS := by
    unfold clockS fullClockSymbol
    apply ContDiff.div (by fun_prop) (by fun_prop)
    exact fun x => (Real.cosh_pos _).ne'
  have hcf : charFun μ = fun t => (clockS t : ℂ) := by
    funext t
    have h := integral_bohrPhase_physicalConvolvedTimeLaw (β:=1) (by norm_num) t
    simpa only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase,one_mul,Complex.ofReal_mul,charFun_apply_real,clockS,μ] using h
  have h2 := iteratedDeriv_charFun_zero (clock_memLp (n:=2) (by decide))
  have h4 := iteratedDeriv_charFun_zero (clock_memLp (n:=4) (by decide))
  change iteratedDeriv 2 (charFun μ) 0 = _ at h2
  change iteratedDeriv 4 (charFun μ) 0 = _ at h4
  rw [hcf,iteratedDeriv_ofReal_clock clockS hs,varianceClock_unit_second] at h2
  rw [hcf,iteratedDeriv_ofReal_clock clockS hs] at h4
  have hd2 : iteratedDeriv 2 clockS 0 = -(3/16) := by
    simpa using congrArg Complex.re h2
  dsimp only at h4
  rw [DSfour hd2] at h4
  apply Complex.ofReal_injective
  norm_num [show Complex.I^4 = 1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num] at h4 ⊢
  exact h4.symm


/-- The normalized quartic (fourth derivative one) attains the sharp coefficient. -/
theorem varianceClock_defect_quartic_unit :
    varianceClockHermiteDefect (fun u => (1/24:ℝ)*u^4) = 5/1536 := by
  rw [varianceClockHermiteDefect,integral_const_mul,varianceClock_unit_fourth]
  have h : varianceClockRadius^4=(3/16:ℝ)^2 := by
    calc _ = (varianceClockRadius^2)^2 := by ring
         _ = _ := by rw [varianceClockRadius_sq]
  rw [show (-varianceClockRadius)^4=varianceClockRadius^4 by ring,h]
  norm_num

/-- Sharp global fourth-derivative quadrature inequality for the actual law.
Equality is attained on a quartic. -/
theorem varianceClock_defect_le_fourth_sup {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hi : Integrable f (physicalConvolvedTimeLaw 1)) {B : ℝ}
    (h4 : ∀ u, |iteratedDeriv 4 f u| ≤ B) :
    |varianceClockHermiteDefect f| ≤ B*(5/1536) := by
  let q := fun u : ℝ => (1/24:ℝ)*u^4
  have hq : Integrable q (physicalConvolvedTimeLaw 1) := (varianceClock_unit_pow_integrable 4).const_mul _
  have hmaj := varianceClockHermiteDefect_abs_le_majorant hf
    (g := fun u => B*q u) (by dsimp only [q]; fun_prop) hi (hq.const_mul B) (fun u => by
      dsimp only [q]
      rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,iteratedDeriv_pow]
      norm_num [Nat.descFactorial]
      exact h4 u)
  have hlin : varianceClockHermiteDefect (fun u => B*q u) = B*varianceClockHermiteDefect q := by
    simp only [varianceClockHermiteDefect,integral_const_mul]
    ring
  rwa [hlin,show varianceClockHermiteDefect q = 5/1536 from varianceClock_defect_quartic_unit] at hmaj

#print axioms varianceClock_unit_fourth
#print axioms varianceClock_defect_le_fourth_sup
end QuantumAlgorithmResearch.GibbsParentHamiltonian

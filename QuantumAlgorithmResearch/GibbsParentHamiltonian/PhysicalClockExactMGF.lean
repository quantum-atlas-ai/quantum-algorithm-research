import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockMomentBudget
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockSymbol
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! Exact moment-generating function of the unit Gaussian--sech clock from
its registered characteristic function, with the analyticity region proved. -/
open MeasureTheory ProbabilityTheory Set Filter Complex
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped Topology
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem physicalClock_mem_interior_integrableExpSet {t : ℝ} (ht : |t| < 2*Real.pi) :
    t ∈ interior (integrableExpSet id (physicalConvolvedTimeLaw 1)) := by
  refine interior_maximal (t := Ioo (-(2*Real.pi)) (2*Real.pi)) ?_ isOpen_Ioo (abs_lt.mp ht)
  intro u hu
  have h : |u|<2*Real.pi := abs_lt.mpr hu
  have hi := (varianceClock_exp_abs_moment 0 h).1
  have hi' : Integrable (fun s : ℝ => Real.exp (|u| * |s|)) (physicalConvolvedTimeLaw 1) := by
    simpa only [pow_zero, one_mul] using hi
  change Integrable (fun s : ℝ => Real.exp (u*id s)) (physicalConvolvedTimeLaw 1)
  apply hi'.mono_nonneg
  · fun_prop
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le
  · exact ae_of_all _ fun s => Real.exp_le_exp.mpr (by simpa only [id_eq,abs_mul] using le_abs_self (u*s))

private theorem clock_mgf_imag (t : ℝ) :
    complexMGF id (physicalConvolvedTimeLaw 1) (t*I) * Complex.cos ((t*I)/4) =
      Complex.exp ((t*I)^2/16) := by
  have hc : charFun (physicalConvolvedTimeLaw 1) t = (fullClockSymbol 1 t : ℂ) := by
    have he := integral_bohrPhase_physicalConvolvedTimeLaw (by norm_num : 0<(1:ℝ)) t
    simpa only [one_mul, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, charFun_apply_real, Complex.ofReal_mul] using he
  rw [complexMGF_id_mul_I, hc, show ((t:ℂ)*I)/4 = ((t:ℂ)/4)*I by ring, Complex.cos_mul_I]
  rw [show ((t:ℂ)*I)^2 / 16 = -((t:ℂ)^2)/16 by rw [mul_pow,Complex.I_sq]; ring]
  unfold fullClockSymbol
  push_cast
  have hne : Complex.cosh ((t:ℂ)/4) ≠ 0 := by
    have he : Complex.cosh ((t:ℂ)/4) = ((Real.cosh (t/4):ℝ):ℂ) := by push_cast; rfl
    rw [he]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  simp [hne]

/-- Analytic continuation after clearing the cosine denominator. All points
of the open vertical strip |Re z|<2π are included. -/
theorem physicalClock_complexMGF_mul_cos (z : ℂ) (hz : |z.re|<2*Real.pi) :
    complexMGF id (physicalConvolvedTimeLaw 1) z * Complex.cos (z/4) =
      Complex.exp (z^2/16) := by
  let μ := physicalConvolvedTimeLaw 1
  let S : Set ℂ := {z | z.re ∈ interior (integrableExpSet id μ)}
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => complexMGF id μ z * Complex.cos (z/4)) S := by
    apply AnalyticOnNhd.mul (analyticOnNhd_complexMGF (X:=id) (μ:=μ))
    intro u _
    fun_prop
  have hb : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (z^2/16)) S := by
    intro u _
    fun_prop
  have hconn : IsPreconnected S := (convex_integrableExpSet.interior.linear_preimage reLm).isPreconnected
  have hz0 : (0:ℂ) ∈ S := by
    apply physicalClock_mem_interior_integrableExpSet
    simp [Real.pi_pos]
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0, complexMGF id μ z * Complex.cos (z/4) =
      Complex.exp (z^2/16) := by
    have hreal : ∃ᶠ t : ℝ in 𝓝[≠] 0, True := .of_forall fun _ => trivial
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨ys,hy,_⟩ := hreal
    refine ⟨fun n => (ys n:ℂ)*I, ?_, fun n => clock_mgf_imag _⟩
    rw [tendsto_nhdsWithin_iff] at hy ⊢
    refine ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).comp hy.1).mul_const I
    · filter_upwards [hy.2] with n hn
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) Complex.I_ne_zero
  exact ha.eqOn_of_preconnected_of_frequently_eq hb hconn hz0 hfreq
    (physicalClock_mem_interior_integrableExpSet hz)

/-- The exact dimensionless (real) clock MGF, finite up to the first poles. -/
theorem physicalClock_mgf_exact {t : ℝ} (ht : |t|<2*Real.pi) :
    mgf id (physicalConvolvedTimeLaw 1) t = Real.exp (t^2/16)/Real.cos (t/4) := by
  have h := physicalClock_complexMGF_mul_cos (t:ℂ) (by simpa using ht)
  rw [complexMGF_ofReal] at h
  have h' : mgf id (physicalConvolvedTimeLaw 1) t * Real.cos (t/4) = Real.exp (t^2/16) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_exp,Complex.ofReal_pow] using h
  apply (eq_div_iff ?_).mpr h'
  exact (Real.cos_pos_of_mem_Ioo (by have := abs_lt.mp ht; constructor <;> linarith [this.1,this.2])).ne'

#print axioms physicalClock_mgf_exact
end QuantumAlgorithmResearch.GibbsParentHamiltonian

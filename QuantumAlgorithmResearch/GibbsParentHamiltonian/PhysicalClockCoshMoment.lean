import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalClockExactMGF
import Mathlib.Probability.Moments.MGFAnalytic

/-! Integrable, exact hyperbolic-cosine moments and tilted polynomial moments
for the registered dimensionless clock, on the entire open moment strip. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem physicalClock_integrable_cosh_mul {t : ℝ} (ht : |t|<2*Real.pi) :
    Integrable (fun u : ℝ => Real.cosh (t*u)) (physicalConvolvedTimeLaw 1) := by
  have h₁ : Integrable (fun u : ℝ => Real.exp (t*u)) (physicalConvolvedTimeLaw 1) :=
    interior_subset (s:=integrableExpSet id (physicalConvolvedTimeLaw 1)) (physicalClock_mem_interior_integrableExpSet ht)
  have h₂ : Integrable (fun u : ℝ => Real.exp ((-t)*u)) (physicalConvolvedTimeLaw 1) :=
    interior_subset (s:=integrableExpSet id (physicalConvolvedTimeLaw 1)) (physicalClock_mem_interior_integrableExpSet (t:=-t) (by simpa using ht))
  simpa only [Real.cosh_eq,neg_mul,Pi.add_apply] using (h₁.add h₂).div_const 2

theorem physicalClock_integral_cosh_mul {t : ℝ} (ht : |t|<2*Real.pi) :
    (∫ u : ℝ, Real.cosh (t*u) ∂physicalConvolvedTimeLaw 1) =
      Real.exp (t^2/16)/Real.cos (t/4) := by
  have h₁ : Integrable (fun u : ℝ => Real.exp (t*u)) (physicalConvolvedTimeLaw 1) :=
    interior_subset (s:=integrableExpSet id (physicalConvolvedTimeLaw 1)) (physicalClock_mem_interior_integrableExpSet ht)
  have h₂ : Integrable (fun u : ℝ => Real.exp ((-t)*u)) (physicalConvolvedTimeLaw 1) :=
    interior_subset (s:=integrableExpSet id (physicalConvolvedTimeLaw 1)) (physicalClock_mem_interior_integrableExpSet (t:=-t) (by simpa using ht))
  simp_rw [Real.cosh_eq, ←neg_mul]
  rw [integral_div, integral_add h₁ h₂]
  change (mgf id (physicalConvolvedTimeLaw 1) t + mgf id (physicalConvolvedTimeLaw 1) (-t))/2 = _
  rw [physicalClock_mgf_exact ht,physicalClock_mgf_exact (t:=-t) (by simpa using ht)]
  simp only [neg_sq,neg_div,Real.cos_neg]
  ring

/-- All actual tilted moments are the ordinary derivatives of the explicit
MGF at an interior point; useful also for estimating fixed quadrature order. -/
theorem physicalClock_tilted_moment {t : ℝ} (ht : |t|<2*Real.pi) (n : ℕ) :
    (∫ u : ℝ, u^n*Real.exp (t*u) ∂physicalConvolvedTimeLaw 1) =
      iteratedDeriv n (fun r : ℝ => Real.exp (r^2/16)/Real.cos (r/4)) t := by
  have h := iteratedDeriv_mgf (physicalClock_mem_interior_integrableExpSet ht) n
  have he : (mgf id (physicalConvolvedTimeLaw 1)) =ᶠ[𝓝 t]
      (fun r : ℝ => Real.exp (r^2/16)/Real.cos (r/4)) := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.eventually_mem ht] with r hr
    exact physicalClock_mgf_exact hr
  exact h.symm.trans (he.iteratedDeriv n).self_of_nhds

#print axioms physicalClock_integral_cosh_mul
#print axioms physicalClock_tilted_moment
end QuantumAlgorithmResearch.GibbsParentHamiltonian

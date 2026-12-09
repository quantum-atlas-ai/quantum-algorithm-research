import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockLowerBound
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteClockMomentTransport
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! # Moments of the actual clock and scalar-symbol lower bounds
The law is dimensionless. Times used in the physical parent have the extra
factor β, which is retained in the exponential and in every harmonic. -/
open MeasureTheory ProbabilityTheory
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators ComplexConjugate

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem bohrPhase_charFun (μ : Measure ℝ) (d : ℝ) :
    (∫ t, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase d t ∂μ) = charFun μ d := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase,Complex.ofReal_mul,charFun_apply_real]

theorem integral_bohrPhase_normalizedSech {β : ℝ} (hb : 0 < β) (d : ℝ) :
    (∫ t, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase d t ∂normalizedPhysicalSechLaw β) = 2*(Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β d : ℂ) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((2:ℝ)*sechTimeDensity β t)) :=
    ((continuous_const.mul (sechTimeDensity_continuous hb) :
      Continuous (fun t => (2:ℝ)*sechTimeDensity β t)).measurable).ennreal_ofReal
  unfold normalizedPhysicalSechLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sechTimeDensity_pos hb _).le), Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_assoc, integral_const_mul, integral_sechTimeDensity_bohrPhase hb]

/-- Continuous full clock symbol with the true physical-to-dimensionless dilation. -/
theorem integral_bohrPhase_physicalConvolvedTimeLaw {β : ℝ} (hb : 0 < β) (d : ℝ) :
    (∫ u, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (β*d) u ∂physicalConvolvedTimeLaw β) = (fullClockSymbol β d : ℂ) := by
  letI := normalizedPhysicalSechLaw_probability (β := 1) (by norm_num)
  rw [physicalConvolvedTimeLaw_eq_unit hb, physicalConvolvedTimeLaw_one_eq_convolution,
    bohrPhase_charFun, charFun_conv, ← bohrPhase_charFun, ← bohrPhase_charFun,
    integral_bohrPhase, integral_bohrPhase_normalizedSech (by norm_num : (0:ℝ)<1)]
  unfold fullClockSymbol Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel
  rw [show -((1:ℝ)^2*(β*d)^2)/16 = -(β^2*d^2)/16 by ring]
  push_cast
  ring

/-- Signed physical time tables matching all integral multiples k=0,...,m
need at least m+1 atoms. This is a clock statement; identifying the moments
inside a particular Hamiltonian requires a separate physical witness. -/
theorem finiteClockMoment_card_ge_of_symbol_match {β ω : ℝ} (hb : 0 < β) (hw : ω ≠ 0)
    (m s : ℕ) (q times : Fin s → ℝ)
    (hm : ∀ k : ℕ, k ≤ m →
      finiteClockMoment q times ((k:ℝ)*ω) = (fullClockSymbol β ((k:ℝ)*ω) : ℂ)) :
    m+1 ≤ s := by
  have ph (a t : ℝ) (k : ℕ) :
      (Circle.exp (a*t) : ℂ)^k = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ((k:ℝ)*a) t := by
    change (Complex.exp ((a*t:ℝ)*Complex.I))^k = _
    rw [← Complex.exp_nat_mul]
    unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
    congr 1
    push_cast
    ring
  apply harmonicClock_card_lower_bound hb (mul_ne_zero hb.ne' hw) m s
    (fun j => Circle.exp (ω*times j)) q
  intro k hk
  simp only [ph]
  rw [show (k:ℝ)*(β*ω)=β*((k:ℝ)*ω) by ring, integral_bohrPhase_physicalConvolvedTimeLaw hb]
  exact (hm k hk).symm

end QuantumAlgorithmResearch.GibbsParentHamiltonian

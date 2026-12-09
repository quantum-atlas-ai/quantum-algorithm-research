import QuantumAlgorithmResearch.GibbsParentHamiltonian.DampedCrossFamilyComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SymmetricCkgNodeSpectrum
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


/-!
# Integrating an even full-source error against the actual Gaussian parent frame

The local time bound is integrated in the same Gibbs model, with the phase
Gaussian of variance β²/8, not the proposal Gaussian of variance β²/4.
Taking the even part precedes the absolute value. The signed combination of
three cosh moments is kept intact, so its value vanishes at zero rate.
-/

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem gaussianFrame_integrable_cosh_mul (β c : ℝ) :
    Integrable (fun t : ℝ => Real.cosh (c*t)) (ckgPhaseMeasure β) := by
  have hp := integrable_exp_mul_ckgPhaseMeasure β c
  have hn := integrable_exp_mul_ckgPhaseMeasure β (-c)
  simpa only [Real.cosh_eq, Pi.add_apply, neg_mul] using (hp.add hn).div_const 2

theorem gaussianFrame_cosh_moment (β c : ℝ) :
    (∫ t, Real.cosh (c*t) ∂ckgPhaseMeasure β) = Real.exp (c^2*β^2/16) := by
  have heq : (fun t : ℝ => Real.cosh (c*t)) =
      fun t => (Real.exp (c*t) + Real.exp ((-c)*t))/2 := by
    funext t
    simp only [Real.cosh_eq, neg_mul]
  rw [heq, integral_div, integral_add (integrable_exp_mul_ckgPhaseMeasure β c)
    (integrable_exp_mul_ckgPhaseMeasure β (-c)), integral_exp_mul_ckgPhaseMeasure,
    integral_exp_mul_ckgPhaseMeasure, neg_sq]
  ring

noncomputable def gaussianFrameEnvelope (κ t : ℝ) : ℝ :=
  (369/40 : ℝ) * (Real.cosh ((3*κ)*t) + Real.cosh (κ*t) - 2*Real.cosh ((2*κ)*t))

theorem gaussianFrameEnvelope_integrable (β κ : ℝ) :
    Integrable (gaussianFrameEnvelope κ) (ckgPhaseMeasure β) := by
  exact (((gaussianFrame_integrable_cosh_mul β (3*κ)).add
    (gaussianFrame_integrable_cosh_mul β κ)).sub
    ((gaussianFrame_integrable_cosh_mul β (2*κ)).const_mul 2)).const_mul _

theorem gaussianFrameEnvelope_integral (β κ : ℝ) :
    (∫ t, gaussianFrameEnvelope κ t ∂ckgPhaseMeasure β) =
      (369/40:ℝ) * (Real.exp (9*(β^2*κ^2/16)) + Real.exp (β^2*κ^2/16) -
        2*Real.exp (4*(β^2*κ^2/16))) := by
  have hab : Integrable (fun t : ℝ => Real.cosh ((3*κ)*t) + Real.cosh (κ*t))
      (ckgPhaseMeasure β) :=
    (gaussianFrame_integrable_cosh_mul β (3*κ)).add (gaussianFrame_integrable_cosh_mul β κ)
  have hc : Integrable (fun t : ℝ => 2 * Real.cosh ((2*κ)*t)) (ckgPhaseMeasure β) :=
    (gaussianFrame_integrable_cosh_mul β (2*κ)).const_mul 2
  unfold gaussianFrameEnvelope
  rw [integral_const_mul, integral_sub hab hc,
    integral_add (gaussianFrame_integrable_cosh_mul β (3*κ))
      (gaussianFrame_integrable_cosh_mul β κ), integral_const_mul]
  rw [gaussianFrame_cosh_moment, gaussianFrame_cosh_moment, gaussianFrame_cosh_moment]
  ring_nf

/-- A genuine full DLL even-time estimate supplies a bound on the actual
Gaussian-frame plain CKG energy. No lower bound on the plain energy is needed. -/
theorem physicalCkgPlainEnergy_gaussianFrame_deviation_of_even
    {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (F : ℝ → ℝ) (hF : Integrable F (ckgPhaseMeasure β))
    (X : Operator D)
    (heven : ∀ t, |(physicalDllTimePlainEnergy H hH β t A X +
        physicalDllTimePlainEnergy H hH β (-t) A X)/2 - physicalDllPlainEnergy H hH β A X| ≤
      F t * physicalDllPlainEnergy H hH β A X) :
    |physicalCkgPlainEnergy H hH β A X - Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy H hH β A X| ≤
      (∫ t, F t ∂ckgPhaseMeasure β) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy H hH β A X) := by
  let f := fun t : ℝ => physicalDllTimePlainEnergy H hH β t A X
  let e := physicalDllPlainEnergy H hH β A X
  have hf : Integrable f (ckgPhaseMeasure β) := by
    simpa only [f,physicalDllTimePlainEnergy_eq_evolved] using
      physicalDllPlainEnergy_evolved_integrable H hH β A X
  have hn := integrable_comp_neg_ckgPhaseMeasure β f hf
  have hpair : Integrable (fun t => (f t + f (-t))/2) (ckgPhaseMeasure β) :=
    (hf.add hn).div_const 2
  have hdelta : Integrable (fun t => (f t + f (-t))/2-e) (ckgPhaseMeasure β) :=
    hpair.sub (integrable_const e)
  have hm : (∫ t, (f t + f (-t))/2-e ∂ckgPhaseMeasure β) = (∫ t, f t ∂ckgPhaseMeasure β)-e := by
    rw [integral_sub hpair (integrable_const e), integral_pair_ckgPhaseMeasure β f hf]
    simp
  have hc : physicalCkgPlainEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t, f t ∂ckgPhaseMeasure β := by
    simpa only [f,physicalDllTimePlainEnergy_eq_evolved] using
      physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved H hH β A X
  have ha : |∫ t, (f t + f (-t))/2-e ∂ckgPhaseMeasure β| ≤
      (∫ t, F t ∂ckgPhaseMeasure β)*e := by
    calc
      _ ≤ ∫ t, |(f t + f (-t))/2-e| ∂ckgPhaseMeasure β := abs_integral_le_integral_abs
      _ ≤ ∫ t, F t * e ∂ckgPhaseMeasure β := integral_mono hdelta.norm (hF.mul_const e) heven
      _ = _ := integral_mul_const e F
  rw [hm] at ha
  change |physicalCkgPlainEnergy H hH β A X - Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * e| ≤
    (∫ t, F t ∂ckgPhaseMeasure β) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * e)
  rw [hc, ← mul_sub, abs_mul, abs_of_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  exact (mul_le_mul_of_nonneg_left ha Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le).trans_eq (by ring)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

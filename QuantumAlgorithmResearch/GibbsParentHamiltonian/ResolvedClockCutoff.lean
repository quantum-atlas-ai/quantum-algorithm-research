import QuantumAlgorithmResearch.GibbsParentHamiltonian.UniversalClockCutoff
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! An explicit lower bound for the original plain CKG gap. The radius is
selected from a damped gap floor and the norm of the complete DLL parent. -/

open Matrix MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Physical time at which the exponential tail costs at most half the gap floor. -/
noncomputable def ckgHalfGapRadius (β top g : ℝ) : ℝ :=
  (β / Real.pi) * Real.log (1 + 16 * Real.exp (Real.pi^2/4) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * top / (Real.pi * g))

theorem ckgHalfGapRadius_tail {β top g : ℝ} (hβ : 0 < β) (ht : 0 ≤ top) (hg : 0 < g) :
    Real.exp (Real.pi^2/4) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β (ckgHalfGapRadius β top g) * top)
      ≤ g / 2 := by
  let M := Real.exp (Real.pi^2/4)
  let K := 16*M*Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*top / (Real.pi*g)
  have hM : 0 < M := Real.exp_pos _
  have hK : 0 ≤ K := by dsimp [K]; positivity [Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  have he : β * (Real.pi / β) = Real.pi := by field_simp
  have htau := clockSechTail_le_exponential (R := ckgHalfGapRadius β top g) hβ
    (div_nonneg Real.pi_pos.le hβ.le) (show β*(Real.pi/β)<2*Real.pi by rw [he]; linarith [Real.pi_pos])
  rw [he, show 2*Real.pi-Real.pi=Real.pi by ring] at htau
  have heq : -(Real.pi/β)*ckgHalfGapRadius β top g = -Real.log (1+K) := by
    unfold ckgHalfGapRadius
    dsimp only [K,M]
    field_simp
  rw [heq, Real.exp_neg, Real.exp_log (by linarith : 0 < 1+K)] at htau
  change M * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * _ * top) ≤ g/2
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htau Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le) ht) hM.le).trans
  have hk : K * (Real.pi*g) = 16*M*Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*top := by
    dsimp [K]; field_simp
  field_simp [Real.pi_pos.ne', show 1+K ≠ 0 by linarith]
  nlinarith [hk, mul_pos Real.pi_pos hg]

/-- No tail estimate or ordinary gap is supplied by the caller. -/
theorem physicalLocalPauliCkgPlainPositiveGap_ge_halfGapCutoff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β g : ℝ}
    (hβ : 0 < β) (hg : 0 < g)
    (hfloor : g ≤ physicalLocalPauliCkgDampedPositiveGap n H hH β) :
    g / (2 * Real.exp (Real.pi^2/4) *
      clockCutoffRatio β (ckgHalfGapRadius β (dllClockTop H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) g))
    ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  let top := dllClockTop H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let R := ckgHalfGapRadius β top g
  have ht := ckgHalfGapRadius_tail hβ (show 0 ≤ top from norm_nonneg _) hg
  have hc := hfloor.trans (physicalCkgGaps_le_clockCutoff hn H hH hβ R)
  change g ≤ Real.exp (Real.pi^2/4) * (clockCutoffRatio β R *
    physicalLocalPauliCkgPlainPositiveGap n H hH β + Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β R * top) at hc
  change Real.exp (Real.pi^2/4) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β R * top) ≤ g/2 at ht
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (clockCutoffRatio_pos hβ R))).mpr
  change g ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β * (2 * Real.exp _ * clockCutoffRatio β R)
  linarith only [hc, ht]

/-- Evaluate the density quotient with the original variance β²/8. -/
theorem clockCutoffRatio_scaled {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    clockCutoffRatio β (β*x) = Real.sqrt Real.pi * Real.exp (4*x^2) := by
  unfold clockCutoffRatio phasePDF gaussianPDFReal
  change (2/β) / ((Real.sqrt (2*Real.pi*(β^2/8)))⁻¹ *
    Real.exp (-((β*x)-0)^2 / (2*(β^2/8)))) = _
  have hs : Real.sqrt (2*Real.pi*(β^2/8)) = β/2 * Real.sqrt Real.pi := by
    rw [show 2*Real.pi*(β^2/8) = (β/2)^2*Real.pi by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : 0 ≤ β/2)]
  rw [hs, show -((β*x)-0)^2 / (2*(β^2/8)) = -(4*x^2) by field_simp; ring, Real.exp_neg]
  field_simp

/-- Evaluated lower bound, using the actual smallest positive damped eigenvalue
or any smaller positive certified floor. The frequencies and a cutoff radius
are absent from the inputs. -/
theorem physicalLocalPauliCkgPlainPositiveGap_ge_logSquared {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β g : ℝ}
    (hβ : 0 < β) (hg : 0 < g)
    (hfloor : g ≤ physicalLocalPauliCkgDampedPositiveGap n H hH β) :
    g / (2 * Real.exp (Real.pi^2/4) * (Real.sqrt Real.pi *
        Real.exp (4 * (Real.log (1 + 16 * Real.exp (Real.pi^2/4) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC *
          dllClockTop H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) / (Real.pi*g)) / Real.pi)^2))) ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have h := physicalLocalPauliCkgPlainPositiveGap_ge_halfGapCutoff hn H hH hβ hg hfloor
  unfold ckgHalfGapRadius at h
  rw [div_mul_eq_mul_div, mul_div_assoc, clockCutoffRatio_scaled hβ] at h
  exact h

end QuantumAlgorithmResearch.GibbsParentHamiltonian

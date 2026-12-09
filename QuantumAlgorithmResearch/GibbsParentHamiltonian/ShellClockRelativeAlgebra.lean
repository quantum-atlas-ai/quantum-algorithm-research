import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteClockMomentTransport
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! # Relative clock error on a single frequency difference per proposal

Writing a shell as a mixture of its zero- and half-period positive DLL
energies avoids dividing by a physical energy or gap. The Fourier error
is scaled by 1 − φ, which is essential when two frequencies nearly agree. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {ι ξ ζ : Type*} [Fintype ι] [Fintype ξ] [Fintype ζ]

/-- Gram form with an arbitrary clock multiplier on ordered differences. -/
noncomputable def dllClockMultiplierForm (β : ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) (c : ℝ → ℂ) : ℂ :=
  ∑ i, ∑ j, (↑(dllGaussianFilter β (ν i) * dllGaussianFilter β (ν j)/2 : ℝ) : ℂ) *
    (c (ν j-ν i) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A i) X) (parentFactor ρ (A j) X))

theorem dllClockMultiplierForm_congr (β : ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) {c b : ℝ → ℂ}
    (hc : ∀ i j, A i ≠ 0 → A j ≠ 0 → c (ν j-ν i) = b (ν j-ν i)) :
    dllClockMultiplierForm β ρ ν A X c = dllClockMultiplierForm β ρ ν A X b := by
  unfold dllClockMultiplierForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : A i = 0
  · simp [hi, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  by_cases hj : A j = 0
  · simp [hj, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  rw [hc i j hi hj]

theorem dllClockMultiplierForm_finite (β : ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) (q times : ξ → ℝ) :
    dllClockMultiplierForm β ρ ν A X (finiteClockMoment q times) =
      ∑ k, (q k : ℂ) * dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (times k) A) X := by
  classical
  simp only [dllClockMultiplierForm, finiteClockMoment, Finset.sum_mul, Finset.mul_sum,
    dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ξ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset ξ))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem ckgSourceDampedForm_eq_clockMultiplier (β : ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC:ℂ) *
      dllClockMultiplierForm β ρ ν A X (fun d => (fullClockSymbol β d : ℂ)) := by
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, dllClockMultiplierForm, Finset.mul_sum,
    ckgSourceDampedWeight_eq_fullClock, Complex.ofReal_mul, mul_assoc]

private noncomputable def endpointWeight (b : ℝ) (k : Bool) : ℝ := if k then (1+b)/2 else (1-b)/2
private noncomputable def endpointTime (ω : ℝ) (k : Bool) : ℝ := if k then 0 else Real.pi/ω

private theorem endpointMoment (b ω d : ℝ) (hω : 0 < ω)
    (h : d=0 ∨ d=ω ∨ d= -ω) :
    finiteClockMoment (endpointWeight b) (endpointTime ω) d = if d=0 then 1 else (b:ℂ) := by
  have hp : ω*(Real.pi/ω) = Real.pi := by field_simp
  rcases h with h | h | h <;> subst d <;>
    simp [finiteClockMoment, endpointWeight, endpointTime,
      Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase,hp,hω.ne',Complex.exp_pi_mul_I,Complex.exp_neg,neg_mul] <;> ring

/-- Evaluate a real, even shell multiplier using two nonnegative endpoint
energies. Intermediate b can be signed. -/
theorem dllClockMultiplierForm_re_shell (β : ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) (c : ℝ → ℂ) (ω b : ℝ) (hω : 0 < ω)
    (hs : ∀ i j, A i ≠ 0 → A j ≠ 0 →
      ν j-ν i=0 ∨ ν j-ν i=ω ∨ ν j-ν i= -ω)
    (h0 : c 0=1) (hp : c ω=(b:ℂ)) (hn : c (-ω)=(b:ℂ)) :
    (dllClockMultiplierForm β ρ ν A X c).re =
      (1+b)/2 * (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν 0 A) X).re +
      (1-b)/2 * (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (Real.pi/ω) A) X).re := by
  rw [dllClockMultiplierForm_congr β ρ ν A X (b := finiteClockMoment (endpointWeight b)
    (endpointTime ω)) (fun i j hi hj => by
      have h := hs i j hi hj
      rw [endpointMoment b ω _ hω h]
      rcases h with h | h | h <;> rw [h] <;> simp [h0,hp,hn,hω.ne']),
    dllClockMultiplierForm_finite]
  simp [endpointWeight, endpointTime, Complex.mul_re, add_comm]

/-- Two endpoint energies are nonnegative; positivity alone pays relative error
even at a zero of the physical form. -/
theorem shellClock_scalar_relative {a b e L R : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (h : |b-a| ≤ e*(1-a)) :
    |((1+b)/2*L+(1-b)/2*R) - ((1+a)/2*L+(1-a)/2*R)| ≤
      e*((1+a)/2*L+(1-a)/2*R) := by
  rw [show ((1+b)/2*L+(1-b)/2*R) - ((1+a)/2*L+(1-a)/2*R) =
      (b-a)*(L-R)/2 by ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hd : |L-R| ≤ L+R := abs_le.mpr ⟨by linarith,by linarith⟩
  have hpre := mul_le_mul h hd (abs_nonneg _) ((abs_nonneg _).trans h)
  nlinarith only [hpre,mul_nonneg (mul_nonneg he ha) hL]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

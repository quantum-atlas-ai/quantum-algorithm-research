import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalShellClockStability
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! # Turning a uniform window budget into a relative spectral guarantee
The lower bound on 1−φ retains the frequency squared and works at zero by
continuity, without dividing by this quantity or by a physical gap. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem fullClockSymbol_missing_mass (β d : ℝ) :
    (β*d)^2/(16+(β*d)^2) ≤ 1-fullClockSymbol β d := by
  let y := (β*d)^2/16
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have he : 1+y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hinv : 1/Real.exp y ≤ 1/(1+y) :=
    one_div_le_one_div_of_le (by linarith) he
  have hφ : fullClockSymbol β d ≤ 1/(1+y) := by
    unfold fullClockSymbol
    rw [show -(β^2*d^2)/16= -y by dsimp [y]; ring,Real.exp_neg]
    apply le_trans _ hinv
    rw [one_div]
    exact div_le_self (by positivity) (Real.one_le_cosh _)
  have hden : 0 < 16+(β*d)^2 := by positivity
  have hscale : (β*d)^2/(16+(β*d)^2) = 1-1/(1+y) := by
    dsimp [y]; field_simp; ring
  rw [hscale]
  linarith

theorem shellClock_relative_of_window {β d b C V η : ℝ} (hC : 0 ≤ C)
    (hV : |β*d| ≤ V) (he : |b-fullClockSymbol β d| ≤ C*(β*d)^2)
    (hη : (16+V^2)*C ≤ η) :
    |b-fullClockSymbol β d| ≤ η*(1-fullClockSymbol β d) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg (β*d)) hV 2
  rw [sq_abs] at hsq
  have hm := fullClockSymbol_missing_mass β d
  have hp : 0 < 16+(β*d)^2 := by positivity
  have hp' : (β*d)^2 ≤ (1-fullClockSymbol β d)*(16+(β*d)^2) := (div_le_iff₀ hp).mp hm
  have hb0 : 0 ≤ 1-fullClockSymbol β d := sub_nonneg.mpr (fullClockSymbol_pos_le_one β d).2
  have hc : (16+(β*d)^2)*C ≤ η :=
    (mul_le_mul_of_nonneg_right (add_le_add_right hsq 16) hC).trans hη
  calc
    _ ≤ C*(β*d)^2 := he
    _ ≤ C*((1-fullClockSymbol β d)*(16+(β*d)^2)) := mul_le_mul_of_nonneg_left hp' hC
    _ = ((16+(β*d)^2)*C)*(1-fullClockSymbol β d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hb0

/-- The comparison is for attained minimum positive eigenvalues in the complete
operator space. The physical energy premise is discharged per proposal. -/
theorem physicalLocalPauliCkgGap_relative_shell_clock {n : ℕ} {ξ : Type*} [Fintype ξ]
    (hn : 0<n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hb : 0<β) (q times : ξ → ℝ) (hq : ∀ k, 0 ≤ q k) (hm : ∑ k, q k=1)
    (ω b : Fin n × Fin 3 → ℝ) (hw : ∀ p, 0<ω p) {η : ℝ} (hη : 0≤η) (hη' : η<1)
    (hs : ∀ p i j, hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) i ≠ 0 →
      hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) j ≠ 0 →
      let d := hermPhysicalBohrFrequencies H hH j-hermPhysicalBohrFrequencies H hH i
      d=0 ∨ d=ω p ∨ d= -(ω p))
    (hp : ∀ p, finiteClockMoment q times (ω p) = (b p:ℂ))
    (hnm : ∀ p, finiteClockMoment q times (-(ω p)) = (b p:ℂ))
    (he : ∀ p, |b p-fullClockSymbol β (ω p)| ≤ η*(1-fullClockSymbol β (ω p))) :
    (1-η)*physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      physicalLocalPauliDllNodePositiveGap n H hH β (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k) times ∧
    physicalLocalPauliDllNodePositiveGap n H hH β (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k) times ≤
      (1+η)*physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError hn H hH hb _ times
    (fun k => mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (hq k)) hη hη'
    (physicalCkgDampedEnergy_relative_shell_clock H hH β _ q times hm ω b hw hη hs hp hnm he)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

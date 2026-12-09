import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSourceCentered
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSourceSmooth
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingFilteredTimeIncrement
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTenthScalars
import Mathlib.Analysis.Calculus.Deriv.Slope
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Actual first-derivative bound for the thermally filtered DLL source

Translate the physical increment to an arbitrary center. Its right-hand
side vanishes there, so comparing the right difference quotients yields an
absolute derivative bound, including centers at which the energy vanishes.
-/

open Filter Set
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped Topology BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem abs_deriv_le_of_right_exp_increment
    (f : ℝ → ℝ) (u a B : ℝ) (hf : DifferentiableAt ℝ f u)
    (hi : ∀ h : ℝ, 0 < h →
      |f (u + h) - f u| ≤ B * (Real.exp (a * h) - 1) *
        (2 + B * (Real.exp (a * h) - 1)) * f u) :
    |deriv f u| ≤ 2 * a * B * f u := by
  let G : ℝ → ℝ := fun h => B * (Real.exp (a * h) - 1) *
    (2 + B * (Real.exp (a * h) - 1)) * f u
  have he : HasDerivAt (fun h : ℝ => Real.exp (a * h) - 1) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).exp.sub_const 1)
  have hb := he.const_mul B
  have hg : HasDerivAt G (2 * a * B * f u) 0 := by
    have h := (hb.mul (hb.const_add 2)).mul_const (f u)
    have heq : B * a * (2 + B * (Real.exp (a * 0) - 1)) +
        B * (Real.exp (a * 0) - 1) * (B * a) = 2 * a * B := by
      simp only [mul_zero, Real.exp_zero, sub_self, add_zero, zero_mul]
      ring
    rw [heq] at h
    exact h
  have hg0 : G 0 = 0 := by simp [G]
  apply le_of_tendsto_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right.abs
    hg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  simp only [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hh), zero_add, hg0, sub_zero]
  exact mul_le_mul_of_nonneg_left (hi h hh) (inv_nonneg.mpr hh.le)

/-- The rate is bounded pointwise by three times the local scale, not merely
by its window-endpoint value. -/
theorem noncommutingPauliSharpRate_scaled_le_three_mul_scale_oneTenth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ 3 * (|β| * (k : ℝ) * K) := by
  let x := |β| * (k : ℝ) * K
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 / 10 := hsmall
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith only [hsmall]
  have hd : 0 < 1 - x / 2 := by linarith only [hx1]
  have hs : 2 * Real.sqrt 2 ≤ (57/20 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      sq_nonneg (Real.sqrt 2 - (7/5 : ℝ))]
  unfold noncommutingPauliSharpRate
  rw [noncommutingSharpGradientRate_eq β K hK0 k hrad]
  unfold noncommutingPauliLocalModularConstant
  calc
    _ = (2 * Real.sqrt 2 * x) / (1 - x / 2) := by dsimp [x]; rw [div_eq_mul_inv]; ring
    _ ≤ ((57 / 20 : ℝ) * x) / (1 - x / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hx) hd.le
    _ ≤ 3 * x := (div_le_iff₀ hd).mpr (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1)])

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- First-order physical estimate with the actual increment factor. -/
theorem abs_deriv_physicalDllTimePlainEnergy_scaled_le_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ)) (u : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |deriv (fun v : ℝ => physicalDllTimePlainEnergy (pauliProductHamiltonian w J)
      hH β (β * v) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤
      2 * (β * noncommutingPauliSharpRate β K k) *
        noncommutingFilteredTimeIncrementFactor β K k *
        physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
          (β * u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k
    (show |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ) by linarith only [hsmall])
  let H := pauliProductHamiltonian w J
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let Y := physicalRealTimeEvolution H hH (-(β * u)) X
  let f : ℝ → ℝ := fun v => physicalDllTimePlainEnergy H hH β (β * v) A X
  let κ := noncommutingPauliSharpRate β K k
  have hf : DifferentiableAt ℝ f u :=
    (contDiff_physicalDllTimePlainEnergy_scaled 1 H hH β A X).differentiable (by norm_num) u
  apply abs_deriv_le_of_right_exp_increment f u (β * κ) _ hf
  intro h hh
  have hi := physicalDllTimePlainEnergy_abs_sub_le_timeIncrement
    hn w J hH β K hK0 k hk1 hk hK hrad heta (β * h) Y
  have hplus : f (u + h) = physicalDllTimePlainEnergy H hH β (β * h) A Y := by
    dsimp only [f]
    rw [mul_add]
    exact physicalDllTimePlainEnergy_add_evolved_input H hH β (β * u) (β * h) A X
  have hcenter : f u = physicalDllPlainEnergy H hH β A Y :=
    physicalDllTimePlainEnergy_eq_evolved H hH β (β * u) A X
  rw [hplus, hcenter]
  rw [abs_of_pos (mul_pos hβ hh)] at hi
  rw [show (β * κ) * h = κ * (β * h) by ring]
  exact hi

/-- On the one-tenth window the slope is at most (63/5) x times the
actual energy at that point; in particular it vanishes at every zero of the source. -/
theorem abs_deriv_physicalDllTimePlainEnergy_scaled_le_scale_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ)) (u : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |deriv (fun v : ℝ => physicalDllTimePlainEnergy (pauliProductHamiltonian w J)
      hH β (β * v) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤
      (63 / 5 : ℝ) * (|β| * (k : ℝ) * K) *
        physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
          (β * u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  let κ := noncommutingPauliSharpRate β K k
  let B := noncommutingFilteredTimeIncrementFactor β K k
  let x := |β| * (k : ℝ) * K
  have hκ : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha : β * κ ≤ 3 * x := by
    dsimp only [κ, x]
    simpa only [abs_of_pos hβ] using
      (noncommutingPauliSharpRate_scaled_le_three_mul_scale_oneTenth β K hK0 k hsmall)
  have hB : B ≤ (21/10 : ℝ) := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ hκ
    (noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hsmall)
  have hfactor : 2 * (β * κ) * B ≤ (63/5 : ℝ) * x := by
    calc
      _ ≤ 2 * (β * κ) * (21/10 : ℝ) :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num) (mul_nonneg hβ.le hκ))
      _ ≤ 2 * (3 * x) * (21/10 : ℝ) := by gcongr
      _ = _ := by ring
  have hE : 0 ≤ physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
          (β * u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [physicalDllTimePlainEnergy_eq_evolved]
    apply physicalDllPlainEnergy_nonneg
  exact (abs_deriv_physicalDllTimePlainEnergy_scaled_le_oneTenth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall u X).trans (mul_le_mul_of_nonneg_right hfactor hE)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

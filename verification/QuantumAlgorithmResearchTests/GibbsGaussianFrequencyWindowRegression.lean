import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianFrequencyWindow
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Frequency-window source regression

At a repeated zero center the integral sees the squared norm of the coherent
sum, even when that sum vanishes. For the zero Hamiltonian this also fixes
the exact coefficient of the actual plain CKG parent for every complex input.
-/

open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

private theorem repeated_zero_center_integral {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : ι → F) :
    ∫ w, frequencyWeight w * ‖frequencyFrame (fun _ => 0) B w‖^2 =
      Real.sqrt (Real.pi/4) * ‖∑ i, B i‖^2 := by
  have hb := integral_frequencyWeight_bumps 0 0 0
  simp [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight, Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.ne'] at hb
  calc
    _ = ∫ w, (frequencyWeight w * frequencyBump 0 w * frequencyBump 0 w) * ‖∑ i, B i‖^2 := by
      apply integral_congr_ae
      filter_upwards with w
      rw [frequencyFrame, ← Finset.smul_sum, norm_smul,
        Real.norm_of_nonneg (show 0 ≤ frequencyBump 0 w from (Real.exp_pos _).le)]
      ring
    _ = _ := by rw [integral_mul_const, hb, Real.sqrt_div Real.pi_pos.le]

example (z : ℂ) : (∫ w, frequencyWeight w *
    ‖frequencyFrame (fun _ : Fin 2 => 0) ![z,-z] w‖^2) = 0 := by
  simp [repeated_zero_center_integral, Fin.sum_univ_two]

example {D : ℕ} {P : Type*} [Fintype P] (β : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalCkgPlainEnergy 0 Matrix.isHermitian_zero β A X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2 * ‖frequencyHSVector (fun p =>
        parentFactor (hermGibbs 0 Matrix.isHermitian_zero β) (A p) X)‖^2 := by
  have hv : ∀ i, hermPhysicalBohrFrequencies (0 : Operator D) Matrix.isHermitian_zero i = 0 := by
    intro i
    have h := (Matrix.isHermitian_zero (n := Fin D) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl
    simp [hermPhysicalBohrFrequencies, matrixUnitBohrFrequencies, h]
  have h := integral_physicalBohrGradient_energy (0 : Operator D) Matrix.isHermitian_zero β A X
  simp only [hv, mul_zero, zero_div, repeated_zero_center_integral, sum_physicalBohrGradient] at h
  have hpos : Real.sqrt (Real.pi/4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.ne', hpos] at h
  linarith only [h]

/-- Test the quantifier order: a single relative envelope for arbitrary
chain lengths and a bare κ/n gap yield one positive c in c/n. -/
example (q : ℝ → ℝ) (hq : Integrable q) (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (H : (n : ℕ) → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : ∀ n, (H n).IsHermitian)
    (hbare : ∀ n, 0 < n → Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => ‖frequencyHSVector (fun p =>
        parentFactor (hermGibbs (H n) (hH n) β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) X)‖^2)
        (CFC.sqrt (hermGibbs (H n) (hH n) β)) (κ / n))
    (hrel : ∀ n, 0 < n → ∀ X w, ‖frequencyFrame
          (fun i => β * hermPhysicalBohrFrequencies (H n) (hH n) i / 2)
          (physicalBohrGradient (H n) (hH n) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) w‖ ≤
        q w * ‖frequencyHSVector (fun p =>
          parentFactor (hermGibbs (H n) (hH n) β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) X)‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 0 < n →
      c / n ≤ physicalLocalPauliCkgPlainPositiveGap n (H n) (hH n) β := by
  obtain ⟨c, hc, hgap⟩ := exists_uniform_plainPositiveGap_factor_of_envelope hq
  exact ⟨c*κ, mul_pos hc hκ, fun n hn => by
    simpa [mul_div_assoc] using hgap hn (H n) (hH n) hβ (κ/n) (hbare n hn) (hrel n hn)⟩

import QuantumAlgorithmResearch.DenseHistory.DiagonalReadout
import QuantumAlgorithmResearch.DenseHistory.PauliEstimator
import QuantumAlgorithmResearch.DenseHistory.SpectralStability
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! An actual integral consumer for a center spin with arbitrary commuting
environment energy. The environment energy cancels from the readout. The
statistical guarantee uses the same fair-axis Born law as the implemented gates.
Certification and digital computation of the coefficient table remain separate. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Matrix Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Real energy of a center Z spin and an arbitrary diagonal environment. -/
noncomputable def sectorEnergy (base field : C → ℝ) (p : Bool × C) : ℝ :=
  base p.2 + if p.1 then -field p.2 else field p.2

noncomputable def isingCosCoeff (field : C → ℝ) (T : ℝ) (j : C) : ℝ :=
  (phaseIntegral (2 * field j) T).re

noncomputable def isingSinCoeff (field : C → ℝ) (T : ℝ) (j : C) : ℝ :=
  (phaseIntegral (2 * field j) T).im

/-- The dense output of the actual evolved density and center-X observable. -/
noncomputable def isingIntegral (base field : C → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    Matrix.trace (Matrix.blockDiagonal (fun _ : C => PauliX) *
      (diagonalEvolution (sectorEnergy base field) t * ketDensity ψ *
        (diagonalEvolution (sectorEnergy base field) t)ᴴ))).re

theorem integrated_diagonal_pauli (base field : C → ℝ) (T : ℝ) :
    integratedDiagonalObservable (sectorEnergy base field)
      (Matrix.blockDiagonal (fun _ : C => PauliX)) T =
      integratedPauli (isingCosCoeff field T) (isingSinCoeff field T) := by
  ext ⟨z,j⟩ ⟨w,k⟩
  by_cases hjk : j = k
  · subst k
    have hp : sectorEnergy base field (false,j) - sectorEnergy base field (true,j) =
        2 * field j := by simp [sectorEnergy]; ring
    have hm : sectorEnergy base field (true,j) - sectorEnergy base field (false,j) =
        -(2 * field j) := by simp [sectorEnergy]; ring
    cases z <;> cases w <;>
      apply Complex.ext <;>
      simp [integratedDiagonalObservable, integratedPauli, Matrix.blockDiagonal_apply,
        isingCosCoeff, isingSinCoeff, PauliX, PauliZ, pauliY, permMatrix,
        Matrix.mul_apply, Fintype.sum_bool, hp, hm, phase_integral_neg,
        Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring
  · simp [integratedDiagonalObservable, integratedPauli, Matrix.blockDiagonal_apply, hjk]

/-- The complex integral's real part equals the original real-valued integral. -/
theorem ising_integral_eq_real (base field : C → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (T : ℝ) :
    isingIntegral base field ψ T =
      ∫ t in (0 : ℝ)..T,
        (Matrix.trace (Matrix.blockDiagonal (fun _ : C => PauliX) *
          (diagonalEvolution (sectorEnergy base field) t * ketDensity ψ *
            (diagonalEvolution (sectorEnergy base field) t)ᴴ))).re := by
  have hc : Continuous (fun t : ℝ =>
      Matrix.trace (Matrix.blockDiagonal (fun _ : C => PauliX) *
        (diagonalEvolution (sectorEnergy base field) t * ketDensity ψ *
          (diagonalEvolution (sectorEnergy base field) t)ᴴ))) := by
    simp_rw [diagonal_readout_mode_signal]
    unfold modeSignal
    fun_prop
  exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 T)).symm

/-- The actual Born estimator reads the original integral, with no answer premise. -/
theorem ising_integral_mean (base field : C → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (T : ℝ) :
    (fairPauliLaw ψ hψ).expect
      (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) =
        isingIntegral base field ψ T := by
  unfold isingIntegral
  rw [diagonal_readout_integral, integrated_diagonal_pauli, fair_pauli_mean]

/-- A verified effective-field gap controls the actual two-quadrature radius. -/
theorem ising_coeff_radius_bound (field : C → ℝ) (T Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : ∀ j, Δ ≤ |field j|) (j : C) :
    isingCosCoeff field T j ^ 2 + isingSinCoeff field T j ^ 2 ≤
      (min |T| (1 / Δ)) ^ 2 := by
  have hfreq : 2 * Δ ≤ |2 * field j| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hgap j) (by norm_num)
  have hn := phase_integral_norm_le_gap (2 * field j) T (2 * Δ) (by positivity) hfreq
  have hs : 2 / (2 * Δ) = 1 / Δ := by ring
  rw [hs] at hn
  have hsquare : ‖phaseIntegral (2 * field j) T‖ ^ 2 ≤ (min |T| (1 / Δ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsquare
  simpa only [isingCosCoeff, isingSinCoeff, pow_two] using hsquare

/-- The complete ideal finite-law error guarantee is centered at the physical
integral and uses a derived gap radius, rather than an assumed variance. -/
theorem ising_integral_median_error (base field : C → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (T Δ ε : ℝ) (L M : ℕ)
    (hΔ : 0 < Δ) (hgap : ∀ j, Δ ≤ |field j|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hsamples : 8 * (min |T| (1 / Δ)) ^ 2 ≤ (L : ℝ) * ε ^ 2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × C) =>
        ε < |(fairPauliLaw ψ hψ).medianOfMeans
          (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) ω -
            isingIntegral base field ψ T|),
      ∏ m, (fairPauliLaw ψ hψ).probOf (ω m)) ≤ 3 ^ (M / 2) / 2 ^ M := by
  have hmean := ising_integral_mean base field ψ hψ T
  rw [fair_pauli_mean] at hmean
  rw [← hmean]
  exact fair_pauli_median_error ψ hψ (isingCosCoeff field T) (isingSinCoeff field T)
    (min |T| (1 / Δ)) ε L M hL hM hε (ising_coeff_radius_bound field T Δ hΔ hgap) hsamples

end QuantumAlgorithmResearch.DenseHistory

import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingDirectNorm
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpectralGap
import Mathlib.Analysis.Matrix.Spectrum
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Construct the spin spectral data from an arbitrary actual real skew input.
This uses Hermitian diagonalization, not a supplied single-particle normal frame. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

def spinHamiltonian {n : ℕ} (K : SingleParticle n) : Register n :=
  Complex.I • rho K

theorem spinHamiltonian_hermitian {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) : (spinHamiltonian K).IsHermitian := by
  change (Complex.I • rho K)ᴴ = Complex.I • rho K
  rw [Matrix.conjTranspose_smul, rho_antiHermitian K hK]
  simp

theorem rho_eq_spinHamiltonian {n : ℕ} (K : SingleParticle n) :
    rho K = (-Complex.I) • spinHamiltonian K := by
  simp [spinHamiltonian, smul_smul]

/-- Actual spin diagonalization and zero mean, with no normal-form assumption. -/
theorem exists_spin_diagonalization {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) :
    ∃ (V : Register n) (lam : (Fin n → Fin 2) → ℝ),
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)) ∧
      ∑ a, lam a = 0 := by
  classical
  let hH := spinHamiltonian_hermitian K hK
  let V : Register n := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hVV : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.prop
  have hV : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.prop
  have hdH : Vᴴ * spinHamiltonian K * V = diagonal (fun a => (lam a : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Function.comp_apply, V, lam, Matrix.star_eq_conjTranspose] using!
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)) := by
    conv_lhs => rw [rho_eq_spinHamiltonian K]
    rw [Matrix.mul_smul, Matrix.smul_mul, hdH]
    ext a b
    simp [Matrix.diagonal_apply]
  refine ⟨V, lam, hVV, hV, hd, ?_⟩
  have ht : Matrix.trace (Vᴴ * spinHamiltonian K * V) = 0 := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hVV, one_mul]
    simp [spinHamiltonian, Matrix.trace_smul, rho_trace_zero K hK]
  rw [hdH, Matrix.trace_diagonal] at ht
  have hs : ((∑ a, lam a : ℝ) : ℂ) = 0 := by
    simpa only [Complex.ofReal_sum] using! ht
  exact Complex.ofReal_eq_zero.mp hs

/-- An actual spectrum with states below and above a level crosses it within ‖K‖.
No ordering, multiplicity restriction, or bound on total spectral diameter is used. -/
theorem spin_spectral_crossing {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (V : Register n) (hVV : V * Vᴴ = 1) (hV : Vᴴ * V = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (t : ℝ) (a b : Fin n → Fin 2) (ha : lam a < t) (hb : t ≤ lam b) :
    ∃ j, t ≤ lam j ∧ lam j < t + ‖K‖ := by
  classical
  let side := fun x => decide (t ≤ lam x)
  obtain ⟨x, y, hs, hg⟩ := no_separated_spectral_partition K hK V hVV hV lam hd
    side a b (by simp [side]; linarith) (by simp [side, hb])
  by_cases hx : t ≤ lam x
  · have hy : lam y < t := by
      by_contra hn
      apply hs
      simp [side, hx, le_of_not_gt hn]
    refine ⟨x, hx, ?_⟩
    have hxy := le_trans (le_abs_self (lam x-lam y)) hg
    linarith
  · have hy : t ≤ lam y := by
      by_contra hn
      apply hs
      simp [side, hx, hn]
    refine ⟨y, hy, ?_⟩
    have hyx := le_trans (neg_le_abs (lam x-lam y)) hg
    have hxt := lt_of_not_ge hx
    linarith

#print axioms spinHamiltonian_hermitian
#print axioms rho_eq_spinHamiltonian
#print axioms exists_spin_diagonalization
#print axioms spin_spectral_crossing
end TrotterConnectedIsingResearch

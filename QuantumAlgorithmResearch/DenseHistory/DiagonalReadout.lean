import QuantumAlgorithmResearch.DenseHistory.SpectralIntegral
import Qatlib.Foundations.PureStateMath.Qubit
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring
open Qatlib.Foundations.PureStateMath

/-! The finite-spectrum integral is connected to an actual diagonal Hamiltonian
unitary and its density readout. An explicit energy table is an input to this
representation; the results do not supply a general diagonalization oracle. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Schrödinger evolution for an explicitly diagonal, real Hamiltonian. -/
noncomputable def diagonalEvolution (energy : I → ℝ) (t : ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ)))

/-- The integrated Heisenberg observable, including every degenerate energy block. -/
noncomputable def integratedDiagonalObservable
    (energy : I → ℝ) (O : Matrix I I ℂ) (T : ℝ) : Matrix I I ℂ :=
  fun i j => O i j * phaseIntegral (energy i - energy j) T

private theorem phase_star (x t : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) := by
  rw [Complex.star_def]
  rw [← Complex.exp_conj]
  congr 1
  simp

private theorem phase_cancel (x t : ℝ) :
    Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  rw [show Complex.I * (x : ℂ) * (t : ℂ) + -Complex.I * (x : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]

theorem diagonal_evolution_unitary (energy : I → ℝ) (t : ℝ) :
    (diagonalEvolution energy t)ᴴ * diagonalEvolution energy t = 1 ∧
      diagonalEvolution energy t * (diagonalEvolution energy t)ᴴ = 1 := by
  have hc (i : I) := phase_cancel (energy i) t
  constructor
  · simp only [diagonalEvolution, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun i => star (Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ))) *
      Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ))) = 1
    rw [show (fun i => star (Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ))) *
      Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ))) = (fun _ : I => (1 : ℂ)) by
        funext i; rw [phase_star, hc], Matrix.diagonal_one]
  · simp only [diagonalEvolution, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun i => Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ)) *
      star (Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ)))) = 1
    rw [show (fun i => Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ)) *
      star (Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ)))) = (fun _ : I => (1 : ℂ)) by
        funext i; rw [phase_star, mul_comm, hc], Matrix.diagonal_one]

/-- This is the existing matrix-exponential Hamiltonian evolution, not an oracle. -/
theorem diagonal_evolution_eq_hamiltonian (energy : I → ℝ) (t : ℝ) :
    diagonalEvolution energy t =
      HamiltonianEvolution (Matrix.diagonal (fun i => (energy i : ℂ))) t := by
  unfold diagonalEvolution HamiltonianEvolution
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem diagonal_density_entry (energy : I → ℝ) (ρ : Matrix I I ℂ)
    (t : ℝ) (i j : I) :
    (diagonalEvolution energy t * ρ * (diagonalEvolution energy t)ᴴ) i j =
      ρ i j * Complex.exp (Complex.I * ((energy j - energy i : ℝ) : ℂ) * (t : ℂ)) := by
  simp only [diagonalEvolution, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, phase_star]
  rw [show Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ)) * ρ i j *
      Complex.exp (Complex.I * (energy j : ℂ) * (t : ℂ)) =
      ρ i j * (Complex.exp (-Complex.I * (energy i : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (energy j : ℂ) * (t : ℂ))) by ring,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem diagonal_readout_mode_signal (energy : I → ℝ) (O ρ : Matrix I I ℂ) (t : ℝ) :
    Matrix.trace (O * (diagonalEvolution energy t * ρ * (diagonalEvolution energy t)ᴴ)) =
      modeSignal (fun p : I × I => O p.1 p.2 * ρ p.2 p.1)
        (fun p => energy p.1 - energy p.2) t := by
  change (∑ i, ∑ j, O i j *
    (diagonalEvolution energy t * ρ * (diagonalEvolution energy t)ᴴ) j i) = _
  simp only [diagonal_density_entry, modeSignal, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diagonal_readout_integral (energy : I → ℝ) (O ρ : Matrix I I ℂ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      Matrix.trace (O * (diagonalEvolution energy t * ρ * (diagonalEvolution energy t)ᴴ))) =
      Matrix.trace (integratedDiagonalObservable energy O T * ρ) := by
  simp_rw [diagonal_readout_mode_signal]
  rw [mode_signal_integral]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    integratedDiagonalObservable, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Equal-energy off-diagonal entries are retained in the zero-frequency term. -/
theorem diagonal_readout_zero_split (energy : I → ℝ) (O ρ : Matrix I I ℂ) (T : ℝ) :
    Matrix.trace (integratedDiagonalObservable energy O T * ρ) =
      (T : ℂ) * (∑ p : I × I, if energy p.1 = energy p.2 then O p.1 p.2 * ρ p.2 p.1 else 0) +
      ∑ p : I × I, if energy p.1 = energy p.2 then 0 else
        O p.1 p.2 * ρ p.2 p.1 * phaseIntegral (energy p.1 - energy p.2) T := by
  rw [← diagonal_readout_integral]
  simp_rw [diagonal_readout_mode_signal]
  simpa only [sub_eq_zero] using mode_integral_zero_split
    (fun p : I × I => O p.1 p.2 * ρ p.2 p.1) (fun p => energy p.1 - energy p.2) T

/-- The scalar readout bound makes the entire coefficient mass explicit. -/
theorem diagonal_readout_oscillatory_bound
    (energy : I → ℝ) (O ρ : Matrix I I ℂ) (T Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : ∀ i j, energy i ≠ energy j → Δ ≤ |energy i - energy j|) :
    ‖Matrix.trace (integratedDiagonalObservable energy O T * ρ) -
      (T : ℂ) * (∑ p : I × I, if energy p.1 = energy p.2 then O p.1 p.2 * ρ p.2 p.1 else 0)‖ ≤
      (2 / Δ) * ∑ p : I × I, if energy p.1 = energy p.2 then 0 else ‖O p.1 p.2 * ρ p.2 p.1‖ := by
  rw [← diagonal_readout_integral]
  simp_rw [diagonal_readout_mode_signal]
  simpa only [sub_eq_zero] using mode_integral_oscillatory_bound
    (fun p : I × I => O p.1 p.2 * ρ p.2 p.1) (fun p => energy p.1 - energy p.2) T Δ hΔ
    (fun p hp => hgap p.1 p.2 (fun he => hp (sub_eq_zero.mpr he)))

end QuantumAlgorithmResearch.DenseHistory

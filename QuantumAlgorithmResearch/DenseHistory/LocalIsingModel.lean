import QuantumAlgorithmResearch.DenseHistory.LocalPauliReadout
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath

/-! A concrete three-site Z/ZZ Hamiltonian feeds the integral estimator.
The remaining diagonal energy has no center-spin dependence. Its value need not
be accessed by the estimator; state preparation and digital coefficients still
have their own obligations. This does not construct a general spectral oracle. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Matrix

variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def neighborField (h l r : ℝ) (s : Bool × Bool) : ℝ :=
  h + l * (if s.1 then -1 else 1) + r * (if s.2 then -1 else 1)

noncomputable def neighborFieldOperator (h l r : ℝ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (h : ℂ) • 1 + (l : ℂ) • TensorGate PauliZ (1 : Matrix Bool Bool ℂ) +
    (r : ℂ) • TensorGate (1 : Matrix Bool Bool ℂ) PauliZ

/-- Center Z, its two ZZ couplings, and an arbitrary center-independent
diagonal Hamiltonian on neighbors and environment. -/
noncomputable def localZZHamiltonian (base : (Bool × Bool) × E → ℝ) (h l r : ℝ) :
    Matrix (Bool × ((Bool × Bool) × E)) (Bool × ((Bool × Bool) × E)) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (Matrix.diagonal (fun j => (base j : ℂ))) +
    TensorGate PauliZ (TensorGate (neighborFieldOperator h l r) (1 : Matrix E E ℂ))

private theorem neighbor_field_operator_diagonal (h l r : ℝ) :
    neighborFieldOperator h l r = Matrix.diagonal (fun s => (neighborField h l r s : ℂ)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [neighborFieldOperator, neighborField, TensorGate, PauliZ, Matrix.one_apply,
      Matrix.diagonal_apply] <;> ring

theorem local_zz_hamiltonian_diagonal (base : (Bool × Bool) × E → ℝ) (h l r : ℝ) :
    localZZHamiltonian base h l r =
      Matrix.diagonal (fun p =>
        (sectorEnergy base (fun j => neighborField h l r j.1) p : ℂ)) := by
  rw [localZZHamiltonian, neighbor_field_operator_diagonal]
  ext ⟨z,s,e⟩ ⟨w,t,f⟩
  by_cases hef : e = f
  · subst f
    rcases s with ⟨a,b⟩
    rcases t with ⟨c,d⟩
    cases z <;> cases w <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp [TensorGate, PauliZ, Matrix.one_apply, Matrix.diagonal_apply,
        sectorEnergy, neighborField] <;> ring
  · simp [TensorGate, PauliZ, Matrix.one_apply, Matrix.diagonal_apply, hef]

private theorem center_x_block :
    TensorGate PauliX (1 : Matrix ((Bool × Bool) × E) ((Bool × Bool) × E) ℂ) =
      Matrix.blockDiagonal (fun _ : (Bool × Bool) × E => PauliX) := by
  ext ⟨z,j⟩ ⟨w,k⟩
  by_cases hjk : j = k
  · subst k
    simp [TensorGate, Matrix.one_apply, Matrix.blockDiagonal_apply]
  · simp [TensorGate, Matrix.one_apply, Matrix.blockDiagonal_apply, hjk]

/-- The estimator's target is the actual real-time Hamiltonian integral. -/
theorem local_zz_readout_integral (base : (Bool × Bool) × E → ℝ) (h l r : ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × ((Bool × Bool) × E))) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      (Matrix.trace (TensorGate PauliX (1 : Matrix ((Bool × Bool) × E) ((Bool × Bool) × E) ℂ) *
        (HamiltonianEvolution (localZZHamiltonian base h l r) t * ketDensity ψ *
          (HamiltonianEvolution (localZZHamiltonian base h l r) t)ᴴ))).re) =
      isingIntegral base (fun j => neighborField h l r j.1) ψ T := by
  rw [local_zz_hamiltonian_diagonal, center_x_block]
  simp_rw [← diagonal_evolution_eq_hamiltonian]
  exact (ising_integral_eq_real base (fun j => neighborField h l r j.1) ψ T).symm

/-- The full-time integral is exactly invariant under changing distant
center-independent diagonal interactions; no global-state closeness is needed. -/
theorem local_zz_integral_base_invariant (base other : (Bool × Bool) × E → ℝ)
    (h l r : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × ((Bool × Bool) × E))) (T : ℝ) :
    isingIntegral base (fun j => neighborField h l r j.1) ψ T =
      isingIntegral other (fun j => neighborField h l r j.1) ψ T := by
  unfold isingIntegral
  rw [diagonal_readout_integral, diagonal_readout_integral,
    integrated_diagonal_pauli, integrated_diagonal_pauli]

end QuantumAlgorithmResearch.DenseHistory

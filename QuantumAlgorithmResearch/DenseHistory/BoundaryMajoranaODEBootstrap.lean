import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaExactDoubling
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDoublingStability
set_option backward.isDefEq.respectTransparency false
/-! Actual stored iteration versus genuine exponential/average references.
The common error invariant uses the stronger 3 delta + rho and 2 delta + rho
bounds, not the weaker 4 delta + rho corollary. Analytic reference unit bounds,
actual seed errors and the precision inequality remain explicit intermediate
hypotheses; a later original-input producer must discharge every one of them.
All error norms are the full real operator or Euclidean vector norm. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEBootstrap

open Matrix BoundaryMajoranaDyadicKernel BoundaryMajoranaDyadicRoundNorm
open BoundaryMajoranaDoublingStability
open scoped Classical Matrix.Norms.L2Operator

variable {d : ℕ}

def run (p : ℕ) (seed : State d) : ℕ → State d
  | 0 => seed
  | j+1 => double p (run p seed j)

noncomputable def budget (d p j : ℕ) : ℝ := (4:ℝ)^(j+1)*rho d p

theorem budget_nonneg (d p j : ℕ) : 0 ≤ budget d p j := by
  unfold budget
  exact mul_nonneg (by positivity) (rho_nonneg d p)

theorem rho_le_budget (d p j : ℕ) : rho d p ≤ budget d p j := by
  have hp : (1:ℝ) ≤ (4:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
  simpa only [one_mul,budget] using mul_le_mul_of_nonneg_right hp (rho_nonneg d p)

theorem budget_succ (d p j : ℕ) : budget d p (j+1)=4*budget d p j := by
  unfold budget
  rw [pow_succ]
  ring

theorem budget_mono (d p j k : ℕ) (hjk : j ≤ k) : budget d p j ≤ budget d p k := by
  unfold budget
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (rho_nonneg d p)

/-- Each reference is the actual exp/Bochner average, not a recursively
defined successful reference state or a caller recurrence law. -/
theorem run_error (L : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (u : Fin d → ℝ)
    (p k : ℕ) (seed : State d)
    (hE : ∀ j, j ≤ k →
      ‖BoundaryMajoranaExactDoubling.evolution L (BoundaryMajoranaExactDoubling.time τ j)‖ ≤ 1)
    (ha : ∀ j, j ≤ k →
      vectorNorm (BoundaryMajoranaExactDoubling.average L
        (BoundaryMajoranaExactDoubling.time τ j) u) ≤ 1)
    (hM : ‖realMatrix p seed-BoundaryMajoranaExactDoubling.evolution L τ‖ ≤ budget d p 0)
    (hv : vectorNorm (realVector p seed-BoundaryMajoranaExactDoubling.average L τ u) ≤ budget d p 0)
    (hsmall : budget d p k ≤ 1) :
    ∀ j, j ≤ k →
      ‖realMatrix p (run p seed j)-BoundaryMajoranaExactDoubling.evolution L
        (BoundaryMajoranaExactDoubling.time τ j)‖ ≤ budget d p j ∧
      vectorNorm (realVector p (run p seed j)-BoundaryMajoranaExactDoubling.average L
        (BoundaryMajoranaExactDoubling.time τ j) u) ≤ budget d p j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [run,BoundaryMajoranaExactDoubling.time_zero]
    exact ⟨hM,hv⟩
  | succ j ih =>
    intro hj
    have hjk : j ≤ k := by omega
    obtain ⟨hm,hv⟩ := ih hjk
    have hδ0 := budget_nonneg d p j
    have hδ1 := (budget_mono d p j k hjk).trans hsmall
    have hρ := rho_le_budget d p j
    have hm' := matrix_double_error p (run p seed j)
      (BoundaryMajoranaExactDoubling.evolution L (BoundaryMajoranaExactDoubling.time τ j))
      (budget d p j) (hE j hjk) hm hδ0 hδ1
    have hv' := vector_double_error p (run p seed j)
      (BoundaryMajoranaExactDoubling.evolution L (BoundaryMajoranaExactDoubling.time τ j))
      (BoundaryMajoranaExactDoubling.average L (BoundaryMajoranaExactDoubling.time τ j) u)
      (budget d p j) (hE j hjk) (ha j hjk) hm hv hδ0 hδ1
    simp only [run,BoundaryMajoranaExactDoubling.evolution_time_succ,
      BoundaryMajoranaExactDoubling.average_time_succ,pow_two,budget_succ]
    exact ⟨hm'.trans (by linarith),hv'.trans (by linarith)⟩

theorem endpoint_time (T : ℝ) (k : ℕ) :
    BoundaryMajoranaExactDoubling.time (T/(2:ℝ)^k) k=T := by
  unfold BoundaryMajoranaExactDoubling.time
  field_simp

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEBootstrap

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellRitzCorrection
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped ComplexOrder
set_option autoImplicit false

private theorem expected_coarse_posDef : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (_hell : 0 < ell) (_htau : 0 < tau)
    (_ha : ∀ c, ell ≤ a c),
    (q1PairedCellCoarseGram N (fun c => (a c : ℂ)) (tau : ℂ)).PosDef :=
  q1_paired_cell_coarse_gram_posDef

private theorem expected_coarse_isUnit : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (_hell : 0 < ell) (_htau : 0 < tau)
    (_ha : ∀ c, ell ≤ a c),
    IsUnit (q1PairedCellCoarseGram N (fun c => (a c : ℂ)) (tau : ℂ)) :=
  q1_paired_cell_coarse_gram_isUnit

private theorem expected_resolvent : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (_hell : 0 < ell) (_htau : 0 < tau)
    (_ha : ∀ c, ell ≤ a c),
    let ac : Fin N → ℂ := fun c => (a c : ℂ)
    let t : ℂ := (tau : ℂ)
    let S := q1PairedCellSchur N ac t
    let C := q1PairedCellCoarseGram N ac t
    S⁻¹-C⁻¹ = (t^2/(8*(1+t/3))) •
      (S⁻¹*q1PairedCellCouplingGram N ac*C⁻¹) := q1_paired_cell_coarse_schur_resolvent

private theorem expected_five : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (_hell : 0 < ell) (_htau : 0 < tau)
    (_ha : ∀ c, ell ≤ a c),
    let ac : Fin N → ℂ := fun c => (a c : ℂ)
    let t : ℂ := (tau : ℂ)
    let K := q1PairedCellHarmonic N ac t
    let Z := q1PairedCellHarmonicCorrection N ac t
    let Q := q1PairedCellOddInjection N
    let S := q1PairedCellSchur N ac t
    let C := q1PairedCellCoarseGram N ac t
    let O := q1PairedCellOddBlock N ac t
    let G := q1PairedCellCouplingGram N ac
    q1PairedCellRitzCorrection N ac t =
      Q*O⁻¹*Qᴴ + (t^2/(8*(1+t/3))) • (K*S⁻¹*G*C⁻¹*Kᴴ) -
        t • (K*C⁻¹*Zᴴ*Qᴴ) - t • (Q*Z*C⁻¹*Kᴴ) -
        t^2 • (Q*Z*C⁻¹*Zᴴ*Qᴴ) := q1_paired_cell_ritz_ordered_five_terms

-- This target is the original X-adjoint fine-pencil X, not a supplied matrix.
example : q1PairedCellCoarseGram 1 (fun _ => (7/3 : ℂ)) 6 0 0 = 28 := by
  unfold q1PairedCellCoarseGram
  rw [q1_paired_cell_parity_coarse]
  norm_num [q1WeightedCellEdge,q1WeightedCellMass,q1CellEvaluation,
    q1CellLocalEdge,q1CellLocalMass,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_two,q1Next]

example : (q1PairedCellCoarseGram 2
    (fun c => ((![1,3] : Fin 2 → ℝ) c : ℂ)) (48 : ℝ)).PosDef :=
  q1_paired_cell_coarse_gram_posDef 2 ![1,3] 1 48 (by norm_num) (by norm_num)
    (by intro c; fin_cases c <;> norm_num)

-- The zero-shift coarse channel is genuinely singular already at N=1;
-- none of the positive-shift ordinary-inverse theorems cover it.
example : ¬ IsUnit (q1PairedCellCoarseGram 1 (fun _ => 1) 0) := by
  have hz : q1PairedCellCoarseGram 1 (fun _ => 1) 0 = 0 := by
    unfold q1PairedCellCoarseGram
    rw [q1_paired_cell_parity_coarse]
    ext i j
    fin_cases i; fin_cases j
    norm_num [q1WeightedCellEdge,q1CellEvaluation,q1CellLocalEdge,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,q1Next]
  rw [hz]
  exact not_isUnit_zero

#print axioms q1_paired_cell_coarse_gram_posDef
#print axioms q1_paired_cell_coarse_gram_isUnit
#print axioms q1_paired_cell_coarse_schur_resolvent
#print axioms q1_paired_cell_ritz_ordered_five_terms
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

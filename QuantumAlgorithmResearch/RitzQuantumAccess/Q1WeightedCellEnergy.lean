import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellAssembly
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFourier
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Abel
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Positive weighted cell energies and genuine positive shifted inverses

Material inequalities are the only energy hypotheses. Positivity, the mass gap
and invertibility are derived for the actual cell-sum operators, including their
constant direction. No matrix-oracle correctness or PosDef promise is supplied.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped BigOperators ComplexOrder

private theorem eval_adjoint {N : ℕ} [NeZero N] (c : Fin N) :
    (q1CellEvaluation c)ᴴ = (q1CellEvaluation c)ᵀ := by
  ext i e
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,q1CellEvaluation]

private theorem local_edge_psd : q1CellLocalEdge.PosSemidef := by
  let D : Matrix Unit (Fin 2) ℂ := fun _ => ![-1,1]
  have h := Matrix.posSemidef_conjTranspose_mul_self D
  have he : Dᴴ*D = q1CellLocalEdge := by
    ext i j
    change (∑ k : Unit, star (D k i) * D k j) = q1CellLocalEdge i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D,q1CellLocalEdge]
  rwa [he] at h

private theorem local_mass_psd : q1CellLocalMass.PosSemidef := by
  let S : Matrix Unit (Fin 2) ℂ := fun _ _ => 1
  have h := (Matrix.posSemidef_conjTranspose_mul_self S).add
    (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
  have hs := h.smul (show (0 : ℂ) ≤ 1/6 by norm_num [Complex.nonneg_iff])
  have he : (1/6 : ℂ) • (Sᴴ*S+1) = q1CellLocalMass := by
    ext i j
    change (1/6 : ℂ) * ((∑ k : Unit, star (S k i) * S k j) +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = q1CellLocalMass i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S,q1CellLocalMass]
  rwa [he] at hs

/-- Actual weighted stiffness is a sum of nonnegative physical cell Grams. -/
theorem q1_weighted_cell_edge_posSemidef (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ha : ∀ c, 0 ≤ a c) :
    (q1WeightedCellEdge N (fun c => (a c : ℂ))).PosSemidef := by
  unfold q1WeightedCellEdge
  apply Matrix.posSemidef_sum
  intro c hc
  have h := local_edge_psd.conjTranspose_mul_mul_same (q1CellEvaluation c)
  rw [eval_adjoint] at h
  apply h.smul
  change (0 : ℂ) ≤ (a c : ℂ)
  exact_mod_cast ha c

/-- Actual weighted consistent mass retains all of its positive cell modes. -/
theorem q1_weighted_cell_mass_posSemidef (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ha : ∀ c, 0 ≤ a c) :
    (q1WeightedCellMass N (fun c => (a c : ℂ))).PosSemidef := by
  unfold q1WeightedCellMass
  apply Matrix.posSemidef_sum
  intro c hc
  have h := local_mass_psd.conjTranspose_mul_mul_same (q1CellEvaluation c)
  rw [eval_adjoint] at h
  apply h.smul
  change (0 : ℂ) ≤ (a c : ℂ)
  exact_mod_cast ha c

private theorem mass_reference_gap (N : ℕ) [NeZero N] :
    (q1WeightedCellMass N (fun _ => 1) - (1/3 : ℂ) • 1).PosSemidef := by
  let d : Fin N → ℂ := fun k => (N : ℂ)*(q1PeriodicMassSymbol N k : ℂ)-1/3
  have hd : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro k
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hs : (N : ℂ)*(q1PeriodicMassSymbol N k : ℂ) = ((2+q1PeriodicCos N k)/3 : ℝ) := by
      unfold q1PeriodicMassSymbol
      push_cast
      field_simp [hn]
    dsimp [d]
    rw [hs]
    have hc := Real.neg_one_le_cos (q1PeriodicAngle N k)
    have hp : (0 : ℝ) ≤ (2+q1PeriodicCos N k)/3-1/3 := by
      change 0 ≤ (2+Real.cos (q1PeriodicAngle N k))/3-1/3
      linarith
    have hpC := Complex.zero_le_real.mpr hp
    push_cast at hpC ⊢
    exact hpC
  have he : Matrix.diagonal d =
      (N : ℂ) • Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) -
        (1/3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [d]
    · simp [d,h]
  have h := hd.mul_mul_conjTranspose_same (QFTMatrix N)
  rw [he] at h
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one] at h
  rw [(q1_grid_fourier_unitary N).2,←(q1_grid_fourier_diagonal N).2.2.1,
    ←q1_weighted_cell_mass_unit N] at h
  exact h

private theorem mass_difference (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ) :
    q1WeightedCellMass N (fun c => ((a c-ell : ℝ) : ℂ)) =
      q1WeightedCellMass N (fun c => (a c : ℂ)) -
        (ell : ℂ) • q1WeightedCellMass N (fun _ => 1) := by
  simp [q1WeightedCellMass,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,
    Finset.smul_sum]

/-- The full-space mass gap, without removing a constant-frequency column. -/
theorem q1_weighted_cell_mass_lower (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0 ≤ ell) (ha : ∀ c, ell ≤ a c) :
    (q1WeightedCellMass N (fun c => (a c : ℂ)) - ((ell : ℂ)/3) • 1).PosSemidef := by
  have hdiff := q1_weighted_cell_mass_posSemidef N (fun c => a c-ell)
    (fun c => sub_nonneg.mpr (ha c))
  have href := (mass_reference_gap N).smul (show (0 : ℂ) ≤ ell by exact_mod_cast hell)
  have h := hdiff.add href
  rw [mass_difference] at h
  have he :
      (q1WeightedCellMass N (fun c => (a c : ℂ)) -
        (ell : ℂ) • q1WeightedCellMass N (fun _ => 1)) +
        (ell : ℂ) • (q1WeightedCellMass N (fun _ => 1) - (1/3 : ℂ) • 1) =
      q1WeightedCellMass N (fun c => (a c : ℂ)) - ((ell : ℂ)/3) • 1 := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rwa [he] at h

/-- Positive physical material makes the original consistent mass invertible. -/
theorem q1_weighted_cell_mass_posDef (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0 < ell) (ha : ∀ c, ell ≤ a c) :
    (q1WeightedCellMass N (fun c => (a c : ℂ))).PosDef := by
  have hgap := q1_weighted_cell_mass_lower N a ell hell.le ha
  have hid : (((ell : ℂ)/3) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast (div_pos hell (by norm_num : (0 : ℝ) < 3)))
  have h := hid.add_posSemidef hgap
  convert h using 1
  abel

/-- The actual shifted pencil has the full-space numerical gap tau*ell/3.
This includes constant inputs and does not assert a zero-shift inverse. -/
theorem q1_weighted_cell_pencil_lower (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 ≤ ell) (htau : 0 ≤ tau) (ha : ∀ c, ell ≤ a c) :
    (q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ)) -
      ((tau : ℂ)*(ell : ℂ)/3) • 1).PosSemidef := by
  have he := q1_weighted_cell_edge_posSemidef N a (fun c => hell.trans (ha c))
  have hm := q1_weighted_cell_mass_lower N a ell hell ha
  have h := he.add (hm.smul (show (0 : ℂ) ≤ tau by exact_mod_cast htau))
  convert h using 1
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Every positive shifted original pencil is positive definite on its full
input space, including the Euclidean constant direction. -/
theorem q1_weighted_cell_pencil_posDef (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau) (ha : ∀ c, ell ≤ a c) :
    (q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ))).PosDef := by
  have he := q1_weighted_cell_edge_posSemidef N a (fun c => hell.le.trans (ha c))
  have hm := q1_weighted_cell_mass_posDef N a ell hell ha
  exact Matrix.PosDef.posSemidef_add he (hm.smul (by exact_mod_cast htau))

/-- The positive pencil's ordinary matrix inverse is a genuine inverse;
no singular-inverse convention is hidden in a changed mass coordinate. -/
theorem q1_weighted_cell_pencil_isUnit (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau) (ha : ∀ c, ell ≤ a c) :
    IsUnit (q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ))) :=
  (q1_weighted_cell_pencil_posDef N a ell tau hell htau ha).isUnit

/-- A real consumer of the nonsingularity certificate: both ordinary inverse
identities hold for the actual positive shifted cell-sum matrix. -/
theorem q1_weighted_cell_pencil_inverse (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau) (ha : ∀ c, ell ≤ a c) :
    let A := q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ))
    A*A⁻¹ = 1 ∧ A⁻¹*A = 1 := by
  let A := q1WeightedCellEdge N (fun c => (a c : ℂ)) +
    (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ))
  have hu : IsUnit A := q1_weighted_cell_pencil_isUnit N a ell tau hell htau ha
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  exact ⟨Matrix.mul_nonsing_inv A hd,Matrix.nonsing_inv_mul A hd⟩

end QuantumAlgorithmResearch.RitzQuantumAccess

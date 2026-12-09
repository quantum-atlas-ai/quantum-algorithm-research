import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LayeredCellFourier
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped BigOperators Kronecker
set_option autoImplicit false

private theorem expected_tensor :
    ∀ (nx ny : ℕ) [NeZero nx] [NeZero ny] (a : Fin nx → ℂ),
    q1LayeredCellOperator2D nx ny a =
      (nx : ℂ)^2 • (q1WeightedCellEdge nx a ⊗ₖ q1WeightedCellMass ny (fun _ => 1)) +
      (ny : ℂ)^2 • (q1WeightedCellMass nx a ⊗ₖ q1WeightedCellEdge ny (fun _ => 1)) :=
  q1_layered_cell_tensor

private theorem expected_original :
    ∀ (N : ℕ) [NeZero N],
    q1LayeredCellOperator2D N N (fun _ => 1) =
      (N : ℂ)^2 • q1PeriodicStiffness2D N := q1_layered_cell_unit_square

private theorem expected_unitary :
    ∀ (nx ny : ℕ) [NeZero ny],
    (q1LayeredTransverseFourier nx ny)ᴴ * q1LayeredTransverseFourier nx ny = 1 ∧
    q1LayeredTransverseFourier nx ny * (q1LayeredTransverseFourier nx ny)ᴴ = 1 :=
  q1_layered_transverse_unitary

private theorem expected_entries :
    ∀ (nx ny : ℕ) [NeZero nx] [NeZero ny] (a : Fin nx → ℂ)
    (i j : Fin nx) (k l : Fin ny),
    ((q1LayeredTransverseFourier nx ny)ᴴ*q1LayeredCellOperator2D nx ny a*
      q1LayeredTransverseFourier nx ny) (i,k) (j,l) =
      if k = l then
        (nx : ℂ)^2 * (((2+q1PeriodicCos ny k)/3 : ℝ) : ℂ) * q1WeightedCellEdge nx a i j +
        (ny : ℂ)^2 * ((2*(1-q1PeriodicCos ny k) : ℝ) : ℂ) * q1WeightedCellMass nx a i j
      else 0 := q1_layered_cell_fourier_entries

private theorem expected_zero :
    ∀ (nx ny : ℕ) [NeZero nx] [NeZero ny] (a : Fin nx → ℂ) (i j : Fin nx),
    ((q1LayeredTransverseFourier nx ny)ᴴ*q1LayeredCellOperator2D nx ny a*
      q1LayeredTransverseFourier nx ny) (i,0) (j,0) =
      (nx : ℂ)^2*q1WeightedCellEdge nx a i j := q1_layered_cell_fourier_zero

private theorem expected_certificates :
    ∀ (nx ny : ℕ) [NeZero nx] [NeZero ny] (k : Fin ny),
    (1/3 : ℝ) ≤ (2+q1PeriodicCos ny k)/3 ∧ (2+q1PeriodicCos ny k)/3 ≤ 1 ∧
    0 ≤ q1LayeredTransverseShift nx ny k ∧
    q1LayeredTransverseShift nx ny k ≤ 12*((ny : ℝ)/(nx : ℝ))^2 ∧
    (q1LayeredTransverseShift nx ny k = 0 ↔ k = 0) :=
  q1_layered_transverse_certificates

private theorem expected_pencil :
    ∀ (nx ny : ℕ) [NeZero nx] [NeZero ny] (a : Fin nx → ℂ)
    (i j : Fin nx) (k : Fin ny),
    ((q1LayeredTransverseFourier nx ny)ᴴ*q1LayeredCellOperator2D nx ny a*
      q1LayeredTransverseFourier nx ny) (i,k) (j,k) =
      (nx : ℂ)^2 * (((2+q1PeriodicCos ny k)/3 : ℝ) : ℂ) *
        (q1WeightedCellEdge nx a i j +
          (q1LayeredTransverseShift nx ny k : ℂ)*q1WeightedCellMass nx a i j) :=
  q1_layered_cell_fourier_pencil

private theorem expected_rectangular_galerkin :
    ∀ (N ny : ℕ) [NeZero N] [NeZero ny] (a : Fin N → ℂ),
    (q1LayeredRawXTransfer N ny)ᴴ *
      q1LayeredCellOperator2D (2*N) ny (fun t => a (q1CoarseFloor t)) *
      q1LayeredRawXTransfer N ny = (2 : ℂ) • q1LayeredCellOperator2D N ny a :=
  q1_layered_cell_x_galerkin

-- Direct original tensor-cell sums: coincident periodic endpoints are added.
example : q1LayeredCellOperator2D 1 1 (fun _ => 2) = 0 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i; fin_cases j; fin_cases k; fin_cases l
  norm_num [q1LayeredCellOperator2D,q1CellEvaluation,q1CellLocalMass,q1CellLocalEdge,
    Fintype.sum_prod_type,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,q1Next]

example : q1LayeredCellOperator2D 2 1 ![1,3] (0,0) (1,0) = (-16 : ℂ) := by
  norm_num [q1LayeredCellOperator2D,q1CellEvaluation,q1CellLocalMass,q1CellLocalEdge,
    Fintype.sum_prod_type,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,q1Next]

-- All off-fibre corners vanish on the same original assembled object.
example : ((q1LayeredTransverseFourier 3 2)ᴴ*
    q1LayeredCellOperator2D 3 2 ![1,3,2]*q1LayeredTransverseFourier 3 2) (0,0) (1,1) = 0 := by
  rw [q1_layered_cell_fourier_entries]
  norm_num

-- Weighted consistent mass is visible at Nyquist, even though the zero
-- transverse fibre has no transverse mass contribution.
example : ((q1LayeredTransverseFourier 3 2)ᴴ*
    q1LayeredCellOperator2D 3 2 ![1,3,2]*q1LayeredTransverseFourier 3 2) (0,1) (1,1) =
    (-1/3 : ℂ) := by
  have hc : q1PeriodicCos 2 (1 : Fin 2) = -1 := by
    simp only [q1PeriodicCos,q1PeriodicAngle,Fin.val_one,Nat.cast_one,Nat.cast_ofNat,mul_one]
    rw [show (2 : ℝ)*Real.pi/2 = Real.pi by ring,Real.cos_pi]
  rw [q1_layered_cell_fourier_entries]
  norm_num only [hc,ite_true]
  have he := q1_weighted_cell_edge_apply (![1,3,2] : Fin 3 → ℂ) (Pi.single 1 1) 0
  have hm := q1_weighted_cell_mass_apply (![1,3,2] : Fin 3 → ℂ) (Pi.single 1 1) 0
  norm_num [q1Prev,q1Next,Pi.single_apply,Fin.ext_iff] at he hm
  rw [he,hm]
  norm_num

-- Longitudinal reference scale on an arbitrary rectangle: tau can exceed
-- the older bounded-shift factory's guard. The aspect ratio must be retained.
example : q1LayeredTransverseShift 2 4 (2 : Fin 4) = 48 := by
  have hc : q1PeriodicCos 4 (2 : Fin 4) = -1 := by
    change Real.cos (2*Real.pi*2/4) = -1
    rw [show (2 : ℝ)*Real.pi*2/4 = Real.pi by ring,Real.cos_pi]
  norm_num [q1LayeredTransverseShift,hc]

example (nx ny : ℕ) [NeZero nx] [NeZero ny] : q1LayeredTransverseShift nx ny 0 = 0 :=
  (q1_layered_transverse_certificates nx ny 0).2.2.2.2.mpr rfl

#print axioms q1_layered_cell_x_galerkin
#print axioms q1_layered_cell_tensor
#print axioms q1_layered_cell_unit_square
#print axioms q1_layered_transverse_unitary
#print axioms q1_layered_cell_fourier_entries
#print axioms q1_layered_cell_fourier_zero
#print axioms q1_layered_transverse_certificates
#print axioms q1_layered_cell_fourier_pencil
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

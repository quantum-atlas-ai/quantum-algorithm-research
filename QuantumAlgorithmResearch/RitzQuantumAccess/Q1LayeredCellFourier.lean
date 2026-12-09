import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellTransfer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTensorData
import Mathlib.LinearAlgebra.Matrix.Kronecker
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Original layered rectangular Q1 cell assembly and transverse Fourier transport

Each physical rectangular cell contributes the tensor product of its integrated
endpoint Grams, divided by its actual volume. The material depends on the first
axis. The tensor pencil and all transverse fibres are derived from that sum;
neither is an assumed matrix oracle. These are mathematical identities, not a
compiled Fourier or inverse-access algorithm.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped BigOperators Kronecker

/-- The actual reduced rectangular cell sum: derivative scales are nx² and ny².
Material is constant on each first-axis cell, and repeated endpoints scatter-add. -/
noncomputable def q1LayeredCellOperator2D (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (a : Fin nx → ℂ) : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℂ :=
  ∑ c : Fin nx × Fin ny, a c.1 • (
    (nx : ℂ)^2 • (((q1CellEvaluation c.1)ᵀ*q1CellLocalEdge*q1CellEvaluation c.1) ⊗ₖ
      ((q1CellEvaluation c.2)ᵀ*q1CellLocalMass*q1CellEvaluation c.2)) +
    (ny : ℂ)^2 • (((q1CellEvaluation c.1)ᵀ*q1CellLocalMass*q1CellEvaluation c.1) ⊗ₖ
      ((q1CellEvaluation c.2)ᵀ*q1CellLocalEdge*q1CellEvaluation c.2)))

/-- Independent cell integration gives the weighted consistent-mass tensor pencil. -/
theorem q1_layered_cell_tensor (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (a : Fin nx → ℂ) :
    q1LayeredCellOperator2D nx ny a =
      (nx : ℂ)^2 • (q1WeightedCellEdge nx a ⊗ₖ q1WeightedCellMass ny (fun _ => 1)) +
      (ny : ℂ)^2 • (q1WeightedCellMass nx a ⊗ₖ q1WeightedCellEdge ny (fun _ => 1)) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [q1LayeredCellOperator2D,q1WeightedCellMass,q1WeightedCellEdge,
    Fintype.sum_prod_type,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.kronecker_apply,one_mul]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- The unit-material square grid is the original assembled 2D stiffness in
reduced coordinates, rather than a newly defined Fourier target. -/
theorem q1_layered_cell_unit_square (N : ℕ) [NeZero N] :
    q1LayeredCellOperator2D N N (fun _ => 1) =
      (N : ℂ)^2 • q1PeriodicStiffness2D N := by
  rw [q1_layered_cell_tensor,q1_weighted_cell_mass_unit]
  ext ⟨i,k⟩ ⟨j,l⟩
  have hi := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i j)
    (q1_weighted_cell_edge_unit N)
  have hk := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A k l)
    (q1_weighted_cell_edge_unit N)
  simp only [Matrix.smul_apply,smul_eq_mul] at hi hk
  simp only [q1PeriodicStiffness2D,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kronecker_apply]
  rw [←hi,←hk]
  ring

/-- Actual positive transverse Fourier transform on the full original nodal space. -/
noncomputable def q1LayeredTransverseFourier (nx ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℂ :=
  (1 : Matrix (Fin nx) (Fin nx) ℂ) ⊗ₖ QFTMatrix ny

private theorem unit_edge_inverse_scale (N : ℕ) [NeZero N] :
    q1WeightedCellEdge N (fun _ => 1) = (N : ℂ)⁻¹ • q1GridStiffness N := by
  ext i j
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i j)
    (q1_weighted_cell_edge_unit N)
  simp only [Matrix.smul_apply,smul_eq_mul] at h ⊢
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [←h]
  field_simp [hn]

private theorem transverse_congruence {nx ny : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℂ) (B : Matrix (Fin ny) (Fin ny) ℂ) :
    (q1LayeredTransverseFourier nx ny)ᴴ * (A ⊗ₖ B) *
      q1LayeredTransverseFourier nx ny = A ⊗ₖ ((QFTMatrix ny)ᴴ*B*QFTMatrix ny) := by
  simp only [q1LayeredTransverseFourier,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Both inverse identities for the actual full transverse frame. -/
theorem q1_layered_transverse_unitary (nx ny : ℕ) [NeZero ny] :
    (q1LayeredTransverseFourier nx ny)ᴴ * q1LayeredTransverseFourier nx ny = 1 ∧
    q1LayeredTransverseFourier nx ny * (q1LayeredTransverseFourier nx ny)ᴴ = 1 := by
  have hu := q1_grid_fourier_unitary ny
  constructor <;>
    simp [q1LayeredTransverseFourier,Matrix.conjTranspose_kronecker,
      ←Matrix.mul_kronecker_mul,hu.1,hu.2]

private theorem unit_mass_fourier (N : ℕ) [NeZero N] :
    (QFTMatrix N)ᴴ*q1WeightedCellMass N (fun _ => 1)*QFTMatrix N =
      (N : ℂ) • Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) := by
  rw [q1_weighted_cell_mass_unit]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  rw [(q1_grid_fourier_diagonal N).1]

private theorem unit_edge_fourier (N : ℕ) [NeZero N] :
    (QFTMatrix N)ᴴ*q1WeightedCellEdge N (fun _ => 1)*QFTMatrix N =
      (N : ℂ)⁻¹ • Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) := by
  rw [unit_edge_inverse_scale]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  rw [(q1_grid_fourier_diagonal N).2.1]

private theorem mass_symbol_scale (N : ℕ) [NeZero N] (k : Fin N) :
    (N : ℂ)*(q1PeriodicMassSymbol N k : ℂ) = ((2+q1PeriodicCos N k)/3 : ℝ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold q1PeriodicMassSymbol
  push_cast
  field_simp [hn]

private theorem edge_symbol_scale (N : ℕ) [NeZero N] (k : Fin N) :
    (N : ℂ)⁻¹*(q1PeriodicStiffnessSymbol N k : ℂ) = (2*(1-q1PeriodicCos N k) : ℝ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold q1PeriodicStiffnessSymbol
  push_cast
  field_simp [hn]

/-- Every transverse frequency block of the original assembled rectangle,
including all off-fibre zeros and the unchanged weighted consistent mass. -/
theorem q1_layered_cell_fourier_entries (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (a : Fin nx → ℂ) (i j : Fin nx) (k l : Fin ny) :
    ((q1LayeredTransverseFourier nx ny)ᴴ * q1LayeredCellOperator2D nx ny a *
      q1LayeredTransverseFourier nx ny) (i,k) (j,l) =
      if k = l then
        (nx : ℂ)^2 * (((2+q1PeriodicCos ny k)/3 : ℝ) : ℂ) * q1WeightedCellEdge nx a i j +
        (ny : ℂ)^2 * ((2*(1-q1PeriodicCos ny k) : ℝ) : ℂ) * q1WeightedCellMass nx a i j
      else 0 := by
  rw [q1_layered_cell_tensor]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    transverse_congruence,unit_mass_fourier,unit_edge_fourier,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,
    Matrix.diagonal_apply]
  by_cases h : k = l
  · subst l
    simp only [ite_true]
    have hm := mass_symbol_scale ny k
    have he := edge_symbol_scale ny k
    calc
      _ = (nx : ℂ)^2 * ((ny : ℂ)*(q1PeriodicMassSymbol ny k : ℂ)) *
            q1WeightedCellEdge nx a i j +
          (ny : ℂ)^2 * ((ny : ℂ)⁻¹*(q1PeriodicStiffnessSymbol ny k : ℂ)) *
            q1WeightedCellMass nx a i j := by ring
      _ = _ := by rw [hm,he]
  · simp [h]

/-- The literal zero transverse fibre is the original longitudinal stiffness;
it is not obtained by a weighted-mass pseudoinverse congruence. -/
theorem q1_layered_cell_fourier_zero (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (a : Fin nx → ℂ) (i j : Fin nx) :
    ((q1LayeredTransverseFourier nx ny)ᴴ*q1LayeredCellOperator2D nx ny a*
      q1LayeredTransverseFourier nx ny) (i,0) (j,0) =
      (nx : ℂ)^2 * q1WeightedCellEdge nx a i j := by
  rw [q1_layered_cell_fourier_entries]
  norm_num [q1PeriodicCos,q1PeriodicAngle]

/-- Actual transverse shift when the longitudinal spacing is the reference.
On unrestricted rectangles it includes the numerical aspect ratio. -/
noncomputable def q1LayeredTransverseShift (nx ny : ℕ) (k : Fin ny) : ℝ :=
  ((ny : ℝ)/(nx : ℝ))^2 * (6*(1-q1PeriodicCos ny k)/(2+q1PeriodicCos ny k))

/-- Literal frequency and denominator certificates, with the actual rectangular
aspect ratio retained. A zero shift is exactly the original zero label. -/
theorem q1_layered_transverse_certificates (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (k : Fin ny) :
    (1/3 : ℝ) ≤ (2+q1PeriodicCos ny k)/3 ∧
    (2+q1PeriodicCos ny k)/3 ≤ 1 ∧
    0 ≤ q1LayeredTransverseShift nx ny k ∧
    q1LayeredTransverseShift nx ny k ≤ 12*((ny : ℝ)/(nx : ℝ))^2 ∧
    (q1LayeredTransverseShift nx ny k = 0 ↔ k = 0) := by
  have hlo : -1 ≤ q1PeriodicCos ny k := Real.neg_one_le_cos _
  have hhi : q1PeriodicCos ny k ≤ 1 := Real.cos_le_one _
  have hd : 0 < 2+q1PeriodicCos ny k := by linarith
  have ht : 0 ≤ 6*(1-q1PeriodicCos ny k)/(2+q1PeriodicCos ny k) :=
    div_nonneg (by nlinarith) hd.le
  have ht12 : 6*(1-q1PeriodicCos ny k)/(2+q1PeriodicCos ny k) ≤ 12 := by
    apply (div_le_iff₀ hd).2
    linarith
  refine ⟨by linarith,by linarith,mul_nonneg (sq_nonneg _) ht,?_,?_⟩
  · unfold q1LayeredTransverseShift
    nlinarith [mul_le_mul_of_nonneg_left ht12 (sq_nonneg ((ny : ℝ)/(nx : ℝ)))]
  · constructor
    · intro hz
      by_contra hk
      have hc : q1PeriodicCos ny k < 1 := by
        rw [q1_alias_cos_coarse]
        nlinarith [q1_alias_cos_sq_lt_one ny k hk]
      have hx : (0 : ℝ) < nx := by exact_mod_cast NeZero.pos nx
      have hy : (0 : ℝ) < ny := by exact_mod_cast NeZero.pos ny
      have hp : 0 < q1LayeredTransverseShift nx ny k := by
        unfold q1LayeredTransverseShift
        exact mul_pos (sq_pos_of_pos (div_pos hy hx)) (div_pos (by nlinarith) hd)
      linarith
    · intro hk
      subst k
      norm_num [q1LayeredTransverseShift,q1PeriodicCos,q1PeriodicAngle]

/-- The original factored pencil uses the longitudinal squared inverse spacing,
the actual transverse consistent mass and the computed aspect-ratio shift. -/
theorem q1_layered_cell_fourier_pencil (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (a : Fin nx → ℂ) (i j : Fin nx) (k : Fin ny) :
    ((q1LayeredTransverseFourier nx ny)ᴴ*q1LayeredCellOperator2D nx ny a*
      q1LayeredTransverseFourier nx ny) (i,k) (j,k) =
      (nx : ℂ)^2 * (((2+q1PeriodicCos ny k)/3 : ℝ) : ℂ) *
        (q1WeightedCellEdge nx a i j +
          (q1LayeredTransverseShift nx ny k : ℂ)*q1WeightedCellMass nx a i j) := by
  rw [q1_layered_cell_fourier_entries]
  simp only [ite_true]
  have hx : (nx : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne nx
  have hdreal : (0 : ℝ) < 2+q1PeriodicCos ny k := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle ny k)
    change 0 < 2+Real.cos (q1PeriodicAngle ny k)
    linarith
  have hd : (2 : ℂ)+(q1PeriodicCos ny k : ℂ) ≠ 0 := by
    exact_mod_cast hdreal.ne'
  unfold q1LayeredTransverseShift
  push_cast
  field_simp [hx,hd]
  ring

/-- Original geometric interpolation in the material axis only, with all
transverse nodal coordinates retained. This is the raw map, before 1/sqrt(2). -/
noncomputable def q1LayeredRawXTransfer (N ny : ℕ) :
    Matrix (Fin (2*N) × Fin ny) (Fin N × Fin ny) ℂ :=
  q1GridInterpolation N ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℂ)

/-- Same-material rectangular Galerkin, including the changed reduced volume.
Dividing this raw Gram by two gives the actual reduced coarse operator. -/
theorem q1_layered_cell_x_galerkin (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) :
    (q1LayeredRawXTransfer N ny)ᴴ *
      q1LayeredCellOperator2D (2*N) ny (fun t => a (q1CoarseFloor t)) *
      q1LayeredRawXTransfer N ny = (2 : ℂ) • q1LayeredCellOperator2D N ny a := by
  simp only [q1LayeredRawXTransfer,q1_layered_cell_tensor,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    ←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    q1_weighted_cell_mass_galerkin,q1_weighted_cell_edge_galerkin,
    Matrix.smul_kronecker,smul_add,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  push_cast
  ring

end QuantumAlgorithmResearch.RitzQuantumAccess

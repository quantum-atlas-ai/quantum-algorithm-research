import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellFactor
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFourier
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! original-model consumer: physical three-row cell factors stacked
on their actual cell index, followed by the ORIGINAL positive Fourier input.
No circuit or column approximation claim is made by these exact matrices. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurFourierFactor
open Matrix
open ShiftedSchurCellFactor
open scoped BigOperators
set_option autoImplicit false

noncomputable def stacked (N : ℕ) [NeZero N] (s0 s1 : ℝ) :
    Matrix (Fin N × Fin 3) (Fin N) ℂ := fun cr i => factor s0 s1 cr.1 cr.2 i

def material (N : ℕ) (a : Fin N → ℂ) : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℂ :=
  Matrix.diagonal (fun cr => a cr.1)

theorem stacked_gram (N : ℕ) [NeZero N] (a : Fin N → ℂ) (s0 s1 : ℝ)
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) :
    (stacked N s0 s1)ᴴ * material N a * stacked N s0 s1 =
      (s0:ℂ) • q1CoarseEndpointDiagonal N a + (s1:ℂ) • q1WeightedCellEdge N a := by
  rw [← weighted_gram N a s0 s1 h0 h1]
  have hm (cr : Fin N × Fin 3) (j : Fin N) :
      (material N a*stacked N s0 s1) cr j=a cr.1*stacked N s0 s1 cr j :=
    Matrix.diagonal_mul _ _ _ _
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [hm,Matrix.mul_apply,Matrix.conjTranspose_apply,stacked,Fintype.sum_prod_type,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem endpoint_unit (N : ℕ) [NeZero N] :
    q1CoarseEndpointDiagonal N (fun _ => (1:ℂ)) = (2:ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  by_cases h : i=j <;> norm_num [q1CoarseEndpointDiagonal,h]

theorem edge_fourier (N : ℕ) [NeZero N] :
    q1WeightedCellEdge N (fun _ => 1)*QFTMatrix N =
      QFTMatrix N * Matrix.diagonal (fun k => ((2*(1-q1PeriodicCos N k):ℝ):ℂ)) := by
  ext i k
  rw [Matrix.mul_diagonal]
  change (q1WeightedCellEdge N (fun _ => 1)*ᵥ(fun j => QFTMatrix N j k)) i = _
  rw [q1_weighted_cell_edge_apply]
  have h := q1_qft_neighbor_sum N i k
  push_cast
  linear_combination -h

noncomputable def symbol (N : ℕ) (s0 s1 : ℝ) (k : Fin N) : ℝ :=
  2*s0+s1*2*(1-q1PeriodicCos N k)

noncomputable def raw (N : ℕ) [NeZero N] (s0 s1 : ℝ) :
    Matrix (Fin N × Fin 3) (Fin N) ℂ := stacked N s0 s1 * QFTMatrix N

theorem raw_gram (N : ℕ) [NeZero N] (s0 s1 : ℝ) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) :
    (raw N s0 s1)ᴴ * raw N s0 s1 = Matrix.diagonal (fun k => (symbol N s0 s1 k:ℂ)) := by
  have hstack : (stacked N s0 s1)ᴴ*stacked N s0 s1 =
      (s0:ℂ) • q1CoarseEndpointDiagonal N (fun _ => 1) +
        (s1:ℂ) • q1WeightedCellEdge N (fun _ => 1) := by
    simpa [material] using stacked_gram N (fun _ => 1) s0 s1 h0 h1
  have he : ((s0:ℂ) • q1CoarseEndpointDiagonal N (fun _ => 1) +
      (s1:ℂ) • q1WeightedCellEdge N (fun _ => 1))*QFTMatrix N =
      QFTMatrix N*Matrix.diagonal (fun k => (symbol N s0 s1 k:ℂ)) := by
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,endpoint_unit,Matrix.smul_mul,
      Matrix.one_mul,edge_fourier]
    ext i k
    simp only [Matrix.mul_diagonal,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,symbol]
    push_cast
    ring
  calc
    (raw N s0 s1)ᴴ*raw N s0 s1 =
        (QFTMatrix N)ᴴ*((stacked N s0 s1)ᴴ*stacked N s0 s1)*QFTMatrix N := by
      simp [raw,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (QFTMatrix N)ᴴ*(QFTMatrix N*Matrix.diagonal (fun k => (symbol N s0 s1 k:ℂ))) := by
      rw [hstack,Matrix.mul_assoc,he]
    _ = _ := by rw [← Matrix.mul_assoc,(q1_grid_fourier_unitary N).1,Matrix.one_mul]

theorem symbol_pos (N : ℕ) (s0 s1 : ℝ) (h0 : 0 < s0) (h1 : 0 ≤ s1) (k : Fin N) :
    0 < symbol N s0 s1 k := by
  have hc : 0 ≤ 1-q1PeriodicCos N k := sub_nonneg.mpr (Real.cos_le_one _)
  unfold symbol
  positivity

noncomputable def normalizer (N : ℕ) (s0 s1 : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k => (Real.sqrt (symbol N s0 s1 k):ℂ)⁻¹)

noncomputable def normalized (N : ℕ) [NeZero N] (s0 s1 : ℝ) :
    Matrix (Fin N × Fin 3) (Fin N) ℂ := raw N s0 s1 * normalizer N s0 s1

theorem normalized_gram (N : ℕ) [NeZero N] (a : Fin N → ℂ) (s0 s1 : ℝ)
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) :
    (normalized N s0 s1)ᴴ * material N a * normalized N s0 s1 =
      (normalizer N s0 s1)ᴴ * (QFTMatrix N)ᴴ *
        ((s0:ℂ) • q1CoarseEndpointDiagonal N a + (s1:ℂ) • q1WeightedCellEdge N a) *
          QFTMatrix N * normalizer N s0 s1 := by
  simp only [normalized,raw,Matrix.conjTranspose_mul]
  rw [← stacked_gram N a s0 s1 h0 h1]
  simp only [Matrix.mul_assoc]

/-- Full-space isometry, including k0. A positive endpoint channel suffices;
the difference row may vanish. This does not remove any constant input. -/
theorem normalized_isometry (N : ℕ) [NeZero N] (s0 s1 : ℝ)
    (h0 : 0 < s0) (h1 : 0 ≤ s1) :
    (normalized N s0 s1)ᴴ*normalized N s0 s1=1 := by
  have hr := raw_gram N s0 s1 h0.le h1
  have hh : (normalizer N s0 s1)ᴴ=normalizer N s0 s1 := by
    ext i j
    by_cases h : i=j
    · subst j; simp [normalizer]
    · simp [normalizer,Matrix.conjTranspose_apply,h,Ne.symm h]
  calc
    (normalized N s0 s1)ᴴ*normalized N s0 s1 =
        (normalizer N s0 s1)ᴴ*((raw N s0 s1)ᴴ*raw N s0 s1)*normalizer N s0 s1 := by
      simp [normalized,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (normalizer N s0 s1)ᴴ *
        Matrix.diagonal (fun k => (symbol N s0 s1 k:ℂ))*normalizer N s0 s1 := by rw [hr]
    _ = 1 := by
      rw [hh]
      simp only [normalizer,Matrix.diagonal_mul_diagonal']
      ext i j
      by_cases hij : i=j
      · subst j
        have hp := symbol_pos N s0 s1 h0 h1 i
        have hroot : (Real.sqrt (symbol N s0 s1 i):ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
        have hsq : (Real.sqrt (symbol N s0 s1 i):ℂ)^2=(symbol N s0 s1 i:ℂ) := by
          exact_mod_cast Real.sq_sqrt hp.le
        simp only [Matrix.diagonal_apply,if_true,Matrix.one_apply_eq]
        rw [← hsq]
        field_simp [hroot]
      · simp [hij]

/-- The original Schur matrix, rather than a supplied energy oracle, in
the exact normalized Fourier energy coordinate. -/
theorem original_schur_normalized_gram (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (ha : ∀ c, a c ≠ 0) (tau : ℝ) (htau : 0 < tau) :
    let s0 := tau*(1+tau/12)/(1+tau/3)
    let s1 := (1-tau/6)^2/(2*(1+tau/3))
    (normalized N s0 s1)ᴴ*material N a*normalized N s0 s1 =
      (normalizer N s0 s1)ᴴ*(QFTMatrix N)ᴴ*q1PairedCellSchur N a (tau:ℂ)*
        QFTMatrix N*normalizer N s0 s1 := by
  dsimp only
  have hd : (1:ℂ)+(tau:ℂ)/3 ≠ 0 := by
    exact_mod_cast (show (0:ℝ)<1+tau/3 by positivity).ne'
  rw [q1_paired_cell_schur_formula N a (tau:ℂ) ha hd,
    normalized_gram N a _ _ (by positivity) (by positivity)]
  push_cast
  rfl

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurFourierFactor

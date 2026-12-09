import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellZeroGreen
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Independent consumers of the actual constant-regularized weighted edge.
These do not assert the paired Ritz identity or a quantum projection word. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.WeightedZeroGreen
open Matrix
open WeightedCellZeroGreen
open scoped Classical BigOperators ComplexOrder
set_option autoImplicit false

private theorem complete_regularized_posDef :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
      (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c),
    (q1WeightedCellEdge N (fun c => (a c : ℂ)) + constantProjector N).PosDef :=
  regularized_posDef

private theorem complete_regularized_inverse :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
      (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c),
    (edge N a+constantProjector N)*(edge N a+constantProjector N)⁻¹=
      (1 : Matrix (Fin N) (Fin N) ℂ) ∧
    (edge N a+constantProjector N)⁻¹*(edge N a+constantProjector N)=
      (1 : Matrix (Fin N) (Fin N) ℂ) :=
  regularized_inverse

/-- The inverse and projector are actual expressions, never supplied as fields. -/
private theorem complete_literal_identities :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
      (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c),
    let A := q1WeightedCellEdge N (fun c => (a c : ℂ))
    let J : Matrix (Fin N) (Fin N) ℂ := fun _ _ => 1/(N : ℂ)
    let G := (A+J)⁻¹-J
    A*G=1-J ∧ G*A=1-J ∧ G*J=0 ∧ J*G=0 :=
  identities

private theorem complete_moore_penrose :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
      (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c),
    edge N a*green N a*edge N a=edge N a ∧
    green N a*edge N a*green N a=green N a ∧
    (edge N a*green N a).IsHermitian ∧ (green N a*edge N a).IsHermitian :=
  moore_penrose_identities

private theorem complete_hermitian :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
      (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c),
    (green N a).IsHermitian :=
  green_hermitian

private theorem complete_kernel :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
      (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c) (v : Fin N → ℂ),
    q1WeightedCellEdge N (fun c => (a c : ℂ)) *ᵥ v=0 ↔
      ∃ c : ℂ, v=(fun _ => c) :=
  edge_kernel

example (N : ℕ) [NeZero N] :
    QFTMatrix N * Matrix.diagonal (fun k : Fin N => if k=0 then (1:ℂ) else 0) *
      (QFTMatrix N)ᴴ=constantProjector N :=
  constantProjector_fourier N

example (N : ℕ) [NeZero N] : constantProjector N*constantProjector N=constantProjector N :=
  constantProjector_idempotent N

private theorem one_edge_zero (a : Fin 1 → ℝ) : edge 1 a=(0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [edge,q1WeightedCellEdge,q1CellEvaluation,q1CellLocalEdge,
    Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,q1Next]

private theorem one_projector : constantProjector 1=(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [constantProjector]

/-- At N=1 the actual edge is singular, its regularization is 1, and its Green is 0. -/
example (a : Fin 1 → ℝ) :
    edge 1 a=0 ∧ constantProjector 1=1 ∧ meanZeroProjector 1=0 ∧ green 1 a=0 := by
  simp [one_edge_zero,one_projector,meanZeroProjector,green]

example :
    ¬ IsUnit (edge 1 (fun _ => (7/3:ℝ))) ∧
    (edge 1 (fun _ => (7/3:ℝ))+constantProjector 1).PosDef ∧
    green 1 (fun _ => (7/3:ℝ))=0 := by
  refine ⟨?_,regularized_posDef 1 (fun _ => (7/3:ℝ)) 1
    (by norm_num) (by intro c; norm_num),?_⟩
  · rw [one_edge_zero]
    exact not_isUnit_zero
  · simp [green,one_edge_zero,one_projector]

private def a2 : Fin 2 → ℝ := ![2,5]
private def a3 : Fin 3 → ℝ := ![1,3,2]
private theorem a2_lower : ∀ c, (2:ℝ) ≤ a2 c := by
  intro c
  fin_cases c <;> norm_num [a2]
private theorem a3_lower : ∀ c, (1:ℝ) ≤ a3 c := by
  intro c
  fin_cases c <;> norm_num [a3]

example : (edge 2 a2+constantProjector 2).PosDef :=
  regularized_posDef 2 a2 2 (by norm_num) a2_lower

example :
    edge 2 a2*green 2 a2=meanZeroProjector 2 ∧
    green 2 a2*edge 2 a2=meanZeroProjector 2 ∧
    green 2 a2*constantProjector 2=0 ∧ constantProjector 2*green 2 a2=0 :=
  identities 2 a2 2 (by norm_num) a2_lower

example :
    edge 2 a2*green 2 a2*edge 2 a2=edge 2 a2 ∧
    green 2 a2*edge 2 a2*green 2 a2=green 2 a2 ∧
    (edge 2 a2*green 2 a2).IsHermitian ∧ (green 2 a2*edge 2 a2).IsHermitian :=
  moore_penrose_identities 2 a2 2 (by norm_num) a2_lower

/-- Positivity of nonuniform cells does not make the constant mode invertible. -/
example (v : Fin 2 → ℂ) : edge 2 a2 *ᵥ v=0 ↔ ∃ c : ℂ, v=(fun _ => c) :=
  edge_kernel 2 a2 2 (by norm_num) a2_lower v

example : edge 2 a2 *ᵥ (![1,-1] : Fin 2 → ℂ)≠0 := by
  intro h
  obtain ⟨c,hc⟩ := (edge_kernel 2 a2 2 (by norm_num) a2_lower _).mp h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have hf : (1:ℂ)=(-1:ℂ) := h0.trans h1.symm
  norm_num at hf

example : (edge 3 a3+constantProjector 3).PosDef :=
  regularized_posDef 3 a3 1 (by norm_num) a3_lower

example :
    (edge 3 a3+constantProjector 3)*(edge 3 a3+constantProjector 3)⁻¹=
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    (edge 3 a3+constantProjector 3)⁻¹*(edge 3 a3+constantProjector 3)=
      (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  regularized_inverse 3 a3 1 (by norm_num) a3_lower

example :
    edge 3 a3*green 3 a3*edge 3 a3=edge 3 a3 ∧
    green 3 a3*edge 3 a3*green 3 a3=green 3 a3 ∧
    (edge 3 a3*green 3 a3).IsHermitian ∧ (green 3 a3*edge 3 a3).IsHermitian :=
  moore_penrose_identities 3 a3 1 (by norm_num) a3_lower

example (v : Fin 3 → ℂ) : edge 3 a3 *ᵥ v=0 ↔ ∃ c : ℂ, v=(fun _ => c) :=
  edge_kernel 3 a3 1 (by norm_num) a3_lower v

/-- The mean-zero Green kills the actual constant load; no inverse oracle is used. -/
example : green 3 a3 *ᵥ (fun _ : Fin 3 => (1:ℂ))=0 := by
  have hj : constantProjector 3 *ᵥ (fun _ : Fin 3 => (1:ℂ))=(fun _ => (1:ℂ)) := by
    rw [constantProjector_apply]
    norm_num
  have hg := (identities 3 a3 1 (by norm_num) a3_lower).2.2.1
  rw [←hj,Matrix.mulVec_mulVec,hg,Matrix.zero_mulVec]

#print axioms regularized_posDef
#print axioms regularized_inverse
#print axioms identities
#print axioms moore_penrose_identities
#print axioms green_hermitian
#print axioms edge_kernel
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.WeightedZeroGreen

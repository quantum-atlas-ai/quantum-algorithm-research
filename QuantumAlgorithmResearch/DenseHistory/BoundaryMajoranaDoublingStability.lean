import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicRoundNorm
set_option backward.isDefEq.respectTransparency false
/-!
One-step stability of the actual materialized signed dyadic doubling kernel.
Every matrix norm is the real L2 operator norm. Every vector norm below is
the norm of WithLp.toLp 2, never the default bare-function Pi norm.

The reference E/a, their unit bounds, and a common OLD error delta in [0,1]
are legitimate intermediate stability hypotheses. This file does not claim
that a real original-input ODE producer already satisfies them. The NEW
state is the actual Kernel.double, and its rounding errors are supplied by
the proved RoundNorm consumers, never a caller residual or success law.
Both NEW outputs depend on the same OLD matrix/vector. Dimension zero and
precision zero are included. There is no global bootstrap, exp/ODE adapter,
automatic schedule or CPU claim.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDoublingStability

open Matrix
open BoundaryMajoranaDyadicKernel BoundaryMajoranaDyadicRoundNorm
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d : ℕ}

noncomputable def vectorNorm (u : Fin d → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖

theorem vectorNorm_nonneg (u : Fin d → ℝ) : 0 ≤ vectorNorm u := norm_nonneg _

theorem vectorNorm_add_le (u v : Fin d → ℝ) :
    vectorNorm (u+v) ≤ vectorNorm u+vectorNorm v :=
  norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

theorem vectorNorm_sub_triangle (u v w : Fin d → ℝ) :
    vectorNorm (u-w) ≤ vectorNorm (u-v)+vectorNorm (v-w) :=
  norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem vectorNorm_smul (c : ℝ) (u : Fin d → ℝ) :
    vectorNorm (c • u)=|c| * vectorNorm u := by
  simpa only [vectorNorm,WithLp.toLp_smul,Real.norm_eq_abs] using
    norm_smul c (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))

/-- Actual real-matrix/Euclidean-vector operator action. -/
theorem vectorNorm_mulVec (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    vectorNorm (M*ᵥu) ≤ ‖M‖*vectorNorm u :=
  Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))

noncomputable def rho (d p : ℕ) : ℝ := ((d : ℝ)+1)/(2 : ℝ)^p

theorem rho_nonneg (d p : ℕ) : 0 ≤ rho d p := by unfold rho; positivity

theorem matrix_norm_le_two (M E : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (hE : ‖E‖ ≤ 1) (hM : ‖M-E‖ ≤ δ) (hδ1 : δ ≤ 1) : ‖M‖ ≤ 2 := by
  calc
    ‖M‖ = ‖(M-E)+E‖ := by congr 1; abel
    _ ≤ ‖M-E‖+‖E‖ := norm_add_le _ _
    _ ≤ δ+1 := add_le_add hM hE
    _ ≤ 2 := by linarith

/-- Matrix-square perturbation before actual rounding. -/
theorem matrix_square_error (M E : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (hE : ‖E‖ ≤ 1) (hM : ‖M-E‖ ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖M*M-E*E‖ ≤ 3*δ := by
  have hm := matrix_norm_le_two M E δ hE hM hδ1
  have heq : M*M-E*E=(M-E)*M+E*(M-E) := by noncomm_ring
  calc
    _ = ‖(M-E)*M+E*(M-E)‖ := congrArg norm heq
    _ ≤ ‖(M-E)*M‖+‖E*(M-E)‖ := norm_add_le _ _
    _ ≤ ‖M-E‖*‖M‖+‖E‖*‖M-E‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ δ*2+1*δ := add_le_add
      (mul_le_mul hM hm (norm_nonneg M) hδ0)
      (mul_le_mul hE hM (norm_nonneg _) (by norm_num))
    _ = 3*δ := by ring

/-- Bilinear matrix/vector perturbation in the complete Euclidean norm. -/
theorem matrix_vector_error (M E : Matrix (Fin d) (Fin d) ℝ)
    (v a : Fin d → ℝ) (δ : ℝ) (hE : ‖E‖ ≤ 1) (ha : vectorNorm a ≤ 1)
    (hM : ‖M-E‖ ≤ δ) (hv : vectorNorm (v-a) ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    vectorNorm (M*ᵥv-E*ᵥa) ≤ 3*δ := by
  have hm := matrix_norm_le_two M E δ hE hM hδ1
  have heq : M*ᵥv-E*ᵥa=M*ᵥ(v-a)+(M-E)*ᵥa := by
    rw [Matrix.mulVec_sub,Matrix.sub_mulVec]
    abel
  calc
    _ = vectorNorm (M*ᵥ(v-a)+(M-E)*ᵥa) := congrArg vectorNorm heq
    _ ≤ vectorNorm (M*ᵥ(v-a))+vectorNorm ((M-E)*ᵥa) := vectorNorm_add_le _ _
    _ ≤ ‖M‖*vectorNorm (v-a)+‖M-E‖*vectorNorm a :=
      add_le_add (vectorNorm_mulVec _ _) (vectorNorm_mulVec _ _)
    _ ≤ 2*δ+δ*1 := add_le_add
      (mul_le_mul hm hv (vectorNorm_nonneg _) (by norm_num))
      (mul_le_mul hM ha (vectorNorm_nonneg _) hδ0)
    _ = 3*δ := by ring

/-- The normalized OLD average has Lipschitz error 2 delta in this unit ball. -/
theorem average_error (M E : Matrix (Fin d) (Fin d) ℝ)
    (v a : Fin d → ℝ) (δ : ℝ) (hE : ‖E‖ ≤ 1) (ha : vectorNorm a ≤ 1)
    (hM : ‖M-E‖ ≤ δ) (hv : vectorNorm (v-a) ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    vectorNorm ((1/2 : ℝ) • (v+M*ᵥv)-(1/2 : ℝ) • (a+E*ᵥa)) ≤ 2*δ := by
  have heq : (1/2 : ℝ) • (v+M*ᵥv)-(1/2 : ℝ) • (a+E*ᵥa)=
      (1/2 : ℝ) • ((v-a)+(M*ᵥv-E*ᵥa)) := by
    rw [← smul_sub]
    congr 1
    abel
  have hm := matrix_vector_error M E v a δ hE ha hM hv hδ0 hδ1
  have hs : vectorNorm ((v-a)+(M*ᵥv-E*ᵥa)) ≤ δ+3*δ :=
    (vectorNorm_add_le _ _).trans (add_le_add hv hm)
  calc
    _ = (1/2 : ℝ)*vectorNorm ((v-a)+(M*ᵥv-E*ᵥa)) := by
      rw [heq,vectorNorm_smul]
      norm_num
    _ ≤ (1/2 : ℝ)*(δ+3*δ) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 2*δ := by ring

/-- Actual materialized matrix-square step, with its proved signed-floor cost. -/
theorem matrix_double_error (p : ℕ) (old : State d)
    (E : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (hE : ‖E‖ ≤ 1) (hM : ‖realMatrix p old-E‖ ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖realMatrix p (double p old)-E*E‖ ≤ 3*δ+rho d p := by
  have hd : (d : ℝ)/(2 : ℝ)^p ≤ rho d p := by
    unfold rho
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hr := (matrix_round_norm p old).trans hd
  have hs := matrix_square_error (realMatrix p old) E δ hE hM hδ0 hδ1
  calc
    _ ≤ ‖realMatrix p (double p old)-realMatrix p old*realMatrix p old‖+
        ‖realMatrix p old*realMatrix p old-E*E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ rho d p+3*δ := add_le_add hr hs
    _ = 3*δ+rho d p := add_comm _ _

/-- Actual materialized vector step. Its matrix factor is the OLD decode. -/
theorem vector_double_error (p : ℕ) (old : State d)
    (E : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) (δ : ℝ)
    (hE : ‖E‖ ≤ 1) (ha : vectorNorm a ≤ 1)
    (hM : ‖realMatrix p old-E‖ ≤ δ) (hv : vectorNorm (realVector p old-a) ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    vectorNorm (realVector p (double p old)-(1/2 : ℝ) • (a+E*ᵥa)) ≤ 2*δ+rho d p := by
  have hr : vectorNorm (realVector p (double p old)-
      (1/2 : ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old)) ≤ rho d p :=
    vector_round_norm p old
  have hs := average_error (realMatrix p old) E (realVector p old) a δ
    hE ha hM hv hδ0 hδ1
  calc
    _ ≤ vectorNorm (realVector p (double p old)-
        (1/2 : ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old))+
        vectorNorm ((1/2 : ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old)-
          (1/2 : ℝ) • (a+E*ᵥa)) := vectorNorm_sub_triangle _ _ _
    _ ≤ rho d p+2*δ := add_le_add hr hs
    _ = 2*δ+rho d p := add_comm _ _

/-- A common safe recurrence budget, ready for a separately proved bootstrap. -/
theorem double_error_four (p : ℕ) (old : State d)
    (E : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) (δ : ℝ)
    (hE : ‖E‖ ≤ 1) (ha : vectorNorm a ≤ 1)
    (hM : ‖realMatrix p old-E‖ ≤ δ) (hv : vectorNorm (realVector p old-a) ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖realMatrix p (double p old)-E*E‖ ≤ 4*δ+rho d p ∧
      vectorNorm (realVector p (double p old)-(1/2 : ℝ) • (a+E*ᵥa)) ≤ 4*δ+rho d p := by
  constructor
  · have hh := matrix_double_error p old E δ hE hM hδ0 hδ1
    linarith
  · have hh := vector_double_error p old E a δ hE ha hM hv hδ0 hδ1
    linarith

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDoublingStability

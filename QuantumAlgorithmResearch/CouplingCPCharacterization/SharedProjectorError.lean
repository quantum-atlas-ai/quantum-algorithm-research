import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedEndpoint
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Preparation error transports to the corresponding physical projector

Rectangular isometries and empty finite references are allowed. The actual
consumer supplies its already proved input and direction Gram identities.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

theorem sharedIsometry_reference_norm {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (F : Matrix I J ℂ) (hF : Fᴴ*F = 1) : ‖F ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := by
  have hg : (F ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (F ⊗ₖ (1 : Matrix R R ℂ)) =
      (1 : Matrix (J × R) (J × R) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hF, Matrix.one_mul]
    simp
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (F ⊗ₖ (1 : Matrix R R ℂ))
  rw [hg] at hn
  have ho := IsStarProjection.norm_le (1 : Matrix (J × R) (J × R) ℂ) (IsStarProjection.one _)
  nlinarith [norm_nonneg (F ⊗ₖ (1 : Matrix R R ℂ))]

theorem sharedProjector_reference_error {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (F V : Matrix I J ℂ) (hF : Fᴴ*F = 1) (hV : Vᴴ*V = 1) :
    ‖(F*Fᴴ-V*Vᴴ) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 2*‖(F-V) ⊗ₖ (1 : Matrix R R ℂ)‖ := by
  let D := F-V
  have he : F*Fᴴ-V*Vᴴ = D*Fᴴ+V*Dᴴ := by
    simp only [D, Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
    abel
  have hm (A : Matrix I J ℂ) (B : Matrix J I ℂ) :
      (A*B) ⊗ₖ (1 : Matrix R R ℂ) = (A ⊗ₖ (1 : Matrix R R ℂ)) * (B ⊗ₖ 1) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul A B
      (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hs (A : Matrix I J ℂ) : ‖Aᴴ ⊗ₖ (1 : Matrix R R ℂ)‖ = ‖A ⊗ₖ (1 : Matrix R R ℂ)‖ := by
    have he : (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ = Aᴴ ⊗ₖ (1 : Matrix R R ℂ) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← he, Matrix.l2_opNorm_conjTranspose]
  rw [he, Matrix.add_kronecker, hm, hm]
  refine (norm_add_le _ _).trans ((add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)).trans ?_)
  rw [hs, hs]
  have hf := sharedIsometry_reference_norm (R := R) F hF
  have hv := sharedIsometry_reference_norm (R := R) V hV
  have hleft := mul_le_of_le_one_right (norm_nonneg (D ⊗ₖ (1 : Matrix R R ℂ))) hf
  have hright := mul_le_of_le_one_left (norm_nonneg (D ⊗ₖ (1 : Matrix R R ℂ))) hv
  change _ ≤ 2*‖D ⊗ₖ (1 : Matrix R R ℂ)‖
  linarith

theorem sharedDirection_projector_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    let F := finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q
    let V := sharedDirectionMatrix s r q v
    ‖(F*Fᴴ-V*Vᴴ) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      2*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) := by
  exact (sharedProjector_reference_error _ _ (sharedPreparation_input_isometry s r q v)
    (sharedDirectionMatrix_isometry s r q v hs hv)).trans
    (mul_le_mul_of_nonneg_left (sharedPreparation_direction_error s r q hq v hs hv) (by norm_num))

theorem sharedIsometryReflection_unitary {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (V : Matrix I J ℂ) (hV : Vᴴ*V=1) :
    (1-(2 : ℂ) • (V*Vᴴ) : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ := by
  let P := V*Vᴴ
  have hp : P*P = P := by
    change (V*Vᴴ)*(V*Vᴴ) = V*Vᴴ
    calc
      _ = V*(Vᴴ*V)*Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV]; simp
  have hstar : (1-(2 : ℂ) • P)ᴴ = 1-(2 : ℂ) • P := by
    simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (1-(2 : ℂ) • P)ᴴ * (1-(2 : ℂ) • P) = 1
  rw [hstar]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, hp]
  module

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

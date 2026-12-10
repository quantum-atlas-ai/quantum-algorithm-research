import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicIdealFrame
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Full-output telescoping through an ideal invariant input frame

The actual prefix and its output have no work-support hypothesis. Only the
ideal prefix is restricted, and every physical output row survives.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

/-- Composition error, in head-first application order. A,B are the old
actual/ideal prefixes and V,U are the new actual/ideal factors. -/
theorem physical_hybrid_step_factor {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (Q : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ)
    (A B V U : Matrix (Reg N) (Reg N) ℂ) (hB : PreservesWork flag ws B)
    (hQ : workMatrix flag ws B * Q = Q * workMatrix flag ws B) :
    workColumns flag ws (V*A-U*B)*Q =
      V*(workColumns flag ws (A-B)*Q) +
        (workColumns flag ws (V-U)*Q)*workMatrix flag ws B := by
  have hd : V*A-U*B = V*(A-B)+(V-U)*B := by
    rw [mul_sub, sub_mul]
    abel
  have ha (D E : Matrix (Reg N) (Reg N) ℂ) :
      workColumns flag ws (D+E) = workColumns flag ws D + workColumns flag ws E := by
    ext y x; rfl
  rw [hd, ha, Matrix.add_mul, workColumns_mul_left,
    workColumns_mul_right flag ws (V-U) B hB]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ]
  simp only [Matrix.mul_assoc]

private theorem unitary_reference_norm_le {I R : Type*} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    ‖U ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := by
  have hu : Uᴴ*U = 1 := Unitary.star_mul_self_of_mem hU
  have hgram : (U ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (U ⊗ₖ 1) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hu, Matrix.one_mul]
    simp
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (U ⊗ₖ (1 : Matrix R R ℂ))
  rw [hgram] at hn
  have ho := IsStarProjection.norm_le (1 : Matrix (I × R) (I × R) ℂ)
    (IsStarProjection.one (Matrix (I × R) (I × R) ℂ))
  nlinarith [norm_nonneg (U ⊗ₖ (1 : Matrix R R ℂ))]

/-- No clean actual output is assumed. The right ideal prefix transports
its initial projection and has unit norm; downstream actual evolution is unitary. -/
theorem physical_hybrid_step_reference {R : Type*} [Fintype R] [DecidableEq R]
    {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (Q : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ)
    (A B V U : Matrix (Reg N) (Reg N) ℂ) (hB : PreservesWork flag ws B)
    (hQ : workMatrix flag ws B * Q = Q * workMatrix flag ws B)
    (hV : V ∈ Matrix.unitaryGroup (Reg N) ℂ)
    (hBF : workMatrix flag ws B ∈ Matrix.unitaryGroup (WorkBasis flag ws) ℂ) :
    ‖(workColumns flag ws (V*A-U*B)*Q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖(workColumns flag ws (A-B)*Q) ⊗ₖ (1 : Matrix R R ℂ)‖ +
      ‖(workColumns flag ws (V-U)*Q) ⊗ₖ (1 : Matrix R R ℂ)‖ := by
  rw [physical_hybrid_step_factor flag ws Q A B V U hB hQ, Matrix.add_kronecker]
  let E := workColumns flag ws (A-B)*Q
  let D := workColumns flag ws (V-U)*Q
  have hl : (V*E) ⊗ₖ (1 : Matrix R R ℂ) =
      (V ⊗ₖ (1 : Matrix R R ℂ))*(E ⊗ₖ 1) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul V E
      (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hr : (D*workMatrix flag ws B) ⊗ₖ (1 : Matrix R R ℂ) =
      (D ⊗ₖ (1 : Matrix R R ℂ))*(workMatrix flag ws B ⊗ₖ 1) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul D (workMatrix flag ws B)
      (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  change ‖(V*E) ⊗ₖ (1 : Matrix R R ℂ) + (D*workMatrix flag ws B) ⊗ₖ 1‖ ≤
    ‖E ⊗ₖ (1 : Matrix R R ℂ)‖ + ‖D ⊗ₖ (1 : Matrix R R ℂ)‖
  rw [hl, hr]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (unitary_reference_norm_le V hV))
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (unitary_reference_norm_le (workMatrix flag ws B) hBF))

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSignedSpectrum
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Strict consumers retaining the actual frame and full spin register.
Includes empty, orientation-reversing and invalid-frame controls. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.Tests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem all_signs_actual_register (n : ℕ) (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) :
    Matrix.trace (jointSignProjector Q e) = 1 ∧
    jointSignProjector Q e ≠ 0 ∧
    (jointSignProjector Q e)ᴴ = jointSignProjector Q e ∧
    jointSignProjector Q e * jointSignProjector Q e = jointSignProjector Q e ∧
    ∃ v : (Fin n → Fin 2) → ℂ, v ≠ 0 ∧
      ∀ j : Fin n, (frameSign Q j).mulVec v = signValue (e j) • v := by
  exact ⟨jointSignProjector_trace Q hQ e, jointSignProjector_nonzero Q hQ e,
    (signProduct_projection Q hQ e _).1, (signProduct_projection Q hQ e _).2,
    jointSignProjector_has_eigenvector Q hQ e⟩

theorem same_rho_signed_action (n : ℕ) (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (angles : Fin n → ℝ) (e : Fin n → Bool) :
    IsSkew (frameNormal Q angles) ∧
    Matrix.trace (jointSignProjector Q e) = 1 ∧
    rho (frameNormal Q angles) * jointSignProjector Q e =
      ((-Complex.I / 2 : ℂ) * (∑ j, signValue (e j) * angles j : ℝ)) •
        jointSignProjector Q e := by
  exact ⟨frameNormal_skew Q angles, jointSignProjector_trace Q hQ e,
    rho_frameNormal_projector Q hQ angles e⟩

theorem identity_frame_nonzero (n : ℕ) (e : Fin n → Bool) :
    jointSignProjector (1 : SingleParticle n) e ≠ 0 :=
  jointSignProjector_nonzero _ (by simp) e

/-- Negating all 2n columns still gives a valid frame (determinant +1). -/
theorem negative_identity_frame_nonzero (n : ℕ) (e : Fin n → Bool) :
    jointSignProjector (-(1 : SingleParticle n)) e ≠ 0 :=
  jointSignProjector_nonzero _ (by simp) e


/-- A genuine one-coordinate reflection on the two actual Majorana labels. -/
def reflectedFrame : SingleParticle 1 :=
  Matrix.diagonal (fun p => if p.2 then 1 else -1)

theorem reflectedFrame_orthogonal : reflectedFrameᵀ * reflectedFrame = 1 := by
  rw [reflectedFrame, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext p q
  rcases p with ⟨p,b⟩
  rcases q with ⟨q,c⟩
  fin_cases p; fin_cases q
  cases b <;> cases c <;> norm_num [Matrix.diagonal, Matrix.one_apply]

theorem reflectedFrame_det : reflectedFrame.det = -1 := by
  rw [reflectedFrame, Matrix.det_diagonal]
  norm_num [Fintype.prod_prod_type, Fin.prod_univ_one, Fintype.prod_bool]

theorem orientation_reversing_frame_nonzero (e : Fin 1 → Bool) :
    reflectedFrame.det = -1 ∧ jointSignProjector reflectedFrame e ≠ 0 :=
  ⟨reflectedFrame_det, jointSignProjector_nonzero _ reflectedFrame_orthogonal e⟩

theorem empty_register_trace (e : Fin 0 → Bool) :
    Matrix.trace (jointSignProjector (1 : SingleParticle 0) e) = 1 :=
  jointSignProjector_trace _ (by simp) e

/-- Zero columns fail the actual frame condition already in one spin. -/
theorem zero_frame_rejected :
    ¬ (0 : SingleParticle 1)ᵀ * (0 : SingleParticle 1) = 1 := by
  intro h
  have he := congrArg (fun M : SingleParticle 1 => M (0,false) (0,false)) h
  norm_num at he

theorem distinct_signs_orthogonal (n : ℕ) (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (e f : Fin n → Bool) (hef : e ≠ f) :
    jointSignProjector Q e * jointSignProjector Q f = 0 :=
  jointSignProjector_orthogonal Q hQ e f hef

#print axioms all_signs_actual_register
#print axioms same_rho_signed_action
#print axioms identity_frame_nonzero
#print axioms negative_identity_frame_nonzero
#print axioms reflectedFrame_orthogonal
#print axioms reflectedFrame_det
#print axioms orientation_reversing_frame_nonzero
#print axioms empty_register_trace
#print axioms zero_frame_rejected
#print axioms distinct_signs_orthogonal
end TrotterConnectedIsingResearch.Tests

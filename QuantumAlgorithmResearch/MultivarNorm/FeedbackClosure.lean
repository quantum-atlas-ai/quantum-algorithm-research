module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackNode

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Full single-node feedback closure

The complete paid-query word realizes a positive Schur update on external
frames. No completion blocks are discarded in this matrix identity.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {H R : Type} [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]

/-- The actual three-query word closes one zero node, including all other blocks. -/
theorem feedback_schur_update (U : Matrix H H ℂ) (a s : Matrix H R ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (has : aᴴ * s = 0) (hUs : U * s = s) (hzero : aᴴ * U * a = 0) :
    evaluate U (feedbackStepWord a s ++ [.forward]) =
      a * aᴴ + (1 - a * aᴴ) * U * (1 - a * aᴴ) + U * a * aᴴ * U := by
  obtain ⟨_, hstep, _, _⟩ := feedback_node U a s hU ha hs has hUs hzero
  have hUdagU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hpath : aᴴ * (U * (a * aᴴ)) = 0 := by
    calc
      _ = (aᴴ * U * a) * aᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.zero_mul]
  rw [evaluate_append, hstep]
  simp only [evaluate, instructionMatrix, Matrix.mul_one]
  simp only [feedbackFrameSwap, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, hUdagU, hpath, Matrix.mul_zero]
  abel

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

omit [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] in
/-- External input/output frames receive the old corner plus the internal path. -/
theorem feedback_schur_compress (U : Matrix H H ℂ) (a s : Matrix H R ℂ)
    (L : Matrix H O ℂ) (J : Matrix H I ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (has : aᴴ * s = 0) (hUs : U * s = s) (hzero : aᴴ * U * a = 0)
    (hLa : Lᴴ * a = 0) (haJ : aᴴ * J = 0) :
    compress L (evaluate U (feedbackStepWord a s ++ [.forward])) J =
      compress L U J + (Lᴴ * U * a) * (aᴴ * U * J) := by
  rw [feedback_schur_update U a s hU ha hs has hUs hzero]
  simp only [compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]
  have hleft : Lᴴ * (a * aᴴ) = 0 := by rw [← Matrix.mul_assoc, hLa, Matrix.zero_mul]
  have hleftpath : Lᴴ * (a * (aᴴ * (U * J))) = 0 := by
    rw [← Matrix.mul_assoc, hLa, Matrix.zero_mul]
  simp only [hleft, Matrix.zero_mul, zero_add, sub_zero, Matrix.mul_assoc,
    haJ, Matrix.mul_zero, hleftpath, sub_zero]

end QuantumAlgorithmResearch.MultivarNorm

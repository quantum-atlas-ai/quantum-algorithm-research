module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackData
public import Mathlib.Tactic.Abel

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # A zero-node transposition with two paid oracle calls

Only the known frame swap appears as a fixed gate. Its unknown conjugate is
identified by the matrix semantics of the actual forward/backward word.
-/

namespace QuantumAlgorithmResearch.MultivarNorm

open Matrix

variable {H R : Type} [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]

omit [Fintype H] [DecidableEq R] in
/-- Swapping the names of the two frames leaves their transposition unchanged. -/
theorem feedbackFrameSwap_symmetric (a s : Matrix H R ℂ) :
    feedbackFrameSwap a s = feedbackFrameSwap s a := by
  unfold feedbackFrameSwap
  abel

omit [Fintype H] [DecidableEq R] in
/-- The frame transposition is Hermitian, independently of frame validity. -/
theorem feedbackFrameSwap_hermitian (a s : Matrix H R ℂ) :
    (feedbackFrameSwap a s)ᴴ = feedbackFrameSwap a s := by
  simp [feedbackFrameSwap, add_comm, add_left_comm]

omit [Fintype R] [DecidableEq H] [DecidableEq R] in
private theorem reverse_frame_orthogonality {a s : Matrix H R ℂ}
    (has : aᴴ * s = 0) : sᴴ * a = 0 := by
  have h := congrArg Matrix.conjTranspose has
  simpa using h

/-- The known swap maps the first isometric frame to the second. -/
theorem feedbackFrameSwap_mul_left (a s : Matrix H R ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (_hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s) (has : aᴴ * s = 0) :
    feedbackFrameSwap a s * a = s := by
  have haa : aᴴ * a = 1 := ha
  have hsa := reverse_frame_orthogonality has
  simp [feedbackFrameSwap, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    haa, hsa]

/-- The known swap maps the second isometric frame to the first. -/
theorem feedbackFrameSwap_mul_right (a s : Matrix H R ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s) (has : aᴴ * s = 0) :
    feedbackFrameSwap a s * s = a := by
  rw [feedbackFrameSwap_symmetric]
  exact feedbackFrameSwap_mul_left s a hs ha (reverse_frame_orthogonality has)

/-- Orthogonal isometric frames define a legal fixed unitary gate. -/
theorem feedbackFrameSwap_unitary (a s : Matrix H R ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s) (has : aᴴ * s = 0) :
    feedbackFrameSwap a s ∈ Matrix.unitaryGroup H ℂ := by
  have haa : aᴴ * a = 1 := ha
  have hss : sᴴ * s = 1 := hs
  have hsa := reverse_frame_orthogonality has
  let d : Matrix H R ℂ := a - s
  let P : Matrix H H ℂ := d * dᴴ
  have hdd : dᴴ * d = (1 : Matrix R R ℂ) + 1 := by
    dsimp [d]
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      haa, hss, has, hsa]
    abel
  have hPP : P * P = P + P := by
    change (d * dᴴ) * (d * dᴴ) = d * dᴴ + d * dᴴ
    calc
      (d * dᴴ) * (d * dᴴ) = d * (dᴴ * d) * dᴴ := by
        simp only [Matrix.mul_assoc]
      _ = d * (1 + 1 : Matrix R R ℂ) * dᴴ := by rw [hdd]
      _ = d * dᴴ + d * dᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have he : feedbackFrameSwap a s = 1 - P := by
    dsimp [feedbackFrameSwap, P, d]
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    feedbackFrameSwap_hermitian, he]
  simp only [mul_sub, sub_mul, one_mul, mul_one]
  rw [hPP]
  abel

omit [DecidableEq R] in
private theorem feedbackFrameSwap_conjugate (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (a s : Matrix H R ℂ) :
    U * feedbackFrameSwap a s * Uᴴ = feedbackFrameSwap (U * a) (U * s) := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  simp only [feedbackFrameSwap, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, hUU]

/-- Full zero-node semantics and the actual two-query, three-gate ledger. -/
theorem feedback_node (U : Matrix H H ℂ) (a s : Matrix H R ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (has : aᴴ * s = 0) (hUs : U * s = s) (hzero : aᴴ * U * a = 0) :
    feedbackFrameSwap a s ∈ Matrix.unitaryGroup H ℂ ∧
    evaluate U (feedbackStepWord a s) = feedbackFrameSwap a (U * a) ∧
    adjointQueryCount (feedbackStepWord a s) = 2 ∧
    adjointGateCount (feedbackStepWord a s) = 3 := by
  have hswap := feedbackFrameSwap_unitary a s ha hs has
  have hUdagU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUds : Uᴴ * s = s := by
    calc
      Uᴴ * s = Uᴴ * (U * s) := by rw [hUs]
      _ = (Uᴴ * U) * s := by rw [Matrix.mul_assoc]
      _ = s := by rw [hUdagU, Matrix.one_mul]
  have hsU : sᴴ * U = sᴴ := by
    have h := congrArg Matrix.conjTranspose hUds
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have haUa : aᴴ * (U * a) = 0 := by
    simpa only [Matrix.mul_assoc] using hzero
  have hsUa : sᴴ * (U * a) = 0 := by
    rw [← Matrix.mul_assoc, hsU]
    exact reverse_frame_orthogonality has
  have hfix : feedbackFrameSwap a s * (U * a) = U * a := by
    simp [feedbackFrameSwap, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
      haUa, hsUa]
  have hright := feedbackFrameSwap_mul_right a s ha hs has
  have hmid : U * feedbackFrameSwap a s * Uᴴ = feedbackFrameSwap (U * a) s := by
    simpa only [hUs] using feedbackFrameSwap_conjugate U hU a s
  have hout : feedbackFrameSwap a s * feedbackFrameSwap (U * a) s *
      feedbackFrameSwap a s = feedbackFrameSwap a (U * a) := by
    calc
      _ = feedbackFrameSwap a s * feedbackFrameSwap (U * a) s *
          (feedbackFrameSwap a s)ᴴ := by rw [feedbackFrameSwap_hermitian]
      _ = feedbackFrameSwap (feedbackFrameSwap a s * (U * a))
          (feedbackFrameSwap a s * s) :=
        feedbackFrameSwap_conjugate (feedbackFrameSwap a s) hswap (U * a) s
      _ = feedbackFrameSwap (U * a) a := by rw [hfix, hright]
      _ = feedbackFrameSwap a (U * a) := feedbackFrameSwap_symmetric _ _
  have hproduct : feedbackFrameSwap a s * U * feedbackFrameSwap a s * Uᴴ *
      feedbackFrameSwap a s = feedbackFrameSwap a (U * a) := by
    calc
      _ = feedbackFrameSwap a s * (U * feedbackFrameSwap a s * Uᴴ) *
          feedbackFrameSwap a s := by simp only [Matrix.mul_assoc]
      _ = feedbackFrameSwap a s * feedbackFrameSwap (U * a) s *
          feedbackFrameSwap a s := by rw [hmid]
      _ = feedbackFrameSwap a (U * a) := hout
  refine ⟨hswap, ?_, rfl, rfl⟩
  simpa only [feedbackStepWord, evaluate, instructionMatrix, Matrix.mul_one,
    Matrix.mul_assoc] using hproduct

end QuantumAlgorithmResearch.MultivarNorm

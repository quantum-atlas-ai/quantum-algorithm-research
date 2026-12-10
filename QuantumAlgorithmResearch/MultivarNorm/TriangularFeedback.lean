module

public import QuantumAlgorithmResearch.MultivarNorm.TriangularFeedbackData
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackNode

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # Original-oracle triangular feedback

Two known frame swaps and three paid original queries implement the full
selected-input action, without deleting any unknown completion amplitude.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

open Matrix

variable {H R : Type} [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]

omit [Fintype R] [DecidableEq H] [DecidableEq R] in
private theorem triangular_reverse_orthogonality {a b : Matrix H R ℂ}
    (hab : aᴴ * b = 0) : bᴴ * a = 0 := by
  have h := congrArg Matrix.conjTranspose hab
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using h

/-- Both fixed instructions in the triangular word are known unitary swaps. -/
theorem triangularFeedbackWord_wellFormed (a b s : Matrix H R ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hb : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (has : aᴴ * s = 0) (hbs : bᴴ * s = 0) :
    WellFormedAdjointCircuit (triangularFeedbackWord a b s) := by
  simp only [triangularFeedbackWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff,
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.backward_cons_iff,
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil, and_true]
  exact ⟨feedbackFrameSwap_unitary a s ha hs has,
    feedbackFrameSwap_unitary b s hb hs hbs⟩

omit [Fintype H] [DecidableEq R] in
/-- The actual triangular word charges every forward and inverse query. -/
@[simp] theorem triangularFeedbackWord_queryCount (a b s : Matrix H R ℂ) :
    adjointQueryCount (triangularFeedbackWord a b s) = 3 := rfl

omit [Fintype H] [DecidableEq R] in
/-- Its two macro gates are exactly the two known frame swaps. -/
@[simp] theorem triangularFeedbackWord_gateCount (a b s : Matrix H R ℂ) :
    adjointGateCount (triangularFeedbackWord a b s) = 2 := rfl

/-- Full selected-input action of the three-query original-oracle word. -/
theorem triangular_feedback_action (U : Matrix H H ℂ) (a b s : Matrix H R ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (hab : aᴴ * b = 0) (has : aᴴ * s = 0) (hbs : bᴴ * s = 0)
    (hUs : U * s = s) (hzero : bᴴ * U * a = 0) :
    evaluate U (triangularFeedbackWord a b s) * b =
      U * b + (U * a - b) * (bᴴ * U * b) := by
  have hUdagU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUUdag : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUdagUs : Uᴴ * s = s := by
    calc
      Uᴴ * s = Uᴴ * (U * s) := by rw [hUs]
      _ = (Uᴴ * U) * s := by rw [Matrix.mul_assoc]
      _ = s := by rw [hUdagU, Matrix.one_mul]
  have hsU : sᴴ * U = sᴴ := by
    have h := congrArg Matrix.conjTranspose hUdagUs
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hsUdag : sᴴ * Uᴴ = sᴴ := by
    have h := congrArg Matrix.conjTranspose hUs
    simpa only [Matrix.conjTranspose_mul] using h
  have hsb : sᴴ * b = 0 := triangular_reverse_orthogonality hbs
  have hsUb : sᴴ * (U * b) = 0 := by
    rw [← Matrix.mul_assoc, hsU, hsb]
  have hsUdagb : sᴴ * (Uᴴ * b) = 0 := by
    rw [← Matrix.mul_assoc, hsUdag, hsb]
  have hazero : aᴴ * (Uᴴ * b) = 0 := by
    have h := congrArg Matrix.conjTranspose hzero
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.mul_assoc] using h
  have hUdagUb : Uᴴ * (U * b) = b := by
    rw [← Matrix.mul_assoc, hUdagU, Matrix.one_mul]
  have hUUdagb : U * (Uᴴ * b) = b := by
    rw [← Matrix.mul_assoc, hUUdag, Matrix.one_mul]
  let C : Matrix R R ℂ := bᴴ * U * b
  let Y : Matrix H R ℂ := b + (s - Uᴴ * b) * C
  have hfirst : feedbackFrameSwap b s * (U * b) = U * b + (s - b) * C := by
    dsimp [C]
    simp only [feedbackFrameSwap, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.one_mul, hsUb, Matrix.mul_zero, sub_zero, add_zero]
    abel
  have hinverse : Uᴴ * (feedbackFrameSwap b s * (U * b)) = Y := by
    rw [hfirst]
    calc
      Uᴴ * (U * b + (s - b) * C) =
          Uᴴ * (U * b) + (Uᴴ * s - Uᴴ * b) * C := by
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Y := by rw [hUdagUb, hUdagUs]
  have haY : aᴴ * Y = 0 := by
    calc
      aᴴ * Y = aᴴ * b + (aᴴ * s - aᴴ * (Uᴴ * b)) * C := by
        dsimp [Y]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hab, has, hazero]; simp
  have hsY : sᴴ * Y = C := by
    have hss : sᴴ * s = 1 := hs
    calc
      sᴴ * Y = sᴴ * b + (sᴴ * s - sᴴ * (Uᴴ * b)) * C := by
        dsimp [Y]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = C := by rw [hsb, hss, hsUdagb]; simp
  have hswapY : feedbackFrameSwap a s * Y = Y + (a - s) * C := by
    simp only [feedbackFrameSwap, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.one_mul, haY, hsY, Matrix.mul_zero, sub_zero, add_zero]
    abel
  have hsecond : feedbackFrameSwap a s * Y = b + (a - Uᴴ * b) * C := by
    rw [hswapY]
    dsimp [Y]
    simp only [Matrix.sub_mul]
    abel
  calc
    evaluate U (triangularFeedbackWord a b s) * b =
        U * (feedbackFrameSwap a s * (Uᴴ * (feedbackFrameSwap b s * (U * b)))) := by
      simp only [triangularFeedbackWord, evaluate, instructionMatrix,
        Matrix.mul_one, Matrix.mul_assoc]
    _ = U * (b + (a - Uᴴ * b) * C) := by rw [hinverse, hsecond]
    _ = U * b + (U * a - U * (Uᴴ * b)) * C := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = U * b + (U * a - b) * C := by rw [hUUdagb]
    _ = U * b + (U * a - b) * (bᴴ * U * b) := rfl

/-- G15: full action, legal known gates, and the actual charged word ledger. -/
theorem triangular_feedback (U : Matrix H H ℂ) (a b s : Matrix H R ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hb : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (hab : aᴴ * b = 0) (has : aᴴ * s = 0) (hbs : bᴴ * s = 0)
    (hUs : U * s = s) (hzero : bᴴ * U * a = 0) :
    WellFormedAdjointCircuit (triangularFeedbackWord a b s) ∧
    adjointQueryCount (triangularFeedbackWord a b s) = 3 ∧
    adjointGateCount (triangularFeedbackWord a b s) = 2 ∧
    evaluate U (triangularFeedbackWord a b s) * b =
      U * b + (U * a - b) * (bᴴ * U * b) :=
  ⟨triangularFeedbackWord_wellFormed a b s ha hb hs has hbs, rfl, rfl,
    triangular_feedback_action U a b s hU hs hab has hbs hUs hzero⟩

/-- An arbitrary triangular completion yields the exact polynomial corner B+A². -/
theorem triangular_feedback_encoding (U : Matrix H H ℂ) (a b s : Matrix H R ℂ)
    (A B : Matrix R R ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hb : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (hab : aᴴ * b = 0) (has : aᴴ * s = 0) (hbs : bᴴ * s = 0)
    (hUs : U * s = s) (hzero : bᴴ * U * a = 0)
    (hAleft : aᴴ * U * a = A) (hAright : bᴴ * U * b = A)
    (hB : aᴴ * U * b = B) :
    ProjectedUnitaryEncoding (B + A * A)
      (evaluate U (triangularFeedbackWord a b s)) a b := by
  have hwf := triangularFeedbackWord_wellFormed a b s ha hb hs has hbs
  refine ⟨hwf.evaluate_unitary hU, ha, hb, ?_⟩
  calc
    compress a (evaluate U (triangularFeedbackWord a b s)) b =
        aᴴ * (evaluate U (triangularFeedbackWord a b s) * b) := by
      simp only [compress, Matrix.mul_assoc]
    _ = aᴴ * (U * b + (U * a - b) * (bᴴ * U * b)) := by
      rw [triangular_feedback_action U a b s hU hs hab has hbs hUs hzero]
    _ = (aᴴ * U * b) + ((aᴴ * U * a) - aᴴ * b) * (bᴴ * U * b) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = B + A * A := by rw [hB, hAleft, hab, hAright]; simp

end QuantumAlgorithmResearch.MultivarNorm

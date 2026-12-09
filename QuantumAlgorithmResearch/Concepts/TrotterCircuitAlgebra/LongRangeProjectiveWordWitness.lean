module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.FixedGateSynthesisDefs
public import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
public import Mathlib.Tactic

@[expose] public section

/-! An actual legal eight-letter local program with matrix minus identity.
This file establishes the word and its exact target, without asserting a
general compiler, acceptance endpoint, or finite-alphabet synthesis theorem. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.PureStateMath
open scoped Classical BigOperators Matrix.Norms.L2Operator

def projectiveWitnessWord : List (LocalQFTGate 2) :=
  [.cp 1 1 1 false, .h 1, .cp 1 1 1 false, .h 1,
    .cp 1 1 1 false, .h 1, .cp 1 1 1 false, .h 1]

theorem projectiveWitnessWord_legal :
    ∀ g ∈ projectiveWitnessWord, Qatlib.Concepts.MatrixAccess.RitzPipeline.IsFixedPrim g := by
  simp [projectiveWitnessWord, Qatlib.Concepts.MatrixAccess.RitzPipeline.IsFixedPrim]

theorem projectiveWitnessWord_length : projectiveWitnessWord.length = 8 := rfl

private theorem wire_diagonal (n : ℕ) (a : Fin n) (f : Bool → ℂ) :
    wireGate n a (Matrix.diagonal f) = Matrix.diagonal (fun x : Reg n => f (x a)) := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [wireGate_apply]
  · have hh : ¬ ((∀ k : Fin n, k ≠ a → x k = y k) ∧ x a = y a) := by
      intro h
      apply hxy
      funext k
      by_cases hk : k = a
      · simpa only [hk] using! h.2
      · exact h.1 k hk
    by_cases ho : ∀ k : Fin n, k ≠ a → x k = y k
    · have ha : x a ≠ y a := fun h => hh ⟨ho, h⟩
      simp [wireGate_apply, ha, hxy]
    · simp [wireGate_apply, ho, hxy]

private theorem local_h_wire (n : ℕ) (a : Fin n) :
    localGateMatrix (.h a) = wireGate n a Hadamard := by
  ext x y
  rw [wireGate_apply]
  rfl

private theorem local_z_wire (n : ℕ) (a : Fin n) :
    localGateMatrix (.cp a a 1 false) = wireGate n a PauliZ := by
  have hZ : PauliZ = Matrix.diagonal (fun b : Bool => if b then -1 else 1) := by
    ext i j
    cases i <;> cases j <;> simp [PauliZ]
  rw [hZ, wire_diagonal]
  have hp : Complex.exp ((dyadicPhaseAngle 1 false : ℝ)*Complex.I) = -1 := by
    have ha : dyadicPhaseAngle 1 false = Real.pi := by
      norm_num [dyadicPhaseAngle]
    rw [ha]
    exact Complex.exp_pi_mul_I
  ext x y
  simp [localGateMatrix, hp]

private theorem bool_word_matrix :
    Hadamard*PauliZ*Hadamard*PauliZ*Hadamard*PauliZ*Hadamard*PauliZ =
      -(1 : Matrix Bool Bool ℂ) := by
  have hh : Hadamard*PauliZ*Hadamard = PauliX := by
    ext i j
    cases i <;> cases j <;>
      simp [Hadamard, PauliZ, PauliX, permMatrix, Matrix.mul_apply] <;>
      ring_nf <;> norm_num [sqrt2_sq]
  calc
    _ = (Hadamard*PauliZ*Hadamard)*PauliZ*((Hadamard*PauliZ*Hadamard)*PauliZ) := by
      noncomm_ring
    _ = (PauliX*PauliZ)*(PauliX*PauliZ) := by rw [hh]
    _ = _ := by
      ext i j
      cases i <;> cases j <;> norm_num [PauliX, PauliZ, permMatrix, Matrix.mul_apply]

private theorem wire_neg (n : ℕ) (a : Fin n) (U : Matrix Bool Bool ℂ) :
    wireGate n a (-U) = -wireGate n a U := by
  ext x y
  simp only [wireGate_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- The actual head-first program has full matrix minus identity on both wires. -/
theorem projectiveWitnessWord_matrix :
    localProgramMatrix projectiveWitnessWord = -(1 : Matrix (Reg 2) (Reg 2) ℂ) := by
  simp only [projectiveWitnessWord, localProgramMatrix_cons, localProgramMatrix_nil,
    Matrix.one_mul, local_h_wire, local_z_wire, wireGate_mul]
  rw [bool_word_matrix, wire_neg, wireGate_one]

/-- The public exponent-zero target is literally identity, including its phase. -/
theorem projectiveIdentityTarget_matrix :
    localGateMatrix (.cp (0 : Fin 1) 0 0 false) = (1 : Matrix (Reg 1) (Reg 1) ℂ) := by
  have hp : Complex.exp ((dyadicPhaseAngle 0 false : ℝ)*Complex.I) = 1 := by
    have ha : dyadicPhaseAngle 0 false = 2*Real.pi := by simp [dyadicPhaseAngle]
    rw [ha]
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using! Complex.exp_two_pi_mul_I
  ext x y
  simp [localGateMatrix, hp, Matrix.one_apply]

#print axioms projectiveWitnessWord
#print axioms projectiveWitnessWord_legal
#print axioms projectiveWitnessWord_length
#print axioms projectiveWitnessWord_matrix
#print axioms projectiveIdentityTarget_matrix
end TrotterLongRangeResearch

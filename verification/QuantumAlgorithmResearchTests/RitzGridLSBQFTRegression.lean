import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LSBQFT
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_lsb_qft_compiler :
  ∀ n : ℕ, ∀ g ∈ localQFT n,
    reflectionLegal (q1LSBQFTGateSteps n g) ∧
    ∀ x y : Reg n,
      reflectionProgramMatrix (q1LSBQFTGateSteps n g) x y =
        localGateMatrix g (fun i => x (Fin.rev i)) (fun i => y (Fin.rev i)) :=
  q1_lsb_qft_compiler

private theorem check_q1_lsb_qft_resources :
  (∀ n : ℕ,
    reflectionLegal (q1LSBQFTSteps n) ∧
    IsUnitaryCircuit (reflectionCompile (q1LSBQFTSteps n)) ∧
    reflectionProgramMatrix (q1LSBQFTSteps n) ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
    (q1LSBQFTSteps n).length = q1LSBQFTGateBudget n ∧
    GateCount (reflectionCompile (q1LSBQFTSteps n)) = q1LSBQFTGateBudget n ∧
    QueryCount (reflectionCompile (q1LSBQFTSteps n)) = 0) ∧
  q1LSBQFTSteps 0 = [] ∧
  q1LSBQFTSteps 1 = [.inl (⟨0, by decide⟩, Hadamard)] ∧
  (q1LSBQFTSteps 2).length = 10 :=
  q1_lsb_qft_resources

private theorem check_q1_lsb_qft_positive_matrix :
  ∀ n : ℕ,
    reflectionProgramMatrix (q1LSBQFTSteps n) = q1LSBQFTTarget n ∧
    (∀ x : Reg n, (q1LSBQFTIndex n x).val = booleanWordLSBValue n x) ∧
    (∀ j : Fin (2^n),
      q1LSBQFTIndex n (booleanWordLSBFromNat n j.val) = j) ∧
    (∀ j k : Fin (2^n),
      reflectionProgramMatrix (q1LSBQFTSteps n)
        (booleanWordLSBFromNat n j.val) (booleanWordLSBFromNat n k.val) =
          QFTMatrix (2^n) j k) ∧
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      Run (1 : Matrix (Reg n) (Reg n) ℂ)
        (reflectionCompile (q1LSBQFTSteps n)) ψ = ApplyGate (q1LSBQFTTarget n) ψ :=
  q1_lsb_qft_positive_matrix

private theorem check_q1_lsb_qft_adjoint :
  ∀ n : ℕ,
    reflectionLegal (q1LSBQFTAdjointSteps n) ∧
    IsUnitaryCircuit (reflectionCompile (q1LSBQFTAdjointSteps n)) ∧
    reflectionProgramMatrix (q1LSBQFTAdjointSteps n) = (q1LSBQFTTarget n)ᴴ ∧
    (q1LSBQFTAdjointSteps n).length = q1LSBQFTGateBudget n ∧
    GateCount (reflectionCompile (q1LSBQFTAdjointSteps n)) = q1LSBQFTGateBudget n ∧
    QueryCount (reflectionCompile (q1LSBQFTAdjointSteps n)) = 0 ∧
    reflectionProgramMatrix (q1LSBQFTAdjointSteps n) *
        reflectionProgramMatrix (q1LSBQFTSteps n) = 1 ∧
    reflectionProgramMatrix (q1LSBQFTSteps n) *
        reflectionProgramMatrix (q1LSBQFTAdjointSteps n) = 1 ∧
    GateCount (reflectionCompile
      (q1LSBQFTSteps n ++ q1LSBQFTAdjointSteps n)) = 2*q1LSBQFTGateBudget n :=
  q1_lsb_qft_adjoint

private theorem check_q1_lsb_qft_error_transport :
  ∀ n : ℕ, ∀ A B : Matrix (Reg n) (Reg n) ℂ,
    ‖reflectionProgramMatrix (q1LSBQFTAdjointSteps n) * A *
        reflectionProgramMatrix (q1LSBQFTSteps n) -
      reflectionProgramMatrix (q1LSBQFTAdjointSteps n) * B *
        reflectionProgramMatrix (q1LSBQFTSteps n)‖ = ‖A-B‖ ∧
    ‖reflectionProgramMatrix (q1LSBQFTSteps n) * A *
        reflectionProgramMatrix (q1LSBQFTAdjointSteps n) -
      reflectionProgramMatrix (q1LSBQFTSteps n) * B *
        reflectionProgramMatrix (q1LSBQFTAdjointSteps n)‖ = ‖A-B‖ :=
  q1_lsb_qft_error_transport

example : q1LSBQFTSteps 0 = [] := by rfl
example : q1LSBQFTSteps 1 = [.inl (⟨0, by decide⟩, Hadamard)] := by rfl
example : (q1LSBQFTSteps 2).length = 10 := by rfl
example : q1LSBQFTGateBudget 0 = 0 := by decide
example : q1LSBQFTGateBudget 1 = 1 := by decide
example : q1LSBQFTGateBudget 2 = 10 := by decide
example : q1LSBQFTSteps 2 =
    [.inl (⟨1,by decide⟩, Hadamard),
     .inl (⟨1,by decide⟩, Rz (dyadicPhaseAngle 3 false)),
     .inl (⟨0,by decide⟩, Rz (dyadicPhaseAngle 3 false)),
     .inr (⟨1,by decide⟩, ⟨0,by decide⟩),
     .inl (⟨0,by decide⟩, Rz (dyadicPhaseAngle 3 true)),
     .inr (⟨1,by decide⟩, ⟨0,by decide⟩),
     .inl (⟨0,by decide⟩, Hadamard),
     .inr (⟨1,by decide⟩, ⟨0,by decide⟩),
     .inr (⟨0,by decide⟩, ⟨1,by decide⟩),
     .inr (⟨1,by decide⟩, ⟨0,by decide⟩)] := by rfl
example (n : ℕ) (x : Reg n) :
    (q1LSBQFTIndex n x).val = booleanWordLSBValue n x := by rfl
example (n : ℕ) (j : Fin (2^n)) :
    q1LSBQFTIndex n (booleanWordLSBFromNat n j.val) = j := by
  simp [q1LSBQFTIndex, booleanWordLSBFromNat, Nat.mod_eq_of_lt j.isLt]
example (k : ℕ) (neg : Bool) :
    dyadicPhaseAngle k (!neg) = -dyadicPhaseAngle k neg := by
  cases neg <;> simp [dyadicPhaseAngle]
example (k : ℕ) (neg : Bool) :
    dyadicPhaseAngle (k+1) neg + dyadicPhaseAngle (k+1) neg = dyadicPhaseAngle k neg := by
  cases neg with
  | false => simp [dyadicPhaseAngle, pow_succ, div_mul_eq_div_div]
  | true =>
    simp [dyadicPhaseAngle, pow_succ, div_mul_eq_div_div]
    ring


-- Full complex input, including relative phases and entangled bit labels.
example (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 2)) :
    Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
      (reflectionCompile (q1LSBQFTSteps 2)) ψ = ApplyGate (q1LSBQFTTarget 2) ψ :=
  (q1_lsb_qft_positive_matrix 2).2.2.2.2 ψ

-- The same actual inverse word cancels the generated transform, with both
-- directions and every instruction charged; no arbitrary inverse is supplied.
example (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 3)) :
    Run (1 : Matrix (Reg 3) (Reg 3) ℂ)
      (reflectionCompile (q1LSBQFTSteps 3 ++ q1LSBQFTAdjointSteps 3)) ψ = ψ := by
  rw [run_reflectionCompile, reflectionProgramMatrix_append,
    (q1_lsb_qft_adjoint 3).2.2.2.2.2.2.1]
  simp [ApplyGate]

example : GateCount (reflectionCompile
    (q1LSBQFTSteps 3 ++ q1LSBQFTAdjointSteps 3)) = 42 := by
  have h := (q1_lsb_qft_adjoint 3).2.2.2.2.2.2.2.2
  simpa [q1LSBQFTGateBudget] using h

-- A nonzero perturbation retains genuine L2 operator error through the actual pair.
example : ‖reflectionProgramMatrix (q1LSBQFTAdjointSteps 2) *
    (1 : Matrix (Reg 2) (Reg 2) ℂ) * reflectionProgramMatrix (q1LSBQFTSteps 2) -
    reflectionProgramMatrix (q1LSBQFTAdjointSteps 2) *
    (0 : Matrix (Reg 2) (Reg 2) ℂ) * reflectionProgramMatrix (q1LSBQFTSteps 2)‖ = 1 := by
  rw [(q1_lsb_qft_error_transport 2 1 0).1]
  simp

private theorem qft_four_root : primRoot 4 = Complex.I := by
  calc
    primRoot 4 = Complex.exp ((Real.pi : ℂ)/2*Complex.I) := by
      unfold primRoot
      apply congrArg Complex.exp
      push_cast
      ring
    _ = Complex.I := Complex.exp_pi_div_two_mul_I

private theorem qft_index_word (n : ℕ) (j : Fin (2^n)) :
    q1LSBQFTIndex n (booleanWordLSBFromNat n j.val) = j := by
  simp [q1LSBQFTIndex, booleanWordLSBFromNat, Nat.mod_eq_of_lt j.isLt]

private theorem qft_phase1 : q1LSBQFTTarget 2 (booleanWordLSBFromNat 2 1)
    (booleanWordLSBFromNat 2 1) = Complex.I/2 := by
  unfold q1LSBQFTTarget
  have h1 : q1LSBQFTIndex 2 (booleanWordLSBFromNat 2 1) = (1 : Fin 4) := by
    simpa using qft_index_word 2 (1 : Fin 4)
  rw [h1]
  norm_num [QFTMatrix, qft_four_root]
  ring

private theorem qft_phase3 : q1LSBQFTTarget 2 (booleanWordLSBFromNat 2 3)
    (booleanWordLSBFromNat 2 1) = -Complex.I/2 := by
  unfold q1LSBQFTTarget
  have h3 : q1LSBQFTIndex 2 (booleanWordLSBFromNat 2 3) = (3 : Fin 4) := by
    simpa using qft_index_word 2 (3 : Fin 4)
  have h1 : q1LSBQFTIndex 2 (booleanWordLSBFromNat 2 1) = (1 : Fin 4) := by
    simpa using qft_index_word 2 (1 : Fin 4)
  rw [h3, h1]
  norm_num [QFTMatrix, qft_four_root]
  ring


-- Complex phases distinguish positive QFT and its actual paid adjoint.
example : reflectionProgramMatrix (q1LSBQFTSteps 2)
    (booleanWordLSBFromNat 2 1) (booleanWordLSBFromNat 2 1) = Complex.I/2 := by
  rw [(q1_lsb_qft_positive_matrix 2).1]
  exact qft_phase1
example : reflectionProgramMatrix (q1LSBQFTSteps 2)
    (booleanWordLSBFromNat 2 3) (booleanWordLSBFromNat 2 1) = -Complex.I/2 := by
  rw [(q1_lsb_qft_positive_matrix 2).1]
  exact qft_phase3
example : reflectionProgramMatrix (q1LSBQFTAdjointSteps 2)
    (booleanWordLSBFromNat 2 1) (booleanWordLSBFromNat 2 1) = -Complex.I/2 := by
  rw [(q1_lsb_qft_adjoint 2).2.2.1]
  change star (q1LSBQFTTarget 2 (booleanWordLSBFromNat 2 1)
    (booleanWordLSBFromNat 2 1)) = _
  rw [qft_phase1]
  simp

#print axioms q1_lsb_qft_compiler
#print axioms q1_lsb_qft_resources
#print axioms q1_lsb_qft_positive_matrix
#print axioms q1_lsb_qft_adjoint
#print axioms q1_lsb_qft_error_transport

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

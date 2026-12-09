import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredCoherentError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Strict consumers of the actual word on arbitrary coherent raw parameters,
targets and references, with all physical output rows. Equal fractions retain
distinct original encodings and no parameter-count factor enters the bound. -/
namespace Qatlib.CouplingCPRegisteredCoherentRegression
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredFrame
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
attribute [local irreducible] RegisteredArithmetic.arithmetic width full

-- The input embedding is isometric without a supplied normalization proof.
example (w b : ℕ) (hb : 0<b) :
    (allInputs w b hb).conjTranspose*allInputs w b hb=1 := allInputs_gram w b hb

-- Arbitrary joint input, including entangled parameters/target/reference;
-- no output projection, success/cleanup certificate or normalization premise.
example {R : Type} [Fintype R] [DecidableEq R] (w b : ℕ) (hb : 0<b) (hb2 : 2≤b)
    (ψ : Qatlib.Foundations.PureStateMath.QState ((Bool × LegalRaw w) × R)) :
    ‖toEuclidean_fromVec
      (((finiteCodeWordMatrix (width w b hb) (full w b hb)*allInputs w b hb-allIdeal w b hb) ⊗ₖ
        (1 : Matrix R R ℂ)) *ᵥ ψ)‖≤
      (12/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  exact (l2_norm_mulVec_fromVec_le _ ψ).trans
    (mul_le_mul_of_nonneg_right (all_reference_error w b hb hb2) (norm_nonneg _))

-- Two raw words with equal probability: 1/2 and nonreduced 2/4.
def fractionBits : Fin 2 → Reg 6 := ![
  ![true,false,false,false,true,false],
  ![false,true,false,false,false,true]]
def fractionRaw (r : Fin 2) : LegalRaw 3 := ⟨fractionBits r,by
  fin_cases r <;> constructor <;> decide⟩

example (r : Fin 2) : probability 3 (fractionRaw r).val=(1/2 : ℚ) := by
  have hl : booleanWordLSBValue 3 (booleanWordAdderLeft 3 (fractionRaw r).val)=(![1,2] r : ℕ) := by
    fin_cases r <;> decide
  have hr : booleanWordLSBValue 3 (booleanWordAdderRight 3 (fractionRaw r).val)=(![2,4] r : ℕ) := by
    fin_cases r <;> decide
  unfold probability
  rw [hl,hr]
  fin_cases r <;> norm_num

example : fractionRaw 0 ≠ fractionRaw 1 := by
  intro h
  have he := congrArg (fun x : LegalRaw 3 => x.val 0) h
  change true=false at he
  cases he

-- Equal fractions remain orthogonal physical columns, for either target pair.
example (b : ℕ) (hb : 0<b) (t u : Bool) :
    ((allInputs 3 b hb).conjTranspose*allInputs 3 b hb) (t,fractionRaw 0) (u,fractionRaw 1)=0 := by
  rw [allInputs_gram,Matrix.one_apply]
  have hn : (t,fractionRaw 0)≠(u,fractionRaw 1) := by
    intro h
    have he := congrArg (fun v : Bool × LegalRaw 3 => v.2.val 0) h
    change true=false at he
    cases he
  exact ite_eq_right hn

end Qatlib.CouplingCPRegisteredCoherentRegression

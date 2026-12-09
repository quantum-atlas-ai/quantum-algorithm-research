import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPatternIdeal
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Fees and one endpoint for the actual paid two-test wrapper -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

def patternCost {N : ℕ} (cs : List (Fin N)) (value : ℕ) : ℕ :=
  2 * (patternNegative cs value).length + mcxCost cs.length

def patternControlledCost {q N : ℕ} (p : ℚ) (nc ns : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) : ℕ :=
  2 * patternCost cs value + controlledRationalRotationCost p nc ns label flag target ws

theorem patternCost_le {N : ℕ} (cs : List (Fin N)) (value : ℕ) :
    patternCost cs value ≤ 32 * cs.length + 1 := by
  have hn := (patternNegative_sublist cs value).length_le
  unfold patternCost mcxCost
  split <;> omega

theorem patternControlledCode_length {q N : ℕ} (p : ℚ) (nc ns : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hw : cs.length-2 ≤ ws.length) :
    (patternControlledCode p nc ns label c extra flag target cs value ws).length =
      patternControlledCost p nc ns label flag target cs value ws := by
  simp only [patternControlledCode, List.length_append, patternCode_length c cs value ws hw,
    controlledRationalRotationCode_length, patternControlledCost, patternCost]
  omega

/-- Literal tests are charged even when p=0. A zero-parent subtree is
skipped by the request scheduler, outside this live-request endpoint. -/
theorem patternControlled_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q) (nc ns : Bool)
    (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag target : Fin N) (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (htest : (c :: (cs ++ ws)).Nodup) (hw : q-1 ≤ ws.length) (hwt : cs.length-1 ≤ ws.length) :
    finiteWordLegal N (patternControlledCode p nc ns label c extra flag target cs value ws) = true ∧
    finiteCodeWordMatrix N (patternControlledCode p nc ns label c extra flag target cs value ws) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (patternControlledCode p nc ns label c extra flag target cs value ws)) = 0 ∧
    GateCount (finiteCodeCircuit N (patternControlledCode p nc ns label c extra flag target cs value ws)) =
      patternControlledCost p nc ns label flag target cs value ws ∧
    patternControlledCost p nc ns label flag target cs value ws ≤
      2*(32*cs.length+1) + 17*(36*q*(32*q+1)+134*q+186) ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (patternControlledCode p nc ns label c extra flag target cs value ws) -
      patternIdealMatrix c cs value ws target (realRotation (signedRoot nc (1-p)) (signedRoot ns p))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2^q : ℕ) : ℝ) := by
  have hm := (controlledRationalRotation_endpoint (R := R) p hp hp1 hq nc ns label hinj
    c extra flag target ws hd hw).1
  have ht := patternCode_legal c cs value ws htest (by omega)
  have hl : finiteWordLegal N (patternControlledCode p nc ns label c extra flag target cs value ws) = true := by
    simp only [patternControlledCode, finiteWordLegal, List.all_append]
    rw [show (patternCode c cs value ws).all (finiteCodeLegal N) = true from ht,
      show (controlledRationalRotationCode p nc ns label c extra flag target ws).all
        (finiteCodeLegal N) = true from hm]
    rfl
  refine ⟨hl, (finite_code_word_determinant_invariant N _ hl).1,
    (finiteCodeCircuit_counts N _).1, ?_, ?_,
    patternControlled_physical_reference_error p hp hp1 hq nc ns label hinj
      c extra flag target cs value ws hd htest hw hwt⟩
  · rw [(finiteCodeCircuit_counts N _).2, patternControlledCode_length p nc ns label c extra flag target cs value ws (by omega)]
  · exact Nat.add_le_add (Nat.mul_le_mul_left 2 (patternCost_le cs value))
      (controlledRationalRotationCost_le p nc ns label c extra flag target ws hw)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

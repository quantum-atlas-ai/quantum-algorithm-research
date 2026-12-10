import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicControlledError
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNativeResources
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # One actual controlled rational request: semantics, error and fees -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

def controlledRationalRotationCost {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N)) : ℕ :=
  ((nativeRationalRotation p negativeC negativeS label flag target ws).map nativeControlCost).sum

theorem controlledRationalRotationCode_length {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N)) :
    (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws).length =
      controlledRationalRotationCost p negativeC negativeS label flag target ws :=
  nativeControl_length c extra _

theorem controlledRationalRotationCost_le {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N))
    (hw : q - 1 ≤ ws.length) :
    controlledRationalRotationCost p negativeC negativeS label flag target ws ≤
      17 * (36 * q * (32 * q + 1) + 134 * q + 186) := by
  have h := nativeControl_length_le c extra
    (nativeRationalRotation p negativeC negativeS label flag target ws)
  rw [← controlledRationalRotationCode_length p negativeC negativeS label c extra flag target ws]
  rw [nativeRationalRotation_lower, rationalRotationCode_length p negativeC negativeS label flag target ws hw] at h
  exact h.trans (Nat.mul_le_mul_left 17 (rationalRotationCost_le p negativeC negativeS label))

theorem controlledRationalRotation_extra_clean {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (x y : Reg N) (hx : x extra = false) (hy : y extra ≠ false) :
    finiteCodeWordMatrix N
      (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws) y x = 0 :=
  nativeControl_extra_clean c extra _
    (nativeRationalRotation_admissible p negativeC negativeS label c extra flag target ws hd hw) x y hx hy

/-- Actual positively lowered coherent control, with exact native histogram
fees and the physical/reference approximation bound in one endpoint. -/
theorem controlledRationalRotation_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (negativeC negativeS : Bool) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag target : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    finiteWordLegal N (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws) = true ∧
    finiteCodeWordMatrix N
      (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws) ∈
        Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N
      (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws)) = 0 ∧
    GateCount (finiteCodeCircuit N
      (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws)) =
        controlledRationalRotationCost p negativeC negativeS label flag target ws ∧
    controlledRationalRotationCost p negativeC negativeS label flag target ws ≤
      17 * (36 * q * (32 * q + 1) + 134 * q + 186) ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws) -
      coherentMatrix c (wireGate N target
        (realRotation (signedRoot negativeC (1 - p)) (signedRoot negativeS p)))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2 ^ q : ℕ) : ℝ) := by
  have hl := nativeControl_legal c extra _
    (nativeRationalRotation_admissible p negativeC negativeS label c extra flag target ws hd hw)
  refine ⟨hl, (finite_code_word_determinant_invariant N _ hl).1,
    (finiteCodeCircuit_counts N _).1, ?_,
    controlledRationalRotationCost_le p negativeC negativeS label c extra flag target ws hw,
    controlledRationalRotation_physical_reference_error p hp hp1 hq negativeC negativeS label hinj
      c extra flag target ws hd hw⟩
  rw [(finiteCodeCircuit_counts N _).2,
    controlledRationalRotationCode_length p negativeC negativeS label c extra flag target ws]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

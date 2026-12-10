import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicRationalRotation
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

/-! Strict actual-data and whole-program consumers. No numerical error
certificate is an input; probabilities and sign bits determine the word. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPRationalRotation
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped Classical Matrix.Norms.L2Operator Kronecker

example (h : ℕ) (p : ℚ) (hp : 0 ≤ p) :
    (Nat.sqrt (h ^ 2 * p.num.toNat / p.den) : ℝ) ≤ (h : ℝ) * Real.sqrt (p : ℝ) ∧
      (h : ℝ) * Real.sqrt (p : ℝ) < (Nat.sqrt (h ^ 2 * p.num.toNat / p.den) : ℝ) + 1 :=
  rootCount_bounds h p hp

example {R : Type*} [Fintype R] [DecidableEq R] {q N : ℕ}
    (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (negativeC negativeS : Bool) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) :
    finiteWordLegal N (rationalRotationCode p negativeC negativeS label flag target work) = true ∧
    finiteCodeWordMatrix N (rationalRotationCode p negativeC negativeS label flag target work) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (rationalRotationCode p negativeC negativeS label flag target work)) = 0 ∧
    GateCount (finiteCodeCircuit N (rationalRotationCode p negativeC negativeS label flag target work)) =
      rationalRotationCost p negativeC negativeS label ∧
    rationalRotationCost p negativeC negativeS label ≤ 36 * q * (32 * q + 1) + 134 * q + 186 ∧
    ‖((finiteCodeWordMatrix N (rationalRotationCode p negativeC negativeS label flag target work) -
      wireGate N target (realRotation
        (if negativeC then -Real.sqrt ((1 - p : ℚ) : ℝ) else Real.sqrt ((1 - p : ℚ) : ℝ))
        (if negativeS then -Real.sqrt (p : ℝ) else Real.sqrt (p : ℝ)))).submatrix
        id (Subtype.val : WorkBasis flag work → Reg N) * workZeroProjector label flag work) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤ 12 / ((2 ^ q : ℕ) : ℝ) :=
  rationalRotation_endpoint p hp hp1 hq negativeC negativeS label hinj flag target work hd hw

-- The odd repair selects u when it is nonzero, also for negative u;
-- otherwise it selects the necessarily nonzero v, also for negative v.
example : parityRepair 3 2 = (2, 2) := by decide +kernel
example : parityRepair (-3) 2 = (-2, 2) := by decide +kernel
example : parityRepair 0 3 = (0, 2) := by decide +kernel
example : parityRepair 0 (-3) = (0, -2) := by decide +kernel
example : parityRepair (-1) 1 = (-1, 1) := by decide +kernel
example : rationalPair (1 / 9) 2 true false = (0, 0) := by decide +kernel
example : rationalPair (576 / 625) 2 false true = (0, 0) := by decide +kernel
example : (rationalE0 (576 / 625) 2 false false,
    rationalE1 (576 / 625) 2 false false, rationalE2 (576 / 625) 2 false false) = (2, 4, 4) := by
  decide +kernel
example : rationalPair (1 / 2) 2 true false = (-1, 1) := by decide +kernel
example : rationalPair 0 3 false true = (4, 0) := by decide +kernel
example : rationalPair 1 3 true true = (0, -4) := by decide +kernel

private def label (i : Fin 2) : Fin 6 := if i.val = 0 then 1 else 3
private theorem layout :
    ((2 : Fin 6) :: 0 :: ((List.finRange 2).map label ++ [4, 5])).Nodup := by decide +kernel

example : GateCount (finiteCodeCircuit 6 (rationalRotationCode (1 / 2) false false label 0 2 [4, 5])) = 394 := by
  rw [(finiteCodeCircuit_counts 6 _).2, rationalRotationCode_length _ _ _ _ _ _ _ (by decide)]
  decide +kernel

example : rationalRotationCode 0 false true label 0 2 [4, 5] = [] := by decide +kernel
example : (rationalRotationCode 0 true false label 0 2 [4, 5]).length = 10 := by decide +kernel
example : rationalRotationCode 1 true true label 0 2 [4, 5] =
    [.x 2, .t 2, .t 2, .t 2, .t 2] := by decide +kernel
example : finiteWordLegal 6 (rationalRotationCode (576 / 625) true true label 0 2 [4, 5]) = true :=
  rationalRotationCode_legal _ _ _ _ _ _ _ layout (by decide)

end Tests.CouplingCPRationalRotation

import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPatternResources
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

/-! Strict consumers of the actual paid outer test/control/uncompute.
The ideal action and the all-output physical bound have distinct hypotheses.
Exact actual auxiliary reset and the whole-row hybrid remain separate bridges. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped Classical Matrix.Norms.L2Operator Kronecker

example {N : ℕ} (c : Fin N) (cs : List (Fin N)) (v : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (x : Reg N) (hx : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (patternCode c cs v ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x c (x c ^^ patternMatches cs v x)) :=
  patternCode_action c cs v ws hd hw x hx

example {N : ℕ} (c target : Fin N) (cs : List (Fin N)) (v : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hct : c ≠ target) (htcs : target ∉ cs) (htws : target ∉ ws)
    (hw : cs.length-1 ≤ ws.length) (A : Matrix Bool Bool ℂ) (x : Reg N)
    (hc : x c = false) (hx : ∀ w ∈ ws, x w = false) :
    ApplyGate (patternMatrix c cs v ws * coherentMatrix c (wireGate N target A) *
      patternMatrix c cs v ws) (Qatlib.Foundations.PureStateMath.Ket x) =
      if patternMatches cs v x then ApplyGate (wireGate N target A) (Qatlib.Foundations.PureStateMath.Ket x) else Qatlib.Foundations.PureStateMath.Ket x :=
  patternIdealMatrix_action c target cs v ws hd hct htcs htws hw A x hc hx

example {R : Type*} [Fintype R] [DecidableEq R] {q N : ℕ}
    (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q) (nc ns : Bool)
    (label : Fin q → Fin N) (hinj : Function.Injective label) (c extra flag target : Fin N)
    (cs : List (Fin N)) (v : ℕ) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (htest : (c :: (cs ++ ws)).Nodup) (hw : q-1 ≤ ws.length) (hwt : cs.length-1 ≤ ws.length) :
    finiteWordLegal N (patternControlledCode p nc ns label c extra flag target cs v ws) = true ∧
    finiteCodeWordMatrix N (patternControlledCode p nc ns label c extra flag target cs v ws) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (patternControlledCode p nc ns label c extra flag target cs v ws)) = 0 ∧
    GateCount (finiteCodeCircuit N (patternControlledCode p nc ns label c extra flag target cs v ws)) =
      2*patternCost cs v + controlledRationalRotationCost p nc ns label flag target ws ∧
    2*patternCost cs v + controlledRationalRotationCost p nc ns label flag target ws ≤
      2*(32*cs.length+1) + 17*(36*q*(32*q+1)+134*q+186) ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (patternControlledCode p nc ns label c extra flag target cs v ws) -
      patternMatrix c cs v ws * coherentMatrix c (wireGate N target
        (realRotation (signedRoot nc (1-p)) (signedRoot ns p))) * patternMatrix c cs v ws) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2^q : ℕ) : ℝ) :=
  patternControlled_endpoint p hp hp1 hq nc ns label hinj c extra flag target cs v ws hd htest hw hwt

example {N : ℕ} (c : Fin N) (cs : List (Fin N)) (v : ℕ) (ws : List (Fin N)) :
    nativeLower (nativeMasked c cs (patternNegative cs v) ws).reverse = patternCode c cs v ws :=
  patternCode_native_inverse c cs v ws

private def labels : Fin 2 → Fin 8 := fun i => ⟨i.val, by omega⟩
example : (patternControlledCode 0 false false labels 2 3 4 5 [6] 0 [7]).length = 6 := by decide +kernel
example : (patternControlledCode 1 false false labels 2 3 4 5 [6] 0 [7]).length = 10 := by decide +kernel
example : (patternControlledCode 0 true false labels 2 3 4 5 [6] 0 [7]).length = 14 := by decide +kernel
example : (patternControlledCode 0 false false labels 2 3 4 5 [] 100 [7]).length = 2 := by decide +kernel
example {N : ℕ} (x : Reg N) : patternMatches [] 100 x = true := by rfl
-- Only the two low bits of v are tested; v need not encode an in-range integer.
example : patternMatches ([0,1] : List (Fin 2)) 4 (fun _ => false) = true := by decide +kernel
example : patternMatches ([0,1] : List (Fin 2)) 1 (fun i => i = 0) = true := by decide +kernel
example : patternMatches ([1,0] : List (Fin 2)) 1 (fun i => i = 0) = false := by decide +kernel

end Tests.CouplingCPDyadicPattern

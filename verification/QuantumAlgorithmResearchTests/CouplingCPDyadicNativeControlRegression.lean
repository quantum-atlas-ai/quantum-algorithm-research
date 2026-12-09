import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicControlledRotation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict consumers: actual native control, all output/reference error,
paid positive lowering, and the dirty-extra counterexample. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicNativeControl
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

example {N : ℕ} (c extra : Fin N) (word : List (NativeGate N))
    (hd : NativeAdmissible c extra word) (x y : Reg N) (he : x extra = false) :
    finiteCodeWordMatrix N (nativeControl c extra word) y x =
      if x c then finiteCodeWordMatrix N (nativeLower word) y x else
        (1 : Matrix (Reg N) (Reg N) ℂ) y x := nativeControl_columns c extra word hd x y he

example {R : Type*} [Fintype R] [DecidableEq R] {q N : ℕ}
    (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (nc ns : Bool) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag target : Fin N) (work : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) :
    ‖(workColumns flag work (finiteCodeWordMatrix N
      (controlledRationalRotationCode p nc ns label c extra flag target work) -
      coherentMatrix c (wireGate N target (realRotation (signedRoot nc (1-p)) (signedRoot ns p)))) *
      workZeroProjector label flag work * workExtraProjector flag work extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2 ^ q : ℕ) : ℝ) :=
  (controlledRationalRotation_endpoint (R := R) p hp hp1 hq nc ns label hinj c extra flag target work hd hw).2.2.2.2.2

example {q N : ℕ} (p : ℚ) (nc ns : Bool) (label : Fin q → Fin N)
    (c extra flag target : Fin N) (work : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (x y : Reg N) (hx : x extra = false) (hy : y extra ≠ false) :
    finiteCodeWordMatrix N (controlledRationalRotationCode p nc ns label c extra flag target work) y x = 0 :=
  controlledRationalRotation_extra_clean p nc ns label c extra flag target work hd hw x y hx hy

private def label (i : Fin 2) : Fin 8 := ⟨i.val+4, by omega⟩
private theorem layout :
    ((0 : Fin 8) :: 1 :: 2 :: 3 :: ((List.finRange 2).map label ++ [6,7])).Nodup := by decide +kernel

example : controlledRationalRotationCost 0 true false label 3 2 [6,7] = 8 := by decide +kernel
example : controlledRationalRotationCost 1 false false label 3 2 [6,7] = 4 := by decide +kernel
example : controlledRationalRotationCost 1 false true label 3 2 [6,7] = 4 := by decide +kernel

-- Keeping the native global minus changes the coherent control phase.
example (x y : Reg 8) (he : x 1 = false) :
    finiteCodeWordMatrix 8 (controlledRationalRotationCode 0 true false label 0 1 3 2 [6,7]) y x =
      if x 0 then -(1 : Matrix (Reg 8) (Reg 8) ℂ) y x else (1 : Matrix (Reg 8) (Reg 8) ℂ) y x := by
  have h := controlledRationalRotation_columns 0 true false label 0 1 3 2 [6,7] layout (by decide) x y he
  simpa [rationalRotationCode, endpointZeroCode, minusCode_matrix] using h

private def dirty : Reg 5 := fun w => decide (w = 1 ∨ w = 3)

-- c=0, extra=1, a=0, b=1: the middle Toffoli flips t despite inactive c.
-- Thus the extra-zero input projection cannot be removed from the theorem.
example : ApplyGate (finiteCodeWordMatrix 5 (controlledCCXCode (0 : Fin 5) 1 2 3 4)) (Qatlib.Foundations.PureStateMath.Ket dirty) =
    Qatlib.Foundations.PureStateMath.Ket (Function.update dirty 4 true) := by
  rw [controlledCCXCode, finiteWordMatrix_append, finiteWordMatrix_append,
    applyGate_mul, applyGate_mul,
    nativeToffoli_action (0 : Fin 5) 2 1 (by decide) (by decide) (by decide),
    nativeToffoli_action (1 : Fin 5) 3 4 (by decide) (by decide) (by decide),
    nativeToffoli_action (0 : Fin 5) 2 1 (by decide) (by decide) (by decide)]
  congr 1
  ext w
  fin_cases w <;> decide +kernel

end Tests.CouplingCPDyadicNativeControl

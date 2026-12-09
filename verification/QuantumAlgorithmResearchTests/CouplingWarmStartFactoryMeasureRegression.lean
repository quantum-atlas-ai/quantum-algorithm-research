import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeMeasure
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker
set_option autoImplicit false

/-! Independent consumers of physical g-only measurement and ordinary discard.
The comparator/prepare/unprepare preceding this good word remains source-level.
Initialization frames and append/trace semantics do not prove native reset or
hardware width, total host cost, or full program/tape correspondence. -/
namespace IndependentNativeMeasureAudit

/-- Literal physical good projector, initialized source frame, native word,
and ordinary full partial trace. X has no positivity or normalization premise. -/
theorem raw_physical_single_good_success (h : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    let U := finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h)
    let J : Matrix (Reg (factoryNativeWidth h)) (FactoryBasis h) ℂ :=
      fun y z => if y=factoryNativeCleanInput h (factorySourceBaseInput h z false) then 1 else 0
    let P : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ :=
      Matrix.diagonal (fun y => if y (factoryNativeGood h)=true then 1 else 0)
    Matrix.traceRight (relabelGate (factoryNativeLabelSplit h)
      (P * (U * (J * X * Jᴴ) * Uᴴ) * Pᴴ)) =
      factorySuccessSelection h * X * (factorySuccessSelection h)ᴴ := by
  exact factoryNativeGood_success_branch h X

/-- The complement is paid with its actual full complex trace, including
trace-zero off-diagonal inputs and subnormalized inputs. -/
theorem raw_physical_failure_trace (h : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    let U := finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h)
    let J := factoryNativeSourceFrame h
    let P : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ :=
      Matrix.diagonal (fun y => if y (factoryNativeGood h)=false then 1 else 0)
    Matrix.trace (P * (U * (J * X * Jᴴ) * Uᴴ) * Pᴴ) =
      Matrix.trace (factoryFailureProjector h * X * (factoryFailureProjector h)ᴴ) := by
  exact factoryNativeGood_failure_branch_trace h X

/-- Label split really keeps wire0 and discards each other physical wire. -/
theorem full_label_split (h : ℕ) (y : Reg (factoryNativeWidth h)) :
    (factoryNativeLabelSplit h y).1 = y ⟨0,by unfold factoryNativeWidth; omega⟩ ∧
    ∀ i : Fin (h+2+(h-1)), (factoryNativeLabelSplit h y).2 i =
      y ⟨i.val+1,by have := i.isLt; unfold factoryNativeWidth; omega⟩ := by
  exact ⟨rfl,fun _ => rfl⟩

/-- Explicit append-fresh-source/trace-old-physical-bank continuation. -/
theorem literal_fresh_continuation (h : ℕ)
    (R : MatrixMap (FactoryBasis h) Bool ℂ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    let Y := factoryNativeGoodRun h X
    let P := factoryNativeGoodProjector h false
    factoryNativeMeasureKeepLabel h true Y +
      R (Matrix.traceLeft ((P * Y * Pᴴ) ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))) =
      factorySuccessSelection h * X * (factorySuccessSelection h)ᴴ +
        Matrix.trace (factoryFailureProjector h * X * (factoryFailureProjector h)ᴴ) •
          R (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) := by
  exact factoryNativeMeasuredContinue_eq h R X

/-- Full original retry consumer. The prefix is explicitly still source-level;
only the good word/physical measurement/fresh continuation is native here. -/
theorem raw_original_retry (h : ℕ) (A : Bool → ℕ) (L : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    let V := factoryAttemptGate h A
    let Y := factoryNativeGoodRun h (V * X * Vᴴ)
    let P := factoryNativeGoodProjector h false
    factoryNativeMeasureKeepLabel h true Y +
      factoryRetryProgram h A L
        (Matrix.traceLeft ((P * Y * Pᴴ) ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))) =
      factoryRetryProgram h A (L+1) X := by
  exact factoryNativeMeasuredContinue_retry h A L X

/-- The zero-reference event alone would not distinguish a missing reversal.
These direct nonzero wire reads do. -/
theorem h3_actual_source_wire_order :
    let x := factoryNativeSourceInput 3 ((false,![true,false,false]),true)
    x ⟨1,by decide⟩=false ∧ x ⟨2,by decide⟩=false ∧ x ⟨3,by decide⟩=true := by
  with_unfolding_all decide

theorem h3_reverse_source_wire_order :
    let x := factoryNativeSourceInput 3 ((true,![false,false,true]),false)
    x ⟨0,by decide⟩=true ∧ x ⟨1,by decide⟩=true ∧
      x ⟨2,by decide⟩=false ∧ x ⟨3,by decide⟩=false ∧
      x ⟨4,by decide⟩=false ∧ x ⟨5,by decide⟩=false := by
  with_unfolding_all decide

/-- Imaginary label coherence survives; full basis measurement would give zero. -/
theorem h1_imaginary_success_coherence :
    factoryNativeMeasureKeepLabel 1 true (factoryNativeGoodRun 1
      (Matrix.single ((false,ZeroStr 1),true) ((true,ZeroStr 1),true) Complex.I)) =
      Matrix.single false true Complex.I := by
  rw [factoryNativeGood_success_branch]
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,factorySuccessSelection,Matrix.single,ite_and,eq_comm]

/-- Nonzero reference is rejected even with f=true. -/
theorem h1_nonzero_reference_reject :
    let X : Matrix (FactoryBasis 1) (FactoryBasis 1) ℂ :=
      Matrix.single ((true,![true]),true) ((true,![true]),true) 1
    factoryNativeMeasureKeepLabel 1 true (factoryNativeGoodRun 1 X)=0 ∧
      Matrix.trace (factoryNativeGoodProjector 1 false * factoryNativeGoodRun 1 X *
        (factoryNativeGoodProjector 1 false)ᴴ)=1 := by
  dsimp only
  have hx : (![true] : Reg 1) ≠ ZeroStr 1 := by decide
  constructor
  · rw [factoryNativeGood_success_branch]
    ext b c
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,factorySuccessSelection,Matrix.single,ite_and,hx]
  · rw [factoryNativeGood_failure_mass,Matrix.trace_mul_comm,Matrix.trace_single_mul]
    simp [factoryFailureProjector,factoryGoodProjector,Matrix.mul_apply,
      Matrix.conjTranspose_apply,factorySuccessSelection,hx]

/-- Reference zero is rejected when f=false. -/
theorem h1_false_flag_reject :
    let X : Matrix (FactoryBasis 1) (FactoryBasis 1) ℂ :=
      Matrix.single ((false,ZeroStr 1),false) ((false,ZeroStr 1),false) 1
    factoryNativeMeasureKeepLabel 1 true (factoryNativeGoodRun 1 X)=0 ∧
      Matrix.trace (factoryNativeGoodProjector 1 false * factoryNativeGoodRun 1 X *
        (factoryNativeGoodProjector 1 false)ᴴ)=1 := by
  dsimp only
  constructor
  · rw [factoryNativeGood_success_branch]
    ext b c
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,factorySuccessSelection,Matrix.single]
  · rw [factoryNativeGood_failure_mass,Matrix.trace_mul_comm,Matrix.trace_single_mul]
    simp [factoryFailureProjector,factoryGoodProjector,Matrix.mul_apply,
      Matrix.conjTranspose_apply,factorySuccessSelection]

/-- Failure mass remains I on I times a rejected matrix unit. Thus it is
neither normalized to one nor incorrectly computed as 1-success mass. -/
theorem h1_imaginary_failure_mass :
    Matrix.trace (factoryNativeGoodProjector 1 false * factoryNativeGoodRun 1
      (Matrix.single ((false,ZeroStr 1),false) ((false,ZeroStr 1),false) Complex.I) *
      (factoryNativeGoodProjector 1 false)ᴴ)=Complex.I := by
  rw [factoryNativeGood_failure_mass,Matrix.trace_mul_comm,Matrix.trace_single_mul]
  simp [factoryFailureProjector,factoryGoodProjector,Matrix.mul_apply,
    Matrix.conjTranspose_apply,factorySuccessSelection]

end IndependentNativeMeasureAudit

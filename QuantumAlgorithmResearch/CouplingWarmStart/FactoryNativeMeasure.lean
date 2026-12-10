import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeMCX
import QuantumAlgorithmResearch.CouplingWarmStart.FactoryInstrument
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Physical single-good-bit measurement of the actual native good word.
The source reference coordinates are reversed into little-endian wire order.
Discard means a full ordinary partial trace, never clean-output projection. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker
set_option autoImplicit false

/-- Source coordinates placed on the physical base wires. The reference
reversal is necessary for later unsigned-threshold correspondence. -/
def factorySourceBaseInput (h : ℕ) (z : FactoryBasis h) (g : Bool) : Reg (h+3) :=
  fun w => if h0 : w.val=0 then z.1.1
    else if hw : w.val<h+1 then z.1.2 ⟨h-w.val,by omega⟩
    else if w.val=h+1 then z.2 else g

private theorem source_base_label (h : ℕ) (z : FactoryBasis h) (g : Bool) :
    factorySourceBaseInput h z g ⟨0,by omega⟩=z.1.1 := by
  simp [factorySourceBaseInput]

theorem factorySourceBaseInput_ref (h : ℕ) (z : FactoryBasis h) (g : Bool) (i : Fin h) :
    factorySourceBaseInput h z g ⟨i.val+1,by omega⟩=z.1.2 i.rev := by
  have hi := i.isLt
  simp [factorySourceBaseInput, show i.val+1<h+1 by omega, Fin.rev]

private theorem source_base_flag (h : ℕ) (z : FactoryBasis h) (g : Bool) :
    factorySourceBaseInput h z g ⟨h+1,by omega⟩=z.2 := by
  simp [factorySourceBaseInput]

private theorem source_base_good (h : ℕ) (z : FactoryBasis h) (g : Bool) :
    factorySourceBaseInput h z g ⟨h+2,by omega⟩=g := by
  simp [factorySourceBaseInput,show ¬h+2<h+1 by omega]

/-- The actual source event, independent of the coherent label. -/
def factorySourceGoodEvent (h : ℕ) (z : FactoryBasis h) : Bool :=
  z.2 && decide (z.1.2=ZeroStr h)

private theorem source_base_event (h : ℕ) (z : FactoryBasis h) (g : Bool) :
    factoryGoodBaseEvent h (factorySourceBaseInput h z g)=factorySourceGoodEvent h z := by
  change (factorySourceBaseInput h z g ⟨h+1,by omega⟩ &&
    (List.ofFn (fun i : Fin h => (⟨i.val+1,by omega⟩ : Fin (h+3)))).all
      (fun w => !(factorySourceBaseInput h z g w))) = _
  rw [source_base_flag]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_ofFn,decide_eq_true_eq]
  constructor
  · intro H
    funext i
    have hi := H ⟨i.rev.val+1,by omega⟩ ⟨i.rev,rfl⟩
    rw [factorySourceBaseInput_ref] at hi
    simpa only [Fin.rev_rev,Bool.not_eq_true_eq_eq_false,ZeroStr] using hi
  · intro H w hw
    obtain ⟨i,rfl⟩ := hw
    rw [factorySourceBaseInput_ref,H]
    rfl

private theorem source_base_update (h : ℕ) (z : FactoryBasis h) (g v : Bool) :
    Function.update (factorySourceBaseInput h z g) (factoryGoodBaseTarget h) v =
      factorySourceBaseInput h z v := by
  funext w
  by_cases hw : w=factoryGoodBaseTarget h
  · subst w
    rw [Function.update_self]
    exact (source_base_good h z v).symm
  · rw [Function.update_of_ne hw]
    have hv : w.val≠h+2 := fun he => hw (Fin.ext he)
    dsimp [factorySourceBaseInput]
    split_ifs with h0 hr hf
    · rfl
    · rfl
    · rfl
    · exfalso
      have := w.isLt
      omega

/-- Actual physical input: append good=false and clean scratch to the whole
source register, preserving every source amplitude and off-diagonal entry. -/
def factoryNativeSourceInput (h : ℕ) (z : FactoryBasis h) : Reg (factoryNativeWidth h) :=
  factoryNativeCleanInput h (factorySourceBaseInput h z false)

def factoryNativeGoodOutput (h : ℕ) (z : FactoryBasis h) : Reg (factoryNativeWidth h) :=
  factoryNativeCleanInput h (factorySourceBaseInput h z (factorySourceGoodEvent h z))

noncomputable def factoryNativeSourceFrame (h : ℕ) :
    Matrix (Reg (factoryNativeWidth h)) (FactoryBasis h) ℂ :=
  fun y z => if y=factoryNativeSourceInput h z then 1 else 0

noncomputable def factoryNativeGoodOutputFrame (h : ℕ) :
    Matrix (Reg (factoryNativeWidth h)) (FactoryBasis h) ℂ :=
  fun y z => if y=factoryNativeGoodOutput h z then 1 else 0

/-- This is the actual word, including native phases, on the source input
with correctly reversed reference wires. -/
theorem factoryGoodFlagWord_source_basis (h : ℕ) (z : FactoryBasis h) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (factoryGoodFlagWord h))
        (Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput h z)) = Qatlib.Foundations.PureStateMath.Ket (factoryNativeGoodOutput h z) := by
  rw [factoryNativeSourceInput,factoryGoodFlagWord_clean_basis]
  unfold factoryGoodBaseCopy
  have hg : factorySourceBaseInput h z false (factoryGoodBaseTarget h)=false :=
    source_base_good h z false
  rw [hg,source_base_event,Bool.false_xor,source_base_update]
  rfl

/-- Literal native word times its explicit source initialization frame. -/
theorem factoryGoodFlagWord_source_intertwine (h : ℕ) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h) *
      factoryNativeSourceFrame h = factoryNativeGoodOutputFrame h := by
  ext y z
  have he := congrFun (factoryGoodFlagWord_source_basis h z) y
  simpa [finite_phase_word_run,ApplyGate,Qatlib.Foundations.PureStateMath.Ket,Matrix.mulVec,dotProduct,
    Matrix.mul_apply,factoryNativeSourceFrame,factoryNativeGoodOutputFrame,
    ite_mul,mul_ite] using he

private theorem source_base_data_injective (h : ℕ) (z z' : FactoryBasis h) (g g' : Bool)
    (he : factorySourceBaseInput h z g=factorySourceBaseInput h z' g') : z=z' := by
  have hb := congrFun he ⟨0,by omega⟩
  have hf := congrFun he ⟨h+1,by omega⟩
  rw [source_base_label,source_base_label] at hb
  rw [source_base_flag,source_base_flag] at hf
  have hx : z.1.2=z'.1.2 := by
    funext i
    have hi := congrFun he (⟨i.rev.val+1,by omega⟩ : Fin (h+3))
    rw [factorySourceBaseInput_ref,factorySourceBaseInput_ref] at hi
    simpa only [Fin.rev_rev] using hi
  exact Prod.ext (Prod.ext hb hx) hf

theorem factoryNativeSourceInput_injective (h : ℕ) :
    Function.Injective (factoryNativeSourceInput h) := by
  intro z z' he
  exact source_base_data_injective h z z' false false ((factoryNativeCleanInput_injective h) he)

theorem factoryNativeGoodOutput_injective (h : ℕ) :
    Function.Injective (factoryNativeGoodOutput h) := by
  intro z z' he
  exact source_base_data_injective h z z' _ _ ((factoryNativeCleanInput_injective h) he)

theorem factoryNativeSourceFrame_isometry (h : ℕ) :
    (factoryNativeSourceFrame h)ᴴ * factoryNativeSourceFrame h=1 := by
  ext x y
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,factoryNativeSourceFrame,
    Matrix.one_apply,(factoryNativeSourceInput_injective h).eq_iff,eq_comm]

private def nativeLabelAssemble (h : ℕ) (p : Bool × Reg (h+2+(h-1))) :
    Reg (factoryNativeWidth h) :=
  fun w => if h0 : w.val=0 then p.1 else
    p.2 ⟨w.val-1,by have := w.isLt; unfold factoryNativeWidth at this; omega⟩

/-- Actual wire-zero label versus every other physical wire. This is a
coordinate equivalence for the full output, not a clean-output projection. -/
def factoryNativeLabelSplit (h : ℕ) :
    Reg (factoryNativeWidth h) ≃ Bool × Reg (h+2+(h-1)) where
  toFun x := (x ⟨0,by unfold factoryNativeWidth; omega⟩,
    fun i => x ⟨i.val+1,by have := i.isLt; unfold factoryNativeWidth; omega⟩)
  invFun := nativeLabelAssemble h
  left_inv x := by
    funext w
    dsimp [nativeLabelAssemble]
    split_ifs with h0
    · congr 1
      exact Fin.ext h0.symm
    · congr 1
      apply Fin.ext
      change w.val-1+1=w.val
      omega
  right_inv p := by
    rcases p with ⟨b,d⟩
    apply Prod.ext
    · simp [nativeLabelAssemble]
    · funext i
      simp [nativeLabelAssemble]

/-- The only observed outcome is the actual physical good wire. -/
noncomputable def factoryNativeGoodProjector (h : ℕ) (outcome : Bool) :
    Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ :=
  Matrix.diagonal (fun y => if y (factoryNativeGood h)=outcome then 1 else 0)

/-- Measure good once and discard every wire other than the coherent label
by the ordinary full partial trace. No scratch-zero output filter occurs. -/
noncomputable def factoryNativeMeasureKeepLabel (h : ℕ) (outcome : Bool)
    (Y : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ) :
    Matrix Bool Bool ℂ :=
  Matrix.traceRight (relabelGate (factoryNativeLabelSplit h)
    (factoryNativeGoodProjector h outcome * Y * (factoryNativeGoodProjector h outcome)ᴴ))

/-- Run the actual native good word on the explicitly initialized source. -/
noncomputable def factoryNativeGoodRun (h : ℕ) (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ :=
  let U := finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h)
  U * (factoryNativeSourceFrame h * X * (factoryNativeSourceFrame h)ᴴ) * Uᴴ

theorem factoryNativeGoodRun_eq (h : ℕ) (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeGoodRun h X =
      factoryNativeGoodOutputFrame h * X * (factoryNativeGoodOutputFrame h)ᴴ := by
  have he := congrArg (fun F => F * X * Fᴴ) (factoryGoodFlagWord_source_intertwine h)
  simpa only [factoryNativeGoodRun,Matrix.conjTranspose_mul,Matrix.mul_assoc] using he

private theorem native_output_good (h : ℕ) (z : FactoryBasis h) :
    factoryNativeGoodOutput h z (factoryNativeGood h)=factorySourceGoodEvent h z := by
  simp only [factoryNativeGoodOutput,factoryNativeCleanInput,factoryNativeGood]
  rw [dif_pos (by omega)]
  exact source_base_good h z _

private theorem source_event_true (h : ℕ) (z : FactoryBasis h) :
    factorySourceGoodEvent h z=true ↔ z=((z.1.1,ZeroStr h),true) := by
  rcases z with ⟨⟨b,x⟩,f⟩
  cases f <;> simp [factorySourceGoodEvent]

private noncomputable def nativeSuccessFrame (h : ℕ) :
    Matrix (Reg (factoryNativeWidth h)) Bool ℂ :=
  fun y b => if y=factoryNativeGoodOutput h ((b,ZeroStr h),true) then 1 else 0

private theorem native_success_factor (h : ℕ) :
    factoryNativeGoodProjector h true * factoryNativeGoodOutputFrame h =
      nativeSuccessFrame h * factorySuccessSelection h := by
  ext y z
  have hr : (nativeSuccessFrame h * factorySuccessSelection h) y z =
      if factorySourceGoodEvent h z=true then nativeSuccessFrame h y z.1.1 else 0 := by
    rcases z with ⟨⟨b,x⟩,f⟩
    cases f <;> by_cases hx : x=ZeroStr h <;>
      simp [Matrix.mul_apply,factorySuccessSelection,factorySourceGoodEvent,hx]
  rw [hr]
  simp only [factoryNativeGoodProjector,Matrix.diagonal_mul,factoryNativeGoodOutputFrame]
  by_cases hz : factorySourceGoodEvent h z=true
  · have he := (source_event_true h z).mp hz
    rw [if_pos hz]
    by_cases hy : y=factoryNativeGoodOutput h z
    · subst y
      simp [native_output_good,hz,nativeSuccessFrame,←he]
    · simp only [if_neg hy,mul_zero]
      simp [nativeSuccessFrame,←he,hy]
  · rw [if_neg hz]
    by_cases hy : y=factoryNativeGoodOutput h z
    · subst y
      simp [native_output_good,hz]
    · simp [hy]

private def nativeSuccessBank (h : ℕ) : Reg (h+2+(h-1)) :=
  (factoryNativeLabelSplit h (factoryNativeGoodOutput h ((false,ZeroStr h),true))).2

private theorem native_success_split (h : ℕ) (b : Bool) :
    factoryNativeLabelSplit h (factoryNativeGoodOutput h ((b,ZeroStr h),true)) =
      (b,nativeSuccessBank h) := by
  apply Prod.ext
  · simp [factoryNativeLabelSplit,factoryNativeGoodOutput,factoryNativeCleanInput,
      factorySourceBaseInput]
  · funext i
    dsimp [nativeSuccessBank,factoryNativeLabelSplit,factoryNativeGoodOutput,
      factoryNativeCleanInput,factorySourceBaseInput]
    simp only [factorySourceGoodEvent,decide_true,Bool.and_self]

/-- Ordinary full discard of a fixed successful bank preserves the entire
label operator; no measurement of the label or reference is introduced. -/
private theorem native_success_discard (h : ℕ) (Y : Matrix Bool Bool ℂ) :
    Matrix.traceRight (relabelGate (factoryNativeLabelSplit h)
      (nativeSuccessFrame h * Y * (nativeSuccessFrame h)ᴴ)) = Y := by
  have he (b c : Bool) (d : Reg (h+2+(h-1))) :
      (factoryNativeLabelSplit h).symm (b,d)=
        factoryNativeGoodOutput h ((c,ZeroStr h),true) ↔ b=c ∧ d=nativeSuccessBank h := by
    rw [← (factoryNativeLabelSplit h).apply_eq_iff_eq,native_success_split,
      Equiv.apply_symm_apply,Prod.mk.injEq]
  have hm (b c : Bool) (d e : Reg (h+2+(h-1))) :
      relabelGate (factoryNativeLabelSplit h) (nativeSuccessFrame h * Y * (nativeSuccessFrame h)ᴴ)
        (b,d) (c,e) = if d=nativeSuccessBank h ∧ e=nativeSuccessBank h then Y b c else 0 := by
    simp only [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,nativeSuccessFrame,he]
    by_cases hd : d=nativeSuccessBank h <;> by_cases hh : e=nativeSuccessBank h <;>
      simp [hd,hh]
  ext b c
  simp only [Matrix.traceRight,Matrix.of_apply,hm,and_self]
  simp

/-- Actual native good word, single physical good-bit outcome, and ordinary
full discard equals the original coherent source success branch on every
complex input. This does not assert native comparator correspondence. -/
theorem factoryNativeGood_success_branch (h : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeMeasureKeepLabel h true (factoryNativeGoodRun h X) =
      factorySuccessSelection h * X * (factorySuccessSelection h)ᴴ := by
  rw [factoryNativeGoodRun_eq]
  unfold factoryNativeMeasureKeepLabel
  have he := congrArg (fun F => F * X * Fᴴ) (native_success_factor h)
  have hf : factoryNativeGoodProjector h true *
      (factoryNativeGoodOutputFrame h * X * (factoryNativeGoodOutputFrame h)ᴴ) *
        (factoryNativeGoodProjector h true)ᴴ =
      nativeSuccessFrame h *
        (factorySuccessSelection h * X * (factorySuccessSelection h)ᴴ) * (nativeSuccessFrame h)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using he
  rw [hf,native_success_discard]

private theorem native_good_output_isometry (h : ℕ) :
    (factoryNativeGoodOutputFrame h)ᴴ * factoryNativeGoodOutputFrame h=1 := by
  ext x y
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,factoryNativeGoodOutputFrame,
    Matrix.one_apply,(factoryNativeGoodOutput_injective h).eq_iff,eq_comm]

theorem factoryNativeGoodProjector_hermitian (h : ℕ) (a : Bool) :
    (factoryNativeGoodProjector h a).IsHermitian := by
  change (factoryNativeGoodProjector h a)ᴴ=factoryNativeGoodProjector h a
  unfold factoryNativeGoodProjector
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext y
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem factoryNativeGoodProjector_idempotent (h : ℕ) (a : Bool) :
    factoryNativeGoodProjector h a * factoryNativeGoodProjector h a=factoryNativeGoodProjector h a := by
  unfold factoryNativeGoodProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  split_ifs <;> simp

private theorem native_projectors_sum (h : ℕ) :
    factoryNativeGoodProjector h false + factoryNativeGoodProjector h true=1 := by
  ext x y
  by_cases he : x=y
  · subst y
    cases hx : x (factoryNativeGood h) <;>
      simp [factoryNativeGoodProjector,hx]
  · simp [factoryNativeGoodProjector,he]

private theorem native_projected_trace (h : ℕ) (a : Bool)
    (Y : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ) :
    Matrix.trace (factoryNativeGoodProjector h a * Y * (factoryNativeGoodProjector h a)ᴴ) =
      Matrix.trace (factoryNativeGoodProjector h a * Y) := by
  rw [(factoryNativeGoodProjector_hermitian h a).eq,Matrix.trace_mul_cycle,
    factoryNativeGoodProjector_idempotent]

theorem factoryNativeGoodRun_trace (h : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix.trace (factoryNativeGoodRun h X)=Matrix.trace X := by
  rw [factoryNativeGoodRun_eq,Matrix.trace_mul_cycle,native_good_output_isometry,Matrix.one_mul]

/-- Ordinary discard keeps the full, possibly complex, branch mass. -/
theorem factoryNativeMeasureKeepLabel_trace (h : ℕ) (a : Bool)
    (Y : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ) :
    Matrix.trace (factoryNativeMeasureKeepLabel h a Y) =
      Matrix.trace (factoryNativeGoodProjector h a * Y * (factoryNativeGoodProjector h a)ᴴ) := by
  unfold factoryNativeMeasureKeepLabel
  rw [Matrix.traceRight_trace]
  exact Matrix.trace_submatrix
    (factoryNativeGoodProjector h a * Y * (factoryNativeGoodProjector h a)ᴴ)
    (factoryNativeLabelSplit h).symm

/-- No renormalization: failure may have zero, subunit, or complex trace on
arbitrary complex operators. This is not the formula 1-success probability. -/
theorem factoryNativeGood_failure_mass (h : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix.trace (factoryNativeGoodProjector h false * factoryNativeGoodRun h X *
      (factoryNativeGoodProjector h false)ᴴ) =
      Matrix.trace (factoryFailureProjector h * X) := by
  have hs : Matrix.trace (factoryNativeGoodProjector h true * factoryNativeGoodRun h X *
      (factoryNativeGoodProjector h true)ᴴ) =
        Matrix.trace (factorySuccessSelection h * X * (factorySuccessSelection h)ᴴ) := by
    rw [← factoryNativeMeasureKeepLabel_trace,factoryNativeGood_success_branch]
  have ht : Matrix.trace (factoryNativeGoodProjector h false * factoryNativeGoodRun h X *
      (factoryNativeGoodProjector h false)ᴴ) +
      Matrix.trace (factoryNativeGoodProjector h true * factoryNativeGoodRun h X *
        (factoryNativeGoodProjector h true)ᴴ) = Matrix.trace X := by
    rw [native_projected_trace,native_projected_trace,← Matrix.trace_add,
      ← Matrix.add_mul,native_projectors_sum,Matrix.one_mul,factoryNativeGoodRun_trace]
  rw [hs] at ht
  have hp : Matrix.trace (factoryGoodProjector h * X)=
      Matrix.trace (factorySuccessSelection h * X * (factorySuccessSelection h)ᴴ) := by
    exact (Matrix.trace_mul_cycle (factorySuccessSelection h) X (factorySuccessSelection h)ᴴ).symm
  rw [factoryFailureProjector,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,hp]
  exact eq_sub_of_add_eq ht

/-- The physical failed branch and the original complementary projective
branch have the same whole-bank discard, for every complex input. -/
theorem factoryNativeGood_failure_branch_trace (h : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix.trace (factoryNativeGoodProjector h false * factoryNativeGoodRun h X *
      (factoryNativeGoodProjector h false)ᴴ) =
      Matrix.trace (factoryFailureProjector h * X * (factoryFailureProjector h)ᴴ) := by
  rw [factoryNativeGood_failure_mass,(factoryFailureProjector_hermitian h).eq,
    Matrix.trace_mul_cycle,factoryFailureProjector_idem]

/-- Failure discards the entire measured physical bank and appends an actual
fresh source-zero bank. Append/trace order is only a matrix semantics here;
this does not certify a width or initialization/discard resource ledger. -/
noncomputable def factoryNativeFailureFresh (h : ℕ)
    (Y : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ) :
    Matrix (FactoryBasis h) (FactoryBasis h) ℂ :=
  Matrix.traceLeft ((factoryNativeGoodProjector h false * Y *
    (factoryNativeGoodProjector h false)ᴴ) ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))

private theorem native_failure_fresh_apply (h : ℕ)
    (Y : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ) :
    factoryNativeFailureFresh h Y =
      Matrix.trace (factoryNativeGoodProjector h false * Y *
        (factoryNativeGoodProjector h false)ᴴ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)) := by
  ext i j
  simp [factoryNativeFailureFresh,Matrix.traceLeft,Matrix.kroneckerMap_apply,
    Matrix.trace,Finset.sum_mul]

/-- A true measured native good step followed by an arbitrary linear
continuation on the failed, discarded and freshly initialized source bank. -/
noncomputable def factoryNativeMeasuredContinue (h : ℕ)
    (R : MatrixMap (FactoryBasis h) Bool ℂ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) : Matrix Bool Bool ℂ :=
  factoryNativeMeasureKeepLabel h true (factoryNativeGoodRun h X) +
    R (factoryNativeFailureFresh h (factoryNativeGoodRun h X))

theorem factoryNativeMeasuredContinue_eq (h : ℕ)
    (R : MatrixMap (FactoryBasis h) Bool ℂ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeMeasuredContinue h R X =
      factorySuccessSelection h * X * (factorySuccessSelection h)ᴴ +
        Matrix.trace (factoryFailureProjector h * X * (factoryFailureProjector h)ᴴ) •
          R (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) := by
  rw [factoryNativeMeasuredContinue,factoryNativeGood_success_branch,native_failure_fresh_apply,
    map_smul,factoryNativeGood_failure_branch_trace]

/-- Exact consumer in the original fresh/reset recursion. The first
prepare/comparator/unprepare matrix is still source-level; only its subsequent
good-bit word, measurement and reset have native correspondence here. The full
native prefix/word consumer is supplied separately by FactoryNativeAttempt. -/
theorem factoryNativeMeasuredContinue_retry (h : ℕ) (A : Bool → ℕ) (L : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeMeasuredContinue h (factoryRetryProgram h A L)
      (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) =
        factoryRetryProgram h A (L+1) X := by
  rw [factoryNativeMeasuredContinue_eq,factoryRetryProgram_succ_apply]

end QuantumAlgorithmResearch.CouplingWarmStart

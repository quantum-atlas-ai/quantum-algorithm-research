import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeAttempt
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.ReferenceError.MixturePaths

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

/-! Independent strict consumers of the full actual native factory. Input
frames are initialization requirements. Per-word gate counts do not certify
measurement/reset width or charges, feedback/host execution, Python extraction,
a controller-wide hardware model, or a system/reference execution bridge. -/
namespace CouplingWarmStartFactoryAttemptRegression

theorem h3_literal_ascending_H_layers :
    factoryHadamardWord 3 true=[.h 0,.h 1,.h 2,.h 3] ∧
      factoryHadamardWord 3 false=[.h 1,.h 2,.h 3] := by
  constructor <;> with_unfolding_all rfl

/-- Full order binding, separate from commutative tensor-product semantics. -/
theorem raw_full_word_order (h : ℕ) (A : Bool → ℕ) :
    factoryNativeAttemptWord h A =
      [.h 0] ++ (factoryNativeRefs h).map (fun w => .h w.val) ++
      factoryThresholdWord h false (A false) ++ factoryThresholdWord h true (A true) ++
      (factoryNativeRefs h).map (fun w => .h w.val) ++ factoryGoodFlagWord h := by
  simp [factoryNativeAttemptWord,factoryNativePrefixWord,factoryComparatorWord,
    factoryHadamardWord,List.append_assoc]

/-- Every output row, including dirty g/scratch rows, belongs to this matrix
identity. There is no compression by J-adjoint or zero-input-column premise. -/
theorem all_rows_H_frame (h : ℕ) (b : Bool) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b) *
      factoryNativeSourceFrame h = factoryNativeSourceFrame h *
      (if b then factoryPrepareGate h else factoryUnprepareGate h) :=
  factoryHadamardWord_source_intertwine h b

theorem dirty_good_H_output_zero (h : ℕ) (b : Bool)
    (y : Reg (factoryNativeWidth h)) (hy : y (factoryNativeGood h)=true) (z : FactoryBasis h) :
    (finiteCodeWordMatrix (factoryNativeWidth h) (factoryHadamardWord h b) *
      factoryNativeSourceFrame h) y z=0 := by
  rw [factoryHadamardWord_source_intertwine]
  have hne (x : FactoryBasis h) : y≠factoryNativeSourceInput h x := by
    intro he
    have hg := congrArg (fun v => v (factoryNativeGood h)) he
    change y (factoryNativeGood h)=factoryNativeSourceInput h x (factoryNativeGood h) at hg
    rw [hy] at hg
    simp [factoryNativeSourceInput,factoryNativeCleanInput,factoryNativeGood,
      factorySourceBaseInput] at hg
  simp [Matrix.mul_apply,factoryNativeSourceFrame,hne]

theorem raw_full_native_success (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    let U := finiteCodeWordMatrix (factoryNativeWidth h) (factoryNativeAttemptWord h A)
    let J := factoryNativeSourceFrame h
    factoryNativeMeasureKeepLabel h true (U * (J * X * Jᴴ) * Uᴴ) =
      factorySuccessSelection h *
        (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) *
        (factorySuccessSelection h)ᴴ := by
  exact factoryNativeAttempt_success h A hA X

theorem raw_full_native_failure (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    Matrix.trace (factoryNativeGoodProjector h false * factoryNativeAttemptRun h A X *
      (factoryNativeGoodProjector h false)ᴴ) =
      Matrix.trace (factoryFailureProjector h *
        (factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ) *
        (factoryFailureProjector h)ᴴ) := factoryNativeAttempt_failure_trace h A hA X

theorem actual_retry_all_complex (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (L : ℕ) (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeRetry h A L X=factoryRetryProgram h A L X ∧
      Matrix.trace (factoryNativeRetry h A L X)=Matrix.trace X :=
  ⟨factoryNativeRetry_eq h A hA L X,factoryNativeRetry_trace h A hA L X⟩

theorem zero_attempts_trace_weighted_fallback (h : ℕ) (A : Bool → ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryNativeRetry h A 0 X=Matrix.trace X • outerProduct (Qatlib.Foundations.PureStateMath.Ket false) := rfl

/-- The exhausted all-failure law is tested from the actual fresh bank. An
arbitrary dirty flag would be a different input, not an all-failure promise. -/
theorem actual_zero_threshold_all_retries (h L : ℕ) :
    factoryNativeRetry h (fun _ => 0) L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket false) := by
  rw [factoryNativeRetry_output h _ (fun _ => Nat.zero_le _)]
  have hv : factorySuccessVector h (fun _ => 0)=0 := by
    funext b
    simpa using factorySuccessVector_formula h (fun _ => 0) (fun _ => Nat.zero_le _) b
  have hs : factorySuccessDensity h (fun _ => 0)=0 := by
    rw [factorySuccessDensity_eq_outer,hv]
    ext i j
    simp [outerProduct]
  have hp : factorySuccessMass h (fun _ => 0)=0 := by
    simp [factorySuccessMass,hs]
  induction L with
  | zero => rfl
  | succ L ih => simp [factoryRetryDensity,hs,hp,ih]

/-- Literal integer sqrt thresholds, actual 4h native retries, all failures
and fallback, and the original rational pure target; no error certificate. -/
theorem literal_sqrt_native_environment_error (a d h : ℕ) (hd : 0<d) (ha : a≤d) (hh : 3≤h) :
    Matrix.traceNorm
      ((factoryNativeRetry h
        (fun b => Nat.sqrt ((2^h)^2*(if b then a else d-a)/d)) (4*h)
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))).submatrix boolEquivFin2.symm boolEquivFin2.symm -
        outerProduct (fun i : Fin 2 =>
          ((if i=0 then Real.sqrt ((d-a:ℕ)/(d:ℝ)) else Real.sqrt ((a:ℝ)/d)):ℂ)))/2 ≤
      2/(2^h:ℝ) := by
  have ht : factoryRationalThresholds a d h =
      (fun b => Nat.sqrt ((2^h)^2*(if b then a else d-a)/d)) := by
    funext b
    rfl
  have hq : (fun i : Fin 2 => (factoryRationalAmplitude a d i:ℂ)) =
      (fun i : Fin 2 => ((if i=0 then Real.sqrt ((d-a:ℕ)/(d:ℝ)) else
        Real.sqrt ((a:ℝ)/d)):ℂ)) := by
    funext i
    by_cases hi : i=0 <;> simp [factoryRationalAmplitude,hi]
  have he := factoryNativeRationalEnvironment_error a d h hd ha hh
  rw [factoryNativeEnvironment,ht,hq] at he
  exact he

theorem actual_per_word_paid_count (h : ℕ) (A : Bool → ℕ) (hh : 1≤h) :
    finiteWordLegal (factoryNativeWidth h) (factoryNativeAttemptWord h A)=true ∧
      QueryCount (finiteCodeCircuit (factoryNativeWidth h) (factoryNativeAttemptWord h A))=0 ∧
      GateCount (finiteCodeCircuit (factoryNativeWidth h) (factoryNativeAttemptWord h A))≤140*h+10 :=
  ⟨factoryNativeAttemptWord_legal h A,factoryNativeAttemptWord_counts h A hh⟩

private def oneRef : Bool ≃ Reg 1 where
  toFun b := ![b]
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i; rfl
private theorem sum_ref (g : Reg 1 → ℂ) : (∑ x,g x)=g ![true]+g ![false] := by
  rw [← oneRef.sum_comp g,Fintype.sum_bool]
  rfl
private theorem full_cmp (z : FactoryBasis 1) :
    factoryComparator 1 (fun _ => 2) z=(z.1,!z.2) := by
  have hl : (bitVecEquiv 1 z.1.2).val<2 := (bitVecEquiv 1 z.1.2).isLt
  simp only [factoryComparator, hl, ite_true]

private theorem full_success_amplitude (c a f b : Bool) :
    (factorySuccessSelection 1 *ᵥ
      (factoryAttemptGate 1 (fun _ => 2) *ᵥ Qatlib.Foundations.PureStateMath.Ket (((c,![a]),f) : FactoryBasis 1))) b =
      if a=false ∧ f=false then Hadamard b c else 0 := by
  rw [factorySuccessSelection_apply]
  change (ApplyGate (factoryAttemptGate 1 (fun _ => 2)) (Qatlib.Foundations.PureStateMath.Ket (((c,![a]),f) : FactoryBasis 1)))
    ((b,ZeroStr 1),true) = _
  simp only [factoryAttemptGate,applyGate_mul]
  simp only [ApplyGate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    factoryUnprepareGate,factoryPrepareGate,Matrix.kroneckerMap_apply]
  simp_rw [sum_ref,Fintype.sum_bool]
  cases c <;> cases a <;> cases f <;> cases b <;>
    norm_num [permMatrix,full_cmp,HadamardN,Hadamard,Matrix.one_apply,Qatlib.Foundations.PureStateMath.Ket,ZeroStr,
      Fin.prod_univ_one,inv_sqrt2_mul_self]
  all_goals ring


private theorem native_pure_success (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (z : FactoryBasis h) :
    factoryNativeMeasureKeepLabel h true
      (factoryNativeAttemptRun h A (outerProduct (Qatlib.Foundations.PureStateMath.Ket z))) =
      outerProduct (factorySuccessSelection h *ᵥ (factoryAttemptGate h A *ᵥ Qatlib.Foundations.PureStateMath.Ket z)) := by
  rw [factoryNativeAttempt_success h A hA]
  simpa only [Matrix.mulVec_mulVec,Matrix.conjTranspose_mul,Matrix.mul_assoc] using
    Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct
      (factorySuccessSelection h * factoryAttemptGate h A) (Qatlib.Foundations.PureStateMath.Ket z)

/-- A nonzero initial label produces the negative off-diagonal of |minus>.
This is the full measured native output, not a supplied successful vector. -/
theorem full_threshold_negative_label_coherence :
    factoryNativeMeasureKeepLabel 1 true
      (factoryNativeAttemptRun 1 (fun _ => 2)
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (((true,![false]),false) : FactoryBasis 1)))) =
      (fun b c : Bool => if b=c then (1/2:ℂ) else -1/2) := by
  rw [native_pure_success 1 _ (fun _ => by decide)]
  ext b c
  simp only [outerProduct,full_success_amplitude]
  cases b <;> cases c <;> norm_num [Hadamard,inv_sqrt2_mul_self]

/-- Reference H is applied twice around a full comparison, so a nonzero
source reference is restored and the actual good branch is empty. -/
theorem full_threshold_nonzero_reference_reject :
    factoryNativeMeasureKeepLabel 1 true
      (factoryNativeAttemptRun 1 (fun _ => 2)
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (((false,![true]),false) : FactoryBasis 1))))=0 := by
  rw [native_pure_success 1 _ (fun _ => by decide)]
  ext b c
  simp [outerProduct,full_success_amplitude]

/-- An initial true flag flips to false on full thresholds. It must not be
silently initialized by the actual word. -/
theorem full_threshold_initial_true_flag_reject :
    factoryNativeMeasureKeepLabel 1 true
      (factoryNativeAttemptRun 1 (fun _ => 2)
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (((false,![false]),true) : FactoryBasis 1))))=0 := by
  rw [native_pure_success 1 _ (fun _ => by decide)]
  ext b c
  simp [outerProduct,full_success_amplitude]

end CouplingWarmStartFactoryAttemptRegression

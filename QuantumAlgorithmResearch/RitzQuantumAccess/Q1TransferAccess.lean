import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferShift
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicStencil
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding

/-!
# Actual normalized periodic Q1 transfer access

The distinct input and output frames retain the original physical ordering
`fine = 2*coarse + parity`. The full basis identity includes the failure
component, while the rectangular corner is the normalized interpolator.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

local instance (n : ℕ) : NeZero (q1TransferAccessNodes n) :=
  ⟨(Nat.two_pow_pos n).ne'⟩

private theorem ta_lsb_injective (n : ℕ) : Function.Injective (booleanWordLSBValue n) := by
  intro a b h
  unfold booleanWordLSBValue at h
  have hv : bitVecEquiv n (fun j => a (Fin.rev j)) =
      bitVecEquiv n (fun j => b (Fin.rev j)) := Fin.ext h
  have hf := (bitVecEquiv n).injective hv
  funext j
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev j)

private theorem ta_word_value (n : ℕ) (j : Fin (q1TransferAccessNodes n)) :
    booleanWordLSBValue n (q1TransferAccessWord n j) = j.val := by
  have h := (boolean_word_lsb_from_nat_and_castSucc n j.val (fun _ => false)).1
  have hj : j.val < 2^n := j.isLt
  simpa only [q1TransferAccessWord, Nat.mod_eq_of_lt hj] using h

private theorem ta_word_injective (n : ℕ) : Function.Injective (q1TransferAccessWord n) := by
  intro j k h
  apply Fin.ext
  have hv := congrArg (booleanWordLSBValue n) h
  simpa only [ta_word_value] using hv

@[simp] private theorem ta_at_a (n : ℕ) (a p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    q1TransferAccessNode n a p j (q1TransferShiftAWire n) = a :=
  (q1_transfer_shift_layout n a p (q1TransferAccessWord n j) (fun _ => false)).1

@[simp] private theorem ta_at_p (n : ℕ) (a p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    q1TransferAccessNode n a p j (q1TransferShiftPWire n) = p :=
  (q1_transfer_shift_layout n a p (q1TransferAccessWord n j) (fun _ => false)).2.1

@[simp] private theorem ta_at_data (n : ℕ) (a p : Bool)
    (j : Fin (q1TransferAccessNodes n)) (i : Fin n) :
    q1TransferAccessNode n a p j (q1TransferShiftDataWire n i) =
      q1TransferAccessWord n j i :=
  (q1_transfer_shift_layout n a p (q1TransferAccessWord n j) (fun _ => false)).2.2.1 i

private theorem ta_node_eq (n : ℕ) (a p b q : Bool)
    (j k : Fin (q1TransferAccessNodes n)) :
    q1TransferAccessNode n a p j = q1TransferAccessNode n b q k ↔
      a=b ∧ p=q ∧ j=k := by
  constructor
  · intro h
    have ha := congrFun h (q1TransferShiftAWire n)
    have hp := congrFun h (q1TransferShiftPWire n)
    refine ⟨by simpa only [ta_at_a] using ha, by simpa only [ta_at_p] using hp, ?_⟩
    apply ta_word_injective n
    funext i
    simpa only [ta_at_data] using congrFun h (q1TransferShiftDataWire n i)
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem ta_floor_fine (n : ℕ) (p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    q1TransferAccessCoarseFloor n (q1TransferAccessFineIndex n p j) = j := by
  apply Fin.ext
  cases p
  · change (2*j.val+0)/2=j.val
    omega
  · change (2*j.val+1)/2=j.val
    omega

private theorem ta_parity_fine (n : ℕ) (p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    decide ((q1TransferAccessFineIndex n p j).val % 2 = 1) = p := by
  cases p <;> simp [q1TransferAccessFineIndex, Nat.add_mod]

private theorem ta_fine_inverse (n : ℕ) (i : Fin (2*q1TransferAccessNodes n)) :
    q1TransferAccessFineIndex n (decide (i.val % 2 = 1))
      (q1TransferAccessCoarseFloor n i) = i := by
  apply Fin.ext
  change 2*(i.val/2)+(if decide (i.val%2=1) then 1 else 0)=i.val
  by_cases h : i.val%2=1
  · simp only [h, decide_true, if_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    omega

private theorem ta_left_fine (n : ℕ) (p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    q1TransferAccessLeftNode n (q1TransferAccessFineIndex n p j) =
      q1TransferAccessNode n false p j := by
  simp only [q1TransferAccessLeftNode, ta_floor_fine, ta_parity_fine]

private theorem ta_left_injective (n : ℕ) : Function.Injective (q1TransferAccessLeftNode n) := by
  intro i j h
  have hh := (ta_node_eq n false (decide (i.val%2=1)) false (decide (j.val%2=1))
    (q1TransferAccessCoarseFloor n i) (q1TransferAccessCoarseFloor n j)).mp h
  rw [← ta_fine_inverse n i, ← ta_fine_inverse n j, hh.2.1, hh.2.2]

private theorem ta_delta_isometry {H A : Type*} [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] (f : A → H) (hf : Function.Injective f) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (fun h a => Qatlib.Foundations.PureStateMath.Ket (f a) h) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Ket]
  · have hn : f i ≠ f j := fun he => h (hf he)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Ket, Ne.symm hn, h]

/-- Both actual rectangular coordinate embeddings have orthonormal columns. -/
theorem q1_transfer_access_frames :
  ∀ n : ℕ,
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferAccessLeftFrame n) ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferAccessRightFrame n) := by
  intro n
  refine ⟨ta_delta_isometry _ (ta_left_injective n), ta_delta_isometry _ ?_⟩
  intro j k h
  exact ((ta_node_eq n false false false false j k).mp h).2.2

private theorem ta_steps_legal (n : ℕ) : reflectionLegal (q1TransferAccessSteps n) := by
  simp only [q1TransferAccessSteps, reflectionLegal_append]
  refine ⟨⟨?_, (q1_transfer_shift_resources n).1⟩, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h
    · subst g; exact hadamard_unitary
    · subst g; exact hadamard_unitary
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact hadamard_unitary

private theorem ta_steps_length (n : ℕ) :
    (q1TransferAccessSteps n).length = if n=0 then 3 else 33*n+1 := by
  have h := (q1_transfer_shift_resources n).2.1
  simp only [q1TransferAccessSteps, List.length_append, List.length_cons, List.length_nil, h]
  by_cases hn : n=0
  · simp only [hn, if_true]
  · simp only [if_neg hn]
    omega

/-- The executed word pays for three Hadamards and the complete controlled shift. -/
theorem q1_transfer_access_resources :
  ∀ n : ℕ,
    reflectionLegal (q1TransferAccessSteps n) ∧
    (q1TransferAccessSteps n).length = (if n = 0 then 3 else 33*n+1) ∧
    QueryCount (reflectionCompile (q1TransferAccessSteps n)) = 0 ∧
    GateCount (reflectionCompile (q1TransferAccessSteps n)) =
      (q1TransferAccessSteps n).length ∧
    reflectionProgramMatrix (q1TransferAccessSteps n) ∈
      Matrix.unitaryGroup (Reg (q1TransferShiftWidth n)) ℂ := by
  intro n
  exact ⟨ta_steps_legal n, ta_steps_length n, queryCount_reflectionCompile _,
    gateCount_reflectionCompile _, reflectionProgramMatrix_unitary _ (ta_steps_legal n)⟩

private theorem ta_h_code {m : ℕ} (a : Fin m) :
    finiteWordLegal m [.h a.val] = true ∧
      finiteCodeCircuit m [.h a.val] = reflectionCompile [Sum.inl (a, Hadamard)] := by
  simp [finiteWordLegal, finiteCodeLegal, finiteCodeCircuit, finiteCodeMatrix, a.isLt,
    reflectionCompile, reflectionGateMatrix]

private theorem ta_codes_append {m : ℕ} {a b : List FiniteGateCode}
    {g h : List (ReflectionGate m)}
    (ha : finiteWordLegal m a = true ∧ finiteCodeCircuit m a = reflectionCompile g)
    (hb : finiteWordLegal m b = true ∧ finiteCodeCircuit m b = reflectionCompile h) :
    finiteWordLegal m (a++b) = true ∧
      finiteCodeCircuit m (a++b) = reflectionCompile (g++h) := by
  constructor
  · simpa only [finiteWordLegal, List.all_append, Bool.and_eq_true] using And.intro ha.1 hb.1
  · have ha' := ha.2
    have hb' := hb.2
    unfold finiteCodeCircuit reflectionCompile at ha' hb' ⊢
    rw [List.map_append,List.map_append,ha',hb']

private theorem ta_complete_codes (n : ℕ) :
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferAccessCodes n) = true ∧
      finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferAccessCodes n) =
        reflectionCompile (q1TransferAccessSteps n) := by
  have hs := q1_transfer_shift_codes n
  exact ta_codes_append
    (ta_codes_append
      (ta_codes_append (ta_h_code (q1TransferShiftPWire n)) (ta_h_code (q1TransferShiftAWire n)))
      ⟨hs.1, hs.2.1⟩) (ta_h_code (q1TransferShiftAWire n))

/-- The computable finite tags denote exactly the executed local instruction list. -/
theorem q1_transfer_access_codes :
  ∀ n : ℕ,
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferAccessCodes n) = true ∧
    finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferAccessCodes n) =
      reflectionCompile (q1TransferAccessSteps n) ∧
    (q1TransferAccessCodes n).length = (if n = 0 then 3 else 33*n+1) ∧
    QueryCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferAccessCodes n)) = 0 ∧
    GateCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferAccessCodes n)) =
      (q1TransferAccessCodes n).length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n)),
      finiteWordRun (q1TransferShiftWidth n) (q1TransferAccessCodes n) ψ =
        some (Run (1 : Matrix (Reg (q1TransferShiftWidth n))
          (Reg (q1TransferShiftWidth n)) ℂ)
          (reflectionCompile (q1TransferAccessSteps n)) ψ)) := by
  intro n
  have he := ta_complete_codes n
  have hc := finiteCodeCircuit_counts (q1TransferShiftWidth n) (q1TransferAccessCodes n)
  have hl : (q1TransferAccessCodes n).length = (q1TransferAccessSteps n).length := by
    rw [← hc.2, he.2, gateCount_reflectionCompile]
  refine ⟨he.1, he.2, hl.trans (ta_steps_length n), hc.1, hc.2, ?_⟩
  intro ψ
  simp only [finiteWordRun, he.1, if_true, he.2]

private theorem ta_update_a (n : ℕ) (a p b : Bool) (j : Fin (q1TransferAccessNodes n)) :
    Function.update (q1TransferAccessNode n a p j) (q1TransferShiftAWire n) b =
      q1TransferAccessNode n b p j := by
  funext k
  by_cases hk : k = q1TransferShiftAWire n
  · subst k
    simp only [Function.update_self, ta_at_a]
  · have hv : k.val ≠ 0 := fun h => hk (Fin.ext h)
    rw [Function.update_of_ne hk]
    simp only [q1TransferAccessNode, q1TransferShiftInput, q1TransferShiftBasis, dif_neg hv]

private theorem ta_update_p (n : ℕ) (a p b : Bool) (j : Fin (q1TransferAccessNodes n)) :
    Function.update (q1TransferAccessNode n a p j) (q1TransferShiftPWire n) b =
      q1TransferAccessNode n a b j := by
  funext k
  by_cases hk : k = q1TransferShiftPWire n
  · subst k
    simp only [Function.update_self, ta_at_p]
  · have hv : k.val ≠ 1 := fun h => hk (Fin.ext h)
    rw [Function.update_of_ne hk]
    simp only [q1TransferAccessNode, q1TransferShiftInput, q1TransferShiftBasis, dif_neg hv]

private noncomputable abbrev ta_r : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem ta_ha (n : ℕ) (a p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    ApplyGate (wireGate (q1TransferShiftWidth n) (q1TransferShiftAWire n) Hadamard)
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n a p j)) =
      ta_r • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false p j) +
        (if a then -ta_r else ta_r) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n true p j) := by
  rw [applyGate_wireGate_ket, ta_at_a, ta_update_a, ta_update_a]
  cases a <;> simp [Hadamard, ta_r]

private theorem ta_hp (n : ℕ) (a : Bool) (j : Fin (q1TransferAccessNodes n)) :
    ApplyGate (wireGate (q1TransferShiftWidth n) (q1TransferShiftPWire n) Hadamard)
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n a false j)) =
      ta_r • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n a false j) +
        ta_r • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n a true j) := by
  rw [applyGate_wireGate_ket, ta_at_p, ta_update_p, ta_update_p]
  simp [Hadamard, ta_r]

private theorem ta_shift_word (n : ℕ) (a p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    q1TransferShiftOutput n a p (q1TransferAccessWord n j) =
      if a && p then q1TransferAccessWord n (q1TransferAccessPred n j)
      else q1TransferAccessWord n j := by
  apply ta_lsb_injective n
  rw [q1_transfer_shift_value, ta_word_value]
  split_ifs
  · rw [ta_word_value]
    rfl
  · rw [ta_word_value]

private theorem ta_shift_basis (n : ℕ) (a p : Bool) (j : Fin (q1TransferAccessNodes n)) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftSteps n)) (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n a p j)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n a p (if a && p then q1TransferAccessPred n j else j)) := by
  unfold q1TransferAccessNode
  rw [q1_transfer_shift_basis, ta_shift_word]
  split_ifs <;> rfl

private theorem ta_run_add {n : ℕ} (gs : List (ReflectionGate n)) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile gs) (ψ+φ) =
      Run 1 (reflectionCompile gs) ψ + Run 1 (reflectionCompile gs) φ := by
  simp only [run_reflectionCompile, reflectionApplyGate_add]

/-- The complete basis output, including the odd failure amplitudes and their signs. -/
theorem q1_transfer_access_basis :
  ∀ (n : ℕ) (j : Fin (q1TransferAccessNodes n)),
    Run (1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferAccessSteps n))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j)) =
    (1 / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j) +
      (1 / (2 * (Real.sqrt 2 : ℂ))) •
        (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false true j) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false true (q1TransferAccessPred n j)) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n true true j) -
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n true true (q1TransferAccessPred n j))) := by
  intro n j
  have hr : ta_r*ta_r = (1/2 : ℂ) := by
    rw [ta_r, ← mul_inv, ← pow_two, sqrt2_sq]
    norm_num
  have hprep :
      ApplyGate (wireGate (q1TransferShiftWidth n) (q1TransferShiftAWire n) Hadamard)
        (ApplyGate (wireGate (q1TransferShiftWidth n) (q1TransferShiftPWire n) Hadamard)
          (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j))) =
      ((1/2 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j) +
        (1/2 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n true false j)) +
      ((1/2 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false true j) +
        (1/2 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n true true j)) := by
    rw [ta_hp]
    simp only [reflectionApplyGate_add, reflectionApplyGate_smul, ta_ha,
      Bool.false_eq_true, if_false, smul_add, smul_smul, hr]
  simp only [q1TransferAccessSteps, reflectionCompile_append, run_append]
  change ApplyGate (wireGate (q1TransferShiftWidth n) (q1TransferShiftAWire n) Hadamard)
    (Run 1 (reflectionCompile (q1TransferShiftSteps n))
      (ApplyGate (wireGate (q1TransferShiftWidth n) (q1TransferShiftAWire n) Hadamard)
        (ApplyGate (wireGate (q1TransferShiftWidth n) (q1TransferShiftPWire n) Hadamard)
          (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j))))) = _
  rw [hprep]
  simp only [ta_run_add, run_reflectionCompile_smul, ta_shift_basis,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true,
    reflectionApplyGate_add, reflectionApplyGate_smul, ta_ha]
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ta_r, one_div, mul_inv]
  ring

private theorem ta_pred_add (n : ℕ) (j : Fin (q1TransferAccessNodes n)) :
    q1TransferAccessPred n j + 1 = j := by
  haveI : NeZero (q1TransferAccessNodes n) := ⟨(Nat.two_pow_pos n).ne'⟩
  apply Fin.ext
  change (((j.val+2^n-1)%2^n)+(1%2^n))%2^n=j.val
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  have hj : j.val < 2^n := j.isLt
  rw [show j.val+2^n-1+1=j.val+2^n by have := Nat.two_pow_pos n; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem ta_pred_relation (n : ℕ) (k j : Fin (q1TransferAccessNodes n)) :
    k = q1TransferAccessPred n j ↔
      @q1Next (q1TransferAccessNodes n) ⟨(Nat.two_pow_pos n).ne'⟩ k = j := by
  haveI : NeZero (q1TransferAccessNodes n) := ⟨(Nat.two_pow_pos n).ne'⟩
  have hn : q1Next k = k+1 := by
    apply Fin.ext
    simp [q1Next, Fin.add_def, Nat.add_mod_mod]
  rw [hn]
  constructor
  · rintro rfl
    exact ta_pred_add n j
  · intro h
    exact add_right_cancel (h.trans (ta_pred_add n j).symm)

private theorem ta_grid_entry (n : ℕ) (p : Bool)
    (k j : Fin (q1TransferAccessNodes n)) :
    q1GridInterpolation (q1TransferAccessNodes n) (q1TransferAccessFineIndex n p k) j =
      if p then
        ((if k=j then 1 else 0) +
          (if @q1Next (q1TransferAccessNodes n) ⟨(Nat.two_pow_pos n).ne'⟩ k = j then 1 else 0))/2
      else if k=j then 1 else 0 := by
  haveI : NeZero (q1TransferAccessNodes n) := ⟨(Nat.two_pow_pos n).ne'⟩
  have hf : q1CoarseFloor (q1TransferAccessFineIndex n p k) = k := ta_floor_fine n p k
  have h := q1_grid_interpolation_apply
    (fun l => if l=j then (1 : ℂ) else 0) (q1TransferAccessFineIndex n p k)
  rw [hf] at h
  cases p with
  | false =>
    have hp : (q1TransferAccessFineIndex n false k).val % 2 = 0 := by
      change (2*k.val+0)%2=0
      omega
    rw [if_pos hp] at h
    simpa [Matrix.mulVec, dotProduct, mul_ite] using h
  | true =>
    have hp : (q1TransferAccessFineIndex n true k).val % 2 ≠ 0 := by
      change (2*k.val+1)%2≠0
      omega
    rw [if_neg hp] at h
    simpa [Matrix.mulVec, dotProduct, mul_ite] using h

private noncomputable def ta_delta_frame {H A : Type*} [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] (f : A → H) : Matrix H A ℂ :=
  fun h a => Qatlib.Foundations.PureStateMath.Ket (f a) h

private theorem ta_delta_entry {H O I : Type*}
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (f : O → H) (g : I → H)
    (U : Matrix H H ℂ) (i : O) (j : I) :
    ((ta_delta_frame f)ᴴ * U * ta_delta_frame g) i j = U (f i) (g j) := by
  simp [ta_delta_frame, Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Ket, ite_mul, mul_ite]

/-- The actual success corner equals the assembled normalized physical interpolator. -/
theorem q1_transfer_access_corner :
  ∀ n : ℕ,
    (q1TransferAccessLeftFrame n)ᴴ * reflectionProgramMatrix (q1TransferAccessSteps n) *
      q1TransferAccessRightFrame n =
    (1 / (Real.sqrt 2 : ℂ)) • q1GridInterpolation (q1TransferAccessNodes n) := by
  intro n
  ext i j
  have he := ta_fine_inverse n i
  rw [← he]
  generalize decide (i.val%2=1) = p
  generalize q1TransferAccessCoarseFloor n i = k
  change ((ta_delta_frame (q1TransferAccessLeftNode n))ᴴ *
    reflectionProgramMatrix (q1TransferAccessSteps n) *
    ta_delta_frame (q1TransferAccessNode n false false))
      (q1TransferAccessFineIndex n p k) j = _
  rw [ta_delta_entry, ta_left_fine]
  have hb := congrFun (q1_transfer_access_basis n j) (q1TransferAccessNode n false p k)
  rw [run_reflectionCompile] at hb
  simp only [ApplyGate, mulVec_ket_apply] at hb
  rw [hb]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [ta_grid_entry]
  cases p with
  | false => simp [Qatlib.Foundations.PureStateMath.Ket, ta_node_eq]
  | true =>
    simp [Qatlib.Foundations.PureStateMath.Ket, ta_node_eq, ← ta_pred_relation, one_div]
    ring

/-- Strict normalization-one exact block encoding of the normalized transfer. -/
theorem q1_transfer_access_block_encoding :
  ∀ n : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      ((1 / (Real.sqrt 2 : ℂ)) • q1GridInterpolation (q1TransferAccessNodes n))
      (reflectionProgramMatrix (q1TransferAccessSteps n))
      (q1TransferAccessLeftFrame n) (q1TransferAccessRightFrame n) 1 0 := by
  intro n
  apply Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding
  refine ⟨(q1_transfer_access_resources n).2.2.2.2,
    (q1_transfer_access_frames n).1, (q1_transfer_access_frames n).2, ?_⟩
  exact q1_transfer_access_corner n

end QuantumAlgorithmResearch.RitzQuantumAccess

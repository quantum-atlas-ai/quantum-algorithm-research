import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrontier
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainderDefs
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual classical space is bounded by the charged sweep work.
The incoming storage is retained explicitly. No whole-controller H^16 claim,
stopping assertion, positive-mass premise, or branch deletion is used here.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Space
open Turing

open scoped Classical BigOperators

def tapeBits {K : Type} [Fintype K] (S : K → List Bool) : ℕ :=
  ∑ k,(S k).length

theorem tapeBits_push_le {K : Type} [Fintype K] [DecidableEq K]
    (S : K → List Bool) (k : K) (bit : Bool) :
    tapeBits (Function.update S k (bit::S k)) ≤ tapeBits S+1 := by
  dsimp only [tapeBits]
  calc
    _ ≤ (∑ j : K,((S j).length+(if j=k then 1 else 0))) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j=k
      · subst j
        simp
      · simp [h]
    _ = (∑ j,(S j).length)+1 := by
      rw [Finset.sum_add_distrib]
      simp

theorem tapeBits_pop_le {K : Type} [Fintype K] [DecidableEq K]
    (S : K → List Bool) (k : K) :
    tapeBits (Function.update S k (S k).tail) ≤ tapeBits S := by
  apply Finset.sum_le_sum
  intro j _
  by_cases h : j=k
  · subst j
    simp only [Function.update_self,List.length_tail]
    exact Nat.sub_le _ _
  · simp only [Function.update_of_ne h,le_refl]

/-- Every push costs at least its added bit. A pop cannot increase storage;
loads and local branching cannot hide a tape update. This covers a full nested
TM2 statement, not merely its outermost constructor. -/
theorem stmt_storage_le_clock {K Λ σ : Type} [Fintype K] [DecidableEq K]
    (body : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → List Bool) :
    tapeBits (TM2.stepAux body v S).stk ≤ tapeBits S+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock body v S := by
  induction body generalizing v S with
  | push k f body ih =>
    have h := ih v (Function.update S k (f v::S k))
    have hpush := tapeBits_push_le S k (f v)
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | peek k f body ih =>
    have h := ih (f v (S k).head?) S
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | pop k f body ih =>
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have hpop := tapeBits_pop_le S k
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | load f body ih =>
    simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock] using ih (f v) S
  | branch f yes no ihYes ihNo =>
    cases h : f v
    · simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,h,cond_false,Bool.false_eq_true,if_false]
        using ihNo v S
    · simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,h,cond_true,if_true] using ihYes v S
  | goto f => exact Nat.le_refl _
  | halt => exact Nat.le_refl _

/-- Every actual interaction leaf obeys the same constant-one storage bound.
The coin case pays its genuine push sweep; queries, measurements, notes and
halt only change finite control, operators or observations. -/
theorem step_storage_le_charge {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n)
    (e : Execution pc bankCount n) (he : e ∈ step P B c) :
    storedBits e.last.classical ≤ storedBits c.classical+e.charge.classical := by
  rcases c with ⟨⟨label,v,S⟩,X,status⟩
  by_cases hstop : status≠.running
  · have heq : e=⟨⟨⟨label,v,S⟩,X,status⟩,{},[]⟩ := by
      simpa only [step,if_pos hstop,List.mem_singleton] using he
    subst e
    exact Nat.le_refl _
  · have hstatus : status=.running := not_ne_iff.mp hstop
    subst status
    cases label with
    | none =>
      simp only [step,ne_eq,not_true_eq_false,if_false,List.mem_singleton] at he
      subst e
      change tapeBits S ≤ tapeBits S+1
      omega
    | some q =>
      cases hc : P.code q with
      | classical body =>
        rw [step_classical P B q v S X body hc,List.mem_singleton] at he
        subst e
        change tapeBits (TM2.stepAux body v S).stk ≤
          tapeBits S+(1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock body v S)
        have h := stmt_storage_le_clock body v S
        omega
      | coin destination next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_map] at he
        obtain ⟨bit,_,rfl⟩ := he
        change tapeBits (Function.update S destination (bit::S destination)) ≤
          tapeBits S+(1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock
            (.push destination (fun _ : Local => bit) (.goto (fun _ => next))) v S)
        have h := tapeBits_push_le S destination bit
        simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Nat.add_zero]
        omega
      | forward next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        change tapeBits S ≤ tapeBits S+1
        omega
      | backward next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        change tapeBits S ≤ tapeBits S+1
        omega
      | known tag next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        change tapeBits S ≤ tapeBits S+1
        omega
      | measure zero one =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_map] at he
        obtain ⟨bit,_,rfl⟩ := he
        change tapeBits S ≤ tapeBits S+1
        omega
      | note mark next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        change tapeBits S ≤ tapeBits S+1
        omega
      | halt accepted =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        change tapeBits S ≤ tapeBits S+1
        omega

/-- The bound is pathwise for every retained run leaf, including zero-operator
leaves. It charges neither the cardinality of the branch tree nor a hidden
enumeration of that tree. -/
theorem run_storage_le_charge {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (e : Execution pc bankCount n) (he : e ∈ run P B ticks c) :
    storedBits e.last.classical ≤ storedBits c.classical+e.charge.classical := by
  induction ticks generalizing c e with
  | zero =>
    simp only [run,List.mem_singleton] at he
    subst e
    exact Nat.le_refl _
  | succ ticks ih =>
    simp only [run,List.mem_flatMap,List.mem_map] at he
    obtain ⟨first,hfirst,rest,hrest,rfl⟩ := he
    have hs := step_storage_le_charge P B c first hfirst
    have hr := ih first.last rest hrest
    change storedBits rest.last.classical ≤
      storedBits c.classical+(first.charge.classical+rest.charge.classical)
    omega

/-- Every actual step has a leaf, even on an impossible measurement branch or
after a genuine stop. No trace-positivity premise is involved. -/
theorem step_has_leaf {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n) :
    ∃ e,e ∈ step P B c := by
  rcases c with ⟨⟨label,v,S⟩,X,status⟩
  by_cases hstop : status≠.running
  · simp only [step,if_pos hstop,List.mem_singleton,exists_eq]
  · have hstatus : status=.running := not_ne_iff.mp hstop
    subst status
    cases label with
    | none => simp [step]
    | some q =>
      cases hc : P.code q <;> simp [step,hc,classicalCode,TM2.step]

theorem run_has_leaf {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n) :
    ∃ e,e ∈ run P B ticks c := by
  induction ticks generalizing c with
  | zero => exact ⟨_,List.mem_singleton_self _⟩
  | succ ticks ih =>
    obtain ⟨first,hfirst⟩ := step_has_leaf P B c
    obtain ⟨rest,hrest⟩ := ih first.last
    refine ⟨⟨rest.last,first.charge.add rest.charge,first.events++rest.events⟩,?_⟩
    exact List.mem_flatMap.mpr ⟨first,hfirst,List.mem_map.mpr ⟨rest,hrest,rfl⟩⟩

/-- A reached prefix has a genuine continuation leaf with a monotone
classical ledger. This is an existence statement in the full actual run,
rather than a chosen positive-mass sublist or an observer checkpoint. -/
theorem prefix_completion {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks extra : ℕ)
    (c : Configuration pc bankCount n) (before : Execution pc bankCount n)
    (hbefore : before ∈ run P B ticks c) :
    ∃ after : Execution pc bankCount n,
      after ∈ run P B extra before.last ∧
      Frontier.appendReceipt before after ∈ run P B (ticks+extra) c ∧
      before.charge.classical ≤ (Frontier.appendReceipt before after).charge.classical := by
  obtain ⟨after,hafter⟩ := run_has_leaf P B extra before.last
  refine ⟨after,hafter,?_,?_⟩
  · rw [run_add]
    exact List.mem_flatMap.mpr ⟨before,hbefore,List.mem_map.mpr ⟨after,hafter,rfl⟩⟩
  · change before.charge.classical ≤ before.charge.classical+after.charge.classical
    omega

theorem prefix_classical_le {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks j bound : ℕ)
    (c : Configuration pc bankCount n) (before : Execution pc bankCount n)
    (hj : j ≤ ticks) (hbefore : before ∈ run P B j c)
    (hbound : ∀ e ∈ run P B ticks c,e.charge.classical ≤ bound) :
    before.charge.classical ≤ bound := by
  obtain ⟨after,_,hfull,hmono⟩ := prefix_completion P B j (ticks-j) c before hbefore
  rw [Nat.add_sub_of_le hj] at hfull
  exact hmono.trans (hbound _ hfull)

/-- A paid bound for a complete fixed-fuel segment gives all-prefix storage,
with its initial saved tapes added exactly once. This does not turn a live
callee return into an absorbing halt; variable-duration segments must still
supply their true same-path continuation in the surrounding proof. -/
theorem all_prefix_storage_le {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks bound : ℕ)
    (c : Configuration pc bankCount n)
    (hbound : ∀ e ∈ run P B ticks c,e.charge.classical ≤ bound) :
    ∀ j ≤ ticks,∀ e ∈ run P B j c,
      storedBits e.last.classical ≤ storedBits c.classical+bound := by
  intro j hj e he
  have hs := run_storage_le_charge P B j c e he
  have hp := prefix_classical_le P B ticks j bound c e hj he hbound
  exact hs.trans (Nat.add_le_add_left hp _)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Space

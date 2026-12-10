import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Fixed finite-control cleanup, with every drain and the final reset charged.
The selected banks are fixed before runtime. Other stacks are preserved.
-/
set_option autoImplicit false
open Turing
open scoped BigOperators
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidStackCleanup

variable {K Λ σ : Type} [DecidableEq K]

theorem stepAux_length_le (q : TM2.Stmt (fun _ : K => Bool) Λ σ)
    (v : σ) (S : K → Bits) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock q v S := by
  induction q generalizing v S with
  | push j f q ih =>
    have h := ih v (Function.update S j (f v :: S j))
    have hu : ((Function.update S j (f v :: S j)) k).length ≤ (S k).length + 1 := by
      by_cases hk : k = j
      · subst k; simp
      · simp [hk]
    simp only [TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | peek j f q ih =>
    have h := ih (f v (S j).head?) S
    simp only [TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | pop j f q ih =>
    have h := ih (f v (S j).head?) (Function.update S j (S j).tail)
    have hu : ((Function.update S j (S j).tail) k).length ≤ (S k).length := by
      by_cases hk : k = j
      · subst k; simp
      · simp [hk]
    simp only [TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | load f q ih => exact ih (f v) S
  | branch f a b iha ihb =>
    cases hf : f v <;> simp only [TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, hf, Bool.cond_false, Bool.cond_true,
      Bool.false_eq_true, ite_false, ite_true]
    · exact ihb v S
    · exact iha v S
  | goto f => simp [TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
  | halt => simp [TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

theorem run_length_le (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (ticks : ℕ)
    (c d : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M ticks c = some d) (k : K) :
    (d.stk k).length ≤ (c.stk k).length + Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M ticks c := by
  induction ticks generalizing c d with
  | zero =>
    have he : c = d := Option.some.inj hr
    subst d
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock]
  | succ ticks ih =>
    cases hs : TM2.step M c with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, hs] at hr
    | some e =>
      have hrest : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M ticks e = some d := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, hs, Option.bind_some] using hr
      have ht := ih e d hrest
      rcases c with ⟨l, v, S⟩
      cases l with
      | none => simp [TM2.step] at hs
      | some l =>
        have he : TM2.stepAux (M l) v S = e := Option.some.inj hs
        have hstep := stepAux_length_le (M l) v S k
        rw [he] at hstep
        simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, hs]
        omega

theorem execution_length_le {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ}
    {c d : TM2.Cfg (fun _ : K => Bool) Λ σ} {B : ℕ}
    (h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M c d B) (k : K) :
    (d.stk k).length ≤ (c.stk k).length + B := by
  obtain ⟨ticks, hr, hc⟩ := h
  exact (run_length_le M ticks c d hr k).trans (Nat.add_le_add_left hc _)

variable {n : ℕ}
abbrev Label (n : ℕ) := Fin (n + 1)
abbrev Local := Symbol

def program (banks : Fin n → K) (i : Label n) :
    TM2.Stmt (fun _ : K => Bool) (Label n) Local :=
  if h : i.val < n then
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => banks ⟨i.val, h⟩) (fun _ => i)
      ⟨i.val + 1, by omega⟩ id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram 0)
  else .load (fun _ => none) .halt

def cleared (banks : Fin n → K) (S : K → Bits) : K → Bits :=
  fun k => if ∃ i, banks i = k then [] else S k

def cost (banks : Fin n → K) (S : K → Bits) : ℕ :=
  ∑ i, ((S (banks i)).length ^ 2 + 3 * (S (banks i)).length + 3)

theorem cleared_at (banks : Fin n → K) (S : K → Bits) (i : Fin n) :
    cleared banks S (banks i) = [] := by simp [cleared]

theorem cleared_outside (banks : Fin n → K) (S : K → Bits) (k : K)
    (hk : ∀ i, banks i ≠ k) : cleared banks S k = S k := by
  simp [cleared, not_exists.mpr hk]

private def frame (bank : K) (S : K → Bits) (T : Fin 1 → Bits) : K → Bits :=
  Function.update S bank (T 0)

theorem drain_call (banks : Fin n → K) (i : Fin n) (S : K → Bits) (saved : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program banks) ⟨some i.castSucc, saved, S⟩
      ⟨some i.succ, none, Function.update S (banks i) []⟩
      ((S (banks i)).length ^ 2 + 3 * (S (banks i)).length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (S (banks i)) saved
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (S (banks i)) saved
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (fun _ : Fin 1 => banks i)
    (fun _ => i.castSucc) i.succ id (fun _ w => w) (frame (banks i) S)
    (by intro data k; fin_cases k; simp [frame])
    (by intro data k bits; fin_cases k; simp [frame])
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (program banks)
    (by intro l; fin_cases l; simp only [program, Fin.val_castSucc, dite_eq_left i.isLt]
        congr 1) saved _ _ _ hr
  have hf : frame (banks i) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (S (banks i))) = S := by
    simp [frame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  refine ⟨(S (banks i)).length + 1, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, id_eq, hf, frame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack,
      Function.update_eq_self] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, id_eq, hf] using hC.trans_le hc.le

private def clearFrom (banks : Fin n → K) (i : Label n) (S : K → Bits) : K → Bits :=
  fun k => if ∃ j : Fin n, i.val ≤ j.val ∧ banks j = k then [] else S k

private def costFrom (banks : Fin n → K) (i : Label n) (S : K → Bits) : ℕ :=
  ∑ j : Fin n, if i.val ≤ j.val then
    (S (banks j)).length ^ 2 + 3 * (S (banks j)).length + 3 else 0

private theorem clearFrom_step (banks : Fin n → K) (hinj : Function.Injective banks)
    (i : Fin n) (S : K → Bits) :
    clearFrom banks i.succ (Function.update S (banks i) []) = clearFrom banks i.castSucc S := by
  funext k
  by_cases hk : banks i = k
  · subst k
    have hnot : ¬ ∃ j : Fin n, i.val + 1 ≤ j.val ∧ banks j = banks i := by
      rintro ⟨j, hj, he⟩
      have heq := hinj he
      subst j
      omega
    have hyes : ∃ j : Fin n, i.val ≤ j.val ∧ banks j = banks i := ⟨i, le_rfl, rfl⟩
    simp only [clearFrom, Fin.val_succ, Fin.val_castSucc, ite_eq_right hnot,
      ite_eq_left hyes, Function.update_self]
  · have he : (∃ j : Fin n, i.val + 1 ≤ j.val ∧ banks j = k) ↔
        ∃ j : Fin n, i.val ≤ j.val ∧ banks j = k := by
      constructor
      · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        have hne : j ≠ i := by intro hij; subst j; exact hk h
        have hv : j.val ≠ i.val := fun hval => hne (Fin.ext hval)
        exact ⟨j, by omega, h⟩
    simp only [clearFrom, Fin.val_succ, Fin.val_castSucc, he]
    rw [Function.update_of_ne (Ne.symm hk)]

private theorem costFrom_step (banks : Fin n → K) (hinj : Function.Injective banks)
    (i : Fin n) (S : K → Bits) :
    costFrom banks i.castSucc S =
      (S (banks i)).length ^ 2 + 3 * (S (banks i)).length + 3 +
        costFrom banks i.succ (Function.update S (banks i) []) := by
  have he (j : Fin n) :
      (if i.castSucc.val ≤ j.val then (S (banks j)).length ^ 2 + 3 * (S (banks j)).length + 3 else 0) =
      (if j = i then (S (banks i)).length ^ 2 + 3 * (S (banks i)).length + 3 else 0) +
      (if i.succ.val ≤ j.val then
        ((Function.update S (banks i) []) (banks j)).length ^ 2 +
          3 * ((Function.update S (banks i) []) (banks j)).length + 3 else 0) := by
    by_cases hji : j = i
    · subst j; simp
    · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hb : banks j ≠ banks i := fun h => hji (hinj h)
      rw [Function.update_of_ne hb]
      simp only [hji, ite_false, Nat.zero_add]
      by_cases hle : i.castSucc.val ≤ j.val
      · have hn : i.val ≤ j.val := by simpa only [Fin.val_castSucc] using hle
        have hs : i.succ.val ≤ j.val := by simp only [Fin.val_succ]; omega
        simp only [ite_eq_left hle, ite_eq_left hs]
      · have hn : ¬ i.val ≤ j.val := by simpa only [Fin.val_castSucc] using hle
        have hs : ¬ i.succ.val ≤ j.val := by simp only [Fin.val_succ]; omega
        simp only [ite_eq_right hle, ite_eq_right hs]
  unfold costFrom
  conv_lhs =>
    arg 2
    ext j
    rw [he j]
  rw [Finset.sum_add_distrib]
  simp

private theorem from_exec (banks : Fin n → K) (hinj : Function.Injective banks)
    (i : Label n) (S : K → Bits) (saved : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program banks) ⟨some i, saved, S⟩
      ⟨none, none, clearFrom banks i S⟩ (costFrom banks i S + 1) := by
  induction i using Fin.reverseInduction generalizing S saved with
  | last =>
    have hf : clearFrom banks (Fin.last n) S = S := by
      funext k
      simp only [clearFrom, Fin.val_last]
      have hn : ¬ ∃ j : Fin n, n ≤ j.val ∧ banks j = k := by
        rintro ⟨j, hj, _⟩; omega
      simp [hn]
    refine ⟨1, ?_, ?_⟩
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, TM2.step, program, TM2.stepAux, hf]
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, costFrom]
  | cast i ih =>
    have h := (drain_call banks i S saved).trans
      (ih (Function.update S (banks i) []) none)
    rw [clearFrom_step banks hinj, ← Nat.add_assoc, ← costFrom_step banks hinj] at h
    exact h

theorem source_exec (banks : Fin n → K) (hinj : Function.Injective banks)
    (S : K → Bits) (saved : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program banks) ⟨some 0, saved, S⟩
      ⟨none, none, cleared banks S⟩ (cost banks S + 1) := by
  have hf : clearFrom banks 0 S = cleared banks S := by
    funext k
    simp [clearFrom, cleared]
  have h := from_exec banks hinj 0 S saved
  rw [hf] at h
  simpa only [costFrom, Fin.val_zero, Nat.zero_le, ite_true, cost] using h

omit [DecidableEq K] in
theorem cost_bound (banks : Fin n → K) (S : K → Bits) (H : ℕ)
    (h : ∀ i, (S (banks i)).length ≤ H) : cost banks S ≤ n * (H ^ 2 + 3 * H + 3) := by
  unfold cost
  calc
    _ ≤ ∑ _i : Fin n, (H ^ 2 + 3 * H + 3) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := h i
      nlinarith
    _ = _ := by simp

theorem cost_bound_after_execution {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ}
    {c d : TM2.Cfg (fun _ : K => Bool) Λ σ} {B H : ℕ}
    (banks : Fin n → K) (h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M c d B)
    (hinit : ∀ i, (c.stk (banks i)).length ≤ H) :
    cost banks d.stk ≤ n * ((H + B) ^ 2 + 3 * (H + B) + 3) := by
  apply cost_bound banks d.stk (H + B)
  intro i
  exact (execution_length_le h (banks i)).trans (Nat.add_le_add_right (hinit i) B)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidStackCleanup

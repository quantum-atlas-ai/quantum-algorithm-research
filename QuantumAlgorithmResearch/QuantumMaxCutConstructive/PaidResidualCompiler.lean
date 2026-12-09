import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidStackCleanup
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! An actual wrapper preserves the result of a finite stack program and drains
all its original stacks. The source budget is proof data, never finite control.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler

inductive Slot (K : Type) where
  | body (k : K) | temp | output
  deriving DecidableEq, Fintype
inductive Label (K Λ : Type) [Fintype K] where
  | body (l : Λ) | copy1 (l : Fin 1) | copy2 (l : Fin 1)
  | clean (l : PaidStackCleanup.Label (Fintype.card K)) | done
  deriving DecidableEq, Fintype
instance {K Λ : Type} [Fintype K] [Inhabited Λ] : Inhabited (Label K Λ) := ⟨.body default⟩

variable {K Λ σ : Type} [DecidableEq K] [Fintype K]
abbrev Local (σ : Type) := σ × Symbol
def state (S : K → Bits) (temp output : Bits) : Slot K → Bits
  | .body k => S k | .temp => temp | .output => output
noncomputable def banks : Fin (Fintype.card K) → Slot K :=
  fun i => .body ((Fintype.equivFin K).symm i)
omit [DecidableEq K] in
theorem banks_injective : Function.Injective (banks (K := K)) := by
  intro i j h
  exact (Fintype.equivFin K).symm.injective (Slot.body.inj h)
def copy1Code (outputStack : K) : Fin 2 → Slot K | 0 => .body outputStack | _ => .temp
def copy2Code : Fin 2 → Slot K | 0 => .temp | _ => .output
def getIO (v : Local σ) : Symbol := v.2
def putIO (v : Local σ) (w : Symbol) : Local σ := (v.1, w)

noncomputable def program [Inhabited σ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (outputStack : K) :
    Label K Λ → TM2.Stmt (fun _ : Slot K => Bool) (Label K Λ) (Local σ)
  | .body l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.body Label.body (.copy1 0) Prod.fst
      (fun v w => (w, v.2)) (M l)
  | .copy1 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copy1Code outputStack) Label.copy1 (.copy2 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .copy2 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copy2Code Label.copy2 (.clean 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .clean l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.clean .done getIO putIO
      (PaidStackCleanup.program (banks (K := K)) l)
  | .done => .load (fun _ => default) .halt

omit [Fintype K] in
private theorem frame_eq {I : Type} [DecidableEq I] (code : I → Slot K)
    (hinj : Function.Injective code) (S T : Slot K → Bits) (data : I → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift [Inhabited σ] {I Λ' σ' : Type} [DecidableEq I]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (outputStack : K)
    (code : I → Slot K) (hinj : Function.Injective code)
    (labels : Λ' → Label K Λ) (ret : Label K Λ)
    (get : Local σ → σ') (put : Local σ → σ' → Local σ)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (P : Λ' → TM2.Stmt (fun _ : I => Bool) Λ' σ')
    (hcode : ∀ l, program M outputStack (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local σ) (S T : Slot K → Bits) (s t : I → Bits) (l : Λ') (last : σ') (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M outputStack) ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P (program M outputStack) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hnc.trans_le hc

omit [DecidableEq K] [Fintype K] in
private theorem copy1_injective (out : K) : Function.Injective (copy1Code out) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [copy1Code]
omit [DecidableEq K] [Fintype K] in
private theorem copy2_injective : Function.Injective (copy2Code (K := K)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [copy2Code]

theorem body_call [Inhabited Λ] [Inhabited σ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (inputStack outputStack : K)
    (input : Bits) (B : ℕ) (v : σ) (S : K → Bits)
    (h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M (TM2.init inputStack input.reverse) ⟨none, v, S⟩ B) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M outputStack) (TM2.init (.body inputStack) input.reverse)
      ⟨some (.copy1 0), (v, none), state S [] []⟩ B := by
  refine lift M outputStack Slot.body (fun _ _ h => Slot.body.inj h)
    Label.body (.copy1 0) Prod.fst (fun v w => (w, v.2))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) M (fun _ => rfl)
    default _ _ _ _ default v B h ?_ ?_ ?_
  · intro k
    by_cases hk : k = inputStack
    · subst k; simp [Function.update]
    · simp [Function.update, hk]
  · intro k; rfl
  · intro j hj
    cases j with
    | body k => exact (hj k rfl).elim
    | temp => simp [state]
    | output => simp [state]

theorem copy1_call [Inhabited σ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (out : K) (S : K → Bits) (v : σ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M out)
      ⟨some (.copy1 0), (v, none), state S [] []⟩
      ⟨some (.copy2 0), (v, none),
        state (Function.update S out []) (S out).reverse []⟩
      (20 * (1 + (S out).length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (S out) [] none
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (S out) [] none
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hr hc
  refine lift M out (copy1Code out) (copy1_injective out) Label.copy1 (.copy2 0)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) (v, none) _ _ _ _ _ _ _
    ⟨(S out).length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> simp [state, copy1Code]
  · intro j hj
    cases j with
    | body k =>
      have hk : k ≠ out := fun he => hj 0 (congrArg Slot.body he.symm)
      exact Function.update_of_ne hk [] S
    | temp => exact (hj 1 rfl).elim
    | output => rfl

theorem copy2_call [Inhabited σ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (out : K)
    (S : K → Bits) (temp : Bits) (v : σ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M out)
      ⟨some (.copy2 0), (v, none), state S temp []⟩
      ⟨some (.clean 0), (v, none), state S [] temp.reverse⟩
      (20 * (1 + temp.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run temp [] none
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock temp [] none
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hr hc
  refine lift M out copy2Code copy2_injective Label.copy2 (.clean 0)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) (v, none) _ _ _ _ _ _ _
    ⟨temp.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | body k => rfl
    | temp => exact (hj 0 rfl).elim
    | output => exact (hj 1 rfl).elim

theorem cleared_state (S : K → Bits) (output : Bits) :
    PaidStackCleanup.cleared banks (state S [] output) = state (fun _ => []) [] output := by
  classical
  funext j
  cases j with
  | body k =>
    simpa only [banks, Equiv.symm_apply_apply, state] using
      PaidStackCleanup.cleared_at banks (state S [] output) ((Fintype.equivFin K) k)
  | temp =>
    apply PaidStackCleanup.cleared_outside
    intro i; simp [banks]
  | output =>
    apply PaidStackCleanup.cleared_outside
    intro i; simp [banks]

theorem clean_call [Inhabited σ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (out : K)
    (S : K → Bits) (output : Bits) (v : σ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M out) ⟨some (.clean 0), (v, none), state S [] output⟩
      ⟨some .done, (v, none), state (fun _ => []) [] output⟩
      (PaidStackCleanup.cost banks (state S [] output) + 1) := by
  have h := PaidStackCleanup.source_exec banks banks_injective (state S [] output) none
  rw [cleared_state] at h
  refine lift M out id (fun _ _ h => h) Label.clean .done
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidStackCleanup.program banks) (fun _ => rfl) (v, none) _ _ _ _ _ _ _ h
    (fun _ => rfl) (fun _ => rfl) ?_
  intro j hj
  exact (hj j rfl).elim

def sourceBudget (input output : Bits) (B : ℕ) : ℕ :=
  B + 40 * (1 + output.length) ^ 2 +
    Fintype.card K * ((input.length + B) ^ 2 + 3 * (input.length + B) + 3) + 2

theorem source_exec [Inhabited Λ] [Inhabited σ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (inputStack outputStack : K)
    (input output : Bits) (B : ℕ) (v : σ) (S : K → Bits)
    (h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M (TM2.init inputStack input.reverse) ⟨none, v, S⟩ B)
    (hout : S outputStack = output.reverse) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M outputStack) (TM2.init (.body inputStack) input.reverse)
      ⟨none, default, Function.update (fun _ => []) .output output.reverse⟩
      (sourceBudget (K := K) input output B) := by
  have e0 := body_call M inputStack outputStack input B v S h
  have e1 := copy1_call M outputStack S v
  have e2 := copy2_call M outputStack (Function.update S outputStack []) (S outputStack).reverse v
  have e3 := clean_call M outputStack (Function.update S outputStack []) (S outputStack) v
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M outputStack)
      ⟨some .done, (v, none), state (fun _ => []) [] (S outputStack)⟩
      ⟨none, default, state (fun _ => []) [] (S outputStack)⟩ 1 := ⟨1, rfl, le_rfl⟩
  have ee := (((e0.trans e1).trans
    (by simpa only [List.reverse_reverse] using e2)).trans e3).trans e4
  have hlen (k : K) : (S k).length ≤ input.length + B := by
    have hh := PaidStackCleanup.execution_length_le h k
    have hi : ((TM2.init inputStack input.reverse : TM2.Cfg (fun _ : K => Bool) Λ σ).stk k).length ≤
        input.length := by
      by_cases hk : k = inputStack
      · subst k; simp [TM2.init]
      · simp [TM2.init, hk]
    exact hh.trans (Nat.add_le_add_right hi B)
  have hc : PaidStackCleanup.cost banks
      (state (Function.update S outputStack []) [] (S outputStack)) ≤
        Fintype.card K * ((input.length + B) ^ 2 + 3 * (input.length + B) + 3) := by
    apply PaidStackCleanup.cost_bound _ _ (input.length + B)
    intro i
    simp only [banks, state]
    by_cases hi : (Fintype.equivFin K).symm i = outputStack
    · rw [hi, Function.update_self]
      exact Nat.zero_le _
    · simpa only [Function.update_of_ne hi] using hlen ((Fintype.equivFin K).symm i)
  have hf (bits : Bits) : state (K := K) (fun _ => []) [] bits =
      Function.update (fun _ => []) .output bits := by
    funext j
    cases j <;> simp [state]
  rw [hout, hf] at ee
  apply ee.mono
  simp only [List.length_reverse]
  unfold sourceBudget
  rw [hout] at hc
  nlinarith

def rawBudget (input output : Bits) (B : ℕ) : ℕ :=
  (1 + input.length) ^ 2 + sourceBudget (K := K) input output B + (1 + output.length) ^ 2

theorem raw_residual_compiler [Inhabited Λ] [Fintype Λ] [Inhabited σ] [Fintype σ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (inputStack outputStack : K) :
    ∃ (q : ℕ) (N : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ (input output : Bits) (B : ℕ) (v : σ) (S : K → Bits),
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M (TM2.init inputStack input.reverse) ⟨none, v, S⟩ B →
        S outputStack = output.reverse →
        Runs N input output (C * rawBudget (K := K) input output B)
          (C * rawBudget (K := K) input output B) := by
  obtain ⟨q, N, C, hC, hN⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program M outputStack) (.body inputStack) .output
  refine ⟨q, N, C, hC, ?_⟩
  intro input output B v S h hout
  obtain ⟨ticks, hr, hc⟩ := source_exec M inputStack outputStack input output B v S h hout
  have hh := hN input output ticks default hr
  have hb : C * ((1 + input.length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program M outputStack) ticks
        (TM2.init (.body inputStack) input.reverse) + (1 + output.length) ^ 2) ≤
      C * rawBudget (K := K) input output B := by
    apply Nat.mul_le_mul_left
    unfold rawBudget
    omega
  exact runs_mono hh hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler

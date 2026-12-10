import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateFrontend
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! # One paid fixed-gate decoder source and raw machine

The frontend, record loop, preserved-word output and complete auxiliary-bank
cleanup share one finite source program. No decoded numeric count controls a
loop or occurs in its fee budget.
-/
set_option autoImplicit false
open Turing

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateDecoderMachine
open FiniteAlgorithmContract

/-- Syntactic certificate used only to prove reader monotonicity. -/
def noPush {K Λ σ : Type} [DecidableEq K] (watched : K) : TM2.Stmt (fun _ : K => Bool) Λ σ → Bool
  | .push k _ q => decide (k ≠ watched) && noPush watched q
  | .peek _ _ q | .pop _ _ q | .load _ q => noPush watched q
  | .branch _ a b => noPush watched a && noPush watched b
  | .goto _ | .halt => true

theorem noPush_step {K Λ σ : Type} [DecidableEq K] (watched : K)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (h : noPush watched q = true)
    (v : σ) (S : K → Bits) : ((TM2.stepAux q v S).stk watched).length ≤ (S watched).length := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [noPush, Bool.and_eq_true, decide_eq_true_eq] at h
    have hi := ih h.2 v (Function.update S k (f v :: S k))
    simpa only [TM2.stepAux, Function.update_of_ne h.1.symm] using hi
  | peek k f q ih => exact ih h (f v (S k).head?) S
  | pop k f q ih =>
    have hi := ih h (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : watched = k
    · subst watched
      simp only [Function.update_self] at hi
      exact hi.trans (by simp [List.length_tail])
    · simpa only [TM2.stepAux, Function.update_of_ne hk] using hi
  | load f q ih => exact ih h (f v) S
  | branch f a b iha ihb =>
    simp only [noPush, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    cases hv : f v <;> simp only [TM2.stepAux, hv, cond_false, cond_true]
    · exact ihb hb v S
    · exact iha ha v S
  | goto f => exact le_rfl
  | halt => exact le_rfl

theorem noPush_run {K Λ σ : Type} [DecidableEq K] (watched : K)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (h : ∀ l, noPush watched (M l) = true)
    (ticks : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M ticks first = some last) : (last.stk watched).length ≤ (first.stk watched).length := by
  induction ticks generalizing first with
  | zero => cases Option.some.inj hr; exact le_rfl
  | succ ticks ih =>
    cases hs : TM2.step M first with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, hs] at hr
    | some next =>
      have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M ticks next = some last := by simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, hs, Option.bind_some] using hr
      have hi := ih next ht
      rcases first with ⟨l, v, S⟩
      cases l with
      | none => simp [TM2.step] at hs
      | some l =>
        have he : TM2.stepAux (M l) v S = next := Option.some.inj hs
        exact hi.trans (by rw [← he]; exact noPush_step watched (M l) (h l) v S)

theorem loop_reader_noPush (l : PaidFixedGateRecordLoop.Label) :
    noPush (Sum.inl PaidFixedGateRecordParser.Slot.reader) (PaidFixedGateRecordLoop.program l) = true := by
  revert l
  decide +kernel

abbrev Slot := PaidFixedGateRecordLoop.Slot ⊕ Fin 4

def loopDefault : PaidFixedGateRecordLoop.Local :=
  {parsed := {tagged := ((false, none), (false, 0, none)), wires := {valid := false, tag := 0, compared := ((.eq, none, none), none), io := none}, ok := false, io := none}, guarded := (.zero, (false, none), none), ok := false, io := none}
instance : Inhabited PaidFixedGateRecordLoop.Local := ⟨loopDefault⟩
structure Local where
  front : PaidFixedGateFrontend.Local
  loop : PaidFixedGateRecordLoop.Local
  io : Symbol
  deriving DecidableEq, Fintype, Inhabited
inductive Label where
  | front (l : PaidFixedGateFrontend.Label) | afterFront
  | loop (l : PaidFixedGateRecordLoop.Label) | afterLoop
  | emit (ok : Bool) | move (second : Bool) (l : Fin 1)
  | clear (bank : Fin 15) (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.front (.move .input 0)⟩
def getFront (v : Local) := v.front
def putFront (v : Local) (p : PaidFixedGateFrontend.Local) : Local := {v with front := p}
def getLoop (v : Local) := v.loop
def putLoop (v : Local) (p : PaidFixedGateRecordLoop.Local) : Local := {v with loop := p}
def getIO (v : Local) := v.io
def putIO (v : Local) (io : Symbol) : Local := {v with io := io}
def originalKey : Slot := .inr 0
def binaryKey : Slot := .inr 2
def outputKey : Slot := .inr 3

def extras (original binary output : Bits) : Fin 4 → Bits := ![original, [], binary, output]
def state (width reader count fuel original binary output : Bits) : Slot → Bits :=
  Sum.elim (PaidFixedGateRecordLoop.ready width reader count fuel) (extras original binary output)

def frontCode : PaidFixedGateFrontend.Slot → Slot
  | .reader => .inl (.inl .reader) | .unary => .inr 1 | .width => .inl (.inl .width)
  | .binary => binaryKey | .temp => .inl (.inr 1) | .markers => .inl (.inl (.work .markers))
  | .payload => .inl (.inl (.work .tagPayload)) | .count => .inl (.inr 0)
  | .original => originalKey | .fuel => .inl (.inr 2)
theorem frontCode_injective : Function.Injective frontCode := by decide +kernel

def moveCode (second : Bool) : Fin 2 → Slot := if second then ![binaryKey, outputKey] else ![originalKey, binaryKey]
def moveNext (second : Bool) : Label := if second then .clear 0 0 else .move true 0

def clearKey : Fin 15 → Slot :=
  ![.inl (.inl .width), .inl (.inl .reader), .inl (.inl (.work .markers)), .inl (.inl (.work .tagPayload)),
    .inl (.inl (.work .first)), .inl (.inl (.work .second)), .inl (.inl (.work .temp)),
    .inl (.inl (.work .left)), .inl (.inl (.work .right)),
    .inl (.inr 0), .inl (.inr 1), .inl (.inr 2), .inr 0, .inr 1, .inr 2]
def clearNext (bank : Fin 15) : Label := if h : bank.val + 1 < 15 then .clear ⟨bank.val + 1, h⟩ 0 else .done

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front .afterFront getFront putFront (PaidFixedGateFrontend.program l)
  | .afterFront => .branch (fun v => v.front.checked.1)
      (.goto (fun _ => .loop (.guard (.counter .borrow)))) (.goto (fun _ => .emit false))
  | .loop l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Sum.inl Label.loop .afterLoop getLoop putLoop (PaidFixedGateRecordLoop.program l)
  | .afterLoop => .goto (fun v => .emit v.loop.ok)
  | .emit ok => .push outputKey (fun _ => ok) (.goto (fun _ => if ok then .move false 0 else .clear 0 0))
  | .move second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (moveCode second) (Label.move second) (moveNext second) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .clear bank l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => clearKey bank) (Label.clear bank) (clearNext bank) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .halt

noncomputable section

theorem frame_target {K : Type} [DecidableEq K] (code : K → Slot)
    (saved target : Slot → Bits) (data : K → Bits) (hinj : Function.Injective code)
    (hm : ∀ k, target (code k) = data k)
    (ho : ∀ bank, (∀ k, code k ≠ bank) → target bank = saved bank) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code saved data = target := by
  classical
  funext bank
  by_cases he : ∃ k, code k = bank
  · obtain ⟨k, rfl⟩ := he
    exact (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code saved data hinj k).trans (hm k).symm
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code saved data bank (fun k hk => he ⟨k, hk⟩)]
    exact (ho bank (fun k hk => he ⟨k, hk⟩)).symm

theorem front_call (n : ℕ) (input : Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.front (.move .input 0)), v,
        state [] [] [] [] [] (decoderInput n input).reverse []⟩ =
        some ⟨some .afterFront, putFront v ⟨(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var, none⟩,
          state n.bits.reverse ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).stk 0)
            (((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).stk 2).reverse) (List.replicate input.length true) input.reverse [] []⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.front (.move .input 0)), v,
        state [] [] [] [] [] (decoderInput n input).reverse []⟩ ≤ 2000 * (1 + n + input.length) ^ 3 := by
  let saved := state [] [] [] [] [] (decoderInput n input).reverse []
  let r := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  let target := state n.bits.reverse (r.stk 0) (r.stk 2).reverse (List.replicate input.length true) input.reverse [] []
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame frontCode saved (PaidFixedGateFrontend.store (PaidFixedGateFrontend.initial n input)) = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ frontCode_injective
    intro k
    cases k <;> rfl
  have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame frontCode saved (PaidFixedGateFrontend.store (PaidFixedGateFrontend.prepared n input)) = target := by
    apply frame_target _ _ _ _ frontCode_injective
    · intro k
      cases k <;> rfl
    · intro bank hb
      cases bank with
      | inl bank =>
        cases bank with
        | inl bank => cases bank with | width => exact (hb .width rfl).elim | reader => exact (hb .reader rfl).elim | work w => cases w <;> rfl
        | inr k => fin_cases k <;> first | rfl | exact (hb .count rfl).elim | exact (hb .fuel rfl).elim
      | inr k => fin_cases k <;> first | rfl | exact (hb .original rfl).elim | exact (hb .binary rfl).elim
  obtain ⟨ticks, hr, hc⟩ := PaidFixedGateFrontend.complete n input (getFront v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution frontCode Label.front .afterFront getFront putFront
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame frontCode saved) (fun S k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ S frontCode_injective k)
    (fun S k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ S frontCode_injective k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) PaidFixedGateFrontend.program program (fun _ => rfl) v ticks _ _ hr
  have hp : putFront v (getFront v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hf, ht, hp] at hR hC
  exact ⟨ticks, hR, hC.trans_le hc⟩

theorem loop_call (n : ℕ) (input count fuel original : Bits) (v : Local) (hf : input.length ≤ fuel.length) :
    ∃ ticks last reader,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.loop (.guard (.counter .borrow))), v,
        state n.bits.reverse input count fuel original [] []⟩ =
        some ⟨some .afterLoop, putLoop v last, state n.bits.reverse reader [] [] original [] []⟩ ∧
      last.ok = (FiniteAlgorithmContract.decodeWord n (natBits (binaryValue count) ++ input)).isSome ∧
      reader.length ≤ input.length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.loop (.guard (.counter .borrow))), v,
        state n.bits.reverse input count fuel original [] []⟩ ≤
          20000 * (1 + n.bits.length + count.length + fuel.length + input.length) ^ 3 := by
  obtain ⟨ticks, last, reader, hr, hok, hc⟩ := PaidFixedGateRecordLoop.complete n input count fuel (getLoop v) hf
  have hlen := noPush_run (Sum.inl PaidFixedGateRecordParser.Slot.reader)
    PaidFixedGateRecordLoop.program loop_reader_noPush ticks _ _ hr
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Sum.inl Label.loop .afterLoop getLoop putLoop
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame (extras original [] [])) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_at _) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_update _)
    (fun _ _ => rfl) (fun _ _ _ => rfl) PaidFixedGateRecordLoop.program program (fun _ => rfl) v ticks _ _ hr
  have hp : putLoop v (getLoop v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hp] at hR hC
  exact ⟨ticks, last, reader, hR, hok, hlen, hC.trans_le hc⟩

theorem clear_call (bank : Fin 15) (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((S (clearKey bank)).length + 1) ⟨some (.clear bank 0), v, S⟩ =
      some ⟨some (clearNext bank), putIO v none, Function.update S (clearKey bank) []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((S (clearKey bank)).length + 1) ⟨some (.clear bank 0), v, S⟩ =
      (S (clearKey bank)).length ^ 2 + 3 * (S (clearKey bank)).length + 3 := by
  let code : Fin 1 → Slot := fun _ => clearKey bank
  have hinj : Function.Injective code := fun _ _ _ => Subsingleton.elim _ _
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (S (clearKey bank))) = S := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ hinj
    intro k
    rfl
  have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) = Function.update S (clearKey bank) [] := by
    have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (S (clearKey bank))) hinj 0 []
    simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack_update, hf] using h
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (S (clearKey bank)) (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code (Label.clear bank) (clearNext bank) getIO putIO
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ data hinj k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v ((S (clearKey bank)).length + 1) _ _ hr
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hf, ht, hp] at hR hC
  exact ⟨hR, hC.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock _ _)⟩

def clearStart : List (Fin 15) → Label | [] => .done | k :: _ => .clear k 0
def clearRoute : List (Fin 15) → Prop | [] => True | k :: ks => clearNext k = clearStart ks ∧ clearRoute ks
def cleared (S : Slot → Bits) : List (Fin 15) → Slot → Bits
  | [] => S | k :: ks => cleared (Function.update S (clearKey k) []) ks
def clearVar (v : Local) : List (Fin 15) → Local | [] => v | _ :: _ => putIO v none
def clearCost (S : Slot → Bits) : List (Fin 15) → ℕ
  | [] => 1
  | k :: ks => (S (clearKey k)).length ^ 2 + 3 * (S (clearKey k)).length + 3 +
      clearCost (Function.update S (clearKey k) []) ks

theorem clear_list (banks : List (Fin 15)) (hroute : clearRoute banks) (S : Slot → Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (clearStart banks), v, S⟩ =
        some ⟨none, clearVar v banks, cleared S banks⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (clearStart banks), v, S⟩ ≤ clearCost S banks := by
  induction banks generalizing S v with
  | nil => exact ⟨1, rfl, le_rfl⟩
  | cons bank banks ih =>
    obtain ⟨hn, ht⟩ := hroute
    obtain ⟨hr, hc⟩ := clear_call bank S v
    rw [hn] at hr
    obtain ⟨ticks, hR, hC⟩ := ih ht (Function.update S (clearKey bank) []) (putIO v none)
    have eD : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨(S (clearKey bank)).length + 1, hr, hc.le⟩
    have eR : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨ticks, hR, hC⟩
    obtain ⟨total, hrun, hclock⟩ := eD.trans eR
    have he : clearVar (putIO v none) banks = putIO v none := by cases banks <;> rfl
    rw [he] at hrun
    exact ⟨total, hrun, hclock⟩

def workList : List (Fin 15) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
theorem workList_route : clearRoute workList := by norm_num [workList, clearRoute, clearNext, clearStart, Fin.ext_iff]

theorem cleared_all (S : Slot → Bits) :
    cleared S workList = Function.update (fun _ => []) outputKey (S outputKey) := by
  funext j
  cases j with
  | inl j =>
    cases j with
    | inl j => cases j with | width => simp [cleared, workList, clearKey, outputKey] | reader => simp [cleared, workList, clearKey, outputKey] | work w => cases w <;> simp [cleared, workList, clearKey, outputKey]
    | inr j => fin_cases j <;> simp [cleared, workList, clearKey, outputKey, Fin.ext_iff]
  | inr j => fin_cases j <;> simp [cleared, workList, clearKey, outputKey, Fin.ext_iff]

theorem clearCost_bound (banks : List (Fin 15)) (S : Slot → Bits) (H : ℕ)
    (hH : ∀ k, (S (clearKey k)).length ≤ H) :
    clearCost S banks ≤ (banks.length + 1) * (H ^ 2 + 3 * H + 4) := by
  induction banks generalizing S with
  | nil => simp [clearCost]
  | cons k ks ih =>
    have hnew : ∀ j, ((Function.update S (clearKey k) []) (clearKey j)).length ≤ H := by
      intro j
      by_cases he : clearKey j = clearKey k
      · rw [he, Function.update_self]
        exact Nat.zero_le _
      · simpa only [Function.update_of_ne he] using hH j
    have ht := ih _ hnew
    have hb := hH k
    have hb2 := Nat.pow_le_pow_left hb 2
    simp only [clearCost, List.length_cons]
    nlinarith

theorem cleanup (S : Slot → Bits) (v : Local) (H : ℕ) (hH : ∀ k, (S (clearKey k)).length ≤ H) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.clear 0 0), v, S⟩ =
        some ⟨none, putIO v none, Function.update (fun _ => []) outputKey (S outputKey)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.clear 0 0), v, S⟩ ≤ 16 * (H ^ 2 + 3 * H + 4) := by
  obtain ⟨ticks, hr, hc⟩ := clear_list workList workList_route S v
  rw [cleared_all] at hr
  exact ⟨ticks, hr, hc.trans (clearCost_bound workList S H hH)⟩

def moveFrame (second : Bool) (S : Slot → Bits) (data : Fin 2 → Bits) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (moveCode second) S data
theorem moveCode_injective (second : Bool) : Function.Injective (moveCode second) := by cases second <;> decide +kernel

theorem move_call (second : Bool) (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((S (moveCode second 0)).length + 1) ⟨some (.move second 0), v, S⟩ =
      some ⟨some (moveNext second), putIO v none,
        moveFrame second S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((S (moveCode second 0)).reverse ++ S (moveCode second 1)))⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((S (moveCode second 0)).length + 1) ⟨some (.move second 0), v, S⟩ =
      (S (moveCode second 0)).length * (2 * ((S (moveCode second 0)).length + (S (moveCode second 1)).length) + 5) + 3 := by
  have hinj := moveCode_injective second
  have hf : moveFrame second S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (S (moveCode second 0)) (S (moveCode second 1))) = S := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ hinj
    intro k
    fin_cases k <;> rfl
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (S (moveCode second 0)) (S (moveCode second 1)) (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (moveCode second) (Label.move second) (moveNext second) getIO putIO
    (moveFrame second S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ data hinj k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v ((S (moveCode second 0)).length + 1) _ _ hr
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hf, hp] at hR hC
  exact ⟨hR, hC.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock _ _ _)⟩

theorem move_frame_state (second : Bool) (width reader count fuel original binary output : Bits) (a b : Bits) :
    moveFrame second (state width reader count fuel original binary output) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b) =
      if second then state width reader count fuel original a b else state width reader count fuel a b output := by
  apply frame_target _ _ _ _ (moveCode_injective second)
  · intro k
    cases second <;> fin_cases k <;> rfl
  · intro bank hb
    cases bank with
    | inl bank => cases second <;> rfl
    | inr k =>
      fin_cases k <;> cases second <;>
        first | rfl | exact (hb 0 rfl).elim | exact (hb 1 rfl).elim

theorem state_output (width reader count fuel original binary output value : Bits) :
    Function.update (state width reader count fuel original binary output) outputKey value =
      state width reader count fuel original binary value := by
  funext bank
  cases bank with
  | inl bank => rfl
  | inr k => fin_cases k <;> simp [state, extras, outputKey, Fin.ext_iff]

theorem state_height (width reader count fuel original binary output : Bits) (H : ℕ)
    (hw : width.length ≤ H) (hr : reader.length ≤ H) (hc : count.length ≤ H)
    (hf : fuel.length ≤ H) (ho : original.length ≤ H) (hb : binary.length ≤ H) :
    ∀ k, ((state width reader count fuel original binary output) (clearKey k)).length ≤ H := by
  intro k
  fin_cases k <;> simp [state, extras, clearKey, PaidFixedGateRecordLoop.ready,
    PaidFixedGateRecordParser.ready, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple, Fin.ext_iff] <;> assumption

theorem after_front (width reader count fuel original : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterFront, v, state width reader count fuel original [] []⟩
      ⟨some (if v.front.checked.1 then .loop (.guard (.counter .borrow)) else .emit false), v,
        state width reader count fuel original [] []⟩ 1 := by
  refine ⟨1, ?_, ?_⟩
  · cases h : v.front.checked.1 <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, h]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program]

theorem after_loop (width reader original : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterLoop, v, state width reader [] [] original [] []⟩
      ⟨some (.emit v.loop.ok), v, state width reader [] [] original [] []⟩ 1 := ⟨1, rfl, le_rfl⟩

/-- Actual preserved-word output followed by physical cleanup of every other
bank. Output reversal is the raw compiler's ABI, not a re-encoding oracle. -/
theorem emit_output (ok : Bool) (width reader count fuel word : Bits) (v : Local) (H : ℕ)
    (hw : width.length ≤ H) (hr : reader.length ≤ H) (hc : count.length ≤ H)
    (hf : fuel.length ≤ H) (ho : word.length ≤ H) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.emit ok), v, state width reader count fuel word.reverse [] []⟩ =
        some ⟨none, putIO v none, Function.update (fun _ => []) outputKey
          ((if ok then true :: word else [false]).reverse)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.emit ok), v, state width reader count fuel word.reverse [] []⟩ ≤
        1000 * (1 + H) ^ 2 := by
  have hPush : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.emit ok), v, state width reader count fuel word.reverse [] []⟩
      ⟨some (if ok then .move false 0 else .clear 0 0), v, state width reader count fuel word.reverse [] [ok]⟩ 4 := by
    refine ⟨1, ?_, ?_⟩
    · exact congrArg (fun S : Slot → Bits => some (⟨some (if ok then .move false 0 else .clear 0 0), v, S⟩ :
        TM2.Cfg (fun _ : Slot => Bool) Label Local)) (state_output width reader count fuel word.reverse [] [] [ok])
    · change (4 : ℕ) ≤ 4
      exact le_rfl
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hPush
    obtain ⟨tc, hC, hCC⟩ := cleanup (state width reader count fuel word.reverse [] [false]) v H
      (state_height _ _ _ _ _ _ _ H hw hr hc hf (by simpa using ho) (by simp))
    have eC : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨tc, hC, hCC⟩
    obtain ⟨ticks, hrun, hcost⟩ := hPush.trans eC
    refine ⟨ticks, hrun, hcost.trans ?_⟩
    nlinarith
  | true =>
    simp only [if_true] at hPush
    have hM := move_call false (state width reader count fuel word.reverse [] [true]) v
    simp only [move_frame_state, Bool.false_eq_true, if_false, moveNext] at hM
    have eM : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        ⟨some (.move false 0), v, state width reader count fuel word.reverse [] [true]⟩
        ⟨some (.move true 0), putIO v none, state width reader count fuel [] word [true]⟩
        (word.length * (2 * word.length + 5) + 3) := by
      refine ⟨word.length + 1, ?_, ?_⟩
      · simpa [state, extras, moveCode, originalKey, binaryKey] using hM.1
      · simpa [state, extras, moveCode, originalKey, binaryKey] using hM.2.le
    have hN := move_call true (state width reader count fuel [] word [true]) (putIO v none)
    simp only [move_frame_state, if_true, moveNext] at hN
    have eN : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        ⟨some (.move true 0), putIO v none, state width reader count fuel [] word [true]⟩
        ⟨some (.clear 0 0), putIO v none, state width reader count fuel [] [] (word.reverse ++ [true])⟩
        (word.length * (2 * (word.length + 1) + 5) + 3) := by
      refine ⟨word.length + 1, ?_, ?_⟩
      · simpa [state, extras, moveCode, binaryKey, outputKey, putIO] using hN.1
      · simpa [state, extras, moveCode, binaryKey, outputKey] using hN.2.le
    obtain ⟨tc, hC, hCC⟩ := cleanup (state width reader count fuel [] [] (word.reverse ++ [true])) (putIO v none) H
      (state_height _ _ _ _ _ _ _ H hw hr hc hf (by simp) (by simp))
    have eC : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨tc, hC, hCC⟩
    obtain ⟨ticks, hrun, hcost⟩ := ((hPush.trans eM).trans eN).trans eC
    refine ⟨ticks, ?_, hcost.trans ?_⟩
    · simpa [putIO, state, extras, outputKey] using hrun
    · have ho2 := Nat.pow_le_pow_left ho 2
      nlinarith

set_option maxHeartbeats 1000000 in
/-- The whole source computation pays frontend, validation, output and cleanup
in one run. The final heap has exactly the raw compiler's single output bank. -/
theorem complete_source (n : ℕ) (input : Bits) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.front (.move .input 0)), v,
        state [] [] [] [] [] (decoderInput n input).reverse []⟩ =
        some ⟨none, last, Function.update (fun _ => []) outputKey (decoderOutput n input).reverse⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.front (.move .input 0)), v,
        state [] [] [] [] [] (decoderInput n input).reverse []⟩ ≤
          1000000 * (1 + n + input.length) ^ 3 := by
  let B := 1 + n + input.length
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hB2 : B ≤ B ^ 2 := Nat.le_pow (by decide)
  have h23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB (by decide)
  have hn : n ≤ B := by dsimp [B]; omega
  have hi : input.length ≤ B := by dsimp [B]; omega
  have hw : n.bits.reverse.length ≤ B := by simpa only [List.length_reverse] using (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n).trans hn
  let r := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  let fuel := List.replicate input.length true
  have hsize := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.result_size input []
  change (r.stk 0).length + (r.stk 1).length + (r.stk 2).length ≤ input.length + 0 at hsize
  have hrlen : (r.stk 0).length ≤ input.length := by omega
  have hclen : (r.stk 2).length ≤ input.length := by omega
  let vF := putFront v ⟨r.var, none⟩
  obtain ⟨tf, hF, hFC⟩ := front_call n input v
  have eF : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _
      ⟨some .afterFront, vF, state n.bits.reverse (r.stk 0) (r.stk 2).reverse fuel input.reverse [] []⟩
      (2000 * B ^ 3) := ⟨tf, hF, hFC⟩
  cases hp : readNat input with
  | none =>
    have hFlag : vF.front.checked.1 = false := PaidFixedGateRecordParser.nat_failure input hp
    have eA := after_front n.bits.reverse (r.stk 0) (r.stk 2).reverse fuel input.reverse vF
    rw [hFlag] at eA
    simp only [Bool.false_eq_true, if_false] at eA
    obtain ⟨te, hE, hEC⟩ := emit_output false n.bits.reverse (r.stk 0) (r.stk 2).reverse fuel input vF B
      hw (hrlen.trans hi) (by simpa only [List.length_reverse] using hclen.trans hi) (by simpa [fuel] using hi) hi
    have eE : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨te, hE, hEC⟩
    obtain ⟨ticks, hrun, hclock⟩ := (eF.trans eA).trans eE
    have hd : FiniteAlgorithmContract.decodeWord n input = none := by
      simp [FiniteAlgorithmContract.decodeWord, rawWordCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list, hp]
    refine ⟨ticks, putIO vF none, ?_, hclock.trans ?_⟩
    · simpa only [decoderOutput, hd, Bool.false_eq_true, if_false] using hrun
    · change _ ≤ 1000000 * B ^ 3
      nlinarith
  | some pair =>
    rcases pair with ⟨count, rest⟩
    have hs : input = natBits count ++ rest := readNat_sound input count rest hp
    have hr0 : r.stk 0 = rest := by simp [r, hs, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid]
    have hc0 : (r.stk 2).reverse = count.bits := by simp [r, hs, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid]
    have hFlag : vF.front.checked.1 = true := by
      change (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var.1 = true
      rw [hs, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid]
    have hrest : rest.length ≤ input.length := by rwa [hr0] at hrlen
    have hcount : count.bits.length ≤ input.length := by
      rw [← hc0, List.length_reverse]
      exact hclen
    rw [hr0, hc0] at eF
    have eA := after_front n.bits.reverse rest count.bits fuel input.reverse vF
    rw [hFlag] at eA
    simp only [if_true] at eA
    obtain ⟨tl, last, reader, hL, hok, hreader, hLC⟩ := loop_call n rest count.bits fuel input.reverse vF
      (by simpa [fuel] using hrest)
    have hbudget : 1 + n.bits.length + count.bits.length + fuel.length + rest.length ≤ 3 * B := by
      have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
      simp only [fuel, List.length_replicate]
      dsimp [B]
      omega
    have eL : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        ⟨some (.loop (.guard (.counter .borrow))), vF, state n.bits.reverse rest count.bits fuel input.reverse [] []⟩
        ⟨some .afterLoop, putLoop vF last, state n.bits.reverse reader [] [] input.reverse [] []⟩ (540000 * B ^ 3) := by
      refine ⟨tl, hL, hLC.trans ?_⟩
      calc
        _ ≤ 20000 * (3 * B) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbudget 3)
        _ = _ := by ring
    have hOK : last.ok = (FiniteAlgorithmContract.decodeWord n input).isSome := by
      simpa only [binaryValue_bits, ← hs] using hok
    have eB := after_loop n.bits.reverse reader input.reverse (putLoop vF last)
    simp only [putLoop] at eB
    rw [hOK] at eB
    obtain ⟨te, hE, hEC⟩ := emit_output (FiniteAlgorithmContract.decodeWord n input).isSome n.bits.reverse reader [] [] input
      (putLoop vF last) B hw ((hreader.trans hrest).trans hi) (by simp) (by simp) hi
    have eE : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨te, hE, hEC⟩
    obtain ⟨ticks, hrun, hclock⟩ := (((eF.trans eA).trans eL).trans eB).trans eE
    refine ⟨ticks, putIO (putLoop vF last) none, ?_, hclock.trans ?_⟩
    · simpa only [← PaidFixedGateDecoder.decoderOutput_eq_preserved n input] using hrun
    · change _ ≤ 1000000 * B ^ 3
      nlinarith

theorem init_eq (n : ℕ) (input : Bits) :
    (TM2.init binaryKey (decoderInput n input).reverse : TM2.Cfg (fun _ : Slot => Bool) Label Local) =
      ⟨some (.front (.move .input 0)), default, state [] [] [] [] [] (decoderInput n input).reverse []⟩ := by
  have hs : state [] [] [] [] [] (decoderInput n input).reverse [] =
      Function.update (fun _ => []) binaryKey (decoderInput n input).reverse := by
    funext j
    cases j with
    | inl j => cases j with | inl j => cases j <;> rfl | inr j => fin_cases j <;> rfl
    | inr j => fin_cases j <;> simp [state, extras, binaryKey, Fin.ext_iff]
  rw [hs]
  rfl

/-- The original unparameterized decoder contract: one raw machine and one
fixed polynomial precede every width and every malformed/accepted payload. -/
theorem raw_machine :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ (n : ℕ) (input : Bits),
      Runs M (decoderInput n input) (decoderOutput n input)
        (c * (n + input.length + 1) ^ 3) (c * (n + input.length + 1) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program binaryKey outputKey
  refine ⟨q, 1000010 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro n input
  obtain ⟨ticks, last, hr, hc⟩ := complete_source n input default
  rw [← init_eq] at hr hc
  have hraw := hM (decoderInput n input) (decoderOutput n input) ticks last hr
  let B := 1 + n + input.length
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hB2 : B ≤ B ^ 2 := Nat.le_pow (by decide)
  have h23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB (by decide)
  have hinput : 1 + (decoderInput n input).length ≤ 2 * B := by
    simp only [decoderInput, List.length_append, List.length_replicate, List.length_singleton]
    dsimp [B]
    omega
  have houtput : 1 + (decoderOutput n input).length ≤ 2 * B := by
    have h := PaidFixedGateDecoder.decoderOutput_length n input
    dsimp [B]
    omega
  have hi2 := Nat.pow_le_pow_left hinput 2
  have ho2 := Nat.pow_le_pow_left houtput 2
  have hsum : (1 + (decoderInput n input).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init binaryKey (decoderInput n input).reverse) +
      (1 + (decoderOutput n input).length) ^ 2 ≤ 1000010 * B ^ 3 := by
    change _ ≤ 1000000 * B ^ 3 at hc
    nlinarith
  have hb : C * ((1 + (decoderInput n input).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init binaryKey (decoderInput n input).reverse) +
      (1 + (decoderOutput n input).length) ^ 2) ≤ 1000010 * C * (n + input.length + 1) ^ 3 := by
    calc
      _ ≤ C * (1000010 * B ^ 3) := Nat.mul_le_mul_left C hsum
      _ = _ := by dsimp [B]; ring
  exact runs_mono hraw hb hb

/-- The unchanged original contract, obtained from the actual uniform raw
machine above, with no supplied parser or complexity certificate. -/
theorem decoderPolynomialTime : DecoderPolynomialTime := by
  obtain ⟨q, c, M, hc, hM⟩ := raw_machine
  exact ⟨q, c, 3, M, hc, hM⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateDecoderMachine

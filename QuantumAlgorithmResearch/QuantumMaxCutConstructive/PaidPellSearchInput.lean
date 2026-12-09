import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSearchData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual counter/framed-seed preparation from the sole threshold word.
The counter is copied, the seven fixed seed bits are pushed, FrameCopy counts
that actual runtime word, and a paid handoff concatenates both real outputs.
The retained seed source is physically drained before halting. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchInput
inductive Slot where
  | raw | copy (k : PaidWordCopy.Slot) | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot)
  | reversed | hand (k : PaidFractionMultiplicationAdditionHandoff.Slot) | output
  deriving DecidableEq, Fintype
inductive Label where
  | copy (l : PaidWordCopy.Label) | seed | frame (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label)
  | transfer (l : Fin 1) | hand (l : PaidFractionMultiplicationAdditionHandoff.Label)
  | drain (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.copy default⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output

def seedSuffix : Bits := natBits 0 ++ (natBits 1 ++ natBits 1)
def seedWord (T : ℕ) : Bits := PellSearchData.encode (PellSearchData.seed T)
def outputWord (T : ℕ) : Bits := natBits T ++ framed (seedWord T)
theorem seedWord_eq (T : ℕ) : seedWord T = natBits T ++ seedSuffix := rfl

def copyCode (k : PaidWordCopy.Slot) : Slot := if k = .source then .raw else .copy k
def frameCode (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot) : Slot := if k = .source then .raw else .frame k
def transferCode : Fin 2 → Slot | 0 => .frame .output | _ => .reversed
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
  | .first => .copy .output | .second => .reversed | .input => .output | k => .hand k

theorem copyCode_inj : Function.Injective copyCode := by
  intro a b h; simp only [copyCode] at h; split_ifs at h <;> simp_all
theorem frameCode_inj : Function.Injective frameCode := by
  intro a b h; simp only [frameCode] at h; split_ifs at h <;> simp_all
theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]
theorem handCode_inj : Function.Injective handCode := by
  intro a b h; cases a <;> cases b <;> simp_all [handCode]
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy .seed id (fun _ w => w) (PaidWordCopy.program l)
  | .seed => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .raw seedSuffix (.goto (fun _ => .frame default))
  | .frame l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frameCode Label.frame (.transfer 0) id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.hand default) id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .hand l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand (.drain 0) id (fun _ w => w) (PaidFractionMultiplicationAdditionHandoff.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .raw) Label.drain .done id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .load (fun _ => default) .halt

def state (raw counter forward reversed output : Bits) : Slot → Bits
  | .raw => raw | .copy .output => counter | .frame .output => forward | .reversed => reversed | .output => output | _ => []
def initial (T : ℕ) : Config := TM2.init rawSlot (natBits T).reverse
def finalState (T : ℕ) : Slot → Bits := Function.update (fun _ => []) outputSlot (outputWord T).reverse
def drainFee (word : Bits) : ℕ := word.length ^ 2 + 3 * word.length + 3
def budget (T : ℕ) : ℕ := PaidWordCopy.budget (natBits T) +
  (1 + 7 * (2 * (natBits T).length + 9)) + 10000 * (1 + (seedWord T).length) ^ 3 +
  20 * (1 + (framed (seedWord T)).length) ^ 2 +
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits T).reverse (framed (seedWord T)).reverse +
  drainFee (seedWord T).reverse + 1

def sourceBound (n : ℕ) : ℕ := 100 * (1 + n) ^ 2 + (1 + 7 * (2 * n + 9)) +
  10000 * (n + 8) ^ 3 + 120 * (3 * n + 23) ^ 2 + ((n + 7) ^ 2 + 3 * (n + 7) + 3) + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Local)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret id (fun _ w => w) (P l))
    (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, default, a⟩ ⟨none, default, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), default, S⟩ ⟨some ret, default, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) P program hcode default ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, id_eq, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, id_eq, hi] using hC.trans_le hc

private theorem copy_call (word : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.copy default), default, state word.reverse [] [] [] []⟩
    ⟨some .seed, default, state word.reverse word.reverse [] [] []⟩ (PaidWordCopy.budget word) := by
  refine lift copyCode copyCode_inj Label.copy .seed PaidWordCopy.program (fun _ => rfl)
    (state word.reverse [] [] [] []) (state word.reverse word.reverse [] [] [])
    _ _ default _ (PaidWordCopy.source_exec word)
    (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl) ?_
  intro j hj; cases j with
  | copy k => cases k <;> first | exact (hj .output rfl).elim | rfl
  | frame k => cases k <;> rfl
  | _ => rfl

private theorem seed_call (word counter : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some .seed, default, state word.reverse counter [] [] []⟩
    ⟨some (.frame default), default, state (word ++ seedSuffix).reverse counter [] [] []⟩
    (1 + 7 * (2 * word.length + 9)) := by
  refine ⟨1, ?_, ?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step, TM2.stepAux]
    congr 2
    funext j; cases j with
    | raw => simp only [List.reverse_append]; rfl
    | copy k => cases k <;> rfl
    | frame k => cases k <;> rfl
    | _ => rfl
  · have hc : seedSuffix.length = 7 := rfl
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock, state, hc]

private theorem frame_call (word counter : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.frame default), default, state word.reverse counter [] [] []⟩
    ⟨some (.transfer 0), default, state word.reverse counter (framed word) [] []⟩
    (10000 * (1 + word.length) ^ 3) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete word [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift frameCode frameCode_inj Label.frame (.transfer 0) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _ => rfl)
    (state word.reverse counter [] [] []) (state word.reverse counter (framed word) [] [])
    _ _ default _ ⟨ticks, hr, hc⟩
    (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl) ?_
  intro j hj; cases j with
  | copy k => cases k <;> rfl
  | frame k => cases k <;> first | exact (hj .output rfl).elim | rfl
  | _ => rfl

private theorem transfer_call (raw counter word : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.transfer 0), default, state raw counter word [] []⟩
    ⟨some (.hand default), default, state raw counter [] word.reverse []⟩
    (20 * (1 + word.length) ^ 2) := by
  have ht := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have htc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at ht htc
  refine lift transferCode transferCode_inj Label.transfer (.hand default) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    (state raw counter word [] []) (state raw counter [] word.reverse [])
    _ _ 0 (20 * (1 + word.length) ^ 2)
    ⟨word.length + 1, ht, htc.le.trans (by nlinarith only [Nat.zero_le word.length])⟩
    (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl) ?_
  intro j hj; cases j with
  | copy k => cases k <;> rfl
  | frame k => cases k <;> first | exact (hj 0 rfl).elim | rfl
  | reversed => exact (hj 1 rfl).elim
  | _ => rfl

private theorem hand_call (raw counter frame : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.hand default), default, state raw counter.reverse [] frame.reverse []⟩
    ⟨some (.drain 0), default, state raw [] [] [] (counter ++ frame).reverse⟩
    (PaidFractionMultiplicationAdditionHandoff.handoffBudget counter.reverse frame.reverse) := by
  have eh := PaidFractionMultiplicationAdditionHandoff.source_exec counter.reverse frame.reverse
  simp only [← List.reverse_append] at eh
  refine lift handCode handCode_inj Label.hand (.drain 0) PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl)
    (state raw counter.reverse [] frame.reverse []) (state raw [] [] [] (counter ++ frame).reverse)
    _ _ default _ eh
    (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl) ?_
  intro j hj; cases j with
  | copy k => cases k <;> first | exact (hj .first rfl).elim | rfl
  | frame k => cases k <;> rfl
  | reversed => exact (hj .second rfl).elim
  | output => exact (hj .input rfl).elim
  | _ => rfl

private theorem drain_call (raw output : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.drain 0), default, state raw [] [] [] output⟩
    ⟨some .done, default, state [] [] [] [] output⟩ (drainFee raw) := by
  have hd := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run raw (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hdc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock raw (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  refine lift (fun _ : Fin 1 => .raw) (fun _ _ _ => Subsingleton.elim _ _) Label.drain .done
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl)
    (state raw [] [] [] output) (state [] [] [] [] output)
    _ _ 0 _ ⟨raw.length + 1, hd, hdc.le⟩
    (by intro k; fin_cases k; rfl) (by intro k; fin_cases k; rfl) ?_
  intro j hj; cases j with
  | raw => exact (hj 0 rfl).elim
  | copy k => cases k <;> rfl
  | frame k => cases k <;> rfl
  | _ => rfl

theorem source_exec (T : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial T)
    ⟨none, default, finalState T⟩ (budget T) := by
  have hi : initial T = ⟨some (.copy default), default, state (natBits T).reverse [] [] [] []⟩ := by
    unfold initial TM2.init
    congr 1
    funext k; cases k with
    | copy k => cases k <;> simp [state, rawSlot]
    | frame k => cases k <;> simp [state, rawSlot]
    | _ => simp [state, rawSlot]
  have e0 := copy_call (natBits T)
  have e1 := seed_call (natBits T) (natBits T).reverse
  have e2 := frame_call (seedWord T) (natBits T).reverse
  have e3 := transfer_call (seedWord T).reverse (natBits T).reverse (framed (seedWord T))
  have e4 := hand_call (seedWord T).reverse (natBits T) (framed (seedWord T))
  have e5 := drain_call (seedWord T).reverse (outputWord T).reverse
  have hf : state [] [] [] [] (outputWord T).reverse = finalState T := by
    funext k; cases k with
    | copy k => cases k <;> simp [state, finalState, outputSlot]
    | frame k => cases k <;> simp [state, finalState, outputSlot]
    | _ => simp [state, finalState, outputSlot]
  rw [hf] at e5
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState T⟩
      ⟨none, default, finalState T⟩ 1 := ⟨1, rfl, le_rfl⟩
  rw [hi]
  simpa only [budget] using (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6

theorem output (T : ℕ) : finalState T outputSlot = (natBits T ++ framed (PellSearchData.encode (PellSearchData.seed T))).reverse := by
  simp [finalState, outputWord, seedWord]
theorem seedWord_length (T : ℕ) : (seedWord T).length = (natBits T).length + 7 := by
  rw [seedWord_eq, List.length_append]
  rfl

theorem framed_length_bound (word : Bits) : (framed word).length ≤ 3 * word.length + 1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le word.length
  simp only [framed, List.length_append, natBits_length]
  omega

theorem output_length_bound (T : ℕ) : (outputWord T).length ≤ 4 * (natBits T).length + 22 := by
  have h := framed_length_bound (seedWord T)
  rw [seedWord_length] at h
  simp only [outputWord, List.length_append]
  omega

theorem budget_sourceBound (T : ℕ) : budget T ≤ sourceBound (natBits T).length := by
  have hw := PaidWordCopy.budget_bound (natBits T)
  have hs := seedWord_length T
  have hf := framed_length_bound (seedWord T)
  rw [hs] at hf
  have ht := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left hf 1) 2)
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    (L := 3 * (natBits T).length + 22) (natBits T).reverse (framed (seedWord T)).reverse
    (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
  unfold budget sourceBound drainFee
  simp only [List.length_reverse, hs]
  nlinarith only [hw, ht, hh]

theorem budget_bound (T : ℕ) : budget T ≤ 10000000 * (1 + (natBits T).length) ^ 3 := by
  apply (budget_sourceBound T).trans
  unfold sourceBound
  nlinarith only [Nat.zero_le (natBits T).length, Nat.zero_le ((natBits T).length ^ 2), Nat.zero_le ((natBits T).length ^ 3)]

/-- The actual machine, seed emission and genuine framing are internal. -/
theorem raw_prepare :
    ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧ ∀ T : ℕ,
      Runs M (natBits T) (natBits T ++ framed (PellSearchData.encode (PellSearchData.seed T)))
        (coef * (1 + (natBits T).length) ^ 3) (coef * (1 + (natBits T).length) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
  refine ⟨q, 10001000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro T
  obtain ⟨ticks, hr, hc⟩ := source_exec T
  have hh := hM (natBits T) (outputWord T) ticks default hr
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (natBits T).reverse) ≤ budget T at hc
  have hs := budget_bound T
  have ho : 1 + (outputWord T).length ≤ 23 * (1 + (natBits T).length) := by
    have h := output_length_bound T
    omega
  have ho2 := Nat.pow_le_pow_left ho 2
  have h23 := Nat.pow_le_pow_right (show 0 < 1 + (natBits T).length by omega) (by decide : 2 ≤ 3)
  have hf : (1 + (natBits T).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (natBits T).reverse) + (1 + (outputWord T).length) ^ 2 ≤
      10001000 * (1 + (natBits T).length) ^ 3 := by nlinarith only [hc, hs, ho2, h23]
  have hm := Nat.mul_le_mul_left C hf
  have he : C * (10001000 * (1 + (natBits T).length) ^ 3) =
      10001000 * C * (1 + (natBits T).length) ^ 3 := by ring
  exact runs_mono hh (hm.trans_eq he) (hm.trans_eq he)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchInput

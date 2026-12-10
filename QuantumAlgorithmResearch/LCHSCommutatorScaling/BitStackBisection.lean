import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisectionModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisectionStep
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClock
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! One actual program produces the clock, initializes low/scale, runs the
same integer bisection body and produces canonical endpoints with real adds.
The integer execution is total; the rational bridge keeps D>0 explicit. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) : Fin 21 → List Bool := fun i => match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7
  | 8 => a8
  | 9 => a9
  | 10 => a10
  | 11 => a11
  | 12 => a12
  | 13 => a13
  | 14 => a14
  | 15 => a15
  | 16 => a16
  | 17 => a17
  | 18 => a18
  | 19 => a19
  | _ => a20
private def cfg (pc : Fin 471) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) : BitStackConfig 471 22 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20) []⟩
private theorem cfg_vector (pc : Fin 471) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) :
    cfg pc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 22 → List Bool => (⟨pc,ts⟩ : BitStackConfig 471 22))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 471) (ports : Fin k ↪ Fin 21)
    (target : Fin 471) (i : Fin s) :
    bisectionBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (bisectionPC offset h) (reservedPorts ports) (P i) := by
  unfold bisectionBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 471) (port : Fin k ↪ Fin 21) (target : Fin 471)
    (spec : FragmentSpec P binaryBisectionProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 21 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 471 22) (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 471 22) = b) :
    ∃ t ≤ budget+1, bitStackRun binaryBisectionProgram t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 471 k 21 P binaryBisectionProgram
    pc port (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_copyK : FragmentSpec binaryCopyProgram binaryBisectionProgram
    (bisectionPC 0 (by decide)) bisectionCopyK (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  change binaryBisectionProgram ⟨0+i.val,_⟩ = _
  unfold binaryBisectionProgram
  rw [dif_pos (show 0+i.val < 9 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) bisectionCopyK 9 i

private theorem call_copyK (xs : List Bool) (a0 a1 a3 a4 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryBisectionProgram t
      (cfg 0 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)) = cfg 9 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
  let f := frame (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)
  have hf : framedTapes bisectionCopyK (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (bisectionCopyK i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionCopyK (binaryCopyOutput xs).tapes f = frame (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    funext j; fin_cases j
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_at bisectionCopyK (binaryCopyOutput xs).tapes f 0
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at bisectionCopyK (binaryCopyOutput xs).tapes f 1
    · exact framed_at bisectionCopyK (binaryCopyOutput xs).tapes f 2
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off bisectionCopyK (binaryCopyOutput xs).tapes f 20 (by decide)
  have hin : embedFragment (bisectionPC 0 (by decide)) bisectionCopyK (binaryCopyInput xs) f = cfg 0 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes bisectionCopyK (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 471 22) =
      cfg 9 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (bisectionPC 0 (by decide))
    bisectionCopyK 9 spec_copyK (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_clock : FragmentSpec binaryClockProgram binaryBisectionProgram
    (bisectionPC 9 (by decide)) bisectionClock (fun _ => paidJump 17) := by
  intro i
  have hi := i.isLt
  change binaryBisectionProgram ⟨9+i.val,_⟩ = _
  unfold binaryBisectionProgram
  rw [dif_neg (show ¬ 9+i.val < 9 by omega)]
  rw [dif_pos (show 9+i.val < 17 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryClockProgram 9 (by decide) bisectionClock 17 i

private theorem call_clock (xs : List Bool) (a0 a1 a2 a3 a4 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) :
    ∃ t ≤ (binaryClockBudget xs)+1, bitStackRun binaryBisectionProgram t
      (cfg 9 (a0) (a1) (a2) (a3) (a4) ([]) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)) = cfg 17 (a0) (a1) (a2) (a3) (a4) (List.replicate (binaryLSBValue xs) true) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) ([]) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)
  have hf : framedTapes bisectionClock (binaryClockInput xs).tapes f = f := by
    have hv : (binaryClockInput xs).tapes = fun i => f (bisectionClock i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (List.replicate (binaryLSBValue xs) true) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    funext j; fin_cases j
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 0 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 1 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 2 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 3 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 4 (by decide)
    · exact framed_at bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 1
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 6 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 7 (by decide)
    · exact framed_at bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 0
    · exact framed_at bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 2
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 10 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 11 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 12 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 13 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 14 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 15 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 16 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 17 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 18 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 19 (by decide)
    · exact framed_off bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f 20 (by decide)
  have hin : embedFragment (bisectionPC 9 (by decide)) bisectionClock (binaryClockInput xs) f = cfg 9 (a0) (a1) (a2) (a3) (a4) ([]) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨17,Fin.snoc (framedTapes bisectionClock (binaryClockOutput (binaryLSBValue xs)).tapes f) []⟩ : BitStackConfig 471 22) =
      cfg 17 (a0) (a1) (a2) (a3) (a4) (List.replicate (binaryLSBValue xs) true) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    rw [ho]
    rfl
  have hc := binary_stack_clock_generation_execution.1 xs
  dsimp only at hc
  exact @paid_call 8 3 binaryClockProgram (bisectionPC 9 (by decide))
    bisectionClock 17 spec_clock (binaryClockInput xs) (binaryClockOutput (binaryLSBValue xs)) f (binaryClockBudget xs) hc.1 (by rfl) _ _ hin hout

private theorem spec_body : FragmentSpec binaryBisectionStepProgram binaryBisectionProgram
    (bisectionPC 19 (by decide)) bisectionBody (fun _ => paidJump 18) := by
  intro i
  have hi := i.isLt
  change binaryBisectionProgram ⟨19+i.val,_⟩ = _
  unfold binaryBisectionProgram
  rw [dif_neg (show ¬ 19+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 19+i.val < 17 by omega)]
  rw [if_neg (show ¬ 19+i.val = 17 by omega)]
  rw [if_neg (show ¬ 19+i.val = 18 by omega)]
  rw [dif_pos (show 19+i.val < 424 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryBisectionStepProgram 19 (by decide) bisectionBody 18 i

private theorem call_body (ns ds ls fs : List Bool) (a2 a5 a6 a7 : List Bool) :
    ∃ t ≤ (binaryBisectionStepBudget ns ds ls fs)+1, bitStackRun binaryBisectionProgram t
      (cfg 19 (ns) (ds) (a2) (ls) (fs) (a5) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 18 (ns) (ds) (a2) (bisectionStepFlag ns ds ls fs::ls) (false::fs) (a5) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (ns) (ds) (a2) (ls) (fs) (a5) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes bisectionBody (binaryBisectionStepInput ns ds ls fs).tapes f = f := by
    have hv : (binaryBisectionStepInput ns ds ls fs).tapes = fun i => f (bisectionBody i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f = frame (ns) (ds) (a2) (bisectionStepFlag ns ds ls fs::ls) (false::fs) (a5) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 0
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 1
    · exact framed_off bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 2 (by decide)
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 2
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 3
    · exact framed_off bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 5 (by decide)
    · exact framed_off bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 6 (by decide)
    · exact framed_off bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 7 (by decide)
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 4
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 5
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 6
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 7
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 8
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 9
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 10
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 11
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 12
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 13
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 14
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 15
    · exact framed_at bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f 16
  have hin : embedFragment (bisectionPC 19 (by decide)) bisectionBody (binaryBisectionStepInput ns ds ls fs) f = cfg 19 (ns) (ds) (a2) (ls) (fs) (a5) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨18,Fin.snoc (framedTapes bisectionBody (binaryBisectionStepOutput ns ds ls fs).tapes f) []⟩ : BitStackConfig 471 22) =
      cfg 18 (ns) (ds) (a2) (bisectionStepFlag ns ds ls fs::ls) (false::fs) (a5) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    rw [ho]
    rfl
  have hc := binary_bisection_step_execution ns ds ls fs
  dsimp only at hc
  exact @paid_call 405 17 binaryBisectionStepProgram (bisectionPC 19 (by decide))
    bisectionBody 18 spec_body (binaryBisectionStepInput ns ds ls fs) (binaryBisectionStepOutput ns ds ls fs) f (binaryBisectionStepBudget ns ds ls fs) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyLow : FragmentSpec binaryCopyProgram binaryBisectionProgram
    (bisectionPC 424 (by decide)) bisectionCopyLow (fun _ => paidJump 433) := by
  intro i
  have hi := i.isLt
  change binaryBisectionProgram ⟨424+i.val,_⟩ = _
  unfold binaryBisectionProgram
  rw [dif_neg (show ¬ 424+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 424+i.val < 17 by omega)]
  rw [if_neg (show ¬ 424+i.val = 17 by omega)]
  rw [if_neg (show ¬ 424+i.val = 18 by omega)]
  rw [dif_neg (show ¬ 424+i.val < 424 by omega)]
  rw [dif_pos (show 424+i.val < 433 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 424 (by decide) bisectionCopyLow 433 i

private theorem call_copyLow (xs : List Bool) (a0 a1 a2 a4 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryBisectionProgram t
      (cfg 424 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)) = cfg 433 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
  let f := frame (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)
  have hf : framedTapes bisectionCopyLow (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (bisectionCopyLow i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionCopyLow (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    funext j; fin_cases j
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_at bisectionCopyLow (binaryCopyOutput xs).tapes f 0
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at bisectionCopyLow (binaryCopyOutput xs).tapes f 1
    · exact framed_at bisectionCopyLow (binaryCopyOutput xs).tapes f 2
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off bisectionCopyLow (binaryCopyOutput xs).tapes f 20 (by decide)
  have hin : embedFragment (bisectionPC 424 (by decide)) bisectionCopyLow (binaryCopyInput xs) f = cfg 424 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨433,Fin.snoc (framedTapes bisectionCopyLow (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 471 22) =
      cfg 433 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (xs) ([]) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (bisectionPC 424 (by decide))
    bisectionCopyLow 433 spec_copyLow (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_addLow : FragmentSpec binaryStackAddProgram binaryBisectionProgram
    (bisectionPC 433 (by decide)) bisectionAddLow (fun _ => paidJump 451) := by
  intro i
  have hi := i.isLt
  change binaryBisectionProgram ⟨433+i.val,_⟩ = _
  unfold binaryBisectionProgram
  rw [dif_neg (show ¬ 433+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 433+i.val < 17 by omega)]
  rw [if_neg (show ¬ 433+i.val = 17 by omega)]
  rw [if_neg (show ¬ 433+i.val = 18 by omega)]
  rw [dif_neg (show ¬ 433+i.val < 424 by omega)]
  rw [dif_neg (show ¬ 433+i.val < 433 by omega)]
  rw [dif_pos (show 433+i.val < 451 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 433 (by decide) bisectionAddLow 451 i

private theorem call_addLow (xs ys : List Bool) (a0 a1 a2 a4 a5 a7 a8 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryBisectionProgram t
      (cfg 433 (a0) (a1) (a2) (xs) (a4) (a5) ([]) (a7) (a8) (ys) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)) = cfg 451 (a0) (a1) (a2) ([]) (a4) (a5) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a7) (a8) ([]) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
  let f := frame (a0) (a1) (a2) (xs) (a4) (a5) ([]) (a7) (a8) (ys) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)
  have hf : framedTapes bisectionAddLow (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (bisectionAddLow i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) ([]) (a4) (a5) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a7) (a8) ([]) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    funext j; fin_cases j
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_at bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_at bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 7 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 8 (by decide)
    · exact framed_at bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_at bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 11 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 12 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 20 (by decide)
  have hin : embedFragment (bisectionPC 433 (by decide)) bisectionAddLow (binaryStackArithmeticInput xs ys) f = cfg 433 (a0) (a1) (a2) (xs) (a4) (a5) ([]) (a7) (a8) (ys) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨451,Fin.snoc (framedTapes bisectionAddLow (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 471 22) =
      cfg 451 (a0) (a1) (a2) ([]) (a4) (a5) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a7) (a8) ([]) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  dsimp only at hc
  exact @paid_call 18 4 binaryStackAddProgram (bisectionPC 433 (by decide))
    bisectionAddLow 451 spec_addLow (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6) hc.1 (by rfl) _ _ hin hout

private theorem spec_addHigh : FragmentSpec binaryStackAddProgram binaryBisectionProgram
    (bisectionPC 452 (by decide)) bisectionAddHigh (fun _ => paidJump 470) := by
  intro i
  have hi := i.isLt
  change binaryBisectionProgram ⟨452+i.val,_⟩ = _
  unfold binaryBisectionProgram
  rw [dif_neg (show ¬ 452+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 452+i.val < 17 by omega)]
  rw [if_neg (show ¬ 452+i.val = 17 by omega)]
  rw [if_neg (show ¬ 452+i.val = 18 by omega)]
  rw [dif_neg (show ¬ 452+i.val < 424 by omega)]
  rw [dif_neg (show ¬ 452+i.val < 433 by omega)]
  rw [dif_neg (show ¬ 452+i.val < 451 by omega)]
  rw [if_neg (show ¬ 452+i.val = 451 by omega)]
  rw [dif_pos (show 452+i.val < 470 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 452 (by decide) bisectionAddHigh 470 i

private theorem call_addHigh (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryBisectionProgram t
      (cfg 452 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (xs) (ys) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)) = cfg 470 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ((binaryLSBValue xs+binaryLSBValue ys).bits) ([]) ([]) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (xs) (ys) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20)
  have hf : framedTapes bisectionAddHigh (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (bisectionAddHigh i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) ((binaryLSBValue xs+binaryLSBValue ys).bits) ([]) ([]) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    funext j; fin_cases j
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_at bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
    · exact framed_at bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_at bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_at bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 11 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 12 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 20 (by decide)
  have hin : embedFragment (bisectionPC 452 (by decide)) bisectionAddHigh (binaryStackArithmeticInput xs ys) f = cfg 452 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (xs) (ys) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨470,Fin.snoc (framedTapes bisectionAddHigh (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 471 22) =
      cfg 470 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ((binaryLSBValue xs+binaryLSBValue ys).bits) ([]) ([]) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  dsimp only at hc
  exact @paid_call 18 4 binaryStackAddProgram (bisectionPC 452 (by decide))
    bisectionAddHigh 470 spec_addHigh (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6) hc.1 (by rfl) _ _ hin hout

private theorem chain {a b c : BitStackConfig 471 22} {s t : ℕ}
    (h₁ : bitStackRun binaryBisectionProgram s a = b)
    (h₂ : bitStackRun binaryBisectionProgram t b = c) :
    bitStackRun binaryBisectionProgram (t+s) a = c := by rw [run_add,h₁,h₂]

private def lowTape (ns ds : List Bool) : ℕ → List Bool
  | 0 => []
  | j+1 => bisectionStepFlag ns ds (lowTape ns ds j) (bisectionScaleTape j)::lowTape ns ds j

private theorem low_length (ns ds : List Bool) (j : ℕ) : (lowTape ns ds j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [lowTape,List.length_cons,ih]

private theorem scale_length (j : ℕ) : (bisectionScaleTape j).length = j+1 := by
  simp only [bisectionScaleTape,List.length_append,List.length_replicate,List.length_cons,List.length_nil]

private theorem scale_next (j : ℕ) : false::bisectionScaleTape j = bisectionScaleTape (j+1) := by
  simp only [bisectionScaleTape,List.replicate_succ,List.cons_append]

private theorem scale_value (j : ℕ) : binaryLSBValue (bisectionScaleTape j) = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [← scale_next]
      simp only [binaryLSBValue,Bool.toNat_false,zero_add,ih,pow_succ,Nat.mul_comm]

private theorem cast_test (N D L F : ℕ) :
    ((2*L+1)^2*D ≤ N*(2*F)^2) ↔
      ((L : ℤ)+(L : ℤ)+1)*((L : ℤ)+(L : ℤ)+1)*(D : ℤ) ≤
        (N : ℤ)*(((F : ℤ)+(F : ℤ))*((F : ℤ)+(F : ℤ))) := by
  have hm : (L : ℤ)+(L : ℤ)+1 = ((2*L+1 : ℕ) : ℤ) := by push_cast; ring
  have hf : (F : ℤ)+(F : ℤ) = ((2*F : ℕ) : ℤ) := by push_cast; ring
  rw [hm,hf,pow_two,pow_two]
  norm_cast

private theorem tape_semantics (ns ds : List Bool) (j : ℕ) :
    let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) j
    (binaryLSBValue (lowTape ns ds j) : ℤ) = z.low ∧
    (binaryLSBValue (lowTape ns ds j) : ℤ)+1 = z.high ∧
    (binaryLSBValue (bisectionScaleTape j) : ℤ) = z.scale := by
  induction j with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
      dsimp only at ih ⊢
      have hL := ih.1
      have hF := ih.2.2
      let l := binaryLSBValue (lowTape ns ds j)
      let f := binaryLSBValue (bisectionScaleTape j)
      by_cases h : (2*l+1)^2*binaryLSBValue ds ≤ binaryLSBValue ns*(2*f)^2
      · have hz := (cast_test (binaryLSBValue ns) (binaryLSBValue ds) l f).mp h
        have hf : bisectionStepFlag ns ds (lowTape ns ds j) (bisectionScaleTape j) = true := by
          change decide ((2*l+1)^2*binaryLSBValue ds ≤ binaryLSBValue ns*(2*f)^2) = true
          simp only [h,decide_true]
        simp [integerDyadicBisection,IntegerDyadicCall.value,lowTape,hf,← hL,← hF,
          ← scale_next,binaryLSBValue,two_mul,add_comm]
        simpa only [l,f,add_comm,add_left_comm,add_assoc] using hz
      · have hz := (cast_test (binaryLSBValue ns) (binaryLSBValue ds) l f).not.mp h
        have hf : bisectionStepFlag ns ds (lowTape ns ds j) (bisectionScaleTape j) = false := by
          change decide ((2*l+1)^2*binaryLSBValue ds ≤ binaryLSBValue ns*(2*f)^2) = false
          simp only [h,decide_false]
        simp [integerDyadicBisection,IntegerDyadicCall.value,lowTape,hf,← hL,← hF,
          ← scale_next,binaryLSBValue,two_mul,add_comm]
        simpa only [l,f,not_le,add_comm,add_left_comm,add_assoc] using hz

private theorem seed (ns ds ks clock : List Bool) :
    bitStackRun binaryBisectionProgram 1 (cfg 17 (ns) (ds) (ks) ([]) ([]) (clock) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 18 (ns) (ds) (ks) ([]) ([true]) (clock) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  simp [bitStackRun,bitStackStep,binaryBisectionProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem check_empty (ns ds ks lo sf : List Bool) :
    bitStackRun binaryBisectionProgram 1 (cfg 18 (ns) (ds) (ks) (lo) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 424 (ns) (ds) (ks) (lo) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  rfl

private theorem check_cons (ns ds ks lo sf clock : List Bool) (bit : Bool) :
    bitStackRun binaryBisectionProgram 1 (cfg 18 (ns) (ds) (ks) (lo) (sf) (bit::clock) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 19 (ns) (ds) (ks) (lo) (sf) (clock) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  cases bit <;>
    simp [bitStackRun,bitStackStep,binaryBisectionProgram,cfg,frame,Fin.snoc]
  all_goals funext i; fin_cases i <;> rfl

private theorem high_one (ns ds ks sf lc raw : List Bool) :
    bitStackRun binaryBisectionProgram 1 (cfg 451 (ns) (ds) (ks) ([]) (sf) ([]) (lc) ([]) (raw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 452 (ns) (ds) (ks) ([]) (sf) ([]) (lc) ([]) (raw) ([true]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  simp [bitStackRun,bitStackStep,binaryBisectionProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem loop (ns ds ks : List Bool) (j m : ℕ) (hjm : j+m = binaryLSBValue ks) :
    ∃ t ≤ m*(16384*(ns.length+ds.length+ks.length+binaryLSBValue ks+2)^2+2)+1,
      bitStackRun binaryBisectionProgram t (cfg 18 (ns) (ds) (ks) (lowTape ns ds (j)) (bisectionScaleTape (j)) (List.replicate (m) true) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
        cfg 424 (ns) (ds) (ks) (lowTape ns ds (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let W := ns.length+ds.length+ks.length+binaryLSBValue ks+2
  induction m generalizing j with
  | zero =>
      have hj : j = binaryLSBValue ks := by omega
      subst j
      refine ⟨1,by simp,?_⟩
      exact check_empty ns ds ks (lowTape ns ds (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks))
  | succ m ih =>
      have ec := check_cons ns ds ks (lowTape ns ds j) (bisectionScaleTape j) (List.replicate m true) true
      have ec' : bitStackRun binaryBisectionProgram 1
          (cfg 18 (ns) (ds) (ks) (lowTape ns ds (j)) (bisectionScaleTape (j)) (List.replicate (m+1) true) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
          cfg 19 (ns) (ds) (ks) (lowTape ns ds (j)) (bisectionScaleTape (j)) (List.replicate (m) true) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
        simpa only [List.replicate_succ] using ec
      obtain ⟨tb,htb,eb⟩ := call_body ns ds (lowTape ns ds j) (bisectionScaleTape j)
        ks (List.replicate m true) [] []
      have eb' : bitStackRun binaryBisectionProgram tb
          (cfg 19 (ns) (ds) (ks) (lowTape ns ds (j)) (bisectionScaleTape (j)) (List.replicate (m) true) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
          cfg 18 (ns) (ds) (ks) (lowTape ns ds (j+1)) (bisectionScaleTape (j+1)) (List.replicate (m) true) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
        simpa only [lowTape,← scale_next] using eb
      obtain ⟨ti,hti,ei⟩ := ih (j+1) (by omega)
      have hw : ns.length+ds.length+(lowTape ns ds j).length+(bisectionScaleTape j).length+1 ≤ 2*W := by
        rw [low_length,scale_length]
        dsimp [W]
        omega
      have hbody : binaryBisectionStepBudget ns ds (lowTape ns ds j) (bisectionScaleTape j) ≤ 16384*W^2 := by
        unfold binaryBisectionStepBudget
        have hs := Nat.mul_le_mul hw hw
        nlinarith only [hs]
      have hbt : tb ≤ 16384*W^2+1 := htb.trans (Nat.add_le_add_right hbody 1)
      refine ⟨ti+(tb+1),?_,chain (chain ec' eb') ei⟩
      change ti+(tb+1) ≤ (m+1)*(16384*W^2+2)+1
      change ti ≤ m*(16384*W^2+2)+1 at hti
      nlinarith only [hti,hbt]

private theorem staged (ns ds ks : List Bool) :
    ∃ t ≤ binaryBisectionBudget ns ds ks, bitStackRun binaryBisectionProgram t
      (binaryBisectionInput ns ds ks) =
      binaryBisectionOutput ns ds ks
        (integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)).low.toNat
        (integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)).high.toNat := by
  let k := binaryLSBValue ks
  let lraw := lowTape ns ds k
  let sf := bisectionScaleTape k
  let lo := binaryLSBValue lraw
  let W := ns.length+ds.length+ks.length+k+2
  have hW : 2 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W^2 := by nlinarith [Nat.mul_le_mul_left W (show 1 ≤ W by omega)]
  obtain ⟨t0,ht0,e0⟩ := call_copyK (ks) (ns) (ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee0 : bitStackRun binaryBisectionProgram t0
      (cfg 0 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 9 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e0
  obtain ⟨t1,ht1,e1⟩ := call_clock (ks) (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee1 : bitStackRun binaryBisectionProgram t1
      (cfg 9 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 17 (ns) (ds) (ks) ([]) ([]) (List.replicate k true) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e1
  have es := seed ns ds ks (List.replicate k true)
  obtain ⟨t2,ht2,e2⟩ := loop ns ds ks 0 k (by omega)
  have ee2 : bitStackRun binaryBisectionProgram t2
      (cfg 18 (ns) (ds) (ks) ([]) ([true]) (List.replicate k true) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 424 (ns) (ds) (ks) (lraw) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e2
  obtain ⟨t3,ht3,e3⟩ := call_copyLow (lraw) (ns) (ds) (ks) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee3 : bitStackRun binaryBisectionProgram t3
      (cfg 424 (ns) (ds) (ks) (lraw) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 433 (ns) (ds) (ks) (lraw) (sf) ([]) ([]) ([]) (lraw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e3
  obtain ⟨t4,ht4,e4⟩ := call_addLow (lraw) ([]) (ns) (ds) (ks) (sf) ([]) ([]) (lraw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee4 : bitStackRun binaryBisectionProgram t4
      (cfg 433 (ns) (ds) (ks) (lraw) (sf) ([]) ([]) ([]) (lraw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 451 (ns) (ds) (ks) ([]) (sf) ([]) (lo.bits) ([]) (lraw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binaryLSBValue,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] using e4
  have eo := high_one ns ds ks sf lo.bits lraw
  obtain ⟨t5,ht5,e5⟩ := call_addHigh (lraw) ([true]) (ns) (ds) (ks) ([]) (sf) ([]) (lo.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee5 : bitStackRun binaryBisectionProgram t5
      (cfg 452 (ns) (ds) (ks) ([]) (sf) ([]) (lo.bits) ([]) (lraw) ([true]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 470 (ns) (ds) (ks) ([]) (sf) ([]) (lo.bits) ((lo+1).bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binaryLSBValue,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] using e5
  have hlen : lraw.length = k := low_length ns ds k
  have h0 : t0 ≤ 5*ks.length+3 := by omega
  have h1 : t1 ≤ 8*(k+1)*(ks.length+1)+9 := by
    simp only [binaryClockBudget] at ht1
    omega
  have h3 : t3 ≤ 5*k+3 := by rw [hlen] at ht3; omega
  have h4 : t4 ≤ 5*k+7 := by
    simp only [List.length_nil,Nat.max_zero,hlen] at ht4
    omega
  have h5 : t5 ≤ 5*(k+1)+7 := by
    simp only [List.length_cons,List.length_nil,hlen] at ht5
    have hm : max k 1 ≤ k+1 := max_le (by omega) (by omega)
    omega
  have hkW : k+1 ≤ W := by dsimp [W]; omega
  have heW : ks.length+1 ≤ W := by dsimp [W]; omega
  have hProd : (k+1)*(ks.length+1) ≤ W^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hkW heW
  have hRest : t0+t1+t3+t4+t5+2+2*k+1 ≤ 128*W^2 := by
    nlinarith only [h0,h1,h3,h4,h5,hProd,hW,hW2,hkW,heW]
  let total := (t5+(1+(t4+(t3+(t2+(1+(t1+t0)))))))
  have hbudget : total ≤ binaryBisectionBudget ns ds ks := by
    change t2 ≤ k*(16384*W^2+2)+1 at ht2
    have htotal : total ≤ (16384*k+128)*W^2 := by
      dsimp only [total]
      nlinarith only [ht2,hRest]
    have hm := Nat.mul_le_mul_right (W^2)
      (show 16384*k+128 ≤ 65536*(k+1) by omega)
    change total ≤ 65536*(k+1)*W^2
    exact htotal.trans hm
  have he := (chain (chain (chain (chain (chain (chain (chain ee0 ee1) es) ee2) ee3) ee4) eo) ee5)
  have hs := tape_semantics ns ds k
  dsimp only at hs
  have hlo : (integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) k).low.toNat = lo := by
    rw [← hs.1]
    rfl
  have hhi : (integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) k).high.toNat = lo+1 := by
    rw [← hs.2.1]
    rfl
  have hin : binaryBisectionInput ns ds ks = cfg 0 ns ds ks [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] := by
    rw [cfg_vector]
    rfl
  have hout : cfg 470 ns ds ks [] sf [] lo.bits (lo+1).bits [] [] [] [] [] [] [] [] [] [] [] [] [] =
      binaryBisectionOutput ns ds ks
        (integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) k).low.toNat
        (integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) k).high.toNat := by
    rw [cfg_vector]
    dsimp only [binaryBisectionOutput]
    rw [hlo,hhi]
  rw [← hin,hout] at he
  exact ⟨total,hbudget,he⟩

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 471) (ports : Fin k ↪ Fin 21)
    (target : Fin 471) (pc : Fin s) (i : Fin 22) (b : Bool) (next : Fin 471)
    (hi : bisectionBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 21 := by
  cases hp : P pc with
  | halt => simp [bisectionBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [bisectionBlock,hp,mapInstruction] at hi
  | push j bit dest =>
      simp only [bisectionBlock,hp,mapInstruction] at hi
      cases hi
      exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryBisectionProgram := by
  intro pc i b next hi
  unfold binaryBisectionProgram at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val < 17
    · rw [dif_pos h1] at hi
      exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · rw [dif_neg h1] at hi
      by_cases h2 : pc.val = 17
      · rw [if_pos h2] at hi
        cases hi; decide
      · rw [if_neg h2] at hi
        by_cases h3 : pc.val = 18
        · rw [if_pos h3] at hi
          cases hi
        · rw [if_neg h3] at hi
          by_cases h4 : pc.val < 424
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val < 433
            · rw [dif_pos h5] at hi
              exact block_no_push _ _ _ _ _ _ _ _ _ hi
            · rw [dif_neg h5] at hi
              by_cases h6 : pc.val < 451
              · rw [dif_pos h6] at hi
                exact block_no_push _ _ _ _ _ _ _ _ _ hi
              · rw [dif_neg h6] at hi
                by_cases h7 : pc.val = 451
                · rw [if_pos h7] at hi
                  cases hi; decide
                · rw [if_neg h7] at hi
                  by_cases h8 : pc.val < 470
                  · rw [dif_pos h8] at hi
                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                  · rw [dif_neg h8] at hi
                    cases hi


/-- Complete source-only execution, including all zero and padding cases. -/
theorem binary_bisection_execution : BinaryBisectionContract := by
  intro ns ds ks
  dsimp only
  let k := binaryLSBValue ks
  let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) k
  obtain ⟨t,ht,he⟩ := staged ns ds ks
  let fuel := binaryBisectionBudget ns ds ks
  let input := binaryBisectionInput ns ds ks
  have hrun : bitStackRun binaryBisectionProgram fuel input = binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat := by
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryBisectionProgram _ rfl _
  have hsem := tape_semantics ns ds k
  dsimp only at hsem
  have hl : 0 ≤ z.low := by rw [← hsem.1]; exact Int.natCast_nonneg _
  have hh : 0 ≤ z.high := by rw [← hsem.2.1]; have := Int.natCast_nonneg (binaryLSBValue (lowTape ns ds k)); omega
  have hs := fresh_and_space 471 21 binaryBisectionProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input = ns.length+ds.length+ks.length := by
    simp [input,bitStackStoredBits,binaryBisectionInput,Fin.sum_univ_succ,Nat.add_assoc]
  refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]
    change (binaryLSBValue z.low.toNat.bits : ℤ) = z.low
    simpa only [binary_lsb_value_bits] using Int.toNat_of_nonneg hl
  · rw [hrun]
    change (binaryLSBValue z.high.toNat.bits : ℤ) = z.high
    simpa only [binary_lsb_value_bits] using Int.toNat_of_nonneg hh
  · rw [hrun]; exact scale_value k
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; exact scale_length k
  · rw [hrun]
    intro i h0 h1 h2 h4 h6 h7
    fin_cases i
    all_goals first
      | exact False.elim (h0 rfl)
      | exact False.elim (h1 rfl)
      | exact False.elim (h2 rfl)
      | exact False.elim (h4 rfl)
      | exact False.elim (h6 rfl)
      | exact False.elim (h7 rfl)
      | rfl
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hrun]
    exact run_halt binaryBisectionProgram _ rfl _
  · intro j; exact (hs j).1
  · intro j hj
    have h := (hs j).2
    rw [hinitial] at h
    exact h.trans (Nat.add_le_add_left hj _)

/-- Every natural input, including zero denominator, has the original integer
record semantics. This does not assert rational semantics when D=0. -/
theorem bisection_machine_outputs : BisectionAllNatConsumer := by
  intro N D k
  dsimp only
  have h := binary_bisection_execution N.bits D.bits k.bits
  dsimp only at h
  simp only [binary_lsb_value_bits] at h
  rcases h with ⟨_,_,_,_,_,_,hscale,hl,hh,_,_,_,_,_,_,_,_,_⟩
  have hs := tape_semantics N.bits D.bits k
  dsimp only at hs
  simp only [binary_lsb_value_bits] at hs
  refine Prod.ext hl (Prod.ext hh ?_)
  rw [hscale]
  exact hs.2.2

/-- The actual canonical endpoint tapes decode to the original rational
algorithm precisely on the positive source denominator domain. -/
theorem bisection_machine_endpoints : BisectionRationalConsumer := by
  intro N D k hD
  dsimp only
  let run := bitStackRun binaryBisectionProgram (binaryBisectionBudget N.bits D.bits k.bits)
    (binaryBisectionInput N.bits D.bits k.bits)
  let z := integerDyadicBisection (N : ℤ) D k
  have h := bisection_machine_outputs N D k
  dsimp only at h
  have hl0 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
  have hh0 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
  have hs0 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h
  dsimp only at hl0 hh0 hs0
  have hl : (binaryLSBValue (run.tapes 6) : ℤ) = z.low := by with_reducible exact hl0
  have hh : (binaryLSBValue (run.tapes 7) : ℤ) = z.high := by with_reducible exact hh0
  have hs : (binaryLSBValue (run.tapes 4) : ℤ) = z.scale := by with_reducible exact hs0
  have hg := integer_dyadic_generated_consumers.1 (N : ℤ) D k hD
  dsimp only at hg
  have hf : binaryLSBValue (run.tapes 4) = 2^k := by exact_mod_cast hs.trans hg.1
  have hlQ : (binaryLSBValue (run.tapes 6) : ℚ) = (z.low : ℚ) := by exact_mod_cast hl
  have hhQ : (binaryLSBValue (run.tapes 7) : ℚ) = (z.high : ℚ) := by exact_mod_cast hh
  have hsQ : (binaryLSBValue (run.tapes 4) : ℚ) = (z.scale : ℚ) := by exact_mod_cast hs
  refine ⟨?_,?_⟩
  · with_reducible change 0 < binaryLSBValue (run.tapes 4)
    rw [hf]; positivity
  · with_reducible change ((binaryLSBValue (run.tapes 6) : ℚ)/(binaryLSBValue (run.tapes 4) : ℚ),
      (binaryLSBValue (run.tapes 7) : ℚ)/(binaryLSBValue (run.tapes 4) : ℚ)) = _
    rw [hlQ,hhQ,hsQ]
    simpa only [Int.cast_natCast] using Prod.ext hg.2.2.2.2.1 hg.2.2.2.2.2.1

/-- G91: actual initialization, clock, full loop, canonical endpoints and all
source-only work, with separate integer and positive-denominator rational APIs. -/
theorem binary_stack_bisection_execution : BinaryBisectionPackage :=
  ⟨binary_bisection_execution,bisection_machine_outputs,bisection_machine_endpoints⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

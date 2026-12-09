import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisectionStepModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompare
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Actual unsigned bisection-body execution. The finite code performs three
copies, four products, one comparison and physical low/scale updates. All
padding, source preservation, intermediate cleanup and stage exits are paid. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : List Bool) : Fin 16 → List Bool := fun i => match i.val with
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
  | _ => a15
private def cfg (pc : Fin 405) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : List Bool) : BitStackConfig 405 17 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) []⟩
private theorem cfg_vector (pc : Fin 405) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : List Bool) :
    cfg pc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 17 → List Bool => (⟨pc,ts⟩ : BitStackConfig 405 17))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 405) (ports : Fin k ↪ Fin 16)
    (target : Fin 405) (i : Fin s) :
    bisectionStepBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (bisectionStepPC offset h) (reservedPorts ports) (P i) := by
  unfold bisectionStepBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 405) (port : Fin k ↪ Fin 16) (target : Fin 405)
    (spec : FragmentSpec P binaryBisectionStepProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 16 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 405 17) (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 405 17) = b) :
    ∃ t ≤ budget+1, bitStackRun binaryBisectionStepProgram t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 405 k 16 P binaryBisectionStepProgram
    pc port (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_copyL : FragmentSpec binaryCopyProgram binaryBisectionStepProgram
    (bisectionStepPC 0 (by decide)) bisectionStepCopyL (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨0+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_pos (show 0+i.val < 9 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) bisectionStepCopyL 9 i

private theorem call_copyL (xs : List Bool) (a0 a1 a3 a5 a6 a7 a8 a9 a10 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 0 (a0) (a1) (xs) (a3) ([]) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15)) = cfg 9 (a0) (a1) (xs) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
  let f := frame (a0) (a1) (xs) (a3) ([]) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15)
  have hf : framedTapes bisectionStepCopyL (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (bisectionStepCopyL i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepCopyL (binaryCopyOutput xs).tapes f = frame (a0) (a1) (xs) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    funext j; fin_cases j
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_at bisectionStepCopyL (binaryCopyOutput xs).tapes f 0
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_at bisectionStepCopyL (binaryCopyOutput xs).tapes f 1
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_at bisectionStepCopyL (binaryCopyOutput xs).tapes f 2
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off bisectionStepCopyL (binaryCopyOutput xs).tapes f 15 (by decide)
  have hin : embedFragment (bisectionStepPC 0 (by decide)) bisectionStepCopyL (binaryCopyInput xs) f =
      cfg 0 (a0) (a1) (xs) (a3) ([]) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes bisectionStepCopyL (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 9 (a0) (a1) (xs) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (bisectionStepPC 0 (by decide))
    bisectionStepCopyL 9 spec_copyL (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_copyM : FragmentSpec binaryCopyProgram binaryBisectionStepProgram
    (bisectionStepPC 11 (by decide)) bisectionStepCopyM (fun _ => paidJump 20) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨11+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_neg (show ¬ 11+i.val < 9 by omega)]
  rw [if_neg (show ¬ 11+i.val = 9 by omega)]
  rw [if_neg (show ¬ 11+i.val = 10 by omega)]
  rw [dif_pos (show 11+i.val < 20 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 11 (by decide) bisectionStepCopyM 20 i

private theorem call_copyM (xs : List Bool) (a0 a1 a2 a3 a6 a7 a8 a9 a10 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 11 (a0) (a1) (a2) (a3) (xs) ([]) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15)) = cfg 20 (a0) (a1) (a2) (a3) (xs) (xs) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
  let f := frame (a0) (a1) (a2) (a3) (xs) ([]) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15)
  have hf : framedTapes bisectionStepCopyM (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (bisectionStepCopyM i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepCopyM (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (xs) (xs) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    funext j; fin_cases j
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_at bisectionStepCopyM (binaryCopyOutput xs).tapes f 0
    · exact framed_at bisectionStepCopyM (binaryCopyOutput xs).tapes f 1
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_at bisectionStepCopyM (binaryCopyOutput xs).tapes f 2
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off bisectionStepCopyM (binaryCopyOutput xs).tapes f 15 (by decide)
  have hin : embedFragment (bisectionStepPC 11 (by decide)) bisectionStepCopyM (binaryCopyInput xs) f =
      cfg 11 (a0) (a1) (a2) (a3) (xs) ([]) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨20,Fin.snoc (framedTapes bisectionStepCopyM (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 20 (a0) (a1) (a2) (a3) (xs) (xs) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (bisectionStepPC 11 (by decide))
    bisectionStepCopyM 20 spec_copyM (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_mulM : FragmentSpec binaryStackMulProgram binaryBisectionStepProgram
    (bisectionStepPC 20 (by decide)) bisectionStepMulM (fun _ => paidJump 109) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨20+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_neg (show ¬ 20+i.val < 9 by omega)]
  rw [if_neg (show ¬ 20+i.val = 9 by omega)]
  rw [if_neg (show ¬ 20+i.val = 10 by omega)]
  rw [dif_neg (show ¬ 20+i.val < 20 by omega)]
  rw [dif_pos (show 20+i.val < 109 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackMulProgram 20 (by decide) bisectionStepMulM 109 i

private theorem call_mulM (xs ys : List Bool) (a0 a1 a2 a3 a7 a8 a9 a10 : List Bool) :
    ∃ t ≤ (64*(xs.length+ys.length+1)^2)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 20 (a0) (a1) (a2) (a3) (ys) (xs) ([]) (a7) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([])) = cfg 109 (a0) (a1) (a2) (a3) (ys) ([]) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a7) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (ys) (xs) ([]) (a7) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes bisectionStepMulM (binaryStackMulInput xs ys).tapes f = f := by
    have hv : (binaryStackMulInput xs ys).tapes = fun i => f (bisectionStepMulM i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepMulM (binaryStackMulOutput xs ys).tapes f = frame (a0) (a1) (a2) (a3) (ys) ([]) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a7) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 0 (by decide)
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 1 (by decide)
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 2 (by decide)
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 3 (by decide)
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 1
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 0
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 3
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 7 (by decide)
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 8 (by decide)
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 9 (by decide)
    · exact framed_off bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 10 (by decide)
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 6
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 2
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 4
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 5
    · exact framed_at bisectionStepMulM (binaryStackMulOutput xs ys).tapes f 7
  have hin : embedFragment (bisectionStepPC 20 (by decide)) bisectionStepMulM (binaryStackMulInput xs ys) f =
      cfg 20 (a0) (a1) (a2) (a3) (ys) (xs) ([]) (a7) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨109,Fin.snoc (framedTapes bisectionStepMulM (binaryStackMulOutput xs ys).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 109 (a0) (a1) (a2) (a3) (ys) ([]) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a7) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_multiplication_execution xs ys
  dsimp only at hc
  exact @paid_call 89 8 binaryStackMulProgram (bisectionStepPC 20 (by decide))
    bisectionStepMulM 109 spec_mulM (binaryStackMulInput xs ys) (binaryStackMulOutput xs ys) f (64*(xs.length+ys.length+1)^2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_mulLeft : FragmentSpec binaryStackMulProgram binaryBisectionStepProgram
    (bisectionStepPC 109 (by decide)) bisectionStepMulLeft (fun _ => paidJump 198) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨109+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_neg (show ¬ 109+i.val < 9 by omega)]
  rw [if_neg (show ¬ 109+i.val = 9 by omega)]
  rw [if_neg (show ¬ 109+i.val = 10 by omega)]
  rw [dif_neg (show ¬ 109+i.val < 20 by omega)]
  rw [dif_neg (show ¬ 109+i.val < 109 by omega)]
  rw [dif_pos (show 109+i.val < 198 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackMulProgram 109 (by decide) bisectionStepMulLeft 198 i

private theorem call_mulLeft (xs ys : List Bool) (a0 a2 a3 a4 a5 a7 a9 a10 : List Bool) :
    ∃ t ≤ (64*(xs.length+ys.length+1)^2)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 109 (a0) (ys) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) ([]) ([]) ([]) ([]) ([])) = cfg 198 (a0) (ys) (a2) (a3) (a4) (a5) ([]) (a7) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (ys) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes bisectionStepMulLeft (binaryStackMulInput xs ys).tapes f = f := by
    have hv : (binaryStackMulInput xs ys).tapes = fun i => f (bisectionStepMulLeft i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f = frame (a0) (ys) (a2) (a3) (a4) (a5) ([]) (a7) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 0 (by decide)
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 1
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 2 (by decide)
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 3 (by decide)
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 4 (by decide)
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 5 (by decide)
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 0
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 7 (by decide)
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 3
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 9 (by decide)
    · exact framed_off bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 10 (by decide)
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 6
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 2
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 4
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 5
    · exact framed_at bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f 7
  have hin : embedFragment (bisectionStepPC 109 (by decide)) bisectionStepMulLeft (binaryStackMulInput xs ys) f =
      cfg 109 (a0) (ys) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨198,Fin.snoc (framedTapes bisectionStepMulLeft (binaryStackMulOutput xs ys).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 198 (a0) (ys) (a2) (a3) (a4) (a5) ([]) (a7) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_multiplication_execution xs ys
  dsimp only at hc
  exact @paid_call 89 8 binaryStackMulProgram (bisectionStepPC 109 (by decide))
    bisectionStepMulLeft 198 spec_mulLeft (binaryStackMulInput xs ys) (binaryStackMulOutput xs ys) f (64*(xs.length+ys.length+1)^2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_copyF : FragmentSpec binaryCopyProgram binaryBisectionStepProgram
    (bisectionStepPC 198 (by decide)) bisectionStepCopyF (fun _ => paidJump 207) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨198+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_neg (show ¬ 198+i.val < 9 by omega)]
  rw [if_neg (show ¬ 198+i.val = 9 by omega)]
  rw [if_neg (show ¬ 198+i.val = 10 by omega)]
  rw [dif_neg (show ¬ 198+i.val < 20 by omega)]
  rw [dif_neg (show ¬ 198+i.val < 109 by omega)]
  rw [dif_neg (show ¬ 198+i.val < 198 by omega)]
  rw [dif_pos (show 198+i.val < 207 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 198 (by decide) bisectionStepCopyF 207 i

private theorem call_copyF (xs : List Bool) (a0 a1 a2 a4 a6 a7 a8 a9 a10 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 198 (a0) (a1) (a2) (xs) (a4) ([]) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15)) = cfg 207 (a0) (a1) (a2) (xs) (a4) (xs) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
  let f := frame (a0) (a1) (a2) (xs) (a4) ([]) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15)
  have hf : framedTapes bisectionStepCopyF (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (bisectionStepCopyF i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepCopyF (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (xs) (a4) (xs) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    funext j; fin_cases j
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_at bisectionStepCopyF (binaryCopyOutput xs).tapes f 0
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_at bisectionStepCopyF (binaryCopyOutput xs).tapes f 1
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_at bisectionStepCopyF (binaryCopyOutput xs).tapes f 2
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off bisectionStepCopyF (binaryCopyOutput xs).tapes f 15 (by decide)
  have hin : embedFragment (bisectionStepPC 198 (by decide)) bisectionStepCopyF (binaryCopyInput xs) f =
      cfg 198 (a0) (a1) (a2) (xs) (a4) ([]) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨207,Fin.snoc (framedTapes bisectionStepCopyF (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 207 (a0) (a1) (a2) (xs) (a4) (xs) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (a14) (a15) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (bisectionStepPC 198 (by decide))
    bisectionStepCopyF 207 spec_copyF (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_mulF : FragmentSpec binaryStackMulProgram binaryBisectionStepProgram
    (bisectionStepPC 207 (by decide)) bisectionStepMulF (fun _ => paidJump 296) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨207+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_neg (show ¬ 207+i.val < 9 by omega)]
  rw [if_neg (show ¬ 207+i.val = 9 by omega)]
  rw [if_neg (show ¬ 207+i.val = 10 by omega)]
  rw [dif_neg (show ¬ 207+i.val < 20 by omega)]
  rw [dif_neg (show ¬ 207+i.val < 109 by omega)]
  rw [dif_neg (show ¬ 207+i.val < 198 by omega)]
  rw [dif_neg (show ¬ 207+i.val < 207 by omega)]
  rw [dif_pos (show 207+i.val < 296 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackMulProgram 207 (by decide) bisectionStepMulF 296 i

private theorem call_mulF (xs ys : List Bool) (a0 a1 a2 a4 a6 a8 a9 a10 : List Bool) :
    ∃ t ≤ (64*(xs.length+ys.length+1)^2)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 207 (a0) (a1) (a2) (ys) (a4) (xs) (a6) ([]) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([])) = cfg 296 (a0) (a1) (a2) (ys) (a4) ([]) (a6) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (ys) (a4) (xs) (a6) ([]) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes bisectionStepMulF (binaryStackMulInput xs ys).tapes f = f := by
    have hv : (binaryStackMulInput xs ys).tapes = fun i => f (bisectionStepMulF i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepMulF (binaryStackMulOutput xs ys).tapes f = frame (a0) (a1) (a2) (ys) (a4) ([]) (a6) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 0 (by decide)
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 1 (by decide)
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 2 (by decide)
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 1
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 4 (by decide)
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 0
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 6 (by decide)
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 3
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 8 (by decide)
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 9 (by decide)
    · exact framed_off bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 10 (by decide)
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 6
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 2
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 4
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 5
    · exact framed_at bisectionStepMulF (binaryStackMulOutput xs ys).tapes f 7
  have hin : embedFragment (bisectionStepPC 207 (by decide)) bisectionStepMulF (binaryStackMulInput xs ys) f =
      cfg 207 (a0) (a1) (a2) (ys) (a4) (xs) (a6) ([]) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨296,Fin.snoc (framedTapes bisectionStepMulF (binaryStackMulOutput xs ys).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 296 (a0) (a1) (a2) (ys) (a4) ([]) (a6) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a8) (a9) (a10) ([]) ([]) ([]) ([]) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_multiplication_execution xs ys
  dsimp only at hc
  exact @paid_call 89 8 binaryStackMulProgram (bisectionStepPC 207 (by decide))
    bisectionStepMulF 296 spec_mulF (binaryStackMulInput xs ys) (binaryStackMulOutput xs ys) f (64*(xs.length+ys.length+1)^2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_mulRight : FragmentSpec binaryStackMulProgram binaryBisectionStepProgram
    (bisectionStepPC 296 (by decide)) bisectionStepMulRight (fun _ => paidJump 385) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨296+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_neg (show ¬ 296+i.val < 9 by omega)]
  rw [if_neg (show ¬ 296+i.val = 9 by omega)]
  rw [if_neg (show ¬ 296+i.val = 10 by omega)]
  rw [dif_neg (show ¬ 296+i.val < 20 by omega)]
  rw [dif_neg (show ¬ 296+i.val < 109 by omega)]
  rw [dif_neg (show ¬ 296+i.val < 198 by omega)]
  rw [dif_neg (show ¬ 296+i.val < 207 by omega)]
  rw [dif_neg (show ¬ 296+i.val < 296 by omega)]
  rw [dif_pos (show 296+i.val < 385 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackMulProgram 296 (by decide) bisectionStepMulRight 385 i

private theorem call_mulRight (xs ys : List Bool) (a1 a2 a3 a4 a5 a6 a8 a10 : List Bool) :
    ∃ t ≤ (64*(xs.length+ys.length+1)^2)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 296 (ys) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) ([]) (a10) ([]) ([]) ([]) ([]) ([])) = cfg 385 (ys) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (a8) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a10) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (ys) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) ([]) (a10) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes bisectionStepMulRight (binaryStackMulInput xs ys).tapes f = f := by
    have hv : (binaryStackMulInput xs ys).tapes = fun i => f (bisectionStepMulRight i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f = frame (ys) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (a8) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a10) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 1
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 1 (by decide)
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 2 (by decide)
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 3 (by decide)
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 4 (by decide)
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 5 (by decide)
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 6 (by decide)
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 0
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 8 (by decide)
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 3
    · exact framed_off bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 10 (by decide)
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 6
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 2
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 4
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 5
    · exact framed_at bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f 7
  have hin : embedFragment (bisectionStepPC 296 (by decide)) bisectionStepMulRight (binaryStackMulInput xs ys) f =
      cfg 296 (ys) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) ([]) (a10) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨385,Fin.snoc (framedTapes bisectionStepMulRight (binaryStackMulOutput xs ys).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 385 (ys) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (a8) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a10) ([]) ([]) ([]) ([]) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_multiplication_execution xs ys
  dsimp only at hc
  exact @paid_call 89 8 binaryStackMulProgram (bisectionStepPC 296 (by decide))
    bisectionStepMulRight 385 spec_mulRight (binaryStackMulInput xs ys) (binaryStackMulOutput xs ys) f (64*(xs.length+ys.length+1)^2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_compare : FragmentSpec binaryUnsignedLeProgram binaryBisectionStepProgram
    (bisectionStepPC 385 (by decide)) bisectionStepCompare (fun _ => paidJump 400) := by
  intro i
  have hi := i.isLt
  change binaryBisectionStepProgram ⟨385+i.val,_⟩ = _
  unfold binaryBisectionStepProgram
  rw [dif_neg (show ¬ 385+i.val < 9 by omega)]
  rw [if_neg (show ¬ 385+i.val = 9 by omega)]
  rw [if_neg (show ¬ 385+i.val = 10 by omega)]
  rw [dif_neg (show ¬ 385+i.val < 20 by omega)]
  rw [dif_neg (show ¬ 385+i.val < 109 by omega)]
  rw [dif_neg (show ¬ 385+i.val < 198 by omega)]
  rw [dif_neg (show ¬ 385+i.val < 207 by omega)]
  rw [dif_neg (show ¬ 385+i.val < 296 by omega)]
  rw [dif_neg (show ¬ 385+i.val < 385 by omega)]
  rw [dif_pos (show 385+i.val < 400 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryUnsignedLeProgram 385 (by decide) bisectionStepCompare 400 i

private theorem call_compare (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a11 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (2*max xs.length ys.length+3)+1, bitStackRun binaryBisectionStepProgram t
      (cfg 385 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (ys) ([]) (a11) (a12) (a13) (a14) (a15)) = cfg 400 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) ([decide (binaryLSBValue xs ≤ binaryLSBValue ys)]) (a11) (a12) (a13) (a14) (a15) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (ys) ([]) (a11) (a12) (a13) (a14) (a15)
  have hf : framedTapes bisectionStepCompare (binaryUnsignedLeInput xs ys).tapes f = f := by
    have hv : (binaryUnsignedLeInput xs ys).tapes = fun i => f (bisectionStepCompare i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) ([decide (binaryLSBValue xs ≤ binaryLSBValue ys)]) (a11) (a12) (a13) (a14) (a15) := by
    funext j; fin_cases j
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 0 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 1 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 2 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 3 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 4 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 5 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 6 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 7 (by decide)
    · exact framed_at bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 0
    · exact framed_at bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 1
    · exact framed_at bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 2
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 11 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 12 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 13 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 14 (by decide)
    · exact framed_off bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f 15 (by decide)
  have hin : embedFragment (bisectionStepPC 385 (by decide)) bisectionStepCompare (binaryUnsignedLeInput xs ys) f =
      cfg 385 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (ys) ([]) (a11) (a12) (a13) (a14) (a15) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨400,Fin.snoc (framedTapes bisectionStepCompare (binaryUnsignedLeOutput xs ys).tapes f) []⟩ : BitStackConfig 405 17) =
      cfg 400 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) ([decide (binaryLSBValue xs ≤ binaryLSBValue ys)]) (a11) (a12) (a13) (a14) (a15) := by
    rw [ho]
    rfl
  have hc := binary_stack_comparison_execution.1.2 xs ys
  dsimp only at hc
  exact @paid_call 15 3 binaryUnsignedLeProgram (bisectionStepPC 385 (by decide))
    bisectionStepCompare 400 spec_compare (binaryUnsignedLeInput xs ys) (binaryUnsignedLeOutput xs ys) f (2*max xs.length ys.length+3)
    hc.1 (by rfl) _ _ hin hout

private theorem chain {a b c : BitStackConfig 405 17} {s t : ℕ}
    (h₁ : bitStackRun binaryBisectionStepProgram s a = b)
    (h₂ : bitStackRun binaryBisectionStepProgram t b = c) :
    bitStackRun binaryBisectionStepProgram (t+s) a = c := by rw [run_add,h₁,h₂]

private theorem initial_shifts (ns ds ls fs : List Bool) :
    bitStackRun binaryBisectionStepProgram 2
      (cfg 9 ns ds ls fs ls [] [] [] [] [] [] [] [] [] [] []) =
      cfg 11 ns ds ls (false::fs) (true::ls) [] [] [] [] [] [] [] [] [] [] [] := by
  simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryBisectionStepProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem choose_bit (ns ds ls fs m : List Bool) (test : Bool) :
    bitStackRun binaryBisectionStepProgram 2
      (cfg 400 ns ds ls fs m [] [] [] [] [] [test] [] [] [] [] []) =
      cfg 403 ns ds (test::ls) fs m [] [] [] [] [] [] [] [] [] [] [] := by
  cases test <;>
    simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryBisectionStepProgram,cfg,frame,Fin.snoc]
  all_goals funext i; fin_cases i <;> rfl

private theorem drain (ns ds ls fs m : List Bool) :
    bitStackRun binaryBisectionStepProgram (m.length+1)
      (cfg 403 ns ds ls fs m [] [] [] [] [] [] [] [] [] [] []) =
      cfg 404 ns ds ls fs [] [] [] [] [] [] [] [] [] [] [] [] := by
  induction m with
  | nil => rfl
  | cons bit m ih =>
      have hs : bitStackRun binaryBisectionStepProgram 1
          (cfg 403 ns ds ls fs (bit::m) [] [] [] [] [] [] [] [] [] [] []) =
          cfg 403 ns ds ls fs m [] [] [] [] [] [] [] [] [] [] [] := by
        cases bit <;> simp [bitStackRun,bitStackStep,binaryBisectionStepProgram,cfg,frame,Fin.snoc]
        all_goals funext i; fin_cases i <;> rfl
      rw [show (bit::m).length+1 = (m.length+1)+1 by simp,run_add,hs,ih]

private theorem product_width (xs ys : List Bool) :
    (binaryLSBValue xs*binaryLSBValue ys).bits.length ≤ xs.length+ys.length := by
  simpa [binarySignedValue,Int.natAbs_mul,Nat.size_eq_bits_len] using
    binary_signed_product_width false false xs ys

private theorem product_budget (xs ys : List Bool) (U : ℕ)
    (hw : xs.length+ys.length+1 ≤ 3*U) :
    64*(xs.length+ys.length+1)^2+1 ≤ 576*U^2+1 := by
  have hh : (xs.length+ys.length+1)^2 ≤ (3*U)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hw hw
  nlinarith

private theorem staged (ns ds ls fs : List Bool) :
    ∃ t ≤ binaryBisectionStepBudget ns ds ls fs, bitStackRun binaryBisectionStepProgram t
      (binaryBisectionStepInput ns ds ls fs) = binaryBisectionStepOutput ns ds ls fs := by
  let m := true::ls
  let f := false::fs
  let mm := binaryLSBValue m*binaryLSBValue m
  let ff := binaryLSBValue f*binaryLSBValue f
  let left := mm*binaryLSBValue ds
  let right := ff*binaryLSBValue ns
  let b := decide (left ≤ right)
  let U := ns.length+ds.length+ls.length+fs.length+1
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hU2 : U ≤ U^2 := by nlinarith [Nat.mul_le_mul_left U hU]
  obtain ⟨t0,ht0,e0⟩ := call_copyL (ls) (ns) (ds) (fs) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee0 : bitStackRun binaryBisectionStepProgram t0
      (cfg 0 (ns) (ds) (ls) (fs) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 9 (ns) (ds) (ls) (fs) (ls) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e0
  have es := initial_shifts ns ds ls fs
  obtain ⟨t1,ht1,e1⟩ := call_copyM (m) (ns) (ds) (ls) (f) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee1 : bitStackRun binaryBisectionStepProgram t1
      (cfg 11 (ns) (ds) (ls) (f) (m) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 20 (ns) (ds) (ls) (f) (m) (m) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e1
  obtain ⟨t2,ht2,e2⟩ := call_mulM (m) (m) (ns) (ds) (ls) (f) ([]) ([]) ([]) ([])
  have ee2 : bitStackRun binaryBisectionStepProgram t2
      (cfg 20 (ns) (ds) (ls) (f) (m) (m) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 109 (ns) (ds) (ls) (f) (m) ([]) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e2
  obtain ⟨t3,ht3,e3⟩ := call_mulLeft (mm.bits) (ds) (ns) (ls) (f) (m) ([]) ([]) ([]) ([])
  have ee3 : bitStackRun binaryBisectionStepProgram t3
      (cfg 109 (ns) (ds) (ls) (f) (m) ([]) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 198 (ns) (ds) (ls) (f) (m) ([]) ([]) ([]) (left.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e3
  obtain ⟨t4,ht4,e4⟩ := call_copyF (f) (ns) (ds) (ls) (m) ([]) ([]) (left.bits) ([]) ([]) ([]) ([]) ([]) ([])
  have ee4 : bitStackRun binaryBisectionStepProgram t4
      (cfg 198 (ns) (ds) (ls) (f) (m) ([]) ([]) ([]) (left.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 207 (ns) (ds) (ls) (f) (m) (f) ([]) ([]) (left.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e4
  obtain ⟨t5,ht5,e5⟩ := call_mulF (f) (f) (ns) (ds) (ls) (m) ([]) (left.bits) ([]) ([])
  have ee5 : bitStackRun binaryBisectionStepProgram t5
      (cfg 207 (ns) (ds) (ls) (f) (m) (f) ([]) ([]) (left.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 296 (ns) (ds) (ls) (f) (m) ([]) ([]) (ff.bits) (left.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e5
  obtain ⟨t6,ht6,e6⟩ := call_mulRight (ff.bits) (ns) (ds) (ls) (f) (m) ([]) ([]) (left.bits) ([])
  have ee6 : bitStackRun binaryBisectionStepProgram t6
      (cfg 296 (ns) (ds) (ls) (f) (m) ([]) ([]) (ff.bits) (left.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 385 (ns) (ds) (ls) (f) (m) ([]) ([]) ([]) (left.bits) (right.bits) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e6
  obtain ⟨t7,ht7,e7⟩ := call_compare (left.bits) (right.bits) (ns) (ds) (ls) (f) (m) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee7 : bitStackRun binaryBisectionStepProgram t7
      (cfg 385 (ns) (ds) (ls) (f) (m) ([]) ([]) ([]) (left.bits) (right.bits) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 400 (ns) (ds) (ls) (f) (m) ([]) ([]) ([]) ([]) ([]) ([b]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits] using e7
  have ec := choose_bit ns ds ls f m b
  have ed := drain ns ds (b::ls) f m
  have hmm : mm.bits.length ≤ m.length+m.length := product_width m m
  have hff : ff.bits.length ≤ f.length+f.length := product_width f f
  have hl : left.bits.length ≤ mm.bits.length+ds.length := by
    simpa only [binary_lsb_value_bits] using product_width mm.bits ds
  have hr : right.bits.length ≤ ff.bits.length+ns.length := by
    simpa only [binary_lsb_value_bits] using product_width ff.bits ns
  have hmLen : m.length = ls.length+1 := rfl
  have hfLen : f.length = fs.length+1 := rfl
  have hb2 : t2 ≤ 576*U^2+1 := ht2.trans (product_budget m m U (by dsimp [U]; omega))
  have hb3 : t3 ≤ 576*U^2+1 := ht3.trans (product_budget mm.bits ds U (by dsimp [U]; omega))
  have hb5 : t5 ≤ 576*U^2+1 := ht5.trans (product_budget f f U (by dsimp [U]; omega))
  have hb6 : t6 ≤ 576*U^2+1 := ht6.trans (product_budget ff.bits ns U (by dsimp [U]; omega))
  have hlU : left.bits.length ≤ 2*U := by dsimp [U]; omega
  have hrU : right.bits.length ≤ 2*U := by dsimp [U]; omega
  have hmU := max_le hlU hrU
  have hb7 : t7 ≤ 8*U := by omega
  have hbCopy : t0+t1+t4 ≤ 19*U := by dsimp [U]; omega
  have hbDrain : m.length+1 ≤ 2*U := by dsimp [U]; omega
  let total := (m.length+1+(2+(t7+(t6+(t5+(t4+(t3+(t2+(t1+(2+t0))))))))))
  have hbudget : total ≤ binaryBisectionStepBudget ns ds ls fs := by
    change total ≤ 4096*U^2
    dsimp only [total]
    nlinarith only [hb2,hb3,hb5,hb6,hb7,hbCopy,hbDrain,hU,hU2]
  have he := (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain ee0 es) ee1) ee2) ee3) ee4) ee5) ee6) ee7) ec) ed)
  have hmValue : binaryLSBValue m = 2*binaryLSBValue ls+1 := by
    simp [m,binaryLSBValue]
    omega
  have hfValue : binaryLSBValue f = 2*binaryLSBValue fs := by simp [f,binaryLSBValue]
  have hleft : left = (2*binaryLSBValue ls+1)^2*binaryLSBValue ds := by
    simp only [left,mm,hmValue,pow_two]
  have hright : right = binaryLSBValue ns*(2*binaryLSBValue fs)^2 := by
    dsimp only [right,ff]
    rw [hfValue]
    ring
  have hflag : b = bisectionStepFlag ns ds ls fs := by
    dsimp only [b,bisectionStepFlag]
    rw [hleft,hright]
  have hin : binaryBisectionStepInput ns ds ls fs = cfg 0 ns ds ls fs [] [] [] [] [] [] [] [] [] [] [] [] := by
    rw [cfg_vector]
    rfl
  have hout : cfg 404 ns ds (b::ls) f [] [] [] [] [] [] [] [] [] [] [] [] =
      binaryBisectionStepOutput ns ds ls fs := by
    rw [cfg_vector]
    dsimp only [binaryBisectionStepOutput]
    rw [hflag]
  rw [← hin,hout] at he
  exact ⟨total,hbudget,he⟩

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 405) (ports : Fin k ↪ Fin 16)
    (target : Fin 405) (pc : Fin s) (i : Fin 17) (b : Bool) (next : Fin 405)
    (hi : bisectionStepBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 16 := by
  cases hp : P pc with
  | halt => simp [bisectionStepBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [bisectionStepBlock,hp,mapInstruction] at hi
  | push j bit dest =>
      simp only [bisectionStepBlock,hp,mapInstruction] at hi
      cases hi
      exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryBisectionStepProgram := by
  intro pc i b next hi
  unfold binaryBisectionStepProgram at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val = 9
    · rw [if_pos h1] at hi
      cases hi; decide
    · rw [if_neg h1] at hi
      by_cases h2 : pc.val = 10
      · rw [if_pos h2] at hi
        cases hi; decide
      · rw [if_neg h2] at hi
        by_cases h3 : pc.val < 20
        · rw [dif_pos h3] at hi
          exact block_no_push _ _ _ _ _ _ _ _ _ hi
        · rw [dif_neg h3] at hi
          by_cases h4 : pc.val < 109
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val < 198
            · rw [dif_pos h5] at hi
              exact block_no_push _ _ _ _ _ _ _ _ _ hi
            · rw [dif_neg h5] at hi
              by_cases h6 : pc.val < 207
              · rw [dif_pos h6] at hi
                exact block_no_push _ _ _ _ _ _ _ _ _ hi
              · rw [dif_neg h6] at hi
                by_cases h7 : pc.val < 296
                · rw [dif_pos h7] at hi
                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                · rw [dif_neg h7] at hi
                  by_cases h8 : pc.val < 385
                  · rw [dif_pos h8] at hi
                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                  · rw [dif_neg h8] at hi
                    by_cases h9 : pc.val < 400
                    · rw [dif_pos h9] at hi
                      exact block_no_push _ _ _ _ _ _ _ _ _ hi
                    · rw [dif_neg h9] at hi
                      by_cases h10 : pc.val = 400
                      · rw [if_pos h10] at hi
                        cases hi
                      · rw [if_neg h10] at hi
                        by_cases h11 : pc.val = 401
                        · rw [if_pos h11] at hi
                          cases hi; decide
                        · rw [if_neg h11] at hi
                          by_cases h12 : pc.val = 402
                          · rw [if_pos h12] at hi
                            cases hi; decide
                          · rw [if_neg h12] at hi
                            by_cases h13 : pc.val = 403
                            · rw [if_pos h13] at hi
                              cases hi
                            · rw [if_neg h13] at hi
                              cases hi


/-- Complete raw body, without positivity or canonical encoding promises. -/
theorem binary_bisection_step_execution : BinaryBisectionStepContract := by
  intro ns ds ls fs
  dsimp only
  obtain ⟨t,ht,he⟩ := staged ns ds ls fs
  let fuel := binaryBisectionStepBudget ns ds ls fs
  let input := binaryBisectionStepInput ns ds ls fs
  have hrun : bitStackRun binaryBisectionStepProgram fuel input = binaryBisectionStepOutput ns ds ls fs := by
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryBisectionStepProgram _ rfl _
  have hs := fresh_and_space 405 16 binaryBisectionStepProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input = ns.length+ds.length+ls.length+fs.length := by
    simp [input,bitStackStoredBits,binaryBisectionStepInput,Fin.sum_univ_succ,Nat.add_assoc]
  refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]
    change binaryLSBValue (bisectionStepFlag ns ds ls fs::ls) = _
    cases hflag : bisectionStepFlag ns ds ls fs <;>
      simp [binaryLSBValue,Nat.add_comm]
  · rw [hrun]
    change binaryLSBValue (false::fs) = _
    simp [binaryLSBValue]
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]
    intro i hi
    fin_cases i <;> dsimp only at hi
    all_goals first | omega | rfl
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hrun]
    exact run_halt binaryBisectionStepProgram _ rfl _
  · intro j; exact (hs j).1
  · intro j hj
    have hh := (hs j).2
    rw [hinitial] at hh
    exact hh.trans (Nat.add_le_add_left hj _)

/-- Mathematical integer sources are represented by actual supplied bit tapes. -/
theorem bisection_step_machine_outputs : BisectionStepAllNatConsumer := by
  intro N D L F
  dsimp only
  have h := binary_bisection_step_execution N.bits D.bits L.bits F.bits
  dsimp only at h
  rcases h with ⟨_,_,_,_,_,hl,hf,_,_,_,_,_,_,_⟩
  simpa [bisectionStepFlag,binary_lsb_value_bits] using And.intro hl hf

/-- G90: actual in-place bisection body, source-only full work and all-Nat consumer. -/
theorem binary_stack_bisection_step_execution : BinaryBisectionStepPackage :=
  ⟨binary_bisection_step_execution,bisection_step_machine_outputs⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

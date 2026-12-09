import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackIntegerCoefficientModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
set_option backward.isDefEq.respectTransparency false
/-! The integer table is produced by actual copies/multiplications and one
physical drain. Fixed stage exits, signs, padding, all source preservation,
fresh port, halt padding and source-only total work are included. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def tape (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits
private theorem decode (z : ℤ) : binarySignedValue (decide (z<0)) z.natAbs.bits = z := by
  by_cases hz : z<0
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_nonneg (le_of_not_gt hz)]
private theorem tape_decode (z : ℤ) : binarySignedTapeValue (tape z) = z := by
  exact decode z

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : List Bool) : Fin 22 → List Bool := fun i => match i.val with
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
  | 20 => a20
  | _ => a21
private def cfg (pc : Fin 1622) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : List Bool) : BitStackConfig 1622 23 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21) []⟩
private theorem cfg_vector (pc : Fin 1622) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : List Bool) :
  cfg pc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 23 → List Bool => (⟨pc,ts⟩ : BitStackConfig 1622 23))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1622) (ports : Fin k ↪ Fin 22)
    (target : Fin 1622) (i : Fin s) :
    coefficientBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (coefficientPC offset h) (reservedPorts ports) (P i) := by
  unfold coefficientBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 1622) (port : Fin k ↪ Fin 22) (target : Fin 1622)
    (spec : FragmentSpec P binaryIntegerCoefficientProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 22 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 1622 23) (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 1622 23) = b) :
    ∃ t ≤ budget+1, bitStackRun binaryIntegerCoefficientProgram t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 1622 k 22 P binaryIntegerCoefficientProgram
    pc port (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_cy : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 0 (by decide)) coefficientPorts_cy (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨0+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_pos (show 0+i.val < 9 by omega)]
  simpa only [Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) coefficientPorts_cy 9 i

private theorem call_cy (xs : List Bool) (a0 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 0 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 9 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cy (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cy i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cy (binaryCopyOutput xs).tapes f = frame (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_at coefficientPorts_cy (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_cy (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cy (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cy (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 0 (by decide)) coefficientPorts_cy (binaryCopyInput xs) f =
      cfg 0 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes coefficientPorts_cy (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 9 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 0 (by decide)) coefficientPorts_cy 9 spec_cy
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 0 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 9 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_cvd : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 9 (by decide)) coefficientPorts_cvd (fun _ => paidJump 18) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨9+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (9+i.val < 9) by omega)]
  rw [dif_pos (show 9+i.val < 18 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 9 (by decide) coefficientPorts_cvd 18 i

private theorem call_cvd (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a8 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 9 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 18 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cvd (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cvd i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cvd (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_at coefficientPorts_cvd (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cvd (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cvd (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cvd (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 9 (by decide)) coefficientPorts_cvd (binaryCopyInput xs) f =
      cfg 9 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨18,Fin.snoc (framedTapes coefficientPorts_cvd (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 18 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 9 (by decide)) coefficientPorts_cvd 18 spec_cvd
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 9 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 18 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (xs) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_mq : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 18 (by decide)) coefficientPorts_mq (fun _ => paidJump 207) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨18+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (18+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (18+i.val < 18) by omega)]
  rw [dif_pos (show 18+i.val < 207 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 18 (by decide) coefficientPorts_mq 207 i

private theorem call_mq (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a11 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 18 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) ([]) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 207 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) ([]) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_mq (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_mq i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 18 (by decide)) coefficientPorts_mq (binarySignedMulInput nx ny xs ys) f =
      cfg 18 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) ([]) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨207,Fin.snoc (framedTapes coefficientPorts_mq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 207 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 18 (by decide)) coefficientPorts_mq 207 spec_mq
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 18 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) ([]) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 207 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cx : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 207 (by decide)) coefficientPorts_cx (fun _ => paidJump 216) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨207+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (207+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (207+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (207+i.val < 207) by omega)]
  rw [dif_pos (show 207+i.val < 216 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 207 (by decide) coefficientPorts_cx 216 i

private theorem call_cx (xs : List Bool) (a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 207 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 216 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cx (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cx i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cx (binaryCopyOutput xs).tapes f = frame (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_at coefficientPorts_cx (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_cx (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cx (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cx (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 207 (by decide)) coefficientPorts_cx (binaryCopyInput xs) f =
      cfg 207 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨216,Fin.snoc (framedTapes coefficientPorts_cx (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 216 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 207 (by decide)) coefficientPorts_cx 216 spec_cx
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 207 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 216 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_cad : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 216 (by decide)) coefficientPorts_cad (fun _ => paidJump 225) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨216+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (216+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (216+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (216+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (216+i.val < 216) by omega)]
  rw [dif_pos (show 216+i.val < 225 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 216 (by decide) coefficientPorts_cad 225 i

private theorem call_cad (xs : List Bool) (a0 a1 a2 a4 a5 a6 a7 a8 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 216 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 225 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cad (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cad i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cad (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_at coefficientPorts_cad (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cad (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cad (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cad (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 216 (by decide)) coefficientPorts_cad (binaryCopyInput xs) f =
      cfg 216 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨225,Fin.snoc (framedTapes coefficientPorts_cad (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 225 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 216 (by decide)) coefficientPorts_cad 225 spec_cad
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 216 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 225 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_mxa : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 225 (by decide)) coefficientPorts_mxa (fun _ => paidJump 414) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨225+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (225+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (225+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (225+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (225+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (225+i.val < 225) by omega)]
  rw [dif_pos (show 225+i.val < 414 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 225 (by decide) coefficientPorts_mxa 414 i

private theorem call_mxa (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a10 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 225 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 414 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_mxa (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_mxa i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 225 (by decide)) coefficientPorts_mxa (binarySignedMulInput nx ny xs ys) f =
      cfg 225 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨414,Fin.snoc (framedTapes coefficientPorts_mxa (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 414 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 225 (by decide)) coefficientPorts_mxa 414 spec_mxa
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 225 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 414 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cwd : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 414 (by decide)) coefficientPorts_cwd (fun _ => paidJump 423) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨414+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (414+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (414+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (414+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (414+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (414+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (414+i.val < 414) by omega)]
  rw [dif_pos (show 414+i.val < 423 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 414 (by decide) coefficientPorts_cwd 423 i

private theorem call_cwd (xs : List Bool) (a0 a1 a2 a3 a4 a6 a7 a8 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 414 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 423 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cwd (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cwd i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cwd (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_at coefficientPorts_cwd (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cwd (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cwd (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cwd (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 414 (by decide)) coefficientPorts_cwd (binaryCopyInput xs) f =
      cfg 414 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨423,Fin.snoc (framedTapes coefficientPorts_cwd (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 423 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 414 (by decide)) coefficientPorts_cwd 423 spec_cwd
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 414 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 423 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_mxaw : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 423 (by decide)) coefficientPorts_mxaw (fun _ => paidJump 612) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨423+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (423+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (423+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (423+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (423+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (423+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (423+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (423+i.val < 423) by omega)]
  rw [dif_pos (show 423+i.val < 612 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 423 (by decide) coefficientPorts_mxaw 612 i

private theorem call_mxaw (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a13 a14 a15 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 423 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) ([]) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 612 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) ([]) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_mxaw (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_mxaw i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 423 (by decide)) coefficientPorts_mxaw (binarySignedMulInput nx ny xs ys) f =
      cfg 423 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) ([]) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨612,Fin.snoc (framedTapes coefficientPorts_mxaw (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 612 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 423 (by decide)) coefficientPorts_mxaw 612 spec_mxaw
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 423 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) ([]) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 612 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cv : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 612 (by decide)) coefficientPorts_cv (fun _ => paidJump 621) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨612+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (612+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (612+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (612+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (612+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (612+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (612+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (612+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (612+i.val < 612) by omega)]
  rw [dif_pos (show 612+i.val < 621 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 612 (by decide) coefficientPorts_cv 621 i

private theorem call_cv (xs : List Bool) (a0 a1 a2 a3 a4 a5 a7 a8 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 612 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 621 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cv (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cv i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cv (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at coefficientPorts_cv (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cv (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cv (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cv (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 612 (by decide)) coefficientPorts_cv (binaryCopyInput xs) f =
      cfg 612 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨621,Fin.snoc (framedTapes coefficientPorts_cv (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 621 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 612 (by decide)) coefficientPorts_cv 621 spec_cv
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 612 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 621 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_mc0 : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 621 (by decide)) coefficientPorts_mc0 (fun _ => paidJump 810) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨621+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (621+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (621+i.val < 621) by omega)]
  rw [dif_pos (show 621+i.val < 810 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 621 (by decide) coefficientPorts_mc0 810 i

private theorem call_mc0 (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11 a14 a15 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 621 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (a11) (nx::xs) ([]) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 810 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (a11) (nx::xs) ([]) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_mc0 (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_mc0 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 11 (by decide)
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 621 (by decide)) coefficientPorts_mc0 (binarySignedMulInput nx ny xs ys) f =
      cfg 621 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (a11) (nx::xs) ([]) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨810,Fin.snoc (framedTapes coefficientPorts_mc0 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 810 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 621 (by decide)) coefficientPorts_mc0 810 spec_mc0
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 621 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (a11) (nx::xs) ([]) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 810 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cw : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 810 (by decide)) coefficientPorts_cw (fun _ => paidJump 819) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨810+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (810+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (810+i.val < 810) by omega)]
  rw [dif_pos (show 810+i.val < 819 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 810 (by decide) coefficientPorts_cw 819 i

private theorem call_cw (xs : List Bool) (a0 a1 a2 a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 810 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 819 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cw (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cw i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cw (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_at coefficientPorts_cw (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_cw (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cw (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cw (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 810 (by decide)) coefficientPorts_cw (binaryCopyInput xs) f =
      cfg 810 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨819,Fin.snoc (framedTapes coefficientPorts_cw (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 819 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 810 (by decide)) coefficientPorts_cw 819 spec_cw
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 810 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 819 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_cq : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 819 (by decide)) coefficientPorts_cq (fun _ => paidJump 828) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨819+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (819+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (819+i.val < 819) by omega)]
  rw [dif_pos (show 819+i.val < 828 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 819 (by decide) coefficientPorts_cq 828 i

private theorem call_cq (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 819 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 828 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cq (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cq i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cq (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cq (binaryCopyOutput xs).tapes f 1
    · exact framed_at coefficientPorts_cq (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cq (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cq (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 819 (by decide)) coefficientPorts_cq (binaryCopyInput xs) f =
      cfg 819 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨828,Fin.snoc (framedTapes coefficientPorts_cq (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 828 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 819 (by decide)) coefficientPorts_cq 828 spec_cq
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 819 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 828 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_mwq : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 828 (by decide)) coefficientPorts_mwq (fun _ => paidJump 1017) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨828+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (828+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (828+i.val < 828) by omega)]
  rw [dif_pos (show 828+i.val < 1017 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 828 (by decide) coefficientPorts_mwq 1017 i

private theorem call_mwq (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a10 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 828 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1017 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_mwq (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_mwq i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 828 (by decide)) coefficientPorts_mwq (binarySignedMulInput nx ny xs ys) f =
      cfg 828 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1017,Fin.snoc (framedTapes coefficientPorts_mwq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1017 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 828 (by decide)) coefficientPorts_mwq 1017 spec_mwq
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 828 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 1017 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cad2 : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 1017 (by decide)) coefficientPorts_cad2 (fun _ => paidJump 1026) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨1017+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (1017+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 828) by omega)]
  rw [dif_neg (show ¬ (1017+i.val < 1017) by omega)]
  rw [dif_pos (show 1017+i.val < 1026 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1017 (by decide) coefficientPorts_cad2 1026 i

private theorem call_cad2 (xs : List Bool) (a0 a1 a2 a4 a5 a6 a7 a8 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 1017 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 1026 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cad2 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cad2 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cad2 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_at coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cad2 (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 1017 (by decide)) coefficientPorts_cad2 (binaryCopyInput xs) f =
      cfg 1017 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1026,Fin.snoc (framedTapes coefficientPorts_cad2 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1026 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 1017 (by decide)) coefficientPorts_cad2 1026 spec_cad2
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 1017 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 1026 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_mc1 : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 1026 (by decide)) coefficientPorts_mc1 (fun _ => paidJump 1215) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨1026+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (1026+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 828) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 1017) by omega)]
  rw [dif_neg (show ¬ (1026+i.val < 1026) by omega)]
  rw [dif_pos (show 1026+i.val < 1215 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 1026 (by decide) coefficientPorts_mc1 1215 i

private theorem call_mc1 (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a12 a13 a15 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 1026 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) ([]) (a15) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1215 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) ([]) (a15) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_mc1 (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_mc1 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 13 (by decide)
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 1026 (by decide)) coefficientPorts_mc1 (binarySignedMulInput nx ny xs ys) f =
      cfg 1026 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) ([]) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1215,Fin.snoc (framedTapes coefficientPorts_mc1 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1215 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 1026 (by decide)) coefficientPorts_mc1 1215 spec_mc1
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 1026 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) ([]) (a15) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 1215 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a15) ([]) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_ca : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 1215 (by decide)) coefficientPorts_ca (fun _ => paidJump 1224) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨1215+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (1215+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 828) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 1017) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 1026) by omega)]
  rw [dif_neg (show ¬ (1215+i.val < 1215) by omega)]
  rw [dif_pos (show 1215+i.val < 1224 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1215 (by decide) coefficientPorts_ca 1224 i

private theorem call_ca (xs : List Bool) (a0 a1 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 1215 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 1224 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_ca (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_ca i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_ca (binaryCopyOutput xs).tapes f = frame (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_at coefficientPorts_ca (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_ca (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_ca (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_ca (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 1215 (by decide)) coefficientPorts_ca (binaryCopyInput xs) f =
      cfg 1215 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1224,Fin.snoc (framedTapes coefficientPorts_ca (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1224 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 1215 (by decide)) coefficientPorts_ca 1224 spec_ca
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 1215 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 1224 (a0) (a1) (xs) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_cq2 : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 1224 (by decide)) coefficientPorts_cq2 (fun _ => paidJump 1233) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨1224+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (1224+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 828) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 1017) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 1026) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 1215) by omega)]
  rw [dif_neg (show ¬ (1224+i.val < 1224) by omega)]
  rw [dif_pos (show 1224+i.val < 1233 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1224 (by decide) coefficientPorts_cq2 1233 i

private theorem call_cq2 (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 1224 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 1233 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cq2 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cq2 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cq2 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 1
    · exact framed_at coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cq2 (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 1224 (by decide)) coefficientPorts_cq2 (binaryCopyInput xs) f =
      cfg 1224 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1233,Fin.snoc (framedTapes coefficientPorts_cq2 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1233 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 1224 (by decide)) coefficientPorts_cq2 1233 spec_cq2
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 1224 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 1233 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (xs) (xs) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_maq : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 1233 (by decide)) coefficientPorts_maq (fun _ => paidJump 1422) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨1233+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (1233+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 828) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 1017) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 1026) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 1215) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 1224) by omega)]
  rw [dif_neg (show ¬ (1233+i.val < 1233) by omega)]
  rw [dif_pos (show 1233+i.val < 1422 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 1233 (by decide) coefficientPorts_maq 1422 i

private theorem call_maq (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a10 a12 a13 a14 a15 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 1233 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1422 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_maq (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_maq i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 1233 (by decide)) coefficientPorts_maq (binarySignedMulInput nx ny xs ys) f =
      cfg 1233 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1422,Fin.snoc (framedTapes coefficientPorts_maq (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1422 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 1233 (by decide)) coefficientPorts_maq 1422 spec_maq
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 1233 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (nx::xs) (ny::ys) (a10) ([]) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 1422 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) ([]) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a12) (a13) (a14) (a15) ([]) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cwd2 : FragmentSpec binaryCopyProgram binaryIntegerCoefficientProgram
    (coefficientPC 1422 (by decide)) coefficientPorts_cwd2 (fun _ => paidJump 1431) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨1422+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (1422+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 828) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 1017) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 1026) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 1215) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 1224) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 1233) by omega)]
  rw [dif_neg (show ¬ (1422+i.val < 1422) by omega)]
  rw [dif_pos (show 1422+i.val < 1431 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1422 (by decide) coefficientPorts_cwd2 1431 i

private theorem call_cwd2 (xs : List Bool) (a0 a1 a2 a3 a4 a6 a7 a8 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 1422 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) = cfg 1431 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)
  have hf : framedTapes coefficientPorts_cwd2 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (coefficientPorts_cwd2 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_at coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 0
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 1
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_at coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 2
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f 21 (by decide)
  have hin : embedFragment (coefficientPC 1422 (by decide)) coefficientPorts_cwd2 (binaryCopyInput xs) f =
      cfg 1422 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1431,Fin.snoc (framedTapes coefficientPorts_cwd2 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1431 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram (coefficientPC 1422 (by decide)) coefficientPorts_cwd2 1431 spec_cwd2
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 1422 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) ([]) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) (cfg 1431 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (xs) (a10) (a11) (a12) (a13) (a14) (a15) ([]) (a17) (a18) (a19) (a20) (a21)) hin hout

private theorem spec_mc2 : FragmentSpec binarySignedMulProgram binaryIntegerCoefficientProgram
    (coefficientPC 1431 (by decide)) coefficientPorts_mc2 (fun _ => paidJump 1620) := by
  intro i
  have hi := i.isLt
  change binaryIntegerCoefficientProgram ⟨1431+i.val,_⟩ = _
  unfold binaryIntegerCoefficientProgram
  rw [dif_neg (show ¬ (1431+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 18) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 207) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 216) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 225) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 414) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 423) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 612) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 621) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 810) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 819) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 828) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 1017) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 1026) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 1215) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 1224) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 1233) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 1422) by omega)]
  rw [dif_neg (show ¬ (1431+i.val < 1431) by omega)]
  rw [dif_pos (show 1431+i.val < 1620 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 1431 (by decide) coefficientPorts_mc2 1620 i

private theorem call_mc2 (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a12 a13 a14 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryIntegerCoefficientProgram t
      (cfg 1431 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) (a14) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1620 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (a14) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) (a14) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes coefficientPorts_mc2 (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (coefficientPorts_mc2 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (a14) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8 (by decide)
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 12 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 13 (by decide)
    · exact framed_off coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 14 (by decide)
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (coefficientPC 1431 (by decide)) coefficientPorts_mc2 (binarySignedMulInput nx ny xs ys) f =
      cfg 1431 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) (a14) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1620,Fin.snoc (framedTapes coefficientPorts_mc2 (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 1622 23) =
      cfg 1620 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (a14) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram (coefficientPC 1431 (by decide)) coefficientPorts_mc2 1620 spec_mc2
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 1431 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (ny::ys) (a10) (nx::xs) (a12) (a13) (a14) ([]) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 1620 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) ([]) (a10) ([]) (a12) (a13) (a14) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([]) ([])) hin hout


private theorem input_cfg (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) :
    binaryIntegerCoefficientInput nn xs = cfg 0 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  unfold binaryIntegerCoefficientInput cfg
  congr 1
  funext i; fin_cases i <;> rfl
private theorem output_cfg (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) (c : ℤ × ℤ × ℤ) :
    binaryIntegerCoefficientOutput nn xs c = cfg 1621 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) ([]) ([]) ([]) (tape c.1) (tape c.2.1) (tape c.2.2) ([]) ([]) ([]) ([]) ([]) ([]) := by
  unfold binaryIntegerCoefficientOutput cfg
  congr 1
  funext i; fin_cases i <;> rfl

@[simp] private theorem get10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : List Bool) :
    (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21) [] : Fin 23 → List Bool) 10 = a10 := rfl

private theorem update10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 zs : List Bool) :
    Function.update (Fin.snoc (frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21)) [] : Fin 23 → List Bool) (10 : Fin 23) zs =
      Fin.snoc (frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (zs) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21)) [] := by
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem chain {m n : ℕ} {x y z : BitStackConfig 1622 23}
    (h : bitStackRun binaryIntegerCoefficientProgram m x = y)
    (h' : bitStackRun binaryIntegerCoefficientProgram n y = z) :
    bitStackRun binaryIntegerCoefficientProgram (n+m) x = z := by rw [run_add,h,h']

private theorem drain (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : List Bool) :
    bitStackRun binaryIntegerCoefficientProgram (a10.length+1) (cfg 1620 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21)) =
      cfg 1621 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) := by
  induction a10 with
  | nil => simp [bitStackRun,bitStackStep,binaryIntegerCoefficientProgram,cfg]
  | cons bit a10 ih =>
    have hs : bitStackRun binaryIntegerCoefficientProgram 1 (cfg 1620 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (bit::a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21)) =
        cfg 1620 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) := by
      cases bit <;> simp [bitStackRun,bitStackStep,binaryIntegerCoefficientProgram,cfg,update10]
    rw [show (bit::a10).length+1 = (a10.length+1)+1 by simp,run_add,hs,ih]

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1622) (ports : Fin k ↪ Fin 22)
    (target : Fin 1622) (pc : Fin s) (i : Fin 23) (b : Bool) (next : Fin 1622)
    (hi : coefficientBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 22 := by
  cases hp : P pc with
  | halt => simp [coefficientBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [coefficientBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [coefficientBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryIntegerCoefficientProgram := by
  intro pc i b next hi
  unfold binaryIntegerCoefficientProgram at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val < 18
    · rw [dif_pos h1] at hi
      exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · rw [dif_neg h1] at hi
      by_cases h2 : pc.val < 207
      · rw [dif_pos h2] at hi
        exact block_no_push _ _ _ _ _ _ _ _ _ hi
      · rw [dif_neg h2] at hi
        by_cases h3 : pc.val < 216
        · rw [dif_pos h3] at hi
          exact block_no_push _ _ _ _ _ _ _ _ _ hi
        · rw [dif_neg h3] at hi
          by_cases h4 : pc.val < 225
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val < 414
            · rw [dif_pos h5] at hi
              exact block_no_push _ _ _ _ _ _ _ _ _ hi
            · rw [dif_neg h5] at hi
              by_cases h6 : pc.val < 423
              · rw [dif_pos h6] at hi
                exact block_no_push _ _ _ _ _ _ _ _ _ hi
              · rw [dif_neg h6] at hi
                by_cases h7 : pc.val < 612
                · rw [dif_pos h7] at hi
                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                · rw [dif_neg h7] at hi
                  by_cases h8 : pc.val < 621
                  · rw [dif_pos h8] at hi
                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                  · rw [dif_neg h8] at hi
                    by_cases h9 : pc.val < 810
                    · rw [dif_pos h9] at hi
                      exact block_no_push _ _ _ _ _ _ _ _ _ hi
                    · rw [dif_neg h9] at hi
                      by_cases h10 : pc.val < 819
                      · rw [dif_pos h10] at hi
                        exact block_no_push _ _ _ _ _ _ _ _ _ hi
                      · rw [dif_neg h10] at hi
                        by_cases h11 : pc.val < 828
                        · rw [dif_pos h11] at hi
                          exact block_no_push _ _ _ _ _ _ _ _ _ hi
                        · rw [dif_neg h11] at hi
                          by_cases h12 : pc.val < 1017
                          · rw [dif_pos h12] at hi
                            exact block_no_push _ _ _ _ _ _ _ _ _ hi
                          · rw [dif_neg h12] at hi
                            by_cases h13 : pc.val < 1026
                            · rw [dif_pos h13] at hi
                              exact block_no_push _ _ _ _ _ _ _ _ _ hi
                            · rw [dif_neg h13] at hi
                              by_cases h14 : pc.val < 1215
                              · rw [dif_pos h14] at hi
                                exact block_no_push _ _ _ _ _ _ _ _ _ hi
                              · rw [dif_neg h14] at hi
                                by_cases h15 : pc.val < 1224
                                · rw [dif_pos h15] at hi
                                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                · rw [dif_neg h15] at hi
                                  by_cases h16 : pc.val < 1233
                                  · rw [dif_pos h16] at hi
                                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                  · rw [dif_neg h16] at hi
                                    by_cases h17 : pc.val < 1422
                                    · rw [dif_pos h17] at hi
                                      exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                    · rw [dif_neg h17] at hi
                                      by_cases h18 : pc.val < 1431
                                      · rw [dif_pos h18] at hi
                                        exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                      · rw [dif_neg h18] at hi
                                        by_cases h19 : pc.val < 1620
                                        · rw [dif_pos h19] at hi
                                          exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                        · rw [dif_neg h19] at hi
                                          by_cases hd : pc.val = 1620
                                          · rw [if_pos hd] at hi; cases hi
                                          · rw [if_neg hd] at hi; cases hi

private theorem raw_size (nn : Bool) (xs : List Bool) :
    (binarySignedValue nn xs).natAbs.size ≤ xs.length := by
  have hh : (binarySignedValue nn xs).natAbs = binaryLSBValue xs := by
    cases nn <;> simp [binarySignedValue]
  rw [hh]
  exact Nat.size_le.mpr (binary_lsb_value_lt_pow_length xs)

private theorem mul_size (x y : ℤ) : (x*y).natAbs.size ≤ x.natAbs.size+y.natAbs.size := by
  have h := binary_signed_product_width (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits
  simpa only [decode,Nat.size_eq_bits_len] using h

private theorem staged (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) :
    ∃ steps ≤ binaryIntegerCoefficientBudget xs,
      bitStackRun binaryIntegerCoefficientProgram steps (binaryIntegerCoefficientInput nn xs) =
        binaryIntegerCoefficientOutput nn xs (coefficientRawValues nn xs) := by
  let v := fun i : Fin 8 => binarySignedValue (nn i) (xs i)
  let M := coefficientMagnitudeWidth xs
  let q := v 1*v 7
  let xa := v 0*v 3
  let xaw := xa*v 5
  let c0 := xaw*v 6
  let wq := v 4*q
  let c1 := wq*v 3
  let aq := v 2*q
  let c2 := aq*v 5
  have hM : M = (xs 0).length+(xs 1).length+(xs 2).length+(xs 3).length+(xs 4).length+(xs 5).length+(xs 6).length+(xs 7).length := by
    simp [M,coefficientMagnitudeWidth,Fin.sum_univ_succ,Nat.add_assoc]
  have hv (i : Fin 8) : (v i).natAbs.size ≤ (xs i).length := raw_size (nn i) (xs i)
  have hl0 : (xs 0).length ≤ M := by omega
  have hl1 : (xs 1).length ≤ M := by omega
  have hl2 : (xs 2).length ≤ M := by omega
  have hl3 : (xs 3).length ≤ M := by omega
  have hl4 : (xs 4).length ≤ M := by omega
  have hl5 : (xs 5).length ≤ M := by omega
  have hl6 : (xs 6).length ≤ M := by omega
  have hl7 : (xs 7).length ≤ M := by omega
  have hq : q.natAbs.size ≤ (xs 1).length+(xs 7).length := by
    have hh := mul_size (v 1) (v 7)
    have hv1 := hv 1
    have hv7 := hv 7
    dsimp only [q]
    omega
  have hqM : q.natAbs.size ≤ M := by omega
  have hxa : xa.natAbs.size ≤ (xs 0).length+(xs 3).length := by
    have hh := mul_size (v 0) (v 3)
    have hv0 := hv 0
    have hv3 := hv 3
    dsimp only [xa]
    omega
  have hxaM : xa.natAbs.size ≤ M := by omega
  have hxaw : xaw.natAbs.size ≤ (xs 0).length+(xs 3).length+(xs 5).length := by
    have hh := mul_size (xa) (v 5)
    have hv0 := hv 0
    have hv3 := hv 3
    have hv5 := hv 5
    dsimp only [xaw]
    omega
  have hxawM : xaw.natAbs.size ≤ M := by omega
  have hwq : wq.natAbs.size ≤ (xs 4).length+(xs 1).length+(xs 7).length := by
    have hh := mul_size (v 4) (q)
    have hv4 := hv 4
    have hv1 := hv 1
    have hv7 := hv 7
    dsimp only [wq]
    omega
  have hwqM : wq.natAbs.size ≤ M := by omega
  have haq : aq.natAbs.size ≤ (xs 2).length+(xs 1).length+(xs 7).length := by
    have hh := mul_size (v 2) (q)
    have hv2 := hv 2
    have hv1 := hv 1
    have hv7 := hv 7
    dsimp only [aq]
    omega
  have haqM : aq.natAbs.size ≤ M := by omega
  obtain ⟨t0,ht0,e0⟩ := call_cy (nn 1::xs 1) (nn 0::xs 0) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb0 : t0 ≤ 5*M+8 := by
    have hw : (nn 1::xs 1).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t1,ht1,e1⟩ := call_cvd (nn 7::xs 7) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 1::xs 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb1 : t1 ≤ 5*M+8 := by
    have hw : (nn 7::xs 7).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t2,ht2,e2⟩ := call_mq (nn 1) (nn 7) (xs 1) (xs 7) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) ([]) ([]) ([])
  have ee2 : bitStackRun binaryIntegerCoefficientProgram t2
      (cfg 18 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (nn 1::xs 1) (nn 7::xs 7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 207 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode] using e2
  have hb2 : t2 ≤ 80*(2*M+1)^2+1 := by
    have hx : (xs 1).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl1
    have hy : (xs 7).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl7
    have hsum : (xs 1).length+(xs 7).length+1 ≤ 2*M+1 := by omega
    have hpow : ((xs 1).length+(xs 7).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  obtain ⟨t3,ht3,e3⟩ := call_cx (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb3 : t3 ≤ 5*M+8 := by
    have hw : (nn 0::xs 0).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t4,ht4,e4⟩ := call_cad (nn 3::xs 3) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (nn 0::xs 0) (tape q) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb4 : t4 ≤ 5*M+8 := by
    have hw : (nn 3::xs 3).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t5,ht5,e5⟩ := call_mxa (nn 0) (nn 3) (xs 0) (xs 3) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (tape q) ([]) ([]) ([]) ([])
  have ee5 : bitStackRun binaryIntegerCoefficientProgram t5
      (cfg 225 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (nn 0::xs 0) (nn 3::xs 3) (tape q) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 414 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) (tape xa) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode] using e5
  have hb5 : t5 ≤ 80*(2*M+1)^2+1 := by
    have hx : (xs 0).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl0
    have hy : (xs 3).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl3
    have hsum : (xs 0).length+(xs 3).length+1 ≤ 2*M+1 := by omega
    have hpow : ((xs 0).length+(xs 3).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht5.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  obtain ⟨t6,ht6,e6⟩ := call_cwd (nn 5::xs 5) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) (tape xa) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb6 : t6 ≤ 5*M+8 := by
    have hw : (nn 5::xs 5).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t7,ht7,e7⟩ := call_mxaw (decide (xa<0)) (nn 5) (xa.natAbs.bits) (xs 5) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) ([]) ([]) ([])
  have ee7 : bitStackRun binaryIntegerCoefficientProgram t7
      (cfg 423 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (nn 5::xs 5) (tape q) (tape xa) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 612 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) ([]) (tape xaw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode,tape,xaw,v] using e7
  have hb7 : t7 ≤ 80*(2*M+1)^2+1 := by
    have hx : (xa.natAbs.bits).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hxaM
    have hy : (xs 5).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl5
    have hsum : (xa.natAbs.bits).length+(xs 5).length+1 ≤ 2*M+1 := by omega
    have hpow : ((xa.natAbs.bits).length+(xs 5).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht7.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  obtain ⟨t8,ht8,e8⟩ := call_cv (nn 6::xs 6) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 7::xs 7) ([]) (tape q) ([]) (tape xaw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb8 : t8 ≤ 5*M+8 := by
    have hw : (nn 6::xs 6).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t9,ht9,e9⟩ := call_mc0 (decide (xaw<0)) (nn 6) (xaw.natAbs.bits) (xs 6) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) ([]) ([]) ([])
  have ee9 : bitStackRun binaryIntegerCoefficientProgram t9
      (cfg 621 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (nn 6::xs 6) (tape q) ([]) (tape xaw) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 810 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) ([]) ([]) (tape c0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode,tape,c0,xaw,v] using e9
  have hb9 : t9 ≤ 80*(2*M+1)^2+1 := by
    have hx : (xaw.natAbs.bits).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hxawM
    have hy : (xs 6).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl6
    have hsum : (xaw.natAbs.bits).length+(xs 6).length+1 ≤ 2*M+1 := by omega
    have hpow : ((xaw.natAbs.bits).length+(xs 6).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht9.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  obtain ⟨t10,ht10,e10⟩ := call_cw (nn 4::xs 4) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) ([]) ([]) (tape c0) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb10 : t10 ≤ 5*M+8 := by
    have hw : (nn 4::xs 4).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t11,ht11,e11⟩ := call_cq (tape q) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (nn 4::xs 4) ([]) ([]) (tape c0) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb11 : t11 ≤ 5*M+8 := by
    have hw : (tape q).length ≤ M+1 := by
      simpa only [tape,List.length_cons,Nat.size_eq_bits_len] using Nat.add_le_add_right hqM 1
    omega
  obtain ⟨t12,ht12,e12⟩ := call_mwq (nn 4) (decide (q<0)) (xs 4) (q.natAbs.bits) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (tape q) ([]) (tape c0) ([]) ([])
  have ee12 : bitStackRun binaryIntegerCoefficientProgram t12
      (cfg 828 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (nn 4::xs 4) (tape q) (tape q) ([]) ([]) (tape c0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1017 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) (tape wq) ([]) (tape c0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode,tape,wq,v] using e12
  have hb12 : t12 ≤ 80*(2*M+1)^2+1 := by
    have hx : (xs 4).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl4
    have hy : (q.natAbs.bits).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hqM
    have hsum : (xs 4).length+(q.natAbs.bits).length+1 ≤ 2*M+1 := by omega
    have hpow : ((xs 4).length+(q.natAbs.bits).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht12.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  obtain ⟨t13,ht13,e13⟩ := call_cad2 (nn 3::xs 3) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) (tape wq) ([]) (tape c0) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hb13 : t13 ≤ 5*M+8 := by
    have hw : (nn 3::xs 3).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t14,ht14,e14⟩ := call_mc1 (decide (wq<0)) (nn 3) (wq.natAbs.bits) (xs 3) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) ([]) (tape c0) ([])
  have ee14 : bitStackRun binaryIntegerCoefficientProgram t14
      (cfg 1026 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (nn 3::xs 3) (tape q) (tape wq) ([]) (tape c0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1215 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) ([]) ([]) (tape c0) (tape c1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode,tape,c1,wq,v] using e14
  have hb14 : t14 ≤ 80*(2*M+1)^2+1 := by
    have hx : (wq.natAbs.bits).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hwqM
    have hy : (xs 3).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl3
    have hsum : (wq.natAbs.bits).length+(xs 3).length+1 ≤ 2*M+1 := by omega
    have hpow : ((wq.natAbs.bits).length+(xs 3).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht14.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  obtain ⟨t15,ht15,e15⟩ := call_ca (nn 2::xs 2) (nn 0::xs 0) (nn 1::xs 1) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) ([]) ([]) (tape c0) (tape c1) ([]) ([]) ([]) ([]) ([]) ([])
  have hb15 : t15 ≤ 5*M+8 := by
    have hw : (nn 2::xs 2).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t16,ht16,e16⟩ := call_cq2 (tape q) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (nn 2::xs 2) ([]) ([]) (tape c0) (tape c1) ([]) ([]) ([]) ([]) ([]) ([])
  have hb16 : t16 ≤ 5*M+8 := by
    have hw : (tape q).length ≤ M+1 := by
      simpa only [tape,List.length_cons,Nat.size_eq_bits_len] using Nat.add_le_add_right hqM 1
    omega
  obtain ⟨t17,ht17,e17⟩ := call_maq (nn 2) (decide (q<0)) (xs 2) (q.natAbs.bits) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (tape q) ([]) (tape c0) (tape c1) ([])
  have ee17 : bitStackRun binaryIntegerCoefficientProgram t17
      (cfg 1233 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) (nn 2::xs 2) (tape q) (tape q) ([]) ([]) (tape c0) (tape c1) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1422 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) (tape aq) ([]) (tape c0) (tape c1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode,tape,aq,v] using e17
  have hb17 : t17 ≤ 80*(2*M+1)^2+1 := by
    have hx : (xs 2).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl2
    have hy : (q.natAbs.bits).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hqM
    have hsum : (xs 2).length+(q.natAbs.bits).length+1 ≤ 2*M+1 := by omega
    have hpow : ((xs 2).length+(q.natAbs.bits).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht17.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  obtain ⟨t18,ht18,e18⟩ := call_cwd2 (nn 5::xs 5) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) (tape aq) ([]) (tape c0) (tape c1) ([]) ([]) ([]) ([]) ([]) ([])
  have hb18 : t18 ≤ 5*M+8 := by
    have hw : (nn 5::xs 5).length ≤ M+1 := by
      simp only [List.length_cons]; omega
    omega
  obtain ⟨t19,ht19,e19⟩ := call_mc2 (decide (aq<0)) (nn 5) (aq.natAbs.bits) (xs 5) (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (tape q) ([]) (tape c0) (tape c1)
  have ee19 : bitStackRun binaryIntegerCoefficientProgram t19
      (cfg 1431 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) (nn 5::xs 5) (tape q) (tape aq) ([]) (tape c0) (tape c1) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1620 (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) ([]) ([]) (tape c0) (tape c1) (tape c2) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [decode,tape,c2,aq,v] using e19
  have hb19 : t19 ≤ 80*(2*M+1)^2+1 := by
    have hx : (aq.natAbs.bits).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using haqM
    have hy : (xs 5).length ≤ M := by
      simpa only [Nat.size_eq_bits_len] using hl5
    have hsum : (aq.natAbs.bits).length+(xs 5).length+1 ≤ 2*M+1 := by omega
    have hpow : ((aq.natAbs.bits).length+(xs 5).length+1)^2 ≤ (2*M+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    exact ht19.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hpow) 1)
  have edrain := drain (nn 0::xs 0) (nn 1::xs 1) (nn 2::xs 2) (nn 3::xs 3) (nn 4::xs 4) (nn 5::xs 5) (nn 6::xs 6) (nn 7::xs 7) ([]) ([]) (tape q) ([]) ([]) (tape c0) (tape c1) (tape c2) ([]) ([]) ([]) ([]) ([]) ([])
  have hqLen : (tape q).length ≤ M+1 := by
    simpa only [tape,List.length_cons,Nat.size_eq_bits_len] using Nat.add_le_add_right hqM 1
  let total := (tape q).length+1+(t19+(t18+(t17+(t16+(t15+(t14+(t13+(t12+(t11+(t10+(t9+(t8+(t7+(t6+(t5+(t4+(t3+(t2+(t1+(t0))))))))))))))))))))
  have hb : total ≤ binaryIntegerCoefficientBudget xs := by
    change total ≤ 8192*(M+1)^2
    dsimp only [total]
    nlinarith only [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15,hb16,hb17,hb18,hb19,hqLen]
  have he := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (e0) (e1)) (ee2)) (e3)) (e4)) (ee5)) (e6)) (ee7)) (e8)) (ee9)) (e10)) (e11)) (ee12)) (e13)) (ee14)) (e15)) (e16)) (ee17)) (e18)) (ee19)) edrain
  have hc : (c0,c1,c2) = coefficientRawValues nn xs := by
    change (c0,c1,c2) = integerCoefficientTuple (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    dsimp only [c0,c1,c2,xaw,xa,wq,aq,q,integerCoefficientTuple]
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  have he' : bitStackRun binaryIntegerCoefficientProgram total (binaryIntegerCoefficientInput nn xs) =
      binaryIntegerCoefficientOutput nn xs (c0,c1,c2) := by
    simpa only [input_cfg,output_cfg] using he
  rw [hc] at he'
  exact ⟨total,hb,he'⟩

private theorem contract : BinaryIntegerCoefficientContract := by
  intro nn xs
  dsimp only
  obtain ⟨t,ht,he⟩ := staged nn xs
  let fuel := binaryIntegerCoefficientBudget xs
  let input := binaryIntegerCoefficientInput nn xs
  let c := coefficientRawValues nn xs
  have hrun : bitStackRun binaryIntegerCoefficientProgram fuel input =
      binaryIntegerCoefficientOutput nn xs c := by
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryIntegerCoefficientProgram _ rfl _
  have hs := fresh_and_space 1622 22 binaryIntegerCoefficientProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input = coefficientMagnitudeWidth xs+8 := by
    simp [input,bitStackStoredBits,binaryIntegerCoefficientInput,coefficientSourceFrame,
      coefficientMagnitudeWidth,Fin.sum_univ_succ,Fin.snoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    omega
  refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]
    intro i; fin_cases i <;> rfl
  · rw [hrun,output_cfg]
    change (binarySignedTapeValue (tape c.1),binarySignedTapeValue (tape c.2.1),
      binarySignedTapeValue (tape c.2.2)) = c
    exact Prod.ext (tape_decode c.1) (Prod.ext (tape_decode c.2.1) (tape_decode c.2.2))
  · rw [hrun]
    change (tape c.1).length = 1+c.1.natAbs.size
    simp only [tape,List.length_cons,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [hrun]
    change (tape c.2.1).length = 1+c.2.1.natAbs.size
    simp only [tape,List.length_cons,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [hrun]
    change (tape c.2.2).length = 1+c.2.2.natAbs.size
    simp only [tape,List.length_cons,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [hrun]
    intro i h8 h13 h14 h15
    fin_cases i <;> simp_all [binaryIntegerCoefficientOutput,coefficientOutputFrame,
      coefficientSourceFrame,Fin.snoc]
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hrun]
    exact run_halt binaryIntegerCoefficientProgram _ rfl _
  · intro j; exact (hs j).1
  · intro j hj
    have hh := (hs j).2
    rw [hinitial] at hh
    exact hh.trans (Nat.add_le_add_left hj _)

private theorem all_int : BinaryIntegerCoefficientAllIntConsumer := by
  intro v
  dsimp only
  have h := contract (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits)
  dsimp only at h
  simpa only [coefficientRawValues,decode] using h.2.2.1

/-- G86: all raw signs/padding, actual source-preserving table, paid physical
copies/products/drain, complete source-based budget and all-Int consumption. -/
theorem binary_stack_integer_coefficient_execution : BinaryIntegerCoefficientPackage :=
  ⟨contract,all_int⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

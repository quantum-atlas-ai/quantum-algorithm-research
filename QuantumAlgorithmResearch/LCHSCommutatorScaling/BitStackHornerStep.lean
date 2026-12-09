import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerStepModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
set_option backward.isDefEq.respectTransparency false
/-! Paid execution of the frozen in-place Horner recurrence step. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def tape (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits
private theorem decode (z : ℤ) : binarySignedValue (decide (z<0)) z.natAbs.bits = z := by
  by_cases hz : z < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_nonneg (le_of_not_gt hz)]
private theorem positive (n : ℕ) : tape (n : ℤ) = false::n.bits := by simp [tape]
private theorem tape_decode (z : ℤ) : binarySignedTapeValue (tape z) = z := by
  exact decode z

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) : Fin 17 → List Bool :=
  fun i => match i.val with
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
  | _ => a16
private def cfg (pc : Fin 953) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) : BitStackConfig 953 18 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) []⟩
private theorem cfg_vector (pc : Fin 953) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    cfg pc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 18 → List Bool => (⟨pc,ts⟩ : BitStackConfig 953 18))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 953) (ports : Fin k ↪ Fin 17)
    (target : Fin 953) (i : Fin s) :
    hornerStepBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (hornerStepPC offset h) (reservedPorts ports) (P i) := by
  unfold hornerStepBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ}
    (P : Fin s → BitStackInstruction s k)
    (R : Fin 953 → BitStackInstruction 953 18)
    (pc : Fin s ↪ Fin 953) (port : Fin k ↪ Fin 17) (target : Fin 953)
    (spec : FragmentSpec P R pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 17 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 953 18)
    (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 953 18) = b) :
    ∃ t ≤ budget+1, bitStackRun R t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 953 k 17 P R pc port
    (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_cj : FragmentSpec binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 0 (by decide)) hornerStepCopyDCount (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨0+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_pos (show 0+i.val < 9 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) hornerStepCopyDCount 9 i

private theorem call_cj (xs : List Bool) (a0 a1 a3 a4 a5 a7 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryHornerStepProgram t
      (cfg 0 (a0) (a1) (xs) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) = cfg 9 (a0) (a1) (xs) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  let f := frame (a0) (a1) (xs) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)
  have hf : framedTapes hornerStepCopyDCount (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (hornerStepCopyDCount i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepCopyDCount (binaryCopyOutput xs).tapes f = frame (a0) (a1) (xs) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    funext j; fin_cases j
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_at hornerStepCopyDCount (binaryCopyOutput xs).tapes f 0
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at hornerStepCopyDCount (binaryCopyOutput xs).tapes f 1
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at hornerStepCopyDCount (binaryCopyOutput xs).tapes f 2
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off hornerStepCopyDCount (binaryCopyOutput xs).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 0 (by decide)) hornerStepCopyDCount (binaryCopyInput xs) f =
      cfg 0 (a0) (a1) (xs) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes hornerStepCopyDCount (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 9 (a0) (a1) (xs) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 0 (by decide)) hornerStepCopyDCount 9 spec_cj
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 0 (a0) (a1) (xs) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) (cfg 9 (a0) (a1) (xs) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) hin hout

private theorem spec_cd : FragmentSpec binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 9 (by decide)) hornerStepCopyD (fun _ => paidJump 18) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨9+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (9+i.val < 9) by omega)]
  rw [dif_pos (show 9+i.val < 18 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 9 (by decide) hornerStepCopyD 18 i

private theorem call_cd (xs : List Bool) (a0 a2 a3 a4 a5 a6 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryHornerStepProgram t
      (cfg 9 (a0) (xs) (a2) (a3) (a4) (a5) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) = cfg 18 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  let f := frame (a0) (xs) (a2) (a3) (a4) (a5) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)
  have hf : framedTapes hornerStepCopyD (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (hornerStepCopyD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepCopyD (binaryCopyOutput xs).tapes f = frame (a0) (xs) (a2) (a3) (a4) (a5) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    funext j; fin_cases j
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_at hornerStepCopyD (binaryCopyOutput xs).tapes f 0
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_at hornerStepCopyD (binaryCopyOutput xs).tapes f 1
    · exact framed_at hornerStepCopyD (binaryCopyOutput xs).tapes f 2
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off hornerStepCopyD (binaryCopyOutput xs).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 9 (by decide)) hornerStepCopyD (binaryCopyInput xs) f =
      cfg 9 (a0) (xs) (a2) (a3) (a4) (a5) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨18,Fin.snoc (framedTapes hornerStepCopyD (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 18 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 9 (by decide)) hornerStepCopyD 18 spec_cd
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 9 (a0) (xs) (a2) (a3) (a4) (a5) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) (cfg 18 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) hin hout

private theorem spec_mdd : FragmentSpec binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 20 (by decide)) hornerStepMulDD (fun _ => paidJump 209) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨20+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (20+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (20+i.val < 18) by omega)]
  rw [if_neg (show ¬ (20+i.val = 18) by omega)]
  rw [if_neg (show ¬ (20+i.val = 19) by omega)]
  rw [dif_pos (show 20+i.val < 209 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 20 (by decide) hornerStepMulDD 209 i

private theorem call_mdd (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a10 a11 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryHornerStepProgram t
      (cfg 20 (a0) (a1) (a2) (a3) (a4) (a5) (nx::xs) (ny::ys) ([]) ([]) (a10) (a11) ([]) ([]) ([]) ([]) ([])) = cfg 209 (a0) (a1) (a2) (a3) (a4) (a5) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (nx::xs) (ny::ys) ([]) ([]) (a10) (a11) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes hornerStepMulDD (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (hornerStepMulDD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_off hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 11 (by decide)
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (hornerStepPC 20 (by decide)) hornerStepMulDD (binarySignedMulInput nx ny xs ys) f =
      cfg 20 (a0) (a1) (a2) (a3) (a4) (a5) (nx::xs) (ny::ys) ([]) ([]) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨209,Fin.snoc (framedTapes hornerStepMulDD (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 209 (a0) (a1) (a2) (a3) (a4) (a5) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 20 (by decide)) hornerStepMulDD 209 spec_mdd
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 20 (a0) (a1) (a2) (a3) (a4) (a5) (nx::xs) (ny::ys) ([]) ([]) (a10) (a11) ([]) ([]) ([]) ([]) ([])) (cfg 209 (a0) (a1) (a2) (a3) (a4) (a5) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a10) (a11) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cq : FragmentSpec binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 209 (by decide)) hornerStepCopyQ (fun _ => paidJump 218) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨209+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (209+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (209+i.val < 18) by omega)]
  rw [if_neg (show ¬ (209+i.val = 18) by omega)]
  rw [if_neg (show ¬ (209+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (209+i.val < 209) by omega)]
  rw [dif_pos (show 209+i.val < 218 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 209 (by decide) hornerStepCopyQ 218 i

private theorem call_cq (xs : List Bool) (a0 a1 a2 a3 a4 a6 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryHornerStepProgram t
      (cfg 209 (a0) (a1) (a2) (a3) (a4) (xs) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) = cfg 218 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)
  have hf : framedTapes hornerStepCopyQ (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (hornerStepCopyQ i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepCopyQ (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    funext j; fin_cases j
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_at hornerStepCopyQ (binaryCopyOutput xs).tapes f 0
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_at hornerStepCopyQ (binaryCopyOutput xs).tapes f 1
    · exact framed_at hornerStepCopyQ (binaryCopyOutput xs).tapes f 2
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off hornerStepCopyQ (binaryCopyOutput xs).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 209 (by decide)) hornerStepCopyQ (binaryCopyInput xs) f =
      cfg 209 (a0) (a1) (a2) (a3) (a4) (xs) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨218,Fin.snoc (framedTapes hornerStepCopyQ (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 218 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 209 (by decide)) hornerStepCopyQ 218 spec_cq
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 209 (a0) (a1) (a2) (a3) (a4) (xs) (a6) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) (cfg 218 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (xs) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) hin hout

private theorem spec_mq : FragmentSpec binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 219 (by decide)) hornerStepMulQ (fun _ => paidJump 408) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨219+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (219+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (219+i.val < 18) by omega)]
  rw [if_neg (show ¬ (219+i.val = 18) by omega)]
  rw [if_neg (show ¬ (219+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (219+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (219+i.val < 218) by omega)]
  rw [if_neg (show ¬ (219+i.val = 218) by omega)]
  rw [dif_pos (show 219+i.val < 408 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 219 (by decide) hornerStepMulQ 408 i

private theorem call_mq (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a11 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryHornerStepProgram t
      (cfg 219 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (ny::ys) ([]) (nx::xs) ([]) (a11) ([]) ([]) ([]) ([]) ([])) = cfg 408 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (ny::ys) ([]) (nx::xs) ([]) (a11) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes hornerStepMulQ (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (hornerStepMulQ i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 11 (by decide)
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (hornerStepPC 219 (by decide)) hornerStepMulQ (binarySignedMulInput nx ny xs ys) f =
      cfg 219 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (ny::ys) ([]) (nx::xs) ([]) (a11) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨408,Fin.snoc (framedTapes hornerStepMulQ (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 408 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 219 (by decide)) hornerStepMulQ 408 spec_mq
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 219 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (ny::ys) ([]) (nx::xs) ([]) (a11) ([]) ([]) ([]) ([]) ([])) (cfg 408 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) ([]) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a11) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cn1 : FragmentSpec binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 408 (by decide)) hornerStepCopyN (fun _ => paidJump 417) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨408+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (408+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (408+i.val < 18) by omega)]
  rw [if_neg (show ¬ (408+i.val = 18) by omega)]
  rw [if_neg (show ¬ (408+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (408+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (408+i.val < 218) by omega)]
  rw [if_neg (show ¬ (408+i.val = 218) by omega)]
  rw [dif_neg (show ¬ (408+i.val < 408) by omega)]
  rw [dif_pos (show 408+i.val < 417 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 408 (by decide) hornerStepCopyN 417 i

private theorem call_cn1 (xs : List Bool) (a1 a2 a3 a4 a5 a7 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryHornerStepProgram t
      (cfg 408 (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) = cfg 417 (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  let f := frame (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)
  have hf : framedTapes hornerStepCopyN (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (hornerStepCopyN i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepCopyN (binaryCopyOutput xs).tapes f = frame (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    funext j; fin_cases j
    · exact framed_at hornerStepCopyN (binaryCopyOutput xs).tapes f 0
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at hornerStepCopyN (binaryCopyOutput xs).tapes f 1
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at hornerStepCopyN (binaryCopyOutput xs).tapes f 2
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 408 (by decide)) hornerStepCopyN (binaryCopyInput xs) f =
      cfg 408 (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨417,Fin.snoc (framedTapes hornerStepCopyN (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 417 (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 408 (by decide)) hornerStepCopyN 417 spec_cn1
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 408 (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) (cfg 417 (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) hin hout

private theorem spec_mb : FragmentSpec binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 417 (by decide)) hornerStepMulB (fun _ => paidJump 606) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨417+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (417+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (417+i.val < 18) by omega)]
  rw [if_neg (show ¬ (417+i.val = 18) by omega)]
  rw [if_neg (show ¬ (417+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (417+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (417+i.val < 218) by omega)]
  rw [if_neg (show ¬ (417+i.val = 218) by omega)]
  rw [dif_neg (show ¬ (417+i.val < 408) by omega)]
  rw [dif_neg (show ¬ (417+i.val < 417) by omega)]
  rw [dif_pos (show 417+i.val < 606 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 417 (by decide) hornerStepMulB 606 i

private theorem call_mb (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a3 a5 a7 a9 a10 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryHornerStepProgram t
      (cfg 417 (a0) (a1) (a2) (a3) (ny::ys) (a5) (nx::xs) (a7) ([]) (a9) (a10) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 606 (a0) (a1) (a2) (a3) ([]) (a5) ([]) (a7) ([]) (a9) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (a3) (ny::ys) (a5) (nx::xs) (a7) ([]) (a9) (a10) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes hornerStepMulB (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (hornerStepMulB i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (a3) ([]) (a5) ([]) (a7) ([]) (a9) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3 (by decide)
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 9 (by decide)
    · exact framed_off hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (hornerStepPC 417 (by decide)) hornerStepMulB (binarySignedMulInput nx ny xs ys) f =
      cfg 417 (a0) (a1) (a2) (a3) (ny::ys) (a5) (nx::xs) (a7) ([]) (a9) (a10) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨606,Fin.snoc (framedTapes hornerStepMulB (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 606 (a0) (a1) (a2) (a3) ([]) (a5) ([]) (a7) ([]) (a9) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 417 (by decide)) hornerStepMulB 606 spec_mb
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 417 (a0) (a1) (a2) (a3) (ny::ys) (a5) (nx::xs) (a7) ([]) (a9) (a10) ([]) ([]) ([]) ([]) ([]) ([])) (cfg 606 (a0) (a1) (a2) (a3) ([]) (a5) ([]) (a7) ([]) (a9) (a10) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cn2 : FragmentSpec binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 606 (by decide)) hornerStepCopyN (fun _ => paidJump 615) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨606+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (606+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (606+i.val < 18) by omega)]
  rw [if_neg (show ¬ (606+i.val = 18) by omega)]
  rw [if_neg (show ¬ (606+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (606+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (606+i.val < 218) by omega)]
  rw [if_neg (show ¬ (606+i.val = 218) by omega)]
  rw [dif_neg (show ¬ (606+i.val < 408) by omega)]
  rw [dif_neg (show ¬ (606+i.val < 417) by omega)]
  rw [dif_neg (show ¬ (606+i.val < 606) by omega)]
  rw [dif_pos (show 606+i.val < 615 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 606 (by decide) hornerStepCopyN 615 i

private theorem call_cn2 (xs : List Bool) (a1 a2 a3 a4 a5 a7 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryHornerStepProgram t
      (cfg 606 (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) = cfg 615 (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  let f := frame (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)
  have hf : framedTapes hornerStepCopyN (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (hornerStepCopyN i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepCopyN (binaryCopyOutput xs).tapes f = frame (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    funext j; fin_cases j
    · exact framed_at hornerStepCopyN (binaryCopyOutput xs).tapes f 0
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at hornerStepCopyN (binaryCopyOutput xs).tapes f 1
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at hornerStepCopyN (binaryCopyOutput xs).tapes f 2
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off hornerStepCopyN (binaryCopyOutput xs).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 606 (by decide)) hornerStepCopyN (binaryCopyInput xs) f =
      cfg 606 (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨615,Fin.snoc (framedTapes hornerStepCopyN (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 615 (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 606 (by decide)) hornerStepCopyN 615 spec_cn2
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 606 (xs) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) (cfg 615 (xs) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) hin hout

private theorem spec_ma : FragmentSpec binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 615 (by decide)) hornerStepMulA (fun _ => paidJump 804) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨615+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (615+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (615+i.val < 18) by omega)]
  rw [if_neg (show ¬ (615+i.val = 18) by omega)]
  rw [if_neg (show ¬ (615+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (615+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (615+i.val < 218) by omega)]
  rw [if_neg (show ¬ (615+i.val = 218) by omega)]
  rw [dif_neg (show ¬ (615+i.val < 408) by omega)]
  rw [dif_neg (show ¬ (615+i.val < 417) by omega)]
  rw [dif_neg (show ¬ (615+i.val < 606) by omega)]
  rw [dif_neg (show ¬ (615+i.val < 615) by omega)]
  rw [dif_pos (show 615+i.val < 804 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedMulProgram 615 (by decide) hornerStepMulA 804 i

private theorem call_ma (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a5 a7 a9 a10 a11 : List Bool) :
    ∃ t ≤ (binarySignedMulBudget xs ys)+1, bitStackRun binaryHornerStepProgram t
      (cfg 615 (a0) (a1) (a2) (ny::ys) ([]) (a5) (nx::xs) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([])) = cfg 804 (a0) (a1) (a2) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a5) ([]) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by
  let f := frame (a0) (a1) (a2) (ny::ys) ([]) (a5) (nx::xs) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes hornerStepMulA (binarySignedMulInput nx ny xs ys).tapes f = f := by
    have hv : (binarySignedMulInput nx ny xs ys).tapes = fun i => f (hornerStepMulA i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a5) ([]) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 1
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 3
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 0
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 2
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 9 (by decide)
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 10 (by decide)
    · exact framed_off hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 11 (by decide)
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 4
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 5
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 6
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 7
    · exact framed_at hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f 8
  have hin : embedFragment (hornerStepPC 615 (by decide)) hornerStepMulA (binarySignedMulInput nx ny xs ys) f =
      cfg 615 (a0) (a1) (a2) (ny::ys) ([]) (a5) (nx::xs) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨804,Fin.snoc (framedTapes hornerStepMulA (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 804 (a0) (a1) (a2) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a5) ([]) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([]) := by rw [ho]; rfl
  exact @paid_call 189 9 binarySignedMulProgram binaryHornerStepProgram
    (hornerStepPC 615 (by decide)) hornerStepMulA 804 spec_ma
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (binarySignedValue nx xs * binarySignedValue ny ys)) f (binarySignedMulBudget xs ys) (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1 rfl
    (cfg 615 (a0) (a1) (a2) (ny::ys) ([]) (a5) (nx::xs) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([])) (cfg 804 (a0) (a1) (a2) ([]) (tape (binarySignedValue nx xs * binarySignedValue ny ys)) (a5) ([]) (a7) ([]) (a9) (a10) (a11) ([]) ([]) ([]) ([]) ([])) hin hout

private theorem spec_cp : FragmentSpec binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 804 (by decide)) hornerStepCopyProduct (fun _ => paidJump 814) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨804+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (804+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 18) by omega)]
  rw [if_neg (show ¬ (804+i.val = 18) by omega)]
  rw [if_neg (show ¬ (804+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 218) by omega)]
  rw [if_neg (show ¬ (804+i.val = 218) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 408) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 417) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 606) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 615) by omega)]
  rw [dif_neg (show ¬ (804+i.val < 804) by omega)]
  rw [dif_pos (show 804+i.val < 813 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 804 (by decide) hornerStepCopyProduct 814 i

private theorem call_cp (xs : List Bool) (a0 a1 a2 a3 a4 a5 a7 a9 a11 a12 a13 a14 a15 a16 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryHornerStepProgram t
      (cfg 804 (a0) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16)) = cfg 814 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16)
  have hf : framedTapes hornerStepCopyProduct (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (hornerStepCopyProduct i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepCopyProduct (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16) := by
    funext j; fin_cases j
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at hornerStepCopyProduct (binaryCopyOutput xs).tapes f 1
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at hornerStepCopyProduct (binaryCopyOutput xs).tapes f 2
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at hornerStepCopyProduct (binaryCopyOutput xs).tapes f 0
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off hornerStepCopyProduct (binaryCopyOutput xs).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 804 (by decide)) hornerStepCopyProduct (binaryCopyInput xs) f =
      cfg 804 (a0) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨814,Fin.snoc (framedTapes hornerStepCopyProduct (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 814 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16) := by rw [ho]; rfl
  exact @paid_call 9 3 binaryCopyProgram binaryHornerStepProgram
    (hornerStepPC 804 (by decide)) hornerStepCopyProduct 814 spec_cp
    (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) (binary_stack_copy_execution xs).1 rfl
    (cfg 804 (a0) (a1) (a2) (a3) (a4) (a5) ([]) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16)) (cfg 814 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) ([]) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16)) hin hout

private theorem spec_sub : FragmentSpec binarySignedArithmeticProgram binaryHornerStepProgram
    (hornerStepPC 813 (by decide)) hornerStepSub (fun _ => paidJump 919) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨813+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (813+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 18) by omega)]
  rw [if_neg (show ¬ (813+i.val = 18) by omega)]
  rw [if_neg (show ¬ (813+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 218) by omega)]
  rw [if_neg (show ¬ (813+i.val = 218) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 408) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 417) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 606) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 615) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 804) by omega)]
  rw [dif_neg (show ¬ (813+i.val < 813) by omega)]
  rw [dif_pos (show 813+i.val < 919 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedArithmeticProgram 813 (by decide) hornerStepSub 919 i

private theorem call_sub (nx ny : Bool) (xs ys : List Bool) (a0 a1 a2 a4 a5 a6 a7 a9 a16 : List Bool) :
    ∃ t ≤ (binarySignedArithmeticBudget xs ys)+1, bitStackRun binaryHornerStepProgram t
      (cfg 814 (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) ([]) (a9) (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) (a16)) = cfg 919 (a0) (a1) (a2) (tape (binarySignedValue nx xs - binarySignedValue ny ys)) (a4) (a5) (a6) (a7) ([]) (a9) ([]) ([]) ([]) ([]) ([]) ([]) (a16) := by
  let f := frame (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) ([]) (a9) (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) (a16)
  have hf : framedTapes hornerStepSub (binarySignedArithmeticInput true nx ny xs ys).tapes f = f := by
    have hv : (binarySignedArithmeticInput true nx ny xs ys).tapes = fun i => f (hornerStepSub i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f = frame (a0) (a1) (a2) (tape (binarySignedValue nx xs - binarySignedValue ny ys)) (a4) (a5) (a6) (a7) ([]) (a9) ([]) ([]) ([]) ([]) ([]) ([]) (a16) := by
    funext j; fin_cases j
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 0 (by decide)
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 1 (by decide)
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 2 (by decide)
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 5
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 4 (by decide)
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 5 (by decide)
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 6 (by decide)
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 7 (by decide)
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 2
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 9 (by decide)
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 0
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 1
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 3
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 4
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 6
    · exact framed_at hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 7
    · exact framed_off hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 813 (by decide)) hornerStepSub (binarySignedArithmeticInput true nx ny xs ys) f =
      cfg 814 (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) ([]) (a9) (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨919,Fin.snoc (framedTapes hornerStepSub (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 919 (a0) (a1) (a2) (tape (binarySignedValue nx xs - binarySignedValue ny ys)) (a4) (a5) (a6) (a7) ([]) (a9) ([]) ([]) ([]) ([]) ([]) ([]) (a16) := by rw [ho]; rfl
  exact @paid_call 106 8 binarySignedArithmeticProgram binaryHornerStepProgram
    (hornerStepPC 813 (by decide)) hornerStepSub 919 spec_sub
    (binarySignedArithmeticInput true nx ny xs ys) (binarySignedArithmeticOutput (binarySignedValue nx xs - binarySignedValue ny ys)) f (binarySignedArithmeticBudget xs ys) (binary_stack_signed_arithmetic_execution true nx ny xs ys).1 rfl
    (cfg 814 (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) ([]) (a9) (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) (a16)) (cfg 919 (a0) (a1) (a2) (tape (binarySignedValue nx xs - binarySignedValue ny ys)) (a4) (a5) (a6) (a7) ([]) (a9) ([]) ([]) ([]) ([]) ([]) ([]) (a16)) hin hout

private theorem spec_dec : FragmentSpec binaryStackSubProgram binaryHornerStepProgram
    (hornerStepPC 928 (by decide)) hornerStepDecrement (fun _ => paidJump 946) := by
  intro i
  have hi := i.isLt
  change binaryHornerStepProgram ⟨928+i.val,_⟩ = _
  unfold binaryHornerStepProgram
  rw [dif_neg (show ¬ (928+i.val < 9) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 18) by omega)]
  rw [if_neg (show ¬ (928+i.val = 18) by omega)]
  rw [if_neg (show ¬ (928+i.val = 19) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 209) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 218) by omega)]
  rw [if_neg (show ¬ (928+i.val = 218) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 408) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 417) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 606) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 615) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 804) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 813) by omega)]
  rw [dif_neg (show ¬ (928+i.val < 919) by omega)]
  rw [if_neg (show ¬ (928+i.val = 919) by omega)]
  rw [if_neg (show ¬ (928+i.val = 920) by omega)]
  rw [if_neg (show ¬ (928+i.val = 921) by omega)]
  rw [if_neg (show ¬ (928+i.val = 922) by omega)]
  rw [if_neg (show ¬ (928+i.val = 923) by omega)]
  rw [if_neg (show ¬ (928+i.val = 924) by omega)]
  rw [if_neg (show ¬ (928+i.val = 925) by omega)]
  rw [if_neg (show ¬ (928+i.val = 926) by omega)]
  rw [if_neg (show ¬ (928+i.val = 927) by omega)]
  rw [dif_pos (show 928+i.val < 946 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackSubProgram 928 (by decide) hornerStepDecrement 946 i

private theorem call_dec (xs ys : List Bool) (a0 a1 a3 a4 a5 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+3)+1, bitStackRun binaryHornerStepProgram t
      (cfg 928 (a0) (a1) (xs) (a3) (a4) (a5) (ys) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) = cfg 946 (a0) (a1) ([]) (a3) (a4) (a5) ([]) ((binaryLSBValue xs-binaryLSBValue ys).bits) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  let f := frame (a0) (a1) (xs) (a3) (a4) (a5) (ys) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)
  have hf : framedTapes hornerStepDecrement (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (hornerStepDecrement i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f = frame (a0) (a1) ([]) (a3) (a4) (a5) ([]) ((binaryLSBValue xs-binaryLSBValue ys).bits) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    funext j; fin_cases j
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_at hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 0
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_at hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 1
    · exact framed_at hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 3
    · exact framed_at hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 2
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 10 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 11 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 12 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 16 (by decide)
  have hin : embedFragment (hornerStepPC 928 (by decide)) hornerStepDecrement (binaryStackArithmeticInput xs ys) f =
      cfg 928 (a0) (a1) (xs) (a3) (a4) (a5) (ys) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨946,Fin.snoc (framedTapes hornerStepDecrement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 953 18) =
      cfg 946 (a0) (a1) ([]) (a3) (a4) (a5) ([]) ((binaryLSBValue xs-binaryLSBValue ys).bits) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by rw [ho]; rfl
  exact @paid_call 18 4 binaryStackSubProgram binaryHornerStepProgram
    (hornerStepPC 928 (by decide)) hornerStepDecrement 946 spec_dec
    (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)) f (5*max xs.length ys.length+3) (binary_stack_arithmetic_execution.2 xs ys).1 rfl
    (cfg 928 (a0) (a1) (xs) (a3) (a4) (a5) (ys) ([]) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) (cfg 946 (a0) (a1) ([]) (a3) (a4) (a5) ([]) ((binaryLSBValue xs-binaryLSBValue ys).bits) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) hin hout

@[simp] private theorem get2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 2 = a2 := rfl

@[simp] private theorem get5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 5 = a5 := rfl

@[simp] private theorem get6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 6 = a6 := rfl

@[simp] private theorem get7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 7 = a7 := rfl

private theorem update2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 v : List Bool) :
    Function.update (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 2 v =
      Fin.snoc (frame (a0) (a1) (v) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) [] := by
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem update5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 v : List Bool) :
    Function.update (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 5 v =
      Fin.snoc (frame (a0) (a1) (a2) (a3) (a4) (v) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) [] := by
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem update6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 v : List Bool) :
    Function.update (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 6 v =
      Fin.snoc (frame (a0) (a1) (a2) (a3) (a4) (a5) (v) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) [] := by
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem update7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 v : List Bool) :
    Function.update (Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) [] : Fin 18 → List Bool) 7 v =
      Fin.snoc (frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (v) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) [] := by
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem chain {m n : ℕ} {x y z : BitStackConfig 953 18}
    (h : bitStackRun binaryHornerStepProgram m x = y)
    (h' : bitStackRun binaryHornerStepProgram n y = z) :
    bitStackRun binaryHornerStepProgram (n+m) x = z := by rw [run_add,h,h']

private theorem drain (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    bitStackRun binaryHornerStepProgram (a5.length+1) (cfg 919 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) =
      cfg 920 (a0) (a1) (a2) (a3) (a4) ([]) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  induction a5 with
  | nil => simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg]
  | cons bit a5 ih =>
    have hs : bitStackRun binaryHornerStepProgram 1 (cfg 919 (a0) (a1) (a2) (a3) (a4) (bit::a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) =
        cfg 919 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 := by
      cases bit <;> simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg,update5]
    rw [show (bit::a5).length+1 = (a5.length+1)+1 by simp,run_add,hs,ih]

private theorem rq1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    bitStackRun binaryHornerStepProgram (2*a6.length+1) (cfg 921 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) =
      cfg 924 (a0) (a1) (a2) (a3) (a4) (a5) ([]) (a6.reverse++a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  induction a6 generalizing a7 with
  | nil => simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg]
  | cons bit a6 ih =>
    have hs : bitStackRun binaryHornerStepProgram 2 (cfg 921 (a0) (a1) (a2) (a3) (a4) (a5) (bit::a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) =
        cfg 921 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (bit::a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binaryHornerStepProgram,cfg,update6,update7]
    rw [show 2*(bit::a6).length+1 = (2*a6.length+1)+2 by simp; omega,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem rq2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    bitStackRun binaryHornerStepProgram (2*a7.length+1) (cfg 924 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) =
      cfg 927 (a0) (a1) (a2) (a3) (a4) (a7.reverse++a5) (a6) ([]) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  induction a7 generalizing a5 with
  | nil => simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg]
  | cons bit a7 ih =>
    have hs : bitStackRun binaryHornerStepProgram 2 (cfg 924 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (bit::a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) =
        cfg 924 (a0) (a1) (a2) (a3) (a4) (bit::a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binaryHornerStepProgram,cfg,update7,update5]
    rw [show 2*(bit::a7).length+1 = (2*a7.length+1)+2 by simp; omega,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem rj1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    bitStackRun binaryHornerStepProgram (2*a7.length+1) (cfg 946 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) =
      cfg 949 (a0) (a1) (a2) (a3) (a4) (a5) (a7.reverse++a6) ([]) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  induction a7 generalizing a6 with
  | nil => simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg]
  | cons bit a7 ih =>
    have hs : bitStackRun binaryHornerStepProgram 2 (cfg 946 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (bit::a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) =
        cfg 946 (a0) (a1) (a2) (a3) (a4) (a5) (bit::a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binaryHornerStepProgram,cfg,update7,update6]
    rw [show 2*(bit::a7).length+1 = (2*a7.length+1)+2 by simp; omega,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem rj2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : List Bool) :
    bitStackRun binaryHornerStepProgram (2*a6.length+1) (cfg 949 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) =
      cfg 952 (a0) (a1) (a6.reverse++a2) (a3) (a4) (a5) ([]) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
  induction a6 generalizing a2 with
  | nil => simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg]
  | cons bit a6 ih =>
    have hs : bitStackRun binaryHornerStepProgram 2 (cfg 949 (a0) (a1) (a2) (a3) (a4) (a5) (bit::a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16)) =
        cfg 949 (a0) (a1) (bit::a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binaryHornerStepProgram,cfg,update6,update2]
    rw [show 2*(bit::a6).length+1 = (2*a6.length+1)+2 by simp; omega,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 953) (ports : Fin k ↪ Fin 17)
    (target : Fin 953) (pc : Fin s) (i : Fin 18) (b : Bool) (next : Fin 953)
    (hi : hornerStepBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 17 := by
  cases hp : P pc with
  | halt => simp [hornerStepBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [hornerStepBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hornerStepBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryHornerStepProgram := by
  intro pc i b next hi
  unfold binaryHornerStepProgram at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val < 18
    · rw [dif_pos h1] at hi
      exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · rw [dif_neg h1] at hi
      by_cases h2 : pc.val = 18
      · rw [if_pos h2] at hi
        cases hi
        intro h
        have hv := congrArg Fin.val h
        norm_num at hv
      · rw [if_neg h2] at hi
        by_cases h3 : pc.val = 19
        · rw [if_pos h3] at hi
          cases hi
          intro h
          have hv := congrArg Fin.val h
          norm_num at hv
        · rw [if_neg h3] at hi
          by_cases h4 : pc.val < 209
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val < 218
            · rw [dif_pos h5] at hi
              exact block_no_push _ _ _ _ _ _ _ _ _ hi
            · rw [dif_neg h5] at hi
              by_cases h6 : pc.val = 218
              · rw [if_pos h6] at hi
                cases hi
                intro h
                have hv := congrArg Fin.val h
                norm_num at hv
              · rw [if_neg h6] at hi
                by_cases h7 : pc.val < 408
                · rw [dif_pos h7] at hi
                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                · rw [dif_neg h7] at hi
                  by_cases h8 : pc.val < 417
                  · rw [dif_pos h8] at hi
                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                  · rw [dif_neg h8] at hi
                    by_cases h9 : pc.val < 606
                    · rw [dif_pos h9] at hi
                      exact block_no_push _ _ _ _ _ _ _ _ _ hi
                    · rw [dif_neg h9] at hi
                      by_cases h10 : pc.val < 615
                      · rw [dif_pos h10] at hi
                        exact block_no_push _ _ _ _ _ _ _ _ _ hi
                      · rw [dif_neg h10] at hi
                        by_cases h11 : pc.val < 804
                        · rw [dif_pos h11] at hi
                          exact block_no_push _ _ _ _ _ _ _ _ _ hi
                        · rw [dif_neg h11] at hi
                          by_cases h12 : pc.val < 813
                          · rw [dif_pos h12] at hi
                            exact block_no_push _ _ _ _ _ _ _ _ _ hi
                          · rw [dif_neg h12] at hi
                            by_cases h13 : pc.val < 919
                            · rw [dif_pos h13] at hi
                              exact block_no_push _ _ _ _ _ _ _ _ _ hi
                            · rw [dif_neg h13] at hi
                              by_cases h14 : pc.val = 919
                              · rw [if_pos h14] at hi
                                cases hi
                              · rw [if_neg h14] at hi
                                by_cases h15 : pc.val = 920
                                · rw [if_pos h15] at hi
                                  cases hi
                                · rw [if_neg h15] at hi
                                  by_cases h16 : pc.val = 921
                                  · rw [if_pos h16] at hi
                                    cases hi
                                  · rw [if_neg h16] at hi
                                    by_cases h17 : pc.val = 922
                                    · rw [if_pos h17] at hi
                                      cases hi
                                      intro h
                                      have hv := congrArg Fin.val h
                                      norm_num at hv
                                    · rw [if_neg h17] at hi
                                      by_cases h18 : pc.val = 923
                                      · rw [if_pos h18] at hi
                                        cases hi
                                        intro h
                                        have hv := congrArg Fin.val h
                                        norm_num at hv
                                      · rw [if_neg h18] at hi
                                        by_cases h19 : pc.val = 924
                                        · rw [if_pos h19] at hi
                                          cases hi
                                        · rw [if_neg h19] at hi
                                          by_cases h20 : pc.val = 925
                                          · rw [if_pos h20] at hi
                                            cases hi
                                            intro h
                                            have hv := congrArg Fin.val h
                                            norm_num at hv
                                          · rw [if_neg h20] at hi
                                            by_cases h21 : pc.val = 926
                                            · rw [if_pos h21] at hi
                                              cases hi
                                              intro h
                                              have hv := congrArg Fin.val h
                                              norm_num at hv
                                            · rw [if_neg h21] at hi
                                              by_cases h22 : pc.val = 927
                                              · rw [if_pos h22] at hi
                                                cases hi
                                                intro h
                                                have hv := congrArg Fin.val h
                                                norm_num at hv
                                              · rw [if_neg h22] at hi
                                                by_cases h23 : pc.val < 946
                                                · rw [dif_pos h23] at hi
                                                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                                · rw [dif_neg h23] at hi
                                                  by_cases h24 : pc.val = 946
                                                  · rw [if_pos h24] at hi
                                                    cases hi
                                                  · rw [if_neg h24] at hi
                                                    by_cases h25 : pc.val = 947
                                                    · rw [if_pos h25] at hi
                                                      cases hi
                                                      intro h
                                                      have hv := congrArg Fin.val h
                                                      norm_num at hv
                                                    · rw [if_neg h25] at hi
                                                      by_cases h26 : pc.val = 948
                                                      · rw [if_pos h26] at hi
                                                        cases hi
                                                        intro h
                                                        have hv := congrArg Fin.val h
                                                        norm_num at hv
                                                      · rw [if_neg h26] at hi
                                                        by_cases h27 : pc.val = 949
                                                        · rw [if_pos h27] at hi
                                                          cases hi
                                                        · rw [if_neg h27] at hi
                                                          by_cases h28 : pc.val = 950
                                                          · rw [if_pos h28] at hi
                                                            cases hi
                                                            intro h
                                                            have hv := congrArg Fin.val h
                                                            norm_num at hv
                                                          · rw [if_neg h28] at hi
                                                            by_cases h29 : pc.val = 951
                                                            · rw [if_pos h29] at hi
                                                              cases hi
                                                              intro h
                                                              have hv := congrArg Fin.val h
                                                              norm_num at hv
                                                            · rw [if_neg h29] at hi
                                                              cases hi

private theorem unsigned_product_width (xs ys : List Bool) :
    (binaryLSBValue xs*binaryLSBValue ys).size ≤ xs.length+ys.length := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (binary_lsb_value_lt_pow_length xs)
    (binary_lsb_value_lt_pow_length ys)

private theorem staged (nn na nb : Bool) (ns ds js as bs qs : List Bool) :
    let n := binarySignedValue nn ns
    let a := binarySignedValue na as
    let b := binarySignedValue nb bs
    let j := binaryLSBValue js
    let q := j*binaryLSBValue ds*binaryLSBValue qs
    ∃ t ≤ binaryHornerStepBudget ns ds js as bs qs,
      bitStackRun binaryHornerStepProgram t (binaryHornerStepInput nn na nb ns ds js as bs qs) =
        binaryHornerStepOutput nn ns ds (j-1) ((q : ℤ)-n*b) (n*a) q := by
  dsimp only
  let n := binarySignedValue nn ns
  let a := binarySignedValue na as
  let b := binarySignedValue nb bs
  let j := binaryLSBValue js
  let jd := j*binaryLSBValue ds
  let q := jd*binaryLSBValue qs
  let s := ns.length+ds.length+js.length+as.length+bs.length+qs.length
  have hjd : jd.bits.length ≤ js.length+ds.length := by
    simpa only [← Nat.size_eq_bits_len] using unsigned_product_width js ds
  have hq : q.bits.length ≤ js.length+ds.length+qs.length := by
    have h := unsigned_product_width jd.bits qs
    rw [binary_lsb_value_bits] at h
    have h' : (jd*binaryLSBValue qs).size ≤ js.length+ds.length+qs.length := h.trans (by omega)
    simpa only [← Nat.size_eq_bits_len] using h'
  have hnb : (n*b).natAbs.bits.length ≤ ns.length+bs.length := by
    simpa only [← Nat.size_eq_bits_len] using binary_signed_product_width nn nb ns bs
  have hna : (n*a).natAbs.bits.length ≤ ns.length+as.length := by
    simpa only [← Nat.size_eq_bits_len] using binary_signed_product_width nn na ns as
  have hj : (j-1).bits.length ≤ js.length := by
    have h := Nat.size_le_size (Nat.sub_le j 1)
    have hv : (binaryLSBValue js).size ≤ js.length := Nat.size_le.mpr (binary_lsb_value_lt_pow_length js)
    simpa only [← Nat.size_eq_bits_len] using h.trans hv
  obtain ⟨t0,h0,e0⟩ := call_cj (js) (nn::ns) (ds) (na::as) (nb::bs) (qs) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  change bitStackRun binaryHornerStepProgram t0 (cfg 0 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 9 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (js) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) at e0
  obtain ⟨t1,h1,e1⟩ := call_cd (ds) (nn::ns) (js) (na::as) (nb::bs) (qs) (js) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  change bitStackRun binaryHornerStepProgram t1 (cfg 9 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (js) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 18 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (js) (ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) at e1
  have signs : bitStackRun binaryHornerStepProgram 2 (cfg 18 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (js) (ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 20 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (false::js) (false::ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryHornerStepProgram,cfg,
      update6,update7]
  obtain ⟨t2,h2,e2⟩ := call_mdd (false) (false) (js) (ds) (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([])
  simp only [binarySignedValue,Bool.false_eq_true,if_false,← Nat.cast_mul,positive] at e2
  change bitStackRun binaryHornerStepProgram t2 (cfg 20 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (false::js) (false::ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 209 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([]) ([]) (false::jd.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) at e2
  obtain ⟨t3,h3,e3⟩ := call_cq (qs) (nn::ns) (ds) (js) (na::as) (nb::bs) ([]) (false::jd.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  change bitStackRun binaryHornerStepProgram t3 (cfg 209 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([]) ([]) (false::jd.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 218 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) (qs) ([]) (false::jd.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) at e3
  have signq : bitStackRun binaryHornerStepProgram 1 (cfg 218 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) (qs) ([]) (false::jd.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 219 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) (false::qs) ([]) (false::jd.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg,
      update7]
  obtain ⟨t4,h4,e4⟩ := call_mq (false) (false) (jd.bits) (qs) (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([])
  simp only [binarySignedValue,Bool.false_eq_true,if_false,binary_lsb_value_bits,← Nat.cast_mul,positive] at e4
  change bitStackRun binaryHornerStepProgram t4 (cfg 219 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) (false::qs) ([]) (false::jd.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 408 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([]) ([]) ([]) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([]) at e4
  obtain ⟨t5,h5,e5⟩ := call_cn1 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([]) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([])
  change bitStackRun binaryHornerStepProgram t5 (cfg 408 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) ([]) ([]) ([]) ([]) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 417 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (nn::ns) ([]) ([]) ([]) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([]) at e5
  obtain ⟨t6,h6,e6⟩ := call_mb (nn) (nb) (ns) (bs) (nn::ns) (ds) (js) (na::as) (qs) ([]) ([]) (false::q.bits)
  change bitStackRun binaryHornerStepProgram t6 (cfg 417 (nn::ns) (ds) (js) (na::as) (nb::bs) (qs) (nn::ns) ([]) ([]) ([]) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 606 (nn::ns) (ds) (js) (na::as) ([]) (qs) ([]) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([]) at e6
  obtain ⟨t7,h7,e7⟩ := call_cn2 (nn::ns) (ds) (js) (na::as) ([]) (qs) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([])
  change bitStackRun binaryHornerStepProgram t7 (cfg 606 (nn::ns) (ds) (js) (na::as) ([]) (qs) ([]) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([])) =
    cfg 615 (nn::ns) (ds) (js) (na::as) ([]) (qs) (nn::ns) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([]) at e7
  obtain ⟨t8,h8,e8⟩ := call_ma (nn) (na) (ns) (as) (nn::ns) (ds) (js) (qs) ([]) ([]) (false::q.bits) (tape (n*b))
  change bitStackRun binaryHornerStepProgram t8 (cfg 615 (nn::ns) (ds) (js) (na::as) ([]) (qs) (nn::ns) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([])) =
    cfg 804 (nn::ns) (ds) (js) ([]) (tape (n*a)) (qs) ([]) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([]) at e8
  obtain ⟨t9,h9,e9⟩ := call_cp (false::q.bits) (nn::ns) (ds) (js) ([]) (tape (n*a)) (qs) ([]) ([]) (tape (n*b)) ([]) ([]) ([]) ([]) ([])
  change bitStackRun binaryHornerStepProgram t9 (cfg 804 (nn::ns) (ds) (js) ([]) (tape (n*a)) (qs) ([]) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([])) =
    cfg 814 (nn::ns) (ds) (js) ([]) (tape (n*a)) (qs) (false::q.bits) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([]) at e9
  obtain ⟨t10,h10,e10⟩ := call_sub (false) (decide (n*b<0)) (q.bits) ((n*b).natAbs.bits) (nn::ns) (ds) (js) (tape (n*a)) (qs) (false::q.bits) ([]) ([]) ([])
  rw [decode (n*b)] at e10
  simp only [binarySignedValue,Bool.false_eq_true,if_false,binary_lsb_value_bits] at e10
  change bitStackRun binaryHornerStepProgram t10 (cfg 814 (nn::ns) (ds) (js) ([]) (tape (n*a)) (qs) (false::q.bits) ([]) ([]) ([]) (false::q.bits) (tape (n*b)) ([]) ([]) ([]) ([]) ([])) =
    cfg 919 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) (qs) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) at e10
  have edrain : bitStackRun binaryHornerStepProgram (qs.length+1) (cfg 919 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) (qs) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 920 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [] using drain (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) (qs) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have epop : bitStackRun binaryHornerStepProgram 1 (cfg 920 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) (false::q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 921 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) (q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg,
      update6]
  have erq1 : bitStackRun binaryHornerStepProgram (2*q.bits.length+1) (cfg 921 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) (q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 924 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) ([]) (q.bits.reverse) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [List.append_nil] using rq1 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) (q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have erq2 : bitStackRun binaryHornerStepProgram (2*q.bits.length+1) (cfg 924 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) ([]) (q.bits.reverse) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 927 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using rq2 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) ([]) ([]) (q.bits.reverse) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have eone : bitStackRun binaryHornerStepProgram 1 (cfg 927 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 928 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([true]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simp [bitStackRun,bitStackStep,binaryHornerStepProgram,cfg,
      update6]
  obtain ⟨t11,h11,e11⟩ := call_dec (js) ([true]) (nn::ns) (ds) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  simp only [show binaryLSBValue [true] = 1 from rfl] at e11
  change bitStackRun binaryHornerStepProgram t11 (cfg 928 (nn::ns) (ds) (js) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([true]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
    cfg 946 (nn::ns) (ds) ([]) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([]) ((j-1).bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) at e11
  have erj1 : bitStackRun binaryHornerStepProgram (2*(j-1).bits.length+1) (cfg 946 (nn::ns) (ds) ([]) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([]) ((j-1).bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 949 (nn::ns) (ds) ([]) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ((j-1).bits.reverse) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [List.append_nil] using rj1 (nn::ns) (ds) ([]) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([]) ((j-1).bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have erj2 : bitStackRun binaryHornerStepProgram (2*(j-1).bits.length+1) (cfg 949 (nn::ns) (ds) ([]) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ((j-1).bits.reverse) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) =
      cfg 952 (nn::ns) (ds) ((j-1).bits) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using rj2 (nn::ns) (ds) ([]) (tape ((q : ℤ)-n*b)) (tape (n*a)) (q.bits) ((j-1).bits.reverse) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  let total := (2*(j-1).bits.length+1)+((2*(j-1).bits.length+1)+(t11+(1+((2*q.bits.length+1)+((2*q.bits.length+1)+(1+((qs.length+1)+(t10+(t9+(t8+(t7+(t6+(t5+(t4+(1+(t3+(t2+(2+(t1+(t0))))))))))))))))))))
  refine ⟨total,?_,?_⟩
  · have hjds : jd.bits.length ≤ s := by dsimp [s]; omega
    have hqs : q.bits.length ≤ s := by dsimp [s]; omega
    have hnbs : (n*b).natAbs.bits.length ≤ s := by dsimp [s]; omega
    have hb0 : t0 ≤ 5*s+8 := by
      dsimp [s] at *
      omega
    have hb1 : t1 ≤ 5*s+8 := by
      dsimp [s] at *
      omega
    have hb2 : t2 ≤ 80*(s+1)^2+1 := by
      apply h2.trans
      unfold binarySignedMulBudget
      gcongr
      dsimp [s]
      omega
    have hb3 : t3 ≤ 5*s+8 := by
      dsimp [s] at *
      omega
    have hb4 : t4 ≤ 80*(s+1)^2+1 := by
      apply h4.trans
      unfold binarySignedMulBudget
      gcongr
      dsimp [s]
      omega
    have hb5 : t5 ≤ 5*s+8 := by
      simp only [List.length_cons] at h5
      dsimp [s] at *
      omega
    have hb6 : t6 ≤ 80*(s+1)^2+1 := by
      apply h6.trans
      unfold binarySignedMulBudget
      gcongr
      dsimp [s]
      omega
    have hb7 : t7 ≤ 5*s+8 := by
      simp only [List.length_cons] at h7
      dsimp [s] at *
      omega
    have hb8 : t8 ≤ 80*(s+1)^2+1 := by
      apply h8.trans
      unfold binarySignedMulBudget
      gcongr
      dsimp [s]
      omega
    have hb9 : t9 ≤ 5*s+8 := by
      simp only [List.length_cons] at h9
      dsimp [s] at *
      omega
    have hb10 : t10 ≤ 17*s+23 := by
      unfold binarySignedArithmeticBudget at h10
      have hm : max q.bits.length (n*b).natAbs.bits.length ≤ s := max_le hqs hnbs
      omega
    have hb11 : t11 ≤ 5*s+9 := by
      simp only [List.length_cons,List.length_nil] at h11
      have hm : max js.length 1 ≤ s+1 := by dsimp [s]; omega
      omega
    have hjs : (j-1).bits.length ≤ s := by dsimp [s]; omega
    have hqss : qs.length ≤ s := by dsimp [s]; omega
    change total ≤ 1024*(s+1)^2
    dsimp [total]
    nlinarith only [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hqs,hjs,hqss]
  · have he := (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain e0 e1) signs) e2) e3) signq) e4) e5) e6) e7) e8) e9) e10) edrain) epop) erq1) erq2) eone) e11) erj1) erj2)
    simpa only [cfg_vector,binaryHornerStepInput,binaryHornerStepOutput,tape] using he

private theorem contract : BinaryHornerStepContract := by
  intro nn na nb ns ds js as bs qs
  dsimp only
  obtain ⟨t,ht,he⟩ := staged nn na nb ns ds js as bs qs
  let fuel := binaryHornerStepBudget ns ds js as bs qs
  let input := binaryHornerStepInput nn na nb ns ds js as bs qs
  have hrun : bitStackRun binaryHornerStepProgram fuel input =
      binaryHornerStepOutput nn ns ds (binaryLSBValue js-1)
        (((binaryLSBValue js*binaryLSBValue ds*binaryLSBValue qs : ℕ) : ℤ)-
          binarySignedValue nn ns*binarySignedValue nb bs)
        (binarySignedValue nn ns*binarySignedValue na as)
        (binaryLSBValue js*binaryLSBValue ds*binaryLSBValue qs) := by
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryHornerStepProgram _ rfl _
  have hs := fresh_and_space 953 17 binaryHornerStepProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input =
      ns.length+ds.length+js.length+as.length+bs.length+qs.length+3 := by
    simp [input,bitStackStoredBits,binaryHornerStepInput,Fin.sum_univ_succ]
    omega
  refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; exact binary_lsb_value_bits _
  · rw [hrun]
    change (binarySignedTapeValue (tape _),binarySignedTapeValue (tape _)) = _
    simp only [tape_decode]
  · rw [hrun]; exact binary_lsb_value_bits _
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]
    simp [binaryHornerStepOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [hrun]
    simp [binaryHornerStepOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; intro i hi
    fin_cases i <;> simp_all [binaryHornerStepOutput]
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hrun]
    exact run_halt binaryHornerStepProgram _ rfl _
  · intro t; exact (hs t).1
  · intro t ht
    have hb := (hs t).2
    rw [hinitial] at hb
    exact hb.trans (Nat.add_le_add_left ht _)

private theorem all_int : BinaryHornerStepAllIntConsumer := by
  intro N A B D j Q
  dsimp only
  have h := contract (decide (N<0)) (decide (A<0)) (decide (B<0))
    N.natAbs.bits D.bits j.bits A.natAbs.bits B.natAbs.bits Q.bits
  dsimp only at h
  simp only [decode,binary_lsb_value_bits] at h
  exact ⟨h.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

/-- G80: every raw input, saturating counter decrement, canonical record,
paid physical writeback, final halt, fresh port and prefix space. -/
theorem binary_stack_horner_step_execution : BinaryHornerStepPackage :=
  ⟨contract,all_int⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

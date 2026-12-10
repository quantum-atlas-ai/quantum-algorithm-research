import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPayoff
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackZeroTailPayoffModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Real denominator normalization, zero detection/bit restoration and a
paid call of the entire payoff producer. Original raw denominator is retained;
no positive denominator or totalized rational conversion is given for free. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

attribute [local instance] zeroTailPayoffStacks_neZero

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : List Bool) : Fin 31 → List Bool := fun i => match i.val with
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
  | 21 => a21
  | 22 => a22
  | 23 => a23
  | 24 => a24
  | 25 => a25
  | 26 => a26
  | 27 => a27
  | 28 => a28
  | 29 => a29
  | _ => a30
private def cfg (pc : Fin 1397) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : List Bool) : BitStackConfig 1397 32 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30) []⟩
private theorem cfg_vector (pc : Fin 1397) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : List Bool) :
    cfg pc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 32 → List Bool => (⟨pc,ts⟩ : BitStackConfig 1397 32))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1397) (ports : Fin k ↪ Fin 31)
    (target : Fin 1397) (i : Fin s) :
    zeroTailPayoffBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (zeroTailPayoffPC offset h) (reservedPorts ports) (P i) := by
  unfold zeroTailPayoffBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 1397) (port : Fin k ↪ Fin 31) (target : Fin 1397)
    (spec : FragmentSpec P binaryZeroTailPayoffProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 31 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 1397 32) (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 1397 32) = b) :
    ∃ t ≤ budget+1, bitStackRun binaryZeroTailPayoffProgram t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 1397 k 31 P binaryZeroTailPayoffProgram
    pc port (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_copyD : FragmentSpec binaryCopyProgram binaryZeroTailPayoffProgram
    (zeroTailPayoffPC 0 (by decide)) zeroTailPayoffCopyD (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  change binaryZeroTailPayoffProgram ⟨0+i.val,_⟩ = _
  unfold binaryZeroTailPayoffProgram
  rw [dif_pos (show 0+i.val < 9 by omega)]
  simpa only [Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) zeroTailPayoffCopyD 9 i

private theorem call_copyD (xs : List Bool) (a0 a1 a2 a4 a5 a6 a7 a8 a9 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryZeroTailPayoffProgram t
      (cfg 0 (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (xs)) = cfg 9 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (a9) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (xs) := by
  let f := frame (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (xs)
  have hf : framedTapes zeroTailPayoffCopyD (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (zeroTailPayoffCopyD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (a9) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (xs) := by
    funext j; fin_cases j
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_at zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 1
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 2
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_at zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f 0
  have hin : embedFragment (zeroTailPayoffPC 0 (by decide)) zeroTailPayoffCopyD (binaryCopyInput xs) f = cfg 0 (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (xs) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes zeroTailPayoffCopyD (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1397 32) =
      cfg 9 (a0) (a1) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (a9) ([]) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (xs) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (zeroTailPayoffPC 0 (by decide))
    zeroTailPayoffCopyD 9 spec_copyD (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_normalizeD : FragmentSpec binaryStackAddProgram binaryZeroTailPayoffProgram
    (zeroTailPayoffPC 9 (by decide)) zeroTailPayoffNormalizeD (fun _ => paidJump 27) := by
  intro i
  have hi := i.isLt
  change binaryZeroTailPayoffProgram ⟨9+i.val,_⟩ = _
  unfold binaryZeroTailPayoffProgram
  rw [dif_neg (show ¬ 9+i.val < 9 by omega)]
  rw [dif_pos (show 9+i.val < 27 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 9 (by decide) zeroTailPayoffNormalizeD 27 i

private theorem call_normalizeD (xs ys : List Bool) (a0 a2 a4 a5 a6 a7 a8 a9 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryZeroTailPayoffProgram t
      (cfg 9 (a0) ([]) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (a9) (ys) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30)) = cfg 27 (a0) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) := by
  let f := frame (a0) ([]) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (a9) (ys) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30)
  have hf : framedTapes zeroTailPayoffNormalizeD (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (zeroTailPayoffNormalizeD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) := by
    funext j; fin_cases j
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_at zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_at zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 7 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 8 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_at zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_at zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 12 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 20 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 21 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 22 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 23 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 24 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 25 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 26 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 27 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 28 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 29 (by decide)
    · exact framed_off zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 30 (by decide)
  have hin : embedFragment (zeroTailPayoffPC 9 (by decide)) zeroTailPayoffNormalizeD (binaryStackArithmeticInput xs ys) f = cfg 9 (a0) ([]) (a2) (xs) (a4) (a5) (a6) (a7) (a8) (a9) (ys) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨27,Fin.snoc (framedTapes zeroTailPayoffNormalizeD (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 1397 32) =
      cfg 27 (a0) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  exact @paid_call 18 4 binaryStackAddProgram (zeroTailPayoffPC 9 (by decide))
    zeroTailPayoffNormalizeD 27 spec_normalizeD (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6) hc.1 (by rfl) _ _ hin hout

private theorem spec_body : FragmentSpec binaryPayoffProgram binaryZeroTailPayoffProgram
    (zeroTailPayoffPC 31 (by decide)) zeroTailPayoffBody (fun _ => paidJump 1396) := by
  intro i
  have hi := i.isLt
  change binaryZeroTailPayoffProgram ⟨31+i.val,_⟩ = _
  unfold binaryZeroTailPayoffProgram
  rw [dif_neg (show ¬ 31+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 31+i.val < 27 by omega)]
  rw [if_neg (show ¬ 31+i.val = 27 by omega)]
  rw [if_neg (show ¬ 31+i.val = 28 by omega)]
  rw [if_neg (show ¬ 31+i.val = 29 by omega)]
  rw [if_neg (show ¬ 31+i.val = 30 by omega)]
  rw [dif_pos (show 31+i.val < 1396 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryPayoffProgram 31 (by decide) zeroTailPayoffBody 1396 i

private theorem call_body (ns ds ks : List Bool) (hD : 0 < binaryLSBValue ds) (hND : binaryLSBValue ns ≤ binaryLSBValue ds) (a30 : List Bool) :
    let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
    let z' := integerDyadicBisection ((binaryLSBValue ds-binaryLSBValue ns : ℕ) : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
    let w := integerDyadicPayoff (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
    ∃ t ≤ (binaryPayoffBudget ns ds ks)+1, bitStackRun binaryZeroTailPayoffProgram t
      (cfg 31 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a30)) = cfg 1396 (ns) (ds) (ks) ((binaryLSBValue ds-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) (a30) := by
  dsimp only
  let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
  let z' := integerDyadicBisection ((binaryLSBValue ds-binaryLSBValue ns : ℕ) : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
  let w := integerDyadicPayoff (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
  let f := frame (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a30)
  have hf : framedTapes zeroTailPayoffBody (binaryPayoffInput ns ds ks).tapes f = f := by
    have hv : (binaryPayoffInput ns ds ks).tapes = fun i => f (zeroTailPayoffBody i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f = frame (ns) (ds) (ks) ((binaryLSBValue ds-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) (a30) := by
    funext j; fin_cases j
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 0
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 1
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 2
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 3
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 4
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 5
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 6
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 7
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 8
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 9
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 10
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 11
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 12
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 13
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 14
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 15
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 16
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 17
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 18
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 19
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 20
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 21
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 22
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 23
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 24
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 25
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 26
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 27
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 28
    · exact framed_at zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 29
    · exact framed_off zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 30 (by decide)
  have hin : embedFragment (zeroTailPayoffPC 31 (by decide)) zeroTailPayoffBody (binaryPayoffInput ns ds ks) f = cfg 31 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a30) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1396,Fin.snoc (framedTapes zeroTailPayoffBody (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f) []⟩ : BitStackConfig 1397 32) =
      cfg 1396 (ns) (ds) (ks) ((binaryLSBValue ds-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) (a30) := by
    rw [ho]
    rfl
  have hc := binary_payoff_execution ns ds ks hD hND
  exact @paid_call 1365 30 binaryPayoffProgram (zeroTailPayoffPC 31 (by decide))
    zeroTailPayoffBody 1396 spec_body (binaryPayoffInput ns ds ks) (binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat) f (binaryPayoffBudget ns ds ks) hc.1 (by rfl) _ _ hin hout

private theorem guard (ys : List Bool) (a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : List Bool) :
    bitStackRun binaryZeroTailPayoffProgram 2 (cfg 27 (a0) (ys) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30)) = cfg 31 (a0) ((if ys=[] then [true] else ys)) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) := by
  cases ys with
  | nil =>
      simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryZeroTailPayoffProgram,cfg,frame,Fin.snoc]
      funext i; fin_cases i <;> rfl
  | cons b ys =>
      cases b <;>
        simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryZeroTailPayoffProgram,cfg,frame,Fin.snoc]

private theorem den_pos (D : ℕ) : 0 < zeroTailPayoffDen D := by
  unfold zeroTailPayoffDen
  split_ifs <;> omega

private theorem numerator_le_den (N D : ℕ) (h : N ≤ D) : N ≤ zeroTailPayoffDen D := by
  unfold zeroTailPayoffDen
  split_ifs <;> omega

private theorem guard_tape (D : ℕ) :
    (if D.bits=[] then [true] else D.bits) = (zeroTailPayoffDen D).bits := by
  by_cases hD : D=0
  · subst D; rfl
  · have hn : D.bits ≠ [] := by
      intro he
      have hv := binary_lsb_value_bits D
      rw [he] at hv
      change 0=D at hv
      omega
    simp only [if_neg hn,zeroTailPayoffDen,if_neg hD]

private theorem den_width (ds : List Bool) :
    (zeroTailPayoffDen (binaryLSBValue ds)).bits.length ≤ ds.length+1 := by
  by_cases hD : binaryLSBValue ds=0
  · simp only [zeroTailPayoffDen,if_pos hD]
    change 1 ≤ ds.length+1
    omega
  · have h := Nat.size_le.mpr (binary_lsb_value_lt_pow_length ds)
    simpa only [zeroTailPayoffDen,if_neg hD,Nat.size_eq_bits_len] using
      h.trans (Nat.le_succ ds.length)

private theorem ratio_effective (N D : ℕ) (h : N ≤ D) :
    (N : ℚ)/(zeroTailPayoffDen D : ℚ) = (N : ℚ)/(D : ℚ) := by
  by_cases hD : D=0
  · have hN : N=0 := by omega
    simp [hN]
  · simp only [zeroTailPayoffDen,if_neg hD]

private theorem chain {a b c : BitStackConfig 1397 32} {s t : ℕ}
    (h₁ : bitStackRun binaryZeroTailPayoffProgram s a = b)
    (h₂ : bitStackRun binaryZeroTailPayoffProgram t b = c) :
    bitStackRun binaryZeroTailPayoffProgram (t+s) a = c := by rw [run_add,h₁,h₂]

private theorem staged (ns ds ks : List Bool) (hND : binaryLSBValue ns ≤ binaryLSBValue ds) :
    let N := binaryLSBValue ns
    let D := zeroTailPayoffDen (binaryLSBValue ds)
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    ∃ t ≤ binaryZeroTailPayoffBudget ns ds ks, bitStackRun binaryZeroTailPayoffProgram t
      (binaryZeroTailPayoffInput ns ds ks) = binaryZeroTailPayoffOutput ns ds ks
        z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat := by
  dsimp only
  let N := binaryLSBValue ns
  let D := zeroTailPayoffDen (binaryLSBValue ds)
  let k := binaryLSBValue ks
  let z := integerDyadicBisection (N : ℤ) D k
  let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
  let w := integerDyadicPayoff (N : ℤ) D k
  let W := ns.length+ds.length+ks.length+k+2
  have hD : 0 < binaryLSBValue D.bits := by rw [binary_lsb_value_bits]; exact den_pos _
  have hNE : binaryLSBValue ns ≤ binaryLSBValue D.bits := by
    rw [binary_lsb_value_bits]
    exact numerator_le_den _ _ hND
  obtain ⟨t0,ht0,e0⟩ := call_copyD (ds) (ns) ([]) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  obtain ⟨t1,ht1,e1⟩ := call_normalizeD (ds) ([]) (ns) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (ds)
  have ee1 : bitStackRun binaryZeroTailPayoffProgram t1
      (cfg 9 (ns) ([]) (ks) (ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (ds)) = cfg 27 (ns) ((binaryLSBValue ds).bits) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (ds) := by
    simpa only [binaryLSBValue,Nat.add_zero] using e1
  have e2 := guard ((binaryLSBValue ds).bits) (ns) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (ds)
  rw [guard_tape] at e2
  obtain ⟨t3,ht3,e3⟩ := call_body ns D.bits ks hD hNE ds
  have ee3 : bitStackRun binaryZeroTailPayoffProgram t3
      (cfg 31 (ns) (D.bits) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (ds)) = cfg 1396 (ns) (D.bits) (ks) ((D-N).bits) (bisectionScaleTape k) (bisectionScaleTape k) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) (ds) := by
    simpa only [binary_lsb_value_bits] using e3
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W^2 := by nlinarith [Nat.mul_le_mul_left W hW]
  have hwD : D.bits.length ≤ ds.length+1 := den_width ds
  have hwidth : ns.length+D.bits.length+ks.length+k+2 ≤ 2*W := by dsimp [W]; omega
  have hpow : (ns.length+D.bits.length+ks.length+k+2)^2 ≤ 4*W^2 := by
    have hh := Nat.mul_le_mul hwidth hwidth
    nlinarith only [hh]
  have hbody : t3 ≤ 4194304*(k+1)*W^2+1 := by
    change t3 ≤ 1048576*(k+1)*(ns.length+D.bits.length+ks.length+k+2)^2+1 at ht3
    have hm := Nat.mul_le_mul_left (1048576*(k+1)) hpow
    nlinarith only [ht3,hm]
  have hcopy : t0 ≤ 5*ds.length+3 := by omega
  have hadd : t1 ≤ 5*ds.length+7 := by
    simp only [List.length_nil,Nat.max_zero] at ht1
    omega
  let total := t3+(2+(t1+t0))
  have hbudget : total ≤ binaryZeroTailPayoffBudget ns ds ks := by
    change total ≤ 8388608*(k+1)*W^2
    have hbase : W^2 ≤ (k+1)*W^2 := by nlinarith only [Nat.zero_le k,Nat.zero_le (W^2)]
    have hdW : ds.length ≤ W := by dsimp [W]; omega
    dsimp only [total]
    nlinarith only [hbody,hcopy,hadd,hbase,hdW,hW,hW2]
  have he := chain (chain (chain e0 ee1) e2) ee3
  have hin : binaryZeroTailPayoffInput ns ds ks = cfg 0 (ns) ([]) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (ds) := by rw [cfg_vector]; rfl
  have hout : cfg 1396 (ns) (D.bits) (ks) ((D-N).bits) (bisectionScaleTape k) (bisectionScaleTape k) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) (ds) =
      binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat := by rw [cfg_vector]; rfl
  rw [← hin,hout] at he
  exact ⟨total,hbudget,he⟩

private theorem payoff_nonnegative (N D k : ℕ) (hD : 0 < D) (hND : N ≤ D) :
    let w := integerDyadicPayoff (N : ℤ) D k
    0 ≤ w.cosine ∧ 0 ≤ w.sine ∧ 0 ≤ w.den := by
  have h := payoff_machine_outputs N D k hD hND
  generalize hr : bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
    (binaryPayoffInput N.bits D.bits k.bits) = actual at h
  have hc := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
  have hs := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
  have hd := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h
  dsimp only at hc hs hd
  exact ⟨hc ▸ Int.natCast_nonneg _,hs ▸ Int.natCast_nonneg _,hd ▸ Int.natCast_nonneg _⟩

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1397) (ports : Fin k ↪ Fin 31)
    (target : Fin 1397) (pc : Fin s) (i : Fin 32) (b : Bool) (next : Fin 1397)
    (hi : zeroTailPayoffBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 31 := by
  cases hp : P pc with
  | halt => simp [zeroTailPayoffBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [zeroTailPayoffBlock,hp,mapInstruction] at hi
  | push j bit dest =>
      simp only [zeroTailPayoffBlock,hp,mapInstruction] at hi
      cases hi
      exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryZeroTailPayoffProgram := by
  intro pc i b next hi
  unfold binaryZeroTailPayoffProgram at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val < 27
    · rw [dif_pos h1] at hi
      exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · rw [dif_neg h1] at hi
      by_cases h2 : pc.val = 27
      · rw [if_pos h2] at hi
        cases hi
      · rw [if_neg h2] at hi
        by_cases h3 : pc.val = 28
        · rw [if_pos h3] at hi
          cases hi; decide
        · rw [if_neg h3] at hi
          by_cases h4 : pc.val = 29
          · rw [if_pos h4] at hi
            cases hi; decide
          · rw [if_neg h4] at hi
            by_cases h5 : pc.val = 30
            · rw [if_pos h5] at hi
              cases hi; decide
            · rw [if_neg h5] at hi
              by_cases h6 : pc.val < 1396
              · rw [dif_pos h6] at hi
                exact block_no_push _ _ _ _ _ _ _ _ _ hi
              · rw [dif_neg h6] at hi
                cases hi

/-- Real normalization/zero branch, then the entire payoff producer. -/
theorem binary_zero_tail_payoff_execution : BinaryZeroTailPayoffContract := by
  intro ns ds ks hND N D k z z' w fuel input run
  have hDp : 0 < D := den_pos _
  have hNE : N ≤ D := numerator_le_den _ _ hND
  have hn := payoff_nonnegative N D k hDp hNE
  have hp := (integer_dyadic_generated_consumers.2.1 (N : ℤ) D k hDp).1
  obtain ⟨t,ht,he⟩ := staged ns ds ks hND
  have hactual : bitStackRun binaryZeroTailPayoffProgram fuel input = run := rfl
  have hrun : run =
      binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat := by
    change bitStackRun binaryZeroTailPayoffProgram fuel input = _
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryZeroTailPayoffProgram _ rfl _
  have hs := fresh_and_space 1397 31 binaryZeroTailPayoffProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input = ns.length+ds.length+ks.length := by
    have hpoint : ∀ i : Fin 32, (input.tapes i).length =
        (if i=0 then ns.length else 0)+(if i=30 then ds.length else 0)+(if i=2 then ks.length else 0) := by
      intro i
      fin_cases i <;> simp [input,binaryZeroTailPayoffInput]
    unfold bitStackStoredBits
    simp_rw [hpoint]
    simp [Finset.sum_add_distrib]
  with_reducible refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; exact binary_lsb_value_bits D
  · rw [hrun]
    change 0 < binaryLSBValue D.bits
    rw [binary_lsb_value_bits]
    exact hDp
  · rw [hrun]; exact den_width ds
  · rw [hrun]
    change (binaryLSBValue w.cosine.toNat.bits : ℤ) = w.cosine
    simpa only [binary_lsb_value_bits] using Int.toNat_of_nonneg hn.1
  · rw [hrun]
    change (binaryLSBValue w.sine.toNat.bits : ℤ) = w.sine
    simpa only [binary_lsb_value_bits] using Int.toNat_of_nonneg hn.2.1
  · rw [hrun]
    change (binaryLSBValue w.den.toNat.bits : ℤ) = w.den
    simpa only [binary_lsb_value_bits] using Int.toNat_of_nonneg hn.2.2
  · rw [hrun]
    change 0 < binaryLSBValue w.den.toNat.bits
    rw [binary_lsb_value_bits]
    exact_mod_cast (show (0 : ℤ) < (w.den.toNat : ℤ) by rw [Int.toNat_of_nonneg hn.2.2]; exact hp)
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]
    intro i hi
    fin_cases i <;> first | rfl | (dsimp only at hi; omega)
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hactual,hrun]
    exact run_halt binaryZeroTailPayoffProgram _ rfl _
  · intro j; exact (hs j).1
  · intro j hj
    have h := (hs j).2
    rw [hinitial] at h
    exact h.trans (Nat.add_le_add_left hj _)

/-- All natural inputs in the weight domain, including original D=0. -/
theorem zero_tail_payoff_machine_outputs : ZeroTailPayoffAllNatConsumer := by
  intro N D k hND w run
  have h := binary_zero_tail_payoff_execution N.bits D.bits k.bits
    (by simpa only [binary_lsb_value_bits] using hND)
  dsimp (config := {proj := false}) only at h
  have hactual : bitStackRun binaryZeroTailPayoffProgram
    (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
    (binaryZeroTailPayoffInput N.bits D.bits k.bits) = run := rfl
  rw [hactual] at h
  have hc := h.2.2.2.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.2.2.2.1
  have hd := h.2.2.2.2.2.2.2.2.2.2.1
  have hw : integerDyadicPayoff (binaryLSBValue N.bits : ℤ)
      (zeroTailPayoffDen (binaryLSBValue D.bits)) (binaryLSBValue k.bits) =
      integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k := by simp only [binary_lsb_value_bits]
  with_reducible exact (Prod.ext (hc.trans (congrArg IntegerPayoffRecord.cosine hw))
    (Prod.ext (hs.trans (congrArg IntegerPayoffRecord.sine hw))
      (hd.trans (congrArg IntegerPayoffRecord.den hw))))

private theorem decode_payoff (c s d : ℕ) (w : IntegerPayoffRecord) (q : ℚ) (k : ℕ)
    (h : ((c : ℤ),(s : ℤ),(d : ℤ)) = (w.cosine,w.sine,w.den))
    (hp : 0 < w.den) (he : integerDyadicPayoffValue w = rationalPayoffCS q k) :
    0 < d ∧ ((c : ℚ)/(d : ℚ),(s : ℚ)/(d : ℚ)) = rationalPayoffCS q k := by
  have hc := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
  have hs := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
  have hd := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h
  dsimp only at hc hs hd
  have hcQ : (c : ℚ) = (w.cosine : ℚ) := by exact_mod_cast hc
  have hsQ : (s : ℚ) = (w.sine : ℚ) := by exact_mod_cast hs
  have hdQ : (d : ℚ) = (w.den : ℚ) := by exact_mod_cast hd
  refine ⟨?_,?_⟩
  · exact Int.natCast_pos.mp (lt_of_lt_of_eq hp hd.symm)
  · rw [hcQ,hsQ,hdQ]
    exact he

/-- Decode an abstract final state linked to the same physical execution. -/
private theorem cs_of_execution (N D k : ℕ) (hND : N ≤ D)
    (result : BitStackConfig 1397 32)
    (hr : bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
      (binaryZeroTailPayoffInput N.bits D.bits k.bits) = result) :
    0 < binaryLSBValue (result.tapes 28) ∧
      ((binaryLSBValue (result.tapes 26) : ℚ)/(binaryLSBValue (result.tapes 28) : ℚ),
        (binaryLSBValue (result.tapes 27) : ℚ)/(binaryLSBValue (result.tapes 28) : ℚ)) =
        rationalPayoffCS ((N : ℚ)/(D : ℚ)) k := by
  have h := zero_tail_payoff_machine_outputs N D k hND
  dsimp (config := {proj := false}) only at h
  rw [hr] at h
  have hg := integer_dyadic_generated_consumers.2.1 (N : ℤ) (zeroTailPayoffDen D) k (den_pos D)
  have he : integerDyadicPayoffValue (integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k) =
      rationalPayoffCS ((N : ℚ)/(D : ℚ)) k := by
    simpa only [Int.cast_natCast,ratio_effective N D hND] using hg.2.1
  with_reducible exact (decode_payoff (binaryLSBValue (result.tapes 26))
    (binaryLSBValue (result.tapes 27)) (binaryLSBValue (result.tapes 28))
    (integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k) ((N : ℚ)/(D : ℚ)) k h hg.1 he)

set_option backward.isDefEq.respectTransparency true in
/-- The original totalized ratio is recovered from the actual produced data. -/
theorem zero_tail_payoff_machine_cs : ZeroTailPayoffRationalConsumer := by
  exact fun N D k hND => cs_of_execution N D k hND _ rfl

/-- G93: real zero-tail branch, complete payoff and original rational decoder. -/
theorem binary_stack_zero_tail_payoff_execution : BinaryZeroTailPayoffPackage :=
  ⟨binary_zero_tail_payoff_execution,zero_tail_payoff_machine_outputs,zero_tail_payoff_machine_cs⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

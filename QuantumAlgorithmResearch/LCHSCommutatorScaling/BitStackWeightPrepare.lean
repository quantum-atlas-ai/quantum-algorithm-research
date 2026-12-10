import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackZeroTailPayoff
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPayoff
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackWeightPrepareModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual signed-source copies/sign consumption, weight tails and two full
payoff calls. Raw source preservation, every control edge and cleanup are paid;
zero tails are passed to the existing real zero-tail producer. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

attribute [local instance] weightPrepareStacks_neZero zeroTailPayoffStacks_neZero

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) : Fin 49 → List Bool := fun i => match i.val with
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
  | 30 => a30
  | 31 => a31
  | 32 => a32
  | 33 => a33
  | 34 => a34
  | 35 => a35
  | 36 => a36
  | 37 => a37
  | 38 => a38
  | 39 => a39
  | 40 => a40
  | 41 => a41
  | 42 => a42
  | 43 => a43
  | 44 => a44
  | 45 => a45
  | 46 => a46
  | 47 => a47
  | _ => a48
private def cfg (pc : Fin 2897) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) : BitStackConfig 2897 50 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48) []⟩
private theorem cfg_vector (pc : Fin 2897) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    cfg pc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40,a41,a42,a43,a44,a45,a46,a47,a48,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 50 → List Bool => (⟨pc,ts⟩ : BitStackConfig 2897 50))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 2897) (ports : Fin k ↪ Fin 49)
    (target : Fin 2897) (i : Fin s) :
    weightPrepareBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (weightPreparePC offset h) (reservedPorts ports) (P i) := by
  unfold weightPrepareBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 2897) (port : Fin k ↪ Fin 49) (target : Fin 2897)
    (spec : FragmentSpec P binaryWeightPrepareProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 49 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 2897 50) (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 2897 50) = b) :
    ∃ t ≤ budget+1, bitStackRun binaryWeightPrepareProgram t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 2897 k 49 P binaryWeightPrepareProgram
    pc port (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_copyC0 : FragmentSpec binaryCopyProgram binaryWeightPrepareProgram
    (weightPreparePC 0 (by decide)) weightPrepareCopyC0 (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨0+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_pos (show 0+i.val < 9 by omega)]
  simpa only [Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) weightPrepareCopyC0 9 i

private theorem call_copyC0 (xs : List Bool) (a1 a2 a3 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 0 (xs) (a1) (a2) (a3) ([]) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 9 (xs) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (xs) (a1) (a2) (a3) ([]) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareCopyC0 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (weightPrepareCopyC0 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareCopyC0 (binaryCopyOutput xs).tapes f = frame (xs) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_at weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 0
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_at weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 1
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 30 (by decide)
    · exact framed_at weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 2
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 32 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 33 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 34 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 35 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 36 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 37 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 38 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 39 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 40 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 41 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 42 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 43 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 44 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 45 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 46 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 47 (by decide)
    · exact framed_off weightPrepareCopyC0 (binaryCopyOutput xs).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 0 (by decide)) weightPrepareCopyC0 (binaryCopyInput xs) f = cfg 0 (xs) (a1) (a2) (a3) ([]) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes weightPrepareCopyC0 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 9 (xs) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (weightPreparePC 0 (by decide))
    weightPrepareCopyC0 9 spec_copyC0 (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyC1 : FragmentSpec binaryCopyProgram binaryWeightPrepareProgram
    (weightPreparePC 10 (by decide)) weightPrepareCopyC1 (fun _ => paidJump 19) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨10+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 10+i.val < 9 by omega)]
  rw [if_neg (show ¬ 10+i.val = 9 by omega)]
  rw [dif_pos (show 10+i.val < 19 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 10 (by decide) weightPrepareCopyC1 19 i

private theorem call_copyC1 (xs : List Bool) (a0 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 10 (a0) (xs) (a2) (a3) (a4) ([]) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 19 (a0) (xs) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (xs) (a2) (a3) (a4) ([]) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareCopyC1 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (weightPrepareCopyC1 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareCopyC1 (binaryCopyOutput xs).tapes f = frame (a0) (xs) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_at weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 0
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_at weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 1
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 30 (by decide)
    · exact framed_at weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 2
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 32 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 33 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 34 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 35 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 36 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 37 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 38 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 39 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 40 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 41 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 42 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 43 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 44 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 45 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 46 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 47 (by decide)
    · exact framed_off weightPrepareCopyC1 (binaryCopyOutput xs).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 10 (by decide)) weightPrepareCopyC1 (binaryCopyInput xs) f = cfg 10 (a0) (xs) (a2) (a3) (a4) ([]) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨19,Fin.snoc (framedTapes weightPrepareCopyC1 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 19 (a0) (xs) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (weightPreparePC 10 (by decide))
    weightPrepareCopyC1 19 spec_copyC1 (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyC2 : FragmentSpec binaryCopyProgram binaryWeightPrepareProgram
    (weightPreparePC 20 (by decide)) weightPrepareCopyC2 (fun _ => paidJump 29) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨20+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 20+i.val < 9 by omega)]
  rw [if_neg (show ¬ 20+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 20+i.val < 19 by omega)]
  rw [if_neg (show ¬ 20+i.val = 19 by omega)]
  rw [dif_pos (show 20+i.val < 29 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 20 (by decide) weightPrepareCopyC2 29 i

private theorem call_copyC2 (xs : List Bool) (a0 a1 a3 a4 a5 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 20 (a0) (a1) (xs) (a3) (a4) (a5) ([]) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 29 (a0) (a1) (xs) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (a1) (xs) (a3) (a4) (a5) ([]) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareCopyC2 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (weightPrepareCopyC2 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareCopyC2 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (xs) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_at weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 0
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 1
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 30 (by decide)
    · exact framed_at weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 2
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 32 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 33 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 34 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 35 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 36 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 37 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 38 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 39 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 40 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 41 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 42 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 43 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 44 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 45 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 46 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 47 (by decide)
    · exact framed_off weightPrepareCopyC2 (binaryCopyOutput xs).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 20 (by decide)) weightPrepareCopyC2 (binaryCopyInput xs) f = cfg 20 (a0) (a1) (xs) (a3) (a4) (a5) ([]) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨29,Fin.snoc (framedTapes weightPrepareCopyC2 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 29 (a0) (a1) (xs) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (weightPreparePC 20 (by decide))
    weightPrepareCopyC2 29 spec_copyC2 (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyW0 : FragmentSpec binaryCopyProgram binaryWeightPrepareProgram
    (weightPreparePC 30 (by decide)) weightPrepareCopyW0 (fun _ => paidJump 39) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨30+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 30+i.val < 9 by omega)]
  rw [if_neg (show ¬ 30+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 30+i.val < 19 by omega)]
  rw [if_neg (show ¬ 30+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 30+i.val < 29 by omega)]
  rw [if_neg (show ¬ 30+i.val = 29 by omega)]
  rw [dif_pos (show 30+i.val < 39 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 30 (by decide) weightPrepareCopyW0 39 i

private theorem call_copyW0 (xs : List Bool) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 30 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 39 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareCopyW0 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (weightPrepareCopyW0 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareCopyW0 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_at weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 0
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 30 (by decide)
    · exact framed_at weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 2
    · exact framed_at weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 1
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 33 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 34 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 35 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 36 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 37 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 38 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 39 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 40 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 41 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 42 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 43 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 44 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 45 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 46 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 47 (by decide)
    · exact framed_off weightPrepareCopyW0 (binaryCopyOutput xs).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 30 (by decide)) weightPrepareCopyW0 (binaryCopyInput xs) f = cfg 30 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨39,Fin.snoc (framedTapes weightPrepareCopyW0 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 39 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (weightPreparePC 30 (by decide))
    weightPrepareCopyW0 39 spec_copyW0 (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyW2 : FragmentSpec binaryCopyProgram binaryWeightPrepareProgram
    (weightPreparePC 39 (by decide)) weightPrepareCopyW2 (fun _ => paidJump 48) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨39+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 39+i.val < 9 by omega)]
  rw [if_neg (show ¬ 39+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 39+i.val < 19 by omega)]
  rw [if_neg (show ¬ 39+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 39+i.val < 29 by omega)]
  rw [if_neg (show ¬ 39+i.val = 29 by omega)]
  rw [dif_neg (show ¬ 39+i.val < 39 by omega)]
  rw [dif_pos (show 39+i.val < 48 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 39 (by decide) weightPrepareCopyW2 48 i

private theorem call_copyW2 (xs : List Bool) (a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a32 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 39 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 48 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (xs) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareCopyW2 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (weightPrepareCopyW2 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareCopyW2 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (xs) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 0
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 30 (by decide)
    · exact framed_at weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 2
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 32 (by decide)
    · exact framed_at weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 1
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 34 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 35 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 36 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 37 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 38 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 39 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 40 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 41 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 42 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 43 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 44 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 45 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 46 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 47 (by decide)
    · exact framed_off weightPrepareCopyW2 (binaryCopyOutput xs).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 39 (by decide)) weightPrepareCopyW2 (binaryCopyInput xs) f = cfg 39 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨48,Fin.snoc (framedTapes weightPrepareCopyW2 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 48 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (xs) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (weightPreparePC 39 (by decide))
    weightPrepareCopyW2 48 spec_copyW2 (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_tail1 : FragmentSpec binaryStackAddProgram binaryWeightPrepareProgram
    (weightPreparePC 48 (by decide)) weightPrepareTail1Ports (fun _ => paidJump 66) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨48+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 48+i.val < 9 by omega)]
  rw [if_neg (show ¬ 48+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 48+i.val < 19 by omega)]
  rw [if_neg (show ¬ 48+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 48+i.val < 29 by omega)]
  rw [if_neg (show ¬ 48+i.val = 29 by omega)]
  rw [dif_neg (show ¬ 48+i.val < 39 by omega)]
  rw [dif_neg (show ¬ 48+i.val < 48 by omega)]
  rw [dif_pos (show 48+i.val < 66 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 48 (by decide) weightPrepareTail1Ports 66 i

private theorem call_tail1 (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 48 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (ys) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 66 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (ys) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareTail1Ports (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (weightPrepareTail1Ports i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 7 (by decide)
    · exact framed_at weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 10 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 11 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 12 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 20 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 21 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 22 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 23 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 24 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 25 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 26 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 27 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 28 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 29 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 30 (by decide)
    · exact framed_at weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
    · exact framed_at weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_at weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 34 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 35 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 36 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 37 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 38 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 39 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 40 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 41 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 42 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 43 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 44 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 45 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 46 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 47 (by decide)
    · exact framed_off weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 48 (by decide)) weightPrepareTail1Ports (binaryStackArithmeticInput xs ys) f = cfg 48 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ([]) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (ys) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨66,Fin.snoc (framedTapes weightPrepareTail1Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 66 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  exact @paid_call 18 4 binaryStackAddProgram (weightPreparePC 48 (by decide))
    weightPrepareTail1Ports 66 spec_tail1 (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyT1 : FragmentSpec binaryCopyProgram binaryWeightPrepareProgram
    (weightPreparePC 66 (by decide)) weightPrepareCopyT1 (fun _ => paidJump 75) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨66+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 66+i.val < 9 by omega)]
  rw [if_neg (show ¬ 66+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 66+i.val < 19 by omega)]
  rw [if_neg (show ¬ 66+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 66+i.val < 29 by omega)]
  rw [if_neg (show ¬ 66+i.val = 29 by omega)]
  rw [dif_neg (show ¬ 66+i.val < 39 by omega)]
  rw [dif_neg (show ¬ 66+i.val < 48 by omega)]
  rw [dif_neg (show ¬ 66+i.val < 66 by omega)]
  rw [dif_pos (show 66+i.val < 75 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 66 (by decide) weightPrepareCopyT1 75 i

private theorem call_copyT1 (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 66 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 75 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareCopyT1 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (weightPrepareCopyT1 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareCopyT1 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 0
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 30 (by decide)
    · exact framed_at weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 2
    · exact framed_at weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 1
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 33 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 34 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 35 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 36 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 37 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 38 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 39 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 40 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 41 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 42 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 43 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 44 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 45 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 46 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 47 (by decide)
    · exact framed_off weightPrepareCopyT1 (binaryCopyOutput xs).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 66 (by decide)) weightPrepareCopyT1 (binaryCopyInput xs) f = cfg 66 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨75,Fin.snoc (framedTapes weightPrepareCopyT1 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 75 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (weightPreparePC 66 (by decide))
    weightPrepareCopyT1 75 spec_copyT1 (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyW1 : FragmentSpec binaryCopyProgram binaryWeightPrepareProgram
    (weightPreparePC 75 (by decide)) weightPrepareCopyW1 (fun _ => paidJump 84) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨75+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 75+i.val < 9 by omega)]
  rw [if_neg (show ¬ 75+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 75+i.val < 19 by omega)]
  rw [if_neg (show ¬ 75+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 75+i.val < 29 by omega)]
  rw [if_neg (show ¬ 75+i.val = 29 by omega)]
  rw [dif_neg (show ¬ 75+i.val < 39 by omega)]
  rw [dif_neg (show ¬ 75+i.val < 48 by omega)]
  rw [dif_neg (show ¬ 75+i.val < 66 by omega)]
  rw [dif_neg (show ¬ 75+i.val < 75 by omega)]
  rw [dif_pos (show 75+i.val < 84 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 75 (by decide) weightPrepareCopyW1 84 i

private theorem call_copyW1 (xs : List Bool) (a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a32 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 75 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 84 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (xs) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareCopyW1 (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (weightPrepareCopyW1 i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareCopyW1 (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (xs) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_at weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 0
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 11 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 28 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 29 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 30 (by decide)
    · exact framed_at weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 2
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 32 (by decide)
    · exact framed_at weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 1
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 34 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 35 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 36 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 37 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 38 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 39 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 40 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 41 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 42 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 43 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 44 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 45 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 46 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 47 (by decide)
    · exact framed_off weightPrepareCopyW1 (binaryCopyOutput xs).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 75 (by decide)) weightPrepareCopyW1 (binaryCopyInput xs) f = cfg 75 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨84,Fin.snoc (framedTapes weightPrepareCopyW1 (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 84 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (a32) (xs) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (weightPreparePC 75 (by decide))
    weightPrepareCopyW1 84 spec_copyW1 (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_tail0 : FragmentSpec binaryStackAddProgram binaryWeightPrepareProgram
    (weightPreparePC 84 (by decide)) weightPrepareTail0Ports (fun _ => paidJump 102) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨84+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 84+i.val < 9 by omega)]
  rw [if_neg (show ¬ 84+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 84+i.val < 19 by omega)]
  rw [if_neg (show ¬ 84+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 84+i.val < 29 by omega)]
  rw [if_neg (show ¬ 84+i.val = 29 by omega)]
  rw [dif_neg (show ¬ 84+i.val < 39 by omega)]
  rw [dif_neg (show ¬ 84+i.val < 48 by omega)]
  rw [dif_neg (show ¬ 84+i.val < 66 by omega)]
  rw [dif_neg (show ¬ 84+i.val < 75 by omega)]
  rw [dif_neg (show ¬ 84+i.val < 84 by omega)]
  rw [dif_pos (show 84+i.val < 102 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 84 (by decide) weightPrepareTail0Ports 102 i

private theorem call_tail0 (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 84 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (ys) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 102 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (ys) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)
  have hf : framedTapes weightPrepareTail0Ports (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (weightPrepareTail0Ports i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_at weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 8 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 10 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 11 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 12 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 20 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 21 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 22 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 23 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 24 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 25 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 26 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 27 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 28 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 29 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 30 (by decide)
    · exact framed_at weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
    · exact framed_at weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_at weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 34 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 35 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 36 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 37 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 38 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 39 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 40 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 41 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 42 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 43 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 44 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 45 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 46 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 47 (by decide)
    · exact framed_off weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 48 (by decide)
  have hin : embedFragment (weightPreparePC 84 (by decide)) weightPrepareTail0Ports (binaryStackArithmeticInput xs ys) f = cfg 84 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ([]) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) (xs) (ys) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨102,Fin.snoc (framedTapes weightPrepareTail0Ports (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 102 (a0) (a1) (a2) (a3) (a4) (a5) (a6) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  exact @paid_call 18 4 binaryStackAddProgram (weightPreparePC 84 (by decide))
    weightPrepareTail0Ports 102 spec_tail0 (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6) hc.1 (by rfl) _ _ hin hout

private theorem spec_first : FragmentSpec binaryZeroTailPayoffProgram binaryWeightPrepareProgram
    (weightPreparePC 102 (by decide)) weightPrepareFirst (fun _ => paidJump 1499) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨102+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 102+i.val < 9 by omega)]
  rw [if_neg (show ¬ 102+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 19 by omega)]
  rw [if_neg (show ¬ 102+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 29 by omega)]
  rw [if_neg (show ¬ 102+i.val = 29 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 39 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 48 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 66 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 75 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 84 by omega)]
  rw [dif_neg (show ¬ 102+i.val < 102 by omega)]
  rw [dif_pos (show 102+i.val < 1499 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryZeroTailPayoffProgram 102 (by decide) weightPrepareFirst 1499 i

private theorem call_first (ns ds ks : List Bool) (hND : binaryLSBValue ns ≤ binaryLSBValue ds) (a0 a1 a2 a4 a6 a8 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : List Bool) :
    let N := binaryLSBValue ns
    let D := zeroTailPayoffDen (binaryLSBValue ds)
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    ∃ t ≤ (binaryZeroTailPayoffBudget ns ds ks)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 102 (a0) (a1) (a2) (ks) (a4) (ns) (a6) (ds) (a8) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1499 (a0) (a1) (a2) (ks) (a4) (ns) (a6) (ds) (a8) ((zeroTailPayoffDen (binaryLSBValue ds)).bits) ((zeroTailPayoffDen (binaryLSBValue ds)-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  dsimp only
  let N := binaryLSBValue ns
  let D := zeroTailPayoffDen (binaryLSBValue ds)
  let k := binaryLSBValue ks
  let z := integerDyadicBisection (N : ℤ) D k
  let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
  let w := integerDyadicPayoff (N : ℤ) D k
  let f := frame (a0) (a1) (a2) (ks) (a4) (ns) (a6) (ds) (a8) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes weightPrepareFirst (binaryZeroTailPayoffInput ns ds ks).tapes f = f := by
    have hv : (binaryZeroTailPayoffInput ns ds ks).tapes = fun i => f (weightPrepareFirst i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f = frame (a0) (a1) (a2) (ks) (a4) (ns) (a6) (ds) (a8) ((zeroTailPayoffDen (binaryLSBValue ds)).bits) ((zeroTailPayoffDen (binaryLSBValue ds)-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 0 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 1 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 2 (by decide)
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 2
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 4 (by decide)
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 0
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 6 (by decide)
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 30
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 8 (by decide)
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 1
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 3
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 4
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 5
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 6
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 7
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 8
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 9
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 26
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 27
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 28
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 20 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 21 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 22 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 23 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 24 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 25 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 26 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 27 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 28 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 29 (by decide)
    · exact framed_off weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 30 (by decide)
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 10
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 11
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 12
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 13
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 14
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 15
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 16
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 17
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 18
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 19
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 20
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 21
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 22
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 23
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 24
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 25
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 29
    · exact framed_at weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 31
  have hin : embedFragment (weightPreparePC 102 (by decide)) weightPrepareFirst (binaryZeroTailPayoffInput ns ds ks) f = cfg 102 (a0) (a1) (a2) (ks) (a4) (ns) (a6) (ds) (a8) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1499,Fin.snoc (framedTapes weightPrepareFirst (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 1499 (a0) (a1) (a2) (ks) (a4) (ns) (a6) (ds) (a8) ((zeroTailPayoffDen (binaryLSBValue ds)).bits) ((zeroTailPayoffDen (binaryLSBValue ds)-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    rw [ho]
    rfl
  have hc := binary_zero_tail_payoff_execution ns ds ks hND
  exact @paid_call 1397 32 binaryZeroTailPayoffProgram (weightPreparePC 102 (by decide))
    weightPrepareFirst 1499 spec_first (binaryZeroTailPayoffInput ns ds ks) (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat) f (binaryZeroTailPayoffBudget ns ds ks) hc.1 (by rfl) _ _ hin hout

private theorem spec_second : FragmentSpec binaryZeroTailPayoffProgram binaryWeightPrepareProgram
    (weightPreparePC 1499 (by decide)) weightPrepareSecond (fun _ => paidJump 2896) := by
  intro i
  have hi := i.isLt
  change binaryWeightPrepareProgram ⟨1499+i.val,_⟩ = _
  unfold binaryWeightPrepareProgram
  rw [dif_neg (show ¬ 1499+i.val < 9 by omega)]
  rw [if_neg (show ¬ 1499+i.val = 9 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 19 by omega)]
  rw [if_neg (show ¬ 1499+i.val = 19 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 29 by omega)]
  rw [if_neg (show ¬ 1499+i.val = 29 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 39 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 48 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 66 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 75 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 84 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 102 by omega)]
  rw [dif_neg (show ¬ 1499+i.val < 1499 by omega)]
  rw [dif_pos (show 1499+i.val < 2896 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryZeroTailPayoffProgram 1499 (by decide) weightPrepareSecond 2896 i

private theorem call_second (ns ds ks : List Bool) (hND : binaryLSBValue ns ≤ binaryLSBValue ds) (a0 a1 a2 a4 a5 a7 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : List Bool) :
    let N := binaryLSBValue ns
    let D := zeroTailPayoffDen (binaryLSBValue ds)
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    ∃ t ≤ (binaryZeroTailPayoffBudget ns ds ks)+1, bitStackRun binaryWeightPrepareProgram t
      (cfg 1499 (a0) (a1) (a2) (ks) (a4) (a5) (ns) (a7) (ds) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 2896 (a0) (a1) (a2) (ks) (a4) (a5) (ns) (a7) (ds) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) ((zeroTailPayoffDen (binaryLSBValue ds)).bits) ((zeroTailPayoffDen (binaryLSBValue ds)-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  dsimp only
  let N := binaryLSBValue ns
  let D := zeroTailPayoffDen (binaryLSBValue ds)
  let k := binaryLSBValue ks
  let z := integerDyadicBisection (N : ℤ) D k
  let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
  let w := integerDyadicPayoff (N : ℤ) D k
  let f := frame (a0) (a1) (a2) (ks) (a4) (a5) (ns) (a7) (ds) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have hf : framedTapes weightPrepareSecond (binaryZeroTailPayoffInput ns ds ks).tapes f = f := by
    have hv : (binaryZeroTailPayoffInput ns ds ks).tapes = fun i => f (weightPrepareSecond i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f = frame (a0) (a1) (a2) (ks) (a4) (a5) (ns) (a7) (ds) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) ((zeroTailPayoffDen (binaryLSBValue ds)).bits) ((zeroTailPayoffDen (binaryLSBValue ds)-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    funext j; fin_cases j
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 0 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 1 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 2 (by decide)
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 2
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 4 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 5 (by decide)
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 0
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 7 (by decide)
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 30
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 9 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 10 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 11 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 12 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 13 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 14 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 15 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 16 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 17 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 18 (by decide)
    · exact framed_off weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 19 (by decide)
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 1
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 3
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 4
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 5
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 6
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 7
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 8
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 9
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 26
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 27
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 28
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 10
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 11
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 12
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 13
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 14
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 15
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 16
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 17
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 18
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 19
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 20
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 21
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 22
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 23
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 24
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 25
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 29
    · exact framed_at weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f 31
  have hin : embedFragment (weightPreparePC 1499 (by decide)) weightPrepareSecond (binaryZeroTailPayoffInput ns ds ks) f = cfg 1499 (a0) (a1) (a2) (ks) (a4) (a5) (ns) (a7) (ds) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨2896,Fin.snoc (framedTapes weightPrepareSecond (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat).tapes f) []⟩ : BitStackConfig 2897 50) =
      cfg 2896 (a0) (a1) (a2) (ks) (a4) (a5) (ns) (a7) (ds) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) ((zeroTailPayoffDen (binaryLSBValue ds)).bits) ((zeroTailPayoffDen (binaryLSBValue ds)-binaryLSBValue ns).bits) (bisectionScaleTape (binaryLSBValue ks)) (bisectionScaleTape (binaryLSBValue ks)) (z.low.toNat.bits) (z.high.toNat.bits) (z'.low.toNat.bits) (z'.high.toNat.bits) (w.cosine.toNat.bits) (w.sine.toNat.bits) (w.den.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    rw [ho]
    rfl
  have hc := binary_zero_tail_payoff_execution ns ds ks hND
  exact @paid_call 1397 32 binaryZeroTailPayoffProgram (weightPreparePC 1499 (by decide))
    weightPrepareSecond 2896 spec_second (binaryZeroTailPayoffInput ns ds ks) (binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat) f (binaryZeroTailPayoffBudget ns ds ks) hc.1 (by rfl) _ _ hin hout

private theorem dropC0 (nn : Bool) (xs : List Bool) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    bitStackRun binaryWeightPrepareProgram 1 (cfg 9 (a0) (a1) (a2) (a3) (nn::xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) (a31) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 10 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) (a31) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  simp [bitStackRun,bitStackStep,binaryWeightPrepareProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem dropC1 (nn : Bool) (xs : List Bool) (a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    bitStackRun binaryWeightPrepareProgram 1 (cfg 19 (a0) (a1) (a2) (a3) (a4) (nn::xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) (a31) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 20 (a0) (a1) (a2) (a3) (a4) (xs) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) (a31) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  simp [bitStackRun,bitStackStep,binaryWeightPrepareProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem dropC2 (nn : Bool) (xs : List Bool) (a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List Bool) :
    bitStackRun binaryWeightPrepareProgram 1 (cfg 29 (a0) (a1) (a2) (a3) (a4) (a5) (nn::xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) (a31) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48)) = cfg 30 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) (a29) (a30) (a31) (a32) (a33) (a34) (a35) (a36) (a37) (a38) (a39) (a40) (a41) (a42) (a43) (a44) (a45) (a46) (a47) (a48) := by
  simp [bitStackRun,bitStackStep,binaryWeightPrepareProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem tail_widths (v : Fin 3 → List Bool) :
    let M := (v 0).length+(v 1).length+(v 2).length
    (weightPrepareTail1 v).bits.length ≤ M+1 ∧
    (weightPrepareTail0 v).bits.length ≤ M+2 := by
  dsimp only
  let M := (v 0).length+(v 1).length+(v 2).length
  have h0 : binaryLSBValue (v 0) < 2^M := lt_of_lt_of_le (binary_lsb_value_lt_pow_length (v 0))
    (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega))
  have h1 : binaryLSBValue (v 1) < 2^M := lt_of_lt_of_le (binary_lsb_value_lt_pow_length (v 1))
    (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega))
  have h2 : binaryLSBValue (v 2) < 2^M := lt_of_lt_of_le (binary_lsb_value_lt_pow_length (v 2))
    (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega))
  have ht1 : weightPrepareTail1 v < 2^(M+1) := by
    rw [pow_succ]
    dsimp only [weightPrepareTail1]
    omega
  have ht0 : weightPrepareTail0 v < 2^(M+2) := by
    rw [pow_add]
    dsimp only [weightPrepareTail0,weightPrepareTail1]
    have hp : 0 < (2 : ℕ)^M := by positivity
    norm_num only [Nat.reducePow]
    omega
  exact ⟨by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr ht1,
    by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr ht0⟩

private theorem chain {a b c : BitStackConfig 2897 50} {s t : ℕ}
    (h₁ : bitStackRun binaryWeightPrepareProgram s a = b)
    (h₂ : bitStackRun binaryWeightPrepareProgram t b = c) :
    bitStackRun binaryWeightPrepareProgram (t+s) a = c := by rw [run_add,h₁,h₂]

private theorem payoff_budget_bound (ns ds ks : List Bool) (W : ℕ)
    (hw : ns.length+ds.length+ks.length+binaryLSBValue ks+2 ≤ 2*W) :
    binaryZeroTailPayoffBudget ns ds ks+1 ≤ 33554432*(binaryLSBValue ks+1)*W^2+1 := by
  unfold binaryZeroTailPayoffBudget
  have hp : (ns.length+ds.length+ks.length+binaryLSBValue ks+2)^2 ≤ 4*W^2 := by
    have hh := Nat.mul_le_mul hw hw
    nlinarith only [hh]
  have hm := Nat.mul_le_mul_left (8388608*(binaryLSBValue ks+1)) hp
  nlinarith only [hm]

private theorem staged (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool) :
    ∃ t ≤ binaryWeightPrepareBudget v ks, bitStackRun binaryWeightPrepareProgram t
      (binaryWeightPrepareInput sign v ks) = binaryWeightPrepareOutput sign v ks := by
  let T1 := weightPrepareTail1 v
  let T0 := weightPrepareTail0 v
  let a := weightPrepareReference v ks 0
  let b := weightPrepareReference v ks 1
  let M := (v 0).length+(v 1).length+(v 2).length
  let k := binaryLSBValue ks
  let W := M+ks.length+k+3
  have hND0 : binaryLSBValue (v 1) ≤ binaryLSBValue T0.bits := by
    rw [binary_lsb_value_bits]
    dsimp [T0,weightPrepareTail0,weightPrepareTail1]
    omega
  have hND1 : binaryLSBValue (v 2) ≤ binaryLSBValue T1.bits := by
    rw [binary_lsb_value_bits]
    dsimp [T1,weightPrepareTail1]
    omega
  obtain ⟨t0,ht0,e0⟩ := call_copyC0 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee0 : bitStackRun binaryWeightPrepareProgram t0
      (cfg 0 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 9 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (sign 0::v 0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e0
  have e1 := dropC0 (sign 0) (v 0) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  obtain ⟨t2,ht2,e2⟩ := call_copyC1 (sign 1::v 1) (sign 0::v 0) (sign 2::v 2) (ks) (v 0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee2 : bitStackRun binaryWeightPrepareProgram t2
      (cfg 10 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 19 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (sign 1::v 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e2
  have e3 := dropC1 (sign 1) (v 1) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  obtain ⟨t4,ht4,e4⟩ := call_copyC2 (sign 2::v 2) (sign 0::v 0) (sign 1::v 1) (ks) (v 0) (v 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee4 : bitStackRun binaryWeightPrepareProgram t4
      (cfg 20 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 29 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (sign 2::v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e4
  have e5 := dropC2 (sign 2) (v 2) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  obtain ⟨t6,ht6,e6⟩ := call_copyW0 (v 0) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee6 : bitStackRun binaryWeightPrepareProgram t6
      (cfg 30 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 39 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (v 0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e6
  obtain ⟨t7,ht7,e7⟩ := call_copyW2 (v 2) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (v 0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee7 : bitStackRun binaryWeightPrepareProgram t7
      (cfg 39 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (v 0) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 48 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (v 0) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e7
  obtain ⟨t8,ht8,e8⟩ := call_tail1 (v 0) (v 2) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee8 : bitStackRun binaryWeightPrepareProgram t8
      (cfg 48 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (v 0) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 66 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [T1,weightPrepareTail1,binary_lsb_value_bits] using e8
  obtain ⟨t9,ht9,e9⟩ := call_copyT1 (T1.bits) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee9 : bitStackRun binaryWeightPrepareProgram t9
      (cfg 66 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 75 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e9
  obtain ⟨t10,ht10,e10⟩ := call_copyW1 (v 1) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 2) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee10 : bitStackRun binaryWeightPrepareProgram t10
      (cfg 75 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 84 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (T1.bits) (v 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    exact e10
  obtain ⟨t11,ht11,e11⟩ := call_tail0 (T1.bits) (v 1) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee11 : bitStackRun binaryWeightPrepareProgram t11
      (cfg 84 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) ([]) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (T1.bits) (v 1) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 102 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) (T0.bits) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [T0,T1,weightPrepareTail0,weightPrepareTail1,binary_lsb_value_bits] using e11
  obtain ⟨t12,ht12,e12⟩ := call_first (v 1) (T0.bits) (ks) (hND0) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (v 0) (v 2) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee12 : bitStackRun binaryWeightPrepareProgram t12
      (cfg 102 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) (T0.bits) (T1.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1499 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) (T0.bits) (T1.bits) (a.tapes 1) (a.tapes 3) (a.tapes 4) (a.tapes 5) (a.tapes 6) (a.tapes 7) (a.tapes 8) (a.tapes 9) (a.tapes 26) (a.tapes 27) (a.tapes 28) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [a,weightPrepareReference,if_pos (show (0 : Fin 2)=0 by rfl),ite_true,
      binaryZeroTailPayoffOutput,Matrix.cons_val,T0] using e12
  obtain ⟨t13,ht13,e13⟩ := call_second (v 2) (T1.bits) (ks) (hND1) (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (v 0) (v 1) (T0.bits) (a.tapes 1) (a.tapes 3) (a.tapes 4) (a.tapes 5) (a.tapes 6) (a.tapes 7) (a.tapes 8) (a.tapes 9) (a.tapes 26) (a.tapes 27) (a.tapes 28)
  have ee13 : bitStackRun binaryWeightPrepareProgram t13
      (cfg 1499 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) (T0.bits) (T1.bits) (a.tapes 1) (a.tapes 3) (a.tapes 4) (a.tapes 5) (a.tapes 6) (a.tapes 7) (a.tapes 8) (a.tapes 9) (a.tapes 26) (a.tapes 27) (a.tapes 28) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 2896 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) (T0.bits) (T1.bits) (a.tapes 1) (a.tapes 3) (a.tapes 4) (a.tapes 5) (a.tapes 6) (a.tapes 7) (a.tapes 8) (a.tapes 9) (a.tapes 26) (a.tapes 27) (a.tapes 28) (b.tapes 1) (b.tapes 3) (b.tapes 4) (b.tapes 5) (b.tapes 6) (b.tapes 7) (b.tapes 8) (b.tapes 9) (b.tapes 26) (b.tapes 27) (b.tapes 28) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [b,weightPrepareReference,if_neg (show (1 : Fin 2)≠0 by decide),ite_false,
      binaryZeroTailPayoffOutput,Matrix.cons_val,T1] using e13
  have hwidths := tail_widths v
  have hT1 : T1.bits.length ≤ M+1 := hwidths.1
  have hT0 : T0.bits.length ≤ M+2 := hwidths.2
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W^2 := by nlinarith [Nat.mul_le_mul_left W hW]
  have hM : M ≤ W := by dsimp [W]; omega
  have hb12 : t12 ≤ 33554432*(k+1)*W^2+1 := ht12.trans
    (payoff_budget_bound (v 1) T0.bits ks W (by dsimp [W,M]; omega))
  have hb13 : t13 ≤ 33554432*(k+1)*W^2+1 := ht13.trans
    (payoff_budget_bound (v 2) T1.bits ks W (by dsimp [W,M]; omega))
  have hbSigned : t0+t2+t4 ≤ 5*M+24 := by
    simp only [List.length_cons] at ht0 ht2 ht4
    dsimp only [M]
    omega
  have hbCopies : t6+t7+t9+t10 ≤ 10*M+17 := by dsimp only [M] at *; omega
  have hbAdds : t8+t11 ≤ 10*M+19 := by
    have hmax0 : max (v 0).length (v 2).length ≤ M := max_le (by dsimp [M]; omega) (by dsimp [M]; omega)
    have hmax1 : max T1.bits.length (v 1).length ≤ M+1 := max_le hT1 (by dsimp [M]; omega)
    omega
  let total := (t13+(t12+(t11+(t10+(t9+(t8+(t7+(t6+(1+(t4+(1+(t2+(1+t0)))))))))))))
  have hbudget : total ≤ binaryWeightPrepareBudget v ks := by
    change total ≤ 134217728*(k+1)*W^2
    have hbase : W^2 ≤ (k+1)*W^2 := by nlinarith only [Nat.zero_le k,Nat.zero_le (W^2)]
    dsimp only [total]
    nlinarith only [hb12,hb13,hbSigned,hbCopies,hbAdds,hbase,hM,hW,hW2]
  have he := (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain ee0 e1) ee2) e3) ee4) e5) ee6) ee7) ee8) ee9) ee10) ee11) ee12) ee13)
  have hin : binaryWeightPrepareInput sign v ks = cfg 0 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by rw [cfg_vector]; rfl
  have hout : cfg 2896 (sign 0::v 0) (sign 1::v 1) (sign 2::v 2) (ks) (v 0) (v 1) (v 2) (T0.bits) (T1.bits) (a.tapes 1) (a.tapes 3) (a.tapes 4) (a.tapes 5) (a.tapes 6) (a.tapes 7) (a.tapes 8) (a.tapes 9) (a.tapes 26) (a.tapes 27) (a.tapes 28) (b.tapes 1) (b.tapes 3) (b.tapes 4) (b.tapes 5) (b.tapes 6) (b.tapes 7) (b.tapes 8) (b.tapes 9) (b.tapes 26) (b.tapes 27) (b.tapes 28) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) = binaryWeightPrepareOutput sign v ks := by rw [cfg_vector]; rfl
  rw [← hin,hout] at he
  exact ⟨total,hbudget,he⟩

private def reference_cs (v : Fin 3 → List Bool) (ks : List Bool) (j : Fin 2) : ℚ × ℚ :=
  let a := weightPrepareReference v ks j
  ((binaryLSBValue (a.tapes 26) : ℚ)/(binaryLSBValue (a.tapes 28) : ℚ),
    (binaryLSBValue (a.tapes 27) : ℚ)/(binaryLSBValue (a.tapes 28) : ℚ))

private theorem payoff_nat_data (N D k : ℕ) (hND : N ≤ D) :
    let w := integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k
    0 < w.den.toNat ∧
    ((w.cosine.toNat : ℚ)/(w.den.toNat : ℚ),(w.sine.toNat : ℚ)/(w.den.toNat : ℚ)) =
      rationalPayoffCS ((N : ℚ)/(D : ℚ)) k := by
  let w := integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k
  have hn : 0 ≤ w.cosine ∧ 0 ≤ w.sine ∧ 0 ≤ w.den := by
    have hi := zero_tail_payoff_machine_outputs N D k hND
    generalize hr : bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
      (binaryZeroTailPayoffInput N.bits D.bits k.bits) = actual at hi
    have hC := congrArg (fun t : ℤ × ℤ × ℤ => t.1) hi
    have hS := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) hi
    have hV := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) hi
    dsimp only at hC hS hV
    exact ⟨hC ▸ Int.natCast_nonneg _,hS ▸ Int.natCast_nonneg _,hV ▸ Int.natCast_nonneg _⟩
  have hD : 0 < zeroTailPayoffDen D := by unfold zeroTailPayoffDen; split_ifs <;> omega
  have hg := integer_dyadic_generated_consumers.2.1 (N : ℤ) (zeroTailPayoffDen D) k hD
  have hratio : (N : ℚ)/(zeroTailPayoffDen D : ℚ) = (N : ℚ)/(D : ℚ) := by
    by_cases hd : D=0
    · have hn : N=0 := by omega
      simp [hn]
    · simp only [zeroTailPayoffDen,if_neg hd]
  have hC : (w.cosine.toNat : ℚ) = (w.cosine : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn.1
  have hS : (w.sine.toNat : ℚ) = (w.sine : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn.2.1
  have hV : (w.den.toNat : ℚ) = (w.den : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn.2.2
  refine ⟨?_,?_⟩
  · exact_mod_cast (show (0 : ℤ) < (w.den.toNat : ℤ) by
      rw [Int.toNat_of_nonneg hn.2.2]; exact hg.1)
  · rw [hC,hS,hV]
    simpa only [integerDyadicPayoffValue,Int.cast_natCast,hratio] using hg.2.1

private theorem reference_spec (v : Fin 3 → List Bool) (ks : List Bool) (j : Fin 2) :
    0 < binaryLSBValue ((weightPrepareReference v ks j).tapes 28) ∧
    reference_cs v ks j = rationalPayoffCS
      (((if j=0 then binaryLSBValue (v 1) else binaryLSBValue (v 2) : ℕ) : ℚ)/
        ((if j=0 then weightPrepareTail0 v else weightPrepareTail1 v : ℕ) : ℚ))
      (binaryLSBValue ks) := by
  fin_cases j
  · have h := payoff_nat_data (binaryLSBValue (v 1)) (weightPrepareTail0 v) (binaryLSBValue ks)
      (by dsimp [weightPrepareTail0,weightPrepareTail1]; omega)
    simpa [reference_cs,weightPrepareReference,binaryZeroTailPayoffOutput,binary_lsb_value_bits] using h
  · have h := payoff_nat_data (binaryLSBValue (v 2)) (weightPrepareTail1 v) (binaryLSBValue ks)
      (by dsimp [weightPrepareTail1]; omega)
    simpa [reference_cs,weightPrepareReference,binaryZeroTailPayoffOutput,binary_lsb_value_bits] using h

private theorem output_first_view (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool)
    (i : Fin 32) :
    (binaryWeightPrepareOutput sign v ks).tapes (reservedPorts weightPrepareFirst i) =
      (weightPrepareReference v ks 0).tapes i := by
  fin_cases i <;> rfl

private theorem output_second_view (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool)
    (i : Fin 32) :
    (binaryWeightPrepareOutput sign v ks).tapes (reservedPorts weightPrepareSecond i) =
      (weightPrepareReference v ks 1).tapes i := by
  fin_cases i <;> rfl

private theorem output_read_cs (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool)
    (j : Fin 2) : weightPrepareReadCS (binaryWeightPrepareOutput sign v ks) j = reference_cs v ks j := by
  fin_cases j <;> rfl

private theorem abs_signed (nn : Bool) (xs : List Bool) :
    |(binarySignedValue nn xs : ℚ)| = (binaryLSBValue xs : ℚ) := by
  cases nn <;> simp [binarySignedValue,abs_of_nonneg (show (0 : ℚ) ≤ binaryLSBValue xs by positivity)]

private theorem weights_ratio (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (j : Fin 2) :
    let w := rationalRescaledWeights (binarySignedValue (sign 0) (v 0) : ℚ)
      (binarySignedValue (sign 1) (v 1) : ℚ) (binarySignedValue (sign 2) (v 2) : ℚ)
    rationalWeightRatio w j =
      (((if j=0 then binaryLSBValue (v 1) else binaryLSBValue (v 2) : ℕ) : ℚ)/
        ((if j=0 then weightPrepareTail0 v else weightPrepareTail1 v : ℕ) : ℚ)) := by
  fin_cases j <;>
    simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,
      abs_signed,weightPrepareTail0,weightPrepareTail1,Nat.cast_add,add_comm,add_left_comm]

private theorem signed_encoding (C : ℤ) :
    binarySignedValue (decide (C<0)) C.natAbs.bits = C := by
  cases C with
  | ofNat n => simp [binarySignedValue,binary_lsb_value_bits]
  | negSucc n =>
      simp [binarySignedValue,binary_lsb_value_bits]
      omega

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 2897) (ports : Fin k ↪ Fin 49)
    (target : Fin 2897) (pc : Fin s) (i : Fin 50) (b : Bool) (next : Fin 2897)
    (hi : weightPrepareBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 49 := by
  cases hp : P pc with
  | halt => simp [weightPrepareBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [weightPrepareBlock,hp,mapInstruction] at hi
  | push j bit dest =>
      simp only [weightPrepareBlock,hp,mapInstruction] at hi
      cases hi
      exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryWeightPrepareProgram := by
  intro pc i b next hi
  unfold binaryWeightPrepareProgram at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val = 9
    · rw [if_pos h1] at hi
      cases hi
    · rw [if_neg h1] at hi
      by_cases h2 : pc.val < 19
      · rw [dif_pos h2] at hi
        exact block_no_push _ _ _ _ _ _ _ _ _ hi
      · rw [dif_neg h2] at hi
        by_cases h3 : pc.val = 19
        · rw [if_pos h3] at hi
          cases hi
        · rw [if_neg h3] at hi
          by_cases h4 : pc.val < 29
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val = 29
            · rw [if_pos h5] at hi
              cases hi
            · rw [if_neg h5] at hi
              by_cases h6 : pc.val < 39
              · rw [dif_pos h6] at hi
                exact block_no_push _ _ _ _ _ _ _ _ _ hi
              · rw [dif_neg h6] at hi
                by_cases h7 : pc.val < 48
                · rw [dif_pos h7] at hi
                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                · rw [dif_neg h7] at hi
                  by_cases h8 : pc.val < 66
                  · rw [dif_pos h8] at hi
                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                  · rw [dif_neg h8] at hi
                    by_cases h9 : pc.val < 75
                    · rw [dif_pos h9] at hi
                      exact block_no_push _ _ _ _ _ _ _ _ _ hi
                    · rw [dif_neg h9] at hi
                      by_cases h10 : pc.val < 84
                      · rw [dif_pos h10] at hi
                        exact block_no_push _ _ _ _ _ _ _ _ _ hi
                      · rw [dif_neg h10] at hi
                        by_cases h11 : pc.val < 102
                        · rw [dif_pos h11] at hi
                          exact block_no_push _ _ _ _ _ _ _ _ _ hi
                        · rw [dif_neg h11] at hi
                          by_cases h12 : pc.val < 1499
                          · rw [dif_pos h12] at hi
                            exact block_no_push _ _ _ _ _ _ _ _ _ hi
                          · rw [dif_neg h12] at hi
                            by_cases h13 : pc.val < 2896
                            · rw [dif_pos h13] at hi
                              exact block_no_push _ _ _ _ _ _ _ _ _ hi
                            · rw [dif_neg h13] at hi
                              cases hi

/-- All original signed inputs, weights/tails, two full records and source work. -/
theorem binary_weight_prepare_execution : BinaryWeightPrepareContract := by
  intro sign v ks fuel input run a b
  obtain ⟨t,ht,he⟩ := staged sign v ks
  have hactual : bitStackRun binaryWeightPrepareProgram fuel input = run := rfl
  have hrun : run = binaryWeightPrepareOutput sign v ks := by
    change bitStackRun binaryWeightPrepareProgram fuel input = _
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryWeightPrepareProgram _ rfl _
  have hs := fresh_and_space 2897 49 binaryWeightPrepareProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input =
      (v 0).length+(v 1).length+(v 2).length+3+ks.length := by
    have hpoint : ∀ i : Fin 50, (input.tapes i).length =
        (if i=0 then (v 0).length+1 else 0)+(if i=1 then (v 1).length+1 else 0)+
        (if i=2 then (v 2).length+1 else 0)+(if i=3 then ks.length else 0) := by
      intro i
      fin_cases i <;> simp [input,binaryWeightPrepareInput]
    unfold bitStackStoredBits
    simp_rw [hpoint]
    simp [Finset.sum_add_distrib,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    omega
  with_reducible refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; exact output_first_view sign v ks
  · rw [hrun]; exact output_second_view sign v ks
  · rw [hrun]
    change 0 < binaryLSBValue ((weightPrepareReference v ks 0).tapes 28)
    exact (reference_spec v ks 0).1
  · rw [hrun]
    change 0 < binaryLSBValue ((weightPrepareReference v ks 1).tapes 28)
    exact (reference_spec v ks 1).1
  · rw [hrun]
    intro i hi
    fin_cases i <;> first | rfl | (dsimp only at hi; omega)
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hactual,hrun]
    exact run_halt binaryWeightPrepareProgram _ rfl _
  · intro j; exact (hs j).1
  · intro j hj
    have h := (hs j).2
    rw [hinitial] at h
    exact h.trans (Nat.add_le_add_left hj _)

/-- The actually produced pairs are the original two native label data. -/
theorem weight_prepare_machine_data : WeightPrepareRawConsumer := by
  intro sign v ks
  have h := binary_weight_prepare_execution sign v ks
  dsimp (config := {proj := false}) only [BinaryWeightPrepareContract] at h
  dsimp (config := {proj := false}) only
  generalize hr : bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v ks)
    (binaryWeightPrepareInput sign v ks) = actual at h ⊢
  intro j
  let w := rationalRescaledWeights (binarySignedValue (sign 0) (v 0) : ℚ)
    (binarySignedValue (sign 1) (v 1) : ℚ) (binarySignedValue (sign 2) (v 2) : ℚ)
  have hCS : weightPrepareReadCS actual j = rationalPayoffCS (rationalWeightRatio w j) (binaryLSBValue ks) := by
    rw [h.1,output_read_cs,weights_ratio]
    exact (reference_spec v ks j).2
  with_reducible refine ⟨hCS,?_⟩
  have hd := congrArg (fun cs : ℚ × ℚ => rationalThreeLabelRotationData j cs.1 cs.2) hCS
  simpa only [rationalThreeLabelGateData] using hd

/-- Every integer coefficient triple, including the all-zero table. -/
theorem weight_prepare_machine_all_int : WeightPrepareAllIntConsumer := by
  intro C k
  let sign := fun i : Fin 3 => decide (C i<0)
  let v := fun i : Fin 3 => (C i).natAbs.bits
  have h := weight_prepare_machine_data sign v k.bits
  dsimp (config := {proj := false}) only [WeightPrepareRawConsumer] at h
  dsimp (config := {proj := false}) only
  generalize hr : bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v k.bits)
    (binaryWeightPrepareInput sign v k.bits) = actual at h ⊢
  have hw : rationalRescaledWeights (binarySignedValue (sign 0) (v 0) : ℚ)
      (binarySignedValue (sign 1) (v 1) : ℚ) (binarySignedValue (sign 2) (v 2) : ℚ) =
      rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ) := by
    change rationalRescaledWeights (binarySignedValue (decide (C 0<0)) (C 0).natAbs.bits : ℚ)
      (binarySignedValue (decide (C 1<0)) (C 1).natAbs.bits : ℚ)
      (binarySignedValue (decide (C 2<0)) (C 2).natAbs.bits : ℚ) = _
    rw [signed_encoding,signed_encoding,signed_encoding]
  rw [hw,binary_lsb_value_bits] at h
  with_reducible exact h

/-- G94: complete two-record preparation data producer and original matrices. -/
theorem binary_stack_weight_prepare_execution : BinaryWeightPreparePackage :=
  ⟨binary_weight_prepare_execution,weight_prepare_machine_data,weight_prepare_machine_all_int⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

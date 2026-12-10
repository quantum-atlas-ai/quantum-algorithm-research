import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPayoffModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual two-bisection payoff production, with all copies, arithmetic and
stage exits paid. The probability-domain guards are raw-source predicates;
no endpoints, scales, complement or arithmetic width bounds are free inputs. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
attribute [local instance] payoffStacks_neZero
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) : Fin 29 → List Bool := fun i => match i.val with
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
  | _ => a28
private def cfg (pc : Fin 1365) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) : BitStackConfig 1365 30 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28) []⟩
private theorem cfg_vector (pc : Fin 1365) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    cfg pc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 30 → List Bool => (⟨pc,ts⟩ : BitStackConfig 1365 30))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1365) (ports : Fin k ↪ Fin 29)
    (target : Fin 1365) (i : Fin s) :
    payoffBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (payoffPC offset h) (reservedPorts ports) (P i) := by
  unfold payoffBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 1365) (port : Fin k ↪ Fin 29) (target : Fin 1365)
    (spec : FragmentSpec P binaryPayoffProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 29 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 1365 30) (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 1365 30) = b) :
    ∃ t ≤ budget+1, bitStackRun binaryPayoffProgram t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 1365 k 29 P binaryPayoffProgram
    pc port (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_first : FragmentSpec binaryBisectionProgram binaryPayoffProgram
    (payoffPC 0 (by decide)) payoffFirst (fun _ => paidJump 471) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨0+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_pos (show 0+i.val < 471 by omega)]
  simpa only [Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel_left] using
    block_spec binaryBisectionProgram 0 (by decide) payoffFirst 471 i

private theorem call_first (ns ds ks : List Bool) (a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
    ∃ t ≤ (binaryBisectionBudget ns ds ks)+1, bitStackRun binaryPayoffProgram t
      (cfg 0 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 471 (ns) (ds) (ks) ([]) (bisectionScaleTape (binaryLSBValue ks)) ([]) (z.low.toNat.bits) (z.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  dsimp only
  let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
  let f := frame (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffFirst (binaryBisectionInput ns ds ks).tapes f = f := by
    have hv : (binaryBisectionInput ns ds ks).tapes = fun i => f (payoffFirst i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f = frame (ns) (ds) (ks) ([]) (bisectionScaleTape (binaryLSBValue ks)) ([]) (z.low.toNat.bits) (z.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 0
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 1
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 2
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 3
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 4
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 5
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 6
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 7
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 8
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 9
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 10
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 11
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 12
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 13
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 14
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 15
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 16
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 17
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 18
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 19
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 20
    · exact framed_at payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 21
    · exact framed_off payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 22 (by decide)
    · exact framed_off payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 23 (by decide)
    · exact framed_off payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 24 (by decide)
    · exact framed_off payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 25 (by decide)
    · exact framed_off payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 26 (by decide)
    · exact framed_off payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 27 (by decide)
    · exact framed_off payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 0 (by decide)) payoffFirst (binaryBisectionInput ns ds ks) f = cfg 0 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨471,Fin.snoc (framedTapes payoffFirst (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 471 (ns) (ds) (ks) ([]) (bisectionScaleTape (binaryLSBValue ks)) ([]) (z.low.toNat.bits) (z.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_bisection_execution ns ds ks
  dsimp only at hc
  exact @paid_call 471 22 binaryBisectionProgram (payoffPC 0 (by decide))
    payoffFirst 471 spec_first (binaryBisectionInput ns ds ks) (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat) f (binaryBisectionBudget ns ds ks) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyD : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 471 (by decide)) payoffCopyD (fun _ => paidJump 480) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨471+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 471+i.val < 471 by omega)]
  rw [dif_pos (show 471+i.val < 480 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 471 (by decide) payoffCopyD 480 i

private theorem call_copyD (xs : List Bool) (a0 a2 a3 a4 a5 a6 a7 a8 a9 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 471 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 480 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyD (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyD (binaryCopyOutput xs).tapes f = frame (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_at payoffCopyD (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at payoffCopyD (binaryCopyOutput xs).tapes f 1
    · exact framed_at payoffCopyD (binaryCopyOutput xs).tapes f 2
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyD (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 471 (by decide)) payoffCopyD (binaryCopyInput xs) f = cfg 471 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨480,Fin.snoc (framedTapes payoffCopyD (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 480 (a0) (xs) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 471 (by decide))
    payoffCopyD 480 spec_copyD (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyN : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 480 (by decide)) payoffCopyN (fun _ => paidJump 489) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨480+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 480+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 480+i.val < 480 by omega)]
  rw [dif_pos (show 480+i.val < 489 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 480 (by decide) payoffCopyN 489 i

private theorem call_copyN (xs : List Bool) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 480 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 489 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (xs) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyN (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyN i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyN (binaryCopyOutput xs).tapes f = frame (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (xs) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_at payoffCopyN (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_at payoffCopyN (binaryCopyOutput xs).tapes f 2
    · exact framed_at payoffCopyN (binaryCopyOutput xs).tapes f 1
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyN (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 480 (by decide)) payoffCopyN (binaryCopyInput xs) f = cfg 480 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨489,Fin.snoc (framedTapes payoffCopyN (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 489 (xs) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (xs) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 480 (by decide))
    payoffCopyN 489 spec_copyN (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_complement : FragmentSpec binaryStackSubProgram binaryPayoffProgram
    (payoffPC 489 (by decide)) payoffComplement (fun _ => paidJump 507) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨489+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 489+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 489+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 489+i.val < 489 by omega)]
  rw [dif_pos (show 489+i.val < 507 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackSubProgram 489 (by decide) payoffComplement 507 i

private theorem call_complement (xs ys : List Bool) (a0 a1 a2 a4 a5 a6 a7 a8 a9 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+3)+1, bitStackRun binaryPayoffProgram t
      (cfg 489 (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 507 (a0) (a1) (a2) ((binaryLSBValue xs-binaryLSBValue ys).bits) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffComplement (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (payoffComplement i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) ((binaryLSBValue xs-binaryLSBValue ys).bits) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_at payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 3
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 7 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 8 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_at payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 0
    · exact framed_at payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 2
    · exact framed_at payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 1
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 20 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 21 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 22 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 23 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 24 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 25 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 26 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 27 (by decide)
    · exact framed_off payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 489 (by decide)) payoffComplement (binaryStackArithmeticInput xs ys) f = cfg 489 (a0) (a1) (a2) ([]) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨507,Fin.snoc (framedTapes payoffComplement (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 507 (a0) (a1) (a2) ((binaryLSBValue xs-binaryLSBValue ys).bits) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.2 xs ys
  dsimp only at hc
  exact @paid_call 18 4 binaryStackSubProgram (payoffPC 489 (by decide))
    payoffComplement 507 spec_complement (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)) f (5*max xs.length ys.length+3) hc.1 (by rfl) _ _ hin hout

private theorem spec_second : FragmentSpec binaryBisectionProgram binaryPayoffProgram
    (payoffPC 507 (by decide)) payoffSecond (fun _ => paidJump 978) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨507+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 507+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 507+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 507+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 507+i.val < 507 by omega)]
  rw [dif_pos (show 507+i.val < 978 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryBisectionProgram 507 (by decide) payoffSecond 978 i

private theorem call_second (ns ds ks : List Bool) (a0 a4 a6 a7 a26 a27 a28 : List Bool) :
    let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
    ∃ t ≤ (binaryBisectionBudget ns ds ks)+1, bitStackRun binaryPayoffProgram t
      (cfg 507 (a0) (ds) (ks) (ns) (a4) ([]) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a26) (a27) (a28)) = cfg 978 (a0) (ds) (ks) (ns) (a4) (bisectionScaleTape (binaryLSBValue ks)) (a6) (a7) (z.low.toNat.bits) (z.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a26) (a27) (a28) := by
  dsimp only
  let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) (binaryLSBValue ks)
  let f := frame (a0) (ds) (ks) (ns) (a4) ([]) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a26) (a27) (a28)
  have hf : framedTapes payoffSecond (binaryBisectionInput ns ds ks).tapes f = f := by
    have hv : (binaryBisectionInput ns ds ks).tapes = fun i => f (payoffSecond i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f = frame (a0) (ds) (ks) (ns) (a4) (bisectionScaleTape (binaryLSBValue ks)) (a6) (a7) (z.low.toNat.bits) (z.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 0 (by decide)
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 1
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 2
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 0
    · exact framed_off payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 4 (by decide)
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 4
    · exact framed_off payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 6 (by decide)
    · exact framed_off payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 7 (by decide)
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 6
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 7
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 3
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 5
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 8
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 9
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 10
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 11
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 12
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 13
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 14
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 15
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 16
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 17
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 18
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 19
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 20
    · exact framed_at payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 21
    · exact framed_off payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 26 (by decide)
    · exact framed_off payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 27 (by decide)
    · exact framed_off payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 507 (by decide)) payoffSecond (binaryBisectionInput ns ds ks) f = cfg 507 (a0) (ds) (ks) (ns) (a4) ([]) (a6) (a7) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨978,Fin.snoc (framedTapes payoffSecond (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 978 (a0) (ds) (ks) (ns) (a4) (bisectionScaleTape (binaryLSBValue ks)) (a6) (a7) (z.low.toNat.bits) (z.high.toNat.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_bisection_execution ns ds ks
  dsimp only at hc
  exact @paid_call 471 22 binaryBisectionProgram (payoffPC 507 (by decide))
    payoffSecond 978 spec_second (binaryBisectionInput ns ds ks) (binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat) f (binaryBisectionBudget ns ds ks) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyF : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 978 (by decide)) payoffCopyF (fun _ => paidJump 987) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨978+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 978+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 978+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 978+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 978+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 978+i.val < 978 by omega)]
  rw [dif_pos (show 978+i.val < 987 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 978 (by decide) payoffCopyF 987 i

private theorem call_copyF (xs : List Bool) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 978 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 987 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyF (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyF i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyF (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_at payoffCopyF (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at payoffCopyF (binaryCopyOutput xs).tapes f 1
    · exact framed_at payoffCopyF (binaryCopyOutput xs).tapes f 2
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyF (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 978 (by decide)) payoffCopyF (binaryCopyInput xs) f = cfg 978 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨987,Fin.snoc (framedTapes payoffCopyF (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 987 (a0) (a1) (a2) (a3) (xs) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 978 (by decide))
    payoffCopyF 987 spec_copyF (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyY : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 987 (by decide)) payoffCopyY (fun _ => paidJump 996) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨987+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 987+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 987+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 987+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 987+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 987+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 987+i.val < 987 by omega)]
  rw [dif_pos (show 987+i.val < 996 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 987 (by decide) payoffCopyY 996 i

private theorem call_copyY (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 987 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 996 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) ([]) (xs) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyY (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyY i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyY (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) ([]) (xs) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_at payoffCopyY (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_at payoffCopyY (binaryCopyOutput xs).tapes f 2
    · exact framed_at payoffCopyY (binaryCopyOutput xs).tapes f 1
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyY (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 987 (by decide)) payoffCopyY (binaryCopyInput xs) f = cfg 987 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨996,Fin.snoc (framedTapes payoffCopyY (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 996 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (xs) (a9) (a10) ([]) (xs) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 987 (by decide))
    payoffCopyY 996 spec_copyY (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_addR : FragmentSpec binaryStackAddProgram binaryPayoffProgram
    (payoffPC 996 (by decide)) payoffAddR (fun _ => paidJump 1014) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨996+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 996+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 996+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 996+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 996+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 996+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 996+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 996+i.val < 996 by omega)]
  rw [dif_pos (show 996+i.val < 1014 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 996 (by decide) payoffAddR 1014 i

private theorem call_addR (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryPayoffProgram t
      (cfg 996 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) ([]) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1014 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) ([]) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffAddR (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (payoffAddR i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 7 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 8 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_at payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_at payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
    · exact framed_at payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_at payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 20 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 21 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 22 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 23 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 24 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 25 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 26 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 27 (by decide)
    · exact framed_off payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 996 (by decide)) payoffAddR (binaryStackArithmeticInput xs ys) f = cfg 996 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) ([]) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1014,Fin.snoc (framedTapes payoffAddR (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1014 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) ((binaryLSBValue xs+binaryLSBValue ys).bits) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  dsimp only at hc
  exact @paid_call 18 4 binaryStackAddProgram (payoffPC 996 (by decide))
    payoffAddR 1014 spec_addR (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyX : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 1014 (by decide)) payoffCopyX (fun _ => paidJump 1023) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1014+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1014+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1014+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1014+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1014+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1014+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1014+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1014+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1014+i.val < 1014 by omega)]
  rw [dif_pos (show 1014+i.val < 1023 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1014 (by decide) payoffCopyX 1023 i

private theorem call_copyX (xs : List Bool) (a0 a1 a2 a3 a4 a5 a7 a8 a9 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1014 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1023 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyX (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyX i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyX (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at payoffCopyX (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at payoffCopyX (binaryCopyOutput xs).tapes f 1
    · exact framed_at payoffCopyX (binaryCopyOutput xs).tapes f 2
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyX (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1014 (by decide)) payoffCopyX (binaryCopyInput xs) f = cfg 1014 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1023,Fin.snoc (framedTapes payoffCopyX (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1023 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 1014 (by decide))
    payoffCopyX 1023 spec_copyX (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_mulM : FragmentSpec binaryStackMulProgram binaryPayoffProgram
    (payoffPC 1023 (by decide)) payoffMulM (fun _ => paidJump 1112) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1023+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1023+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1023+i.val < 1023 by omega)]
  rw [dif_pos (show 1023+i.val < 1112 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackMulProgram 1023 (by decide) payoffMulM 1112 i

private theorem call_mulM (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a7 a8 a9 a13 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (64*(xs.length+ys.length+1)^2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1023 (a0) (a1) (a2) (a3) (a4) (a5) (ys) (a7) (a8) (a9) (xs) ([]) ([]) (a13) ([]) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1112 (a0) (a1) (a2) (a3) (a4) (a5) (ys) (a7) (a8) (a9) ([]) ([]) ([]) (a13) ((binaryLSBValue xs*binaryLSBValue ys).bits) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (ys) (a7) (a8) (a9) (xs) ([]) ([]) (a13) ([]) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffMulM (binaryStackMulInput xs ys).tapes f = f := by
    have hv : (binaryStackMulInput xs ys).tapes = fun i => f (payoffMulM i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffMulM (binaryStackMulOutput xs ys).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (ys) (a7) (a8) (a9) ([]) ([]) ([]) (a13) ((binaryLSBValue xs*binaryLSBValue ys).bits) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 0 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 1 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 2 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 3 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 4 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 5 (by decide)
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 1
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 7 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 8 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 9 (by decide)
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 0
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 6
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 2
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 13 (by decide)
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 3
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 4
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 5
    · exact framed_at payoffMulM (binaryStackMulOutput xs ys).tapes f 7
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 18 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 19 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 20 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 21 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 22 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 23 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 24 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 25 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 26 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 27 (by decide)
    · exact framed_off payoffMulM (binaryStackMulOutput xs ys).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1023 (by decide)) payoffMulM (binaryStackMulInput xs ys) f = cfg 1023 (a0) (a1) (a2) (a3) (a4) (a5) (ys) (a7) (a8) (a9) (xs) ([]) ([]) (a13) ([]) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1112,Fin.snoc (framedTapes payoffMulM (binaryStackMulOutput xs ys).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1112 (a0) (a1) (a2) (a3) (a4) (a5) (ys) (a7) (a8) (a9) ([]) ([]) ([]) (a13) ((binaryLSBValue xs*binaryLSBValue ys).bits) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_multiplication_execution xs ys
  dsimp only at hc
  exact @paid_call 89 8 binaryStackMulProgram (payoffPC 1023 (by decide))
    payoffMulM 1112 spec_mulM (binaryStackMulInput xs ys) (binaryStackMulOutput xs ys) f (64*(xs.length+ys.length+1)^2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyR : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 1112 (by decide)) payoffCopyR (fun _ => paidJump 1121) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1112+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1112+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1112+i.val < 1112 by omega)]
  rw [dif_pos (show 1112+i.val < 1121 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1112 (by decide) payoffCopyR 1121 i

private theorem call_copyR (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a12 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1112 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1121 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyR (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyR i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyR (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at payoffCopyR (binaryCopyOutput xs).tapes f 1
    · exact framed_at payoffCopyR (binaryCopyOutput xs).tapes f 2
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_at payoffCopyR (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyR (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1112 (by decide)) payoffCopyR (binaryCopyInput xs) f = cfg 1112 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1121,Fin.snoc (framedTapes payoffCopyR (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1121 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 1112 (by decide))
    payoffCopyR 1121 spec_copyR (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_mulR : FragmentSpec binaryStackMulProgram binaryPayoffProgram
    (payoffPC 1121 (by decide)) payoffMulR (fun _ => paidJump 1210) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1121+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1121+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 1112 by omega)]
  rw [dif_neg (show ¬ 1121+i.val < 1121 by omega)]
  rw [dif_pos (show 1121+i.val < 1210 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackMulProgram 1121 (by decide) payoffMulR 1210 i

private theorem call_mulR (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a14 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (64*(xs.length+ys.length+1)^2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1121 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) ([]) (ys) (a14) ([]) ([]) ([]) ([]) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1210 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (ys) (a14) ([]) ([]) ([]) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) ([]) (ys) (a14) ([]) ([]) ([]) ([]) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffMulR (binaryStackMulInput xs ys).tapes f = f := by
    have hv : (binaryStackMulInput xs ys).tapes = fun i => f (payoffMulR i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffMulR (binaryStackMulOutput xs ys).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (ys) (a14) ([]) ([]) ([]) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 0 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 1 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 2 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 3 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 4 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 5 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 6 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 7 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 8 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 9 (by decide)
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 0
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 6
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 2
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 1
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 14 (by decide)
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 4
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 5
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 7
    · exact framed_at payoffMulR (binaryStackMulOutput xs ys).tapes f 3
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 19 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 20 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 21 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 22 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 23 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 24 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 25 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 26 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 27 (by decide)
    · exact framed_off payoffMulR (binaryStackMulOutput xs ys).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1121 (by decide)) payoffMulR (binaryStackMulInput xs ys) f = cfg 1121 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) ([]) (ys) (a14) ([]) ([]) ([]) ([]) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1210,Fin.snoc (framedTapes payoffMulR (binaryStackMulOutput xs ys).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1210 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (ys) (a14) ([]) ([]) ([]) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_multiplication_execution xs ys
  dsimp only at hc
  exact @paid_call 89 8 binaryStackMulProgram (payoffPC 1121 (by decide))
    payoffMulR 1210 spec_mulR (binaryStackMulInput xs ys) (binaryStackMulOutput xs ys) f (64*(xs.length+ys.length+1)^2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyRR : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 1210 (by decide)) payoffCopyRR (fun _ => paidJump 1219) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1210+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1210+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 1112 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 1121 by omega)]
  rw [dif_neg (show ¬ 1210+i.val < 1210 by omega)]
  rw [dif_pos (show 1210+i.val < 1219 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1210 (by decide) payoffCopyRR 1219 i

private theorem call_copyRR (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a12 a13 a14 a15 a16 a17 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1210 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1219 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyRR (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyRR i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyRR (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at payoffCopyRR (binaryCopyOutput xs).tapes f 1
    · exact framed_at payoffCopyRR (binaryCopyOutput xs).tapes f 2
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_at payoffCopyRR (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyRR (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1210 (by decide)) payoffCopyRR (binaryCopyInput xs) f = cfg 1210 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1219,Fin.snoc (framedTapes payoffCopyRR (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1219 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 1210 (by decide))
    payoffCopyRR 1219 spec_copyRR (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyMM : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 1219 (by decide)) payoffCopyMM (fun _ => paidJump 1228) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1219+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1219+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 1112 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 1121 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 1210 by omega)]
  rw [dif_neg (show ¬ 1219+i.val < 1219 by omega)]
  rw [dif_pos (show 1219+i.val < 1228 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1219 (by decide) payoffCopyMM 1228 i

private theorem call_copyMM (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a13 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1219 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) ([]) (a13) (xs) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1228 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (xs) (a13) (xs) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) ([]) (a13) (xs) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyMM (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyMM i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyMM (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (xs) (a13) (xs) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 10 (by decide)
    · exact framed_at payoffCopyMM (binaryCopyOutput xs).tapes f 2
    · exact framed_at payoffCopyMM (binaryCopyOutput xs).tapes f 1
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_at payoffCopyMM (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyMM (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1219 (by decide)) payoffCopyMM (binaryCopyInput xs) f = cfg 1219 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) ([]) (a13) (xs) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1228,Fin.snoc (framedTapes payoffCopyMM (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1228 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (xs) (a13) (xs) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 1219 (by decide))
    payoffCopyMM 1228 spec_copyMM (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_cosine : FragmentSpec binaryStackSubProgram binaryPayoffProgram
    (payoffPC 1228 (by decide)) payoffCosine (fun _ => paidJump 1246) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1228+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1228+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 1112 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 1121 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 1210 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 1219 by omega)]
  rw [dif_neg (show ¬ 1228+i.val < 1228 by omega)]
  rw [dif_pos (show 1228+i.val < 1246 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackSubProgram 1228 (by decide) payoffCosine 1246 i

private theorem call_cosine (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a27 a28 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+3)+1, bitStackRun binaryPayoffProgram t
      (cfg 1228 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) ([]) (a27) (a28)) = cfg 1246 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) ((binaryLSBValue xs-binaryLSBValue ys).bits) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) ([]) (a27) (a28)
  have hf : framedTapes payoffCosine (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (payoffCosine i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) ((binaryLSBValue xs-binaryLSBValue ys).bits) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 7 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 8 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_at payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 0
    · exact framed_at payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 2
    · exact framed_at payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 1
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 14 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 18 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 20 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 21 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 22 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 23 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 24 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 25 (by decide)
    · exact framed_at payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 3
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 27 (by decide)
    · exact framed_off payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1228 (by decide)) payoffCosine (binaryStackArithmeticInput xs ys) f = cfg 1228 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) (ys) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) ([]) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1246,Fin.snoc (framedTapes payoffCosine (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1246 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) ((binaryLSBValue xs-binaryLSBValue ys).bits) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.2 xs ys
  dsimp only at hc
  exact @paid_call 18 4 binaryStackSubProgram (payoffPC 1228 (by decide))
    payoffCosine 1246 spec_cosine (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)) f (5*max xs.length ys.length+3) hc.1 (by rfl) _ _ hin hout

private theorem spec_den : FragmentSpec binaryStackAddProgram binaryPayoffProgram
    (payoffPC 1246 (by decide)) payoffDen (fun _ => paidJump 1264) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1246+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1246+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1112 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1121 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1210 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1219 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1228 by omega)]
  rw [dif_neg (show ¬ 1246+i.val < 1246 by omega)]
  rw [dif_pos (show 1246+i.val < 1264 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 1246 (by decide) payoffDen 1264 i

private theorem call_den (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 a13 a15 a16 a17 a19 a20 a21 a22 a23 a24 a25 a26 a27 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryPayoffProgram t
      (cfg 1246 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (ys) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) ([])) = cfg 1264 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) ([]) (a15) (a16) (a17) ([]) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) ((binaryLSBValue xs+binaryLSBValue ys).bits) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (ys) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) ([])
  have hf : framedTapes payoffDen (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (payoffDen i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) ([]) (a15) (a16) (a17) ([]) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) ((binaryLSBValue xs+binaryLSBValue ys).bits) := by
    funext j; fin_cases j
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 4 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 5 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 7 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 8 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 9 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 10 (by decide)
    · exact framed_at payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 12 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 13 (by decide)
    · exact framed_at payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 15 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 16 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 17 (by decide)
    · exact framed_at payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 19 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 20 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 21 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 22 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 23 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 24 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 25 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 26 (by decide)
    · exact framed_off payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 27 (by decide)
    · exact framed_at payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
  have hin : embedFragment (payoffPC 1246 (by decide)) payoffDen (binaryStackArithmeticInput xs ys) f = cfg 1246 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) (ys) (a15) (a16) (a17) (xs) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1264,Fin.snoc (framedTapes payoffDen (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1264 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) ([]) (a12) (a13) ([]) (a15) (a16) (a17) ([]) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) ((binaryLSBValue xs+binaryLSBValue ys).bits) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  dsimp only at hc
  exact @paid_call 18 4 binaryStackAddProgram (payoffPC 1246 (by decide))
    payoffDen 1264 spec_den (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6) hc.1 (by rfl) _ _ hin hout

private theorem spec_copyTwice : FragmentSpec binaryCopyProgram binaryPayoffProgram
    (payoffPC 1264 (by decide)) payoffCopyTwice (fun _ => paidJump 1273) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1264+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1264+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1112 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1121 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1210 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1219 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1228 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1246 by omega)]
  rw [dif_neg (show ¬ 1264+i.val < 1264 by omega)]
  rw [dif_pos (show 1264+i.val < 1273 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 1264 (by decide) payoffCopyTwice 1273 i

private theorem call_copyTwice (xs : List Bool) (a0 a1 a2 a3 a4 a5 a7 a8 a9 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1264 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1273 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)
  have hf : framedTapes payoffCopyTwice (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (payoffCopyTwice i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffCopyTwice (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_at payoffCopyTwice (binaryCopyOutput xs).tapes f 0
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 7 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 8 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 9 (by decide)
    · exact framed_at payoffCopyTwice (binaryCopyOutput xs).tapes f 1
    · exact framed_at payoffCopyTwice (binaryCopyOutput xs).tapes f 2
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 12 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 13 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 14 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 15 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 16 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 17 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 18 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 19 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 20 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 21 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 22 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 23 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 24 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 25 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 26 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 27 (by decide)
    · exact framed_off payoffCopyTwice (binaryCopyOutput xs).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1264 (by decide)) payoffCopyTwice (binaryCopyInput xs) f = cfg 1264 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) ([]) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1273,Fin.snoc (framedTapes payoffCopyTwice (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1273 (a0) (a1) (a2) (a3) (a4) (a5) (xs) (a7) (a8) (a9) (xs) ([]) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (payoffPC 1264 (by decide))
    payoffCopyTwice 1273 spec_copyTwice (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2) hc.1 (by rfl) _ _ hin hout

private theorem spec_sine : FragmentSpec binaryStackMulProgram binaryPayoffProgram
    (payoffPC 1274 (by decide)) payoffSine (fun _ => paidJump 1363) := by
  intro i
  have hi := i.isLt
  change binaryPayoffProgram ⟨1274+i.val,_⟩ = _
  unfold binaryPayoffProgram
  rw [dif_neg (show ¬ 1274+i.val < 471 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 480 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 489 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 507 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 978 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 987 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 996 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1014 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1023 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1112 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1121 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1210 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1219 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1228 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1246 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1264 by omega)]
  rw [dif_neg (show ¬ 1274+i.val < 1273 by omega)]
  rw [if_neg (show ¬ 1274+i.val = 1273 by omega)]
  rw [dif_pos (show 1274+i.val < 1363 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackMulProgram 1274 (by decide) payoffSine 1363 i

private theorem call_sine (xs ys : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a14 a18 a19 a20 a21 a22 a23 a24 a25 a26 a28 : List Bool) :
    ∃ t ≤ (64*(xs.length+ys.length+1)^2)+1, bitStackRun binaryPayoffProgram t
      (cfg 1274 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) ([]) (ys) (a14) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) ([]) (a28)) = cfg 1363 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (ys) (a14) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a28) := by
  let f := frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) ([]) (ys) (a14) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) ([]) (a28)
  have hf : framedTapes payoffSine (binaryStackMulInput xs ys).tapes f = f := by
    have hv : (binaryStackMulInput xs ys).tapes = fun i => f (payoffSine i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes payoffSine (binaryStackMulOutput xs ys).tapes f = frame (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (ys) (a14) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a28) := by
    funext j; fin_cases j
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 0 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 1 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 2 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 3 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 4 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 5 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 6 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 7 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 8 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 9 (by decide)
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 0
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 6
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 2
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 1
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 14 (by decide)
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 4
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 5
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 7
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 18 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 19 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 20 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 21 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 22 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 23 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 24 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 25 (by decide)
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 26 (by decide)
    · exact framed_at payoffSine (binaryStackMulOutput xs ys).tapes f 3
    · exact framed_off payoffSine (binaryStackMulOutput xs ys).tapes f 28 (by decide)
  have hin : embedFragment (payoffPC 1274 (by decide)) payoffSine (binaryStackMulInput xs ys) f = cfg 1274 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) ([]) ([]) (ys) (a14) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) ([]) (a28) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨1363,Fin.snoc (framedTapes payoffSine (binaryStackMulOutput xs ys).tapes f) []⟩ : BitStackConfig 1365 30) =
      cfg 1363 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) ([]) ([]) ([]) (ys) (a14) ([]) ([]) ([]) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) ((binaryLSBValue xs*binaryLSBValue ys).bits) (a28) := by
    rw [ho]
    rfl
  have hc := binary_stack_multiplication_execution xs ys
  dsimp only at hc
  exact @paid_call 89 8 binaryStackMulProgram (payoffPC 1274 (by decide))
    payoffSine 1363 spec_sine (binaryStackMulInput xs ys) (binaryStackMulOutput xs ys) f (64*(xs.length+ys.length+1)^2) hc.1 (by rfl) _ _ hin hout

private theorem payoff_semantics (N D k : ℕ) (hD : 0 < D) (hND : N ≤ D) :
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    let x := z.low.toNat
    let y := z'.low.toNat
    let r := 2^k+y
    (z.high.toNat = x+1) ∧ (z'.high.toNat = y+1) ∧
    x.size ≤ k ∧ y.size ≤ k ∧
    w.cosine = ((r*r-x*x : ℕ) : ℤ) ∧
    w.sine = (((2*x)*r : ℕ) : ℤ) ∧
    w.den = ((r*r+x*x : ℕ) : ℤ) ∧ 0 < w.den := by
  dsimp only
  let z := integerDyadicBisection (N : ℤ) D k
  let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
  let x := z.low.toNat
  let y := z'.low.toNat
  let r := 2^k+y
  have h := integer_dyadic_generated_consumers.1 (N : ℤ) D k hD
  have h' := integer_dyadic_generated_consumers.1 ((D-N : ℕ) : ℤ) D k hD
  dsimp only at h h'
  have hx : (x : ℤ) = z.low := Int.toNat_of_nonneg h.2.1
  have hy : (y : ℤ) = z'.low := Int.toNat_of_nonneg h'.2.1
  have hxLt : x < 2^k := by
    have hz := h.2.2.2.1
    rw [h.2.2.1,← hx,h.1] at hz
    exact_mod_cast (show (x : ℤ) < (2 : ℤ)^k by omega)
  have hyLt : y < 2^k := by
    have hz := h'.2.2.2.1
    rw [h'.2.2.1,← hy,h'.1] at hz
    exact_mod_cast (show (y : ℤ) < (2 : ℤ)^k by omega)
  have hxhigh : z.high.toNat = x+1 := by
    have he : z.high = ((x+1 : ℕ) : ℤ) := by rw [h.2.2.1,← hx]; simp
    rw [he]; rfl
  have hyhigh : z'.high.toNat = y+1 := by
    have he : z'.high = ((y+1 : ℕ) : ℤ) := by rw [h'.2.2.1,← hy]; simp
    rw [he]; rfl
  have hcomp : (D : ℤ)-(N : ℤ) = ((D-N : ℕ) : ℤ) := (Int.natCast_sub hND).symm
  have hrr : x*x ≤ r*r := Nat.mul_self_le_mul_self (by dsimp [r]; omega)
  have hcos : (integerDyadicPayoff (N : ℤ) D k).cosine = ((r*r-x*x : ℕ) : ℤ) := by
    dsimp only [integerDyadicPayoff,IntegerDyadicCall.value]
    rw [hcomp,← hx,← hy,h.1]
    rw [Int.natCast_sub hrr]
    simp only [r,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hsin : (integerDyadicPayoff (N : ℤ) D k).sine = (((2*x)*r : ℕ) : ℤ) := by
    dsimp only [integerDyadicPayoff,IntegerDyadicCall.value]
    rw [hcomp,← hx,← hy,h.1]
    simp only [r,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hden : (integerDyadicPayoff (N : ℤ) D k).den = ((r*r+x*x : ℕ) : ℤ) := by
    dsimp only [integerDyadicPayoff,IntegerDyadicCall.value]
    rw [hcomp,← hx,← hy,h.1]
    simp only [r,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hp := (integer_dyadic_generated_consumers.2.1 (N : ℤ) D k hD).1
  exact ⟨hxhigh,hyhigh,Nat.size_le.mpr hxLt,Nat.size_le.mpr hyLt,hcos,hsin,hden,hp⟩

private theorem double (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    bitStackRun binaryPayoffProgram 1
      (cfg 1273 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (xs) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1274 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (false::xs) (a11) (a12) (a13) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  simp [bitStackRun,bitStackStep,binaryPayoffProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem drain (xs : List Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : List Bool) :
    bitStackRun binaryPayoffProgram (xs.length+1)
      (cfg 1363 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1364 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) ([]) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
  induction xs with
  | nil => rfl
  | cons bit xs ih =>
      have hs : bitStackRun binaryPayoffProgram 1
          (cfg 1363 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (bit::xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28)) = cfg 1363 (a0) (a1) (a2) (a3) (a4) (a5) (a6) (a7) (a8) (a9) (a10) (a11) (a12) (xs) (a14) (a15) (a16) (a17) (a18) (a19) (a20) (a21) (a22) (a23) (a24) (a25) (a26) (a27) (a28) := by
        cases bit <;> simp [bitStackRun,bitStackStep,binaryPayoffProgram,cfg,frame,Fin.snoc]
        all_goals funext i; fin_cases i <;> rfl
      rw [show (bit::xs).length+1 = (xs.length+1)+1 by simp,run_add,hs,ih]

private theorem chain {a b c : BitStackConfig 1365 30} {s t : ℕ}
    (h₁ : bitStackRun binaryPayoffProgram s a = b)
    (h₂ : bitStackRun binaryPayoffProgram t b = c) :
    bitStackRun binaryPayoffProgram (t+s) a = c := by rw [run_add,h₁,h₂]

private theorem product_width (xs ys : List Bool) :
    (binaryLSBValue xs*binaryLSBValue ys).bits.length ≤ xs.length+ys.length := by
  simpa [binarySignedValue,Int.natAbs_mul,Nat.size_eq_bits_len] using
    binary_signed_product_width false false xs ys

private theorem product_budget (xs ys : List Bool) (W : ℕ)
    (hw : xs.length+ys.length+1 ≤ 3*W) :
    64*(xs.length+ys.length+1)^2+1 ≤ 576*W^2+1 := by
  have hh : (xs.length+ys.length+1)^2 ≤ (3*W)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hw hw
  nlinarith

private theorem staged (ns ds ks : List Bool) (hD : 0 < binaryLSBValue ds)
    (hND : binaryLSBValue ns ≤ binaryLSBValue ds) :
    let N := binaryLSBValue ns
    let D := binaryLSBValue ds
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    ∃ t ≤ binaryPayoffBudget ns ds ks, bitStackRun binaryPayoffProgram t
      (binaryPayoffInput ns ds ks) = binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat
        z'.low.toNat z'.high.toNat w.cosine.toNat w.sine.toNat w.den.toNat := by
  dsimp only
  let N := binaryLSBValue ns
  let D := binaryLSBValue ds
  let k := binaryLSBValue ks
  let z := integerDyadicBisection (N : ℤ) D k
  let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
  let w := integerDyadicPayoff (N : ℤ) D k
  let comp := (D-N).bits
  let sf := bisectionScaleTape k
  let x := z.low.toNat
  let xh := z.high.toNat
  let y := z'.low.toNat
  let yh := z'.high.toNat
  let r := 2^k+y
  let mm := x*x
  let rr := r*r
  let cosine := rr-mm
  let sine := (2*x)*r
  let den := rr+mm
  let W := ns.length+ds.length+ks.length+k+2
  have hsf : binaryLSBValue sf = 2^k := by
    have hz : binaryLSBValue (List.replicate k false) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,binaryLSBValue,ih]
    simp only [sf,bisectionScaleTape,binary_lsb_value_append_true,hz,List.length_replicate,zero_add]
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W^2 := by nlinarith [Nat.mul_le_mul_left W hW]
  obtain ⟨t0,ht0,e0⟩ := call_first (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee0 : bitStackRun binaryPayoffProgram t0
      (cfg 0 (ns) (ds) (ks) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 471 (ns) (ds) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e0
  obtain ⟨t1,ht1,e1⟩ := call_copyD (ds) (ns) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee1 : bitStackRun binaryPayoffProgram t1
      (cfg 471 (ns) (ds) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 480 (ns) (ds) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) (ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e1
  obtain ⟨t2,ht2,e2⟩ := call_copyN (ns) (ds) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) (ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee2 : bitStackRun binaryPayoffProgram t2
      (cfg 480 (ns) (ds) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) (ds) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 489 (ns) (ds) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) (ds) ([]) (ns) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e2
  obtain ⟨t3,ht3,e3⟩ := call_complement (ds) (ns) (ns) (ds) (ks) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee3 : bitStackRun binaryPayoffProgram t3
      (cfg 489 (ns) (ds) (ks) ([]) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) (ds) ([]) (ns) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 507 (ns) (ds) (ks) (comp) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e3
  obtain ⟨t4,ht4,e4⟩ := call_second (comp) (ds) (ks) (ns) (sf) (x.bits) (xh.bits) ([]) ([]) ([])
  have hcompValue : binaryLSBValue comp = D-N := binary_lsb_value_bits _
  have ee4 : bitStackRun binaryPayoffProgram t4
      (cfg 507 (ns) (ds) (ks) (comp) (sf) ([]) (x.bits) (xh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 978 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using (by rw [hcompValue] at e4; exact e4)
  obtain ⟨t5,ht5,e5⟩ := call_copyF (sf) (ns) (ds) (ks) (comp) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee5 : bitStackRun binaryPayoffProgram t5
      (cfg 978 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 987 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e5
  obtain ⟨t6,ht6,e6⟩ := call_copyY (y.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (yh.bits) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee6 : bitStackRun binaryPayoffProgram t6
      (cfg 987 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (sf) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 996 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (sf) ([]) (y.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e6
  obtain ⟨t7,ht7,e7⟩ := call_addR (sf) (y.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee7 : bitStackRun binaryPayoffProgram t7
      (cfg 996 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (sf) ([]) (y.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1014 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e7
  obtain ⟨t8,ht8,e8⟩ := call_copyX (x.bits) (ns) (ds) (ks) (comp) (sf) (sf) (xh.bits) (y.bits) (yh.bits) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee8 : bitStackRun binaryPayoffProgram t8
      (cfg 1014 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1023 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (x.bits) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e8
  obtain ⟨t9,ht9,e9⟩ := call_mulM (x.bits) (x.bits) (ns) (ds) (ks) (comp) (sf) (sf) (xh.bits) (y.bits) (yh.bits) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee9 : bitStackRun binaryPayoffProgram t9
      (cfg 1023 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (x.bits) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1112 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e9
  obtain ⟨t10,ht10,e10⟩ := call_copyR (r.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee10 : bitStackRun binaryPayoffProgram t10
      (cfg 1112 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1121 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (r.bits) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e10
  obtain ⟨t11,ht11,e11⟩ := call_mulR (r.bits) (r.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee11 : bitStackRun binaryPayoffProgram t11
      (cfg 1121 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (r.bits) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1210 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e11
  obtain ⟨t12,ht12,e12⟩ := call_copyRR (rr.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee12 : bitStackRun binaryPayoffProgram t12
      (cfg 1210 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1219 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (rr.bits) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e12
  obtain ⟨t13,ht13,e13⟩ := call_copyMM (mm.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (rr.bits) (r.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee13 : bitStackRun binaryPayoffProgram t13
      (cfg 1219 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (rr.bits) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1228 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (rr.bits) ([]) (mm.bits) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e13
  obtain ⟨t14,ht14,e14⟩ := call_cosine (rr.bits) (mm.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])
  have ee14 : bitStackRun binaryPayoffProgram t14
      (cfg 1228 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (rr.bits) ([]) (mm.bits) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = cfg 1246 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) ([]) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e14
  obtain ⟨t15,ht15,e15⟩ := call_den (rr.bits) (mm.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([])
  have ee15 : bitStackRun binaryPayoffProgram t15
      (cfg 1246 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) (mm.bits) ([]) ([]) ([]) (rr.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) ([])) = cfg 1264 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) (den.bits) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e15
  obtain ⟨t16,ht16,e16⟩ := call_copyTwice (x.bits) (ns) (ds) (ks) (comp) (sf) (sf) (xh.bits) (y.bits) (yh.bits) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) (den.bits)
  have ee16 : bitStackRun binaryPayoffProgram t16
      (cfg 1264 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) (den.bits)) = cfg 1273 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (x.bits) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) (den.bits) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e16
  have e17 := double (x.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) (den.bits)
  obtain ⟨t18,ht18,e18⟩ := call_sine (false::x.bits) (r.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) (den.bits)
  have ee18 : bitStackRun binaryPayoffProgram t18
      (cfg 1274 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) (false::x.bits) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) ([]) (den.bits)) = cfg 1363 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) (r.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) (sine.bits) (den.bits) := by
    simpa only [binary_lsb_value_bits,hsf,binaryLSBValue,Bool.toNat_false,Nat.zero_add] using e18
  have e19 := drain (r.bits) (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) (sine.bits) (den.bits)
  have hsem := payoff_semantics N D k hD hND
  dsimp only at hsem
  have hxLen : x.bits.length ≤ k := by simpa only [Nat.size_eq_bits_len] using hsem.2.2.1
  have hyLen : y.bits.length ≤ k := by simpa only [Nat.size_eq_bits_len] using hsem.2.2.2.1
  have hfLen : sf.length = k+1 := by simp [sf,bisectionScaleTape]
  have hxLt : x < 2^k := Nat.size_le.mp hsem.2.2.1
  have hyLt : y < 2^k := Nat.size_le.mp hsem.2.2.2.1
  have hrLt : r < 2^(k+1) := by dsimp only [r]; rw [pow_succ]; omega
  have hrLen : r.bits.length ≤ k+1 := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hrLt
  have hmmLen : mm.bits.length ≤ 2*k := by
    have hh := product_width x.bits x.bits
    simp only [binary_lsb_value_bits] at hh
    change (x*x).bits.length ≤ 2*k
    omega
  have hrrLen : rr.bits.length ≤ 2*(k+1) := by
    have hh := product_width r.bits r.bits
    simp only [binary_lsb_value_bits] at hh
    change (r*r).bits.length ≤ 2*(k+1)
    omega
  have hcLen : comp.length ≤ ds.length := by
    have h1 := Nat.size_le_size (Nat.sub_le D N)
    have h2 := Nat.size_le.mpr (binary_lsb_value_lt_pow_length ds)
    simpa only [comp,Nat.size_eq_bits_len] using h1.trans h2
  have hFirst : t0 ≤ 65536*(k+1)*W^2+1 := ht0
  have hwidthSecond : comp.length+ds.length+ks.length+k+2 ≤ 2*W := by dsimp [W]; omega
  have hpowSecond : (comp.length+ds.length+ks.length+k+2)^2 ≤ 4*W^2 := by
    have hh := Nat.mul_le_mul hwidthSecond hwidthSecond
    nlinarith only [hh]
  have hSecond : t4 ≤ 262144*(k+1)*W^2+1 := by
    have hb : t4 ≤ 65536*(k+1)*(comp.length+ds.length+ks.length+k+2)^2+1 := ht4
    have hm := Nat.mul_le_mul_left (65536*(k+1)) hpowSecond
    nlinarith only [hb,hm]
  have hkW : k+1 ≤ W := by dsimp [W]; omega
  have hb9 : t9 ≤ 576*W^2+1 := ht9.trans (product_budget x.bits x.bits W (by omega))
  have hb11 : t11 ≤ 576*W^2+1 := ht11.trans (product_budget r.bits r.bits W (by omega))
  have hb18 : t18 ≤ 576*W^2+1 := ht18.trans (product_budget (false::x.bits) r.bits W (by simp only [List.length_cons]; omega))
  have hnW : ns.length ≤ W := by dsimp [W]; omega
  have hdW : ds.length ≤ W := by dsimp [W]; omega
  have hbCopies : t1+t2+t5+t6+t8+t10+t12+t13+t16 ≤ 90*W+27 := by omega
  have hbAdds : t3+t7+t14+t15 ≤ 30*W+22 := by
    have h0 := max_le hdW hnW
    have h1 := max_le (show sf.length ≤ W by omega) (show y.bits.length ≤ W by omega)
    have h2 := max_le (show rr.bits.length ≤ 2*W by omega) (show mm.bits.length ≤ 2*W by omega)
    omega
  let total := (r.bits.length+1+(t18+(1+(t16+(t15+(t14+(t13+(t12+(t11+(t10+(t9+(t8+(t7+(t6+(t5+(t4+(t3+(t2+(t1+t0)))))))))))))))))))
  have hbudget : total ≤ binaryPayoffBudget ns ds ks := by
    change total ≤ 1048576*(k+1)*W^2
    have hbase : W^2 ≤ (k+1)*W^2 := by nlinarith only [Nat.zero_le k,Nat.zero_le (W^2)]
    dsimp only [total]
    nlinarith only [hFirst,hSecond,hb9,hb11,hb18,hbCopies,hbAdds,hrLen,hkW,hW,hW2,hbase]
  have he := (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain ee0 ee1) ee2) ee3) ee4) ee5) ee6) ee7) ee8) ee9) ee10) ee11) ee12) ee13) ee14) ee15) ee16) e17) ee18) e19)
  have hin : binaryPayoffInput ns ds ks = cfg 0 ns ds ks [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] := by rw [cfg_vector]; rfl
  have hout : cfg 1364 (ns) (ds) (ks) (comp) (sf) (sf) (x.bits) (xh.bits) (y.bits) (yh.bits) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([]) (cosine.bits) (sine.bits) (den.bits) =
      binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat := by
    rw [cfg_vector]
    dsimp only [binaryPayoffOutput]
    rw [hsem.2.2.2.2.1,hsem.2.2.2.2.2.1,hsem.2.2.2.2.2.2.1]
    rfl
  rw [← hin,hout] at he
  exact ⟨total,hbudget,he⟩

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1365) (ports : Fin k ↪ Fin 29)
    (target : Fin 1365) (pc : Fin s) (i : Fin 30) (b : Bool) (next : Fin 1365)
    (hi : payoffBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 29 := by
  cases hp : P pc with
  | halt => simp [payoffBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [payoffBlock,hp,mapInstruction] at hi
  | push j bit dest =>
      simp only [payoffBlock,hp,mapInstruction] at hi
      cases hi
      exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryPayoffProgram := by
  intro pc i b next hi
  unfold binaryPayoffProgram at hi
  by_cases h0 : pc.val < 471
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val < 480
    · rw [dif_pos h1] at hi
      exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · rw [dif_neg h1] at hi
      by_cases h2 : pc.val < 489
      · rw [dif_pos h2] at hi
        exact block_no_push _ _ _ _ _ _ _ _ _ hi
      · rw [dif_neg h2] at hi
        by_cases h3 : pc.val < 507
        · rw [dif_pos h3] at hi
          exact block_no_push _ _ _ _ _ _ _ _ _ hi
        · rw [dif_neg h3] at hi
          by_cases h4 : pc.val < 978
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val < 987
            · rw [dif_pos h5] at hi
              exact block_no_push _ _ _ _ _ _ _ _ _ hi
            · rw [dif_neg h5] at hi
              by_cases h6 : pc.val < 996
              · rw [dif_pos h6] at hi
                exact block_no_push _ _ _ _ _ _ _ _ _ hi
              · rw [dif_neg h6] at hi
                by_cases h7 : pc.val < 1014
                · rw [dif_pos h7] at hi
                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                · rw [dif_neg h7] at hi
                  by_cases h8 : pc.val < 1023
                  · rw [dif_pos h8] at hi
                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                  · rw [dif_neg h8] at hi
                    by_cases h9 : pc.val < 1112
                    · rw [dif_pos h9] at hi
                      exact block_no_push _ _ _ _ _ _ _ _ _ hi
                    · rw [dif_neg h9] at hi
                      by_cases h10 : pc.val < 1121
                      · rw [dif_pos h10] at hi
                        exact block_no_push _ _ _ _ _ _ _ _ _ hi
                      · rw [dif_neg h10] at hi
                        by_cases h11 : pc.val < 1210
                        · rw [dif_pos h11] at hi
                          exact block_no_push _ _ _ _ _ _ _ _ _ hi
                        · rw [dif_neg h11] at hi
                          by_cases h12 : pc.val < 1219
                          · rw [dif_pos h12] at hi
                            exact block_no_push _ _ _ _ _ _ _ _ _ hi
                          · rw [dif_neg h12] at hi
                            by_cases h13 : pc.val < 1228
                            · rw [dif_pos h13] at hi
                              exact block_no_push _ _ _ _ _ _ _ _ _ hi
                            · rw [dif_neg h13] at hi
                              by_cases h14 : pc.val < 1246
                              · rw [dif_pos h14] at hi
                                exact block_no_push _ _ _ _ _ _ _ _ _ hi
                              · rw [dif_neg h14] at hi
                                by_cases h15 : pc.val < 1264
                                · rw [dif_pos h15] at hi
                                  exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                · rw [dif_neg h15] at hi
                                  by_cases h16 : pc.val < 1273
                                  · rw [dif_pos h16] at hi
                                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                  · rw [dif_neg h16] at hi
                                    by_cases h17 : pc.val = 1273
                                    · rw [if_pos h17] at hi
                                      cases hi; decide
                                    · rw [if_neg h17] at hi
                                      by_cases h18 : pc.val < 1363
                                      · rw [dif_pos h18] at hi
                                        exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                      · rw [dif_neg h18] at hi
                                        by_cases h19 : pc.val = 1363
                                        · rw [if_pos h19] at hi
                                          cases hi
                                        · rw [if_neg h19] at hi
                                          cases hi

/-- The last instruction halts on any tapes. -/
private theorem payoff_halt : binaryPayoffProgram 1364 = .halt := rfl

/-- Extra fuel leaves a halted configuration fixed. -/
private theorem payoff_run_extra {input output : BitStackConfig 1365 30} {fuel : ℕ}
    (extra : ℕ) (hrun : bitStackRun binaryPayoffProgram fuel input = output)
    (hhalt : binaryPayoffProgram output.pc = .halt) :
    bitStackRun binaryPayoffProgram (extra + fuel) input = output := by
  rw [run_add, hrun]
  exact run_halt binaryPayoffProgram output hhalt extra

/-- Only the three raw input tapes contribute to the initial stored bit count. -/
private theorem payoff_input_stored_bits (ns ds ks : List Bool) :
    bitStackStoredBits (binaryPayoffInput ns ds ks) = ns.length + ds.length + ks.length := by
  have hpoint : ∀ i : Fin 30, ((binaryPayoffInput ns ds ks).tapes i).length =
      (if i = 0 then ns.length else 0) + (if i = 1 then ds.length else 0) +
        (if i = 2 then ks.length else 0) := by
    intro i
    fin_cases i <;> simp [binaryPayoffInput]
  unfold bitStackStoredBits
  simp_rw [hpoint]
  simp [Finset.sum_add_distrib]

/-- The output layout clears all scratch tapes, including the reserved tape. -/
private theorem payoff_output_scratch_empty (ns ds ks : List Bool) (x xh y yh c s d : ℕ)
    (i : Fin 30) (hi : (10 ≤ i.val ∧ i.val < 26) ∨ i.val = 29) :
    (binaryPayoffOutput ns ds ks x xh y yh c s d).tapes i = [] := by
  fin_cases i <;> first | rfl | (dsimp only at hi; omega)

/-- Reading the canonical bits recovers a nonnegative signed value. -/
private theorem payoff_read_bits {n : ℤ} (hn : 0 ≤ n) :
    (binaryLSBValue n.toNat.bits : ℤ) = n := by
  rw [binary_lsb_value_bits, Int.toNat_of_nonneg hn]

/-- Extend a staged run to any budget at least as large as its stopping time. -/
private theorem payoff_extend_run {input output : BitStackConfig 1365 30} {used fuel : ℕ}
    (hle : used ≤ fuel) (hrun : bitStackRun binaryPayoffProgram used input = output)
    (hhalt : binaryPayoffProgram output.pc = .halt) (extra : ℕ) :
    bitStackRun binaryPayoffProgram (fuel + extra) input = output := by
  have hsteps : fuel + extra = (fuel + extra - used) + used :=
    (Nat.sub_add_cancel (Nat.le_trans hle (Nat.le_add_right fuel extra))).symm
  rw [hsteps]
  exact payoff_run_extra _ hrun hhalt

private theorem payoff_run_padded (ns ds ks : List Bool) (hD : 0 < binaryLSBValue ds)
    (hND : binaryLSBValue ns ≤ binaryLSBValue ds) :
    let N := binaryLSBValue ns
    let D := binaryLSBValue ds
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D - N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    ∀ extra, bitStackRun binaryPayoffProgram (binaryPayoffBudget ns ds ks + extra)
      (binaryPayoffInput ns ds ks) =
      binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat := by
  dsimp only
  obtain ⟨used, hle, hrun⟩ := staged ns ds ks hD hND
  exact payoff_extend_run hle hrun payoff_halt

private theorem payoff_signs (N D k : ℕ) (hD : 0 < D) (hND : N ≤ D) :
    let w := integerDyadicPayoff (N : ℤ) D k
    0 ≤ w.cosine ∧ 0 ≤ w.sine ∧ 0 < w.den := by
  dsimp only
  have h := payoff_semantics N D k hD hND
  dsimp only at h
  refine ⟨?_, ?_, h.2.2.2.2.2.2.2⟩
  · rw [h.2.2.2.2.1]
    exact Int.natCast_nonneg _
  · rw [h.2.2.2.2.2.1]
    exact Int.natCast_nonneg _

private def PayoffObservations (ns ds ks : List Bool) (w : IntegerPayoffRecord)
    (output : BitStackConfig 1365 30) : Prop :=
  output.tapes 0 = ns ∧ output.tapes 1 = ds ∧ output.tapes 2 = ks ∧
  output.tapes 3 = (binaryLSBValue ds - binaryLSBValue ns).bits ∧
  output.tapes 4 = bisectionScaleTape (binaryLSBValue ks) ∧
  output.tapes 5 = bisectionScaleTape (binaryLSBValue ks) ∧
  (binaryLSBValue (output.tapes 26) : ℤ) = w.cosine ∧
  (binaryLSBValue (output.tapes 27) : ℤ) = w.sine ∧
  (binaryLSBValue (output.tapes 28) : ℤ) = w.den ∧
  0 < binaryLSBValue (output.tapes 28) ∧
  (output.tapes 26).length = w.cosine.toNat.size ∧
  (output.tapes 27).length = w.sine.toNat.size ∧
  (output.tapes 28).length = w.den.toNat.size ∧
  (∀ i : Fin 30, (10 ≤ i.val ∧ i.val < 26) ∨ i.val = 29 → output.tapes i = []) ∧
  binaryPayoffProgram output.pc = .halt

private theorem payoff_observe (ns ds ks : List Bool) (x xh y yh : ℕ)
    (w : IntegerPayoffRecord) (hc : 0 ≤ w.cosine) (hs : 0 ≤ w.sine) (hd : 0 < w.den) :
    PayoffObservations ns ds ks w
      (binaryPayoffOutput ns ds ks x xh y yh w.cosine.toNat w.sine.toNat w.den.toNat) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, payoff_read_bits hc, payoff_read_bits hs,
    payoff_read_bits (le_of_lt hd), ?_, Nat.size_eq_bits_len _, Nat.size_eq_bits_len _,
    Nat.size_eq_bits_len _, payoff_output_scratch_empty _ _ _ _ _ _ _ _ _ _, payoff_halt⟩
  change 0 < binaryLSBValue w.den.toNat.bits
  rw [binary_lsb_value_bits]
  exact Int.natCast_pos.mp (by simpa only [Int.toNat_of_nonneg (le_of_lt hd)] using hd)

private theorem payoff_space (ns ds ks : List Bool) :
    let input := binaryPayoffInput ns ds ks
    let fuel := binaryPayoffBudget ns ds ks
    (∀ j, (bitStackRun binaryPayoffProgram j input).tapes 29 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPayoffProgram j input) ≤
      ns.length + ds.length + ks.length + fuel) := by
  dsimp only
  have h := fresh_and_space 1365 29 binaryPayoffProgram no_push_fresh
    (binaryPayoffInput ns ds ks) rfl
  refine ⟨fun j => (h j).1, ?_⟩
  intro j hj
  have hjSpace := (h j).2
  rw [payoff_input_stored_bits] at hjSpace
  exact hjSpace.trans (Nat.add_le_add_left hj _)

/-- Attach the execution and space guarantees using only abstract configurations.
Keeping the run abstract here avoids rewriting the concrete runner through every
projection of the nested contract. -/
private theorem payoff_assemble (ns ds ks : List Bool) (w : IntegerPayoffRecord)
    {actual output : BitStackConfig 1365 30} (hrun : actual = output)
    (houtput : PayoffObservations ns ds ks w output) {P Q R : Prop}
    (hp : P) (hqr : Q ∧ R) :
    actual = output ∧
    actual.tapes 0 = ns ∧ actual.tapes 1 = ds ∧ actual.tapes 2 = ks ∧
    actual.tapes 3 = (binaryLSBValue ds - binaryLSBValue ns).bits ∧
    actual.tapes 4 = bisectionScaleTape (binaryLSBValue ks) ∧
    actual.tapes 5 = bisectionScaleTape (binaryLSBValue ks) ∧
    (binaryLSBValue (actual.tapes 26) : ℤ) = w.cosine ∧
    (binaryLSBValue (actual.tapes 27) : ℤ) = w.sine ∧
    (binaryLSBValue (actual.tapes 28) : ℤ) = w.den ∧
    0 < binaryLSBValue (actual.tapes 28) ∧
    (actual.tapes 26).length = w.cosine.toNat.size ∧
    (actual.tapes 27).length = w.sine.toNat.size ∧
    (actual.tapes 28).length = w.den.toNat.size ∧
    (∀ i : Fin 30, (10 ≤ i.val ∧ i.val < 26) ∨ i.val = 29 → actual.tapes i = []) ∧
    binaryPayoffProgram actual.pc = .halt ∧ P ∧ Q ∧ R := by
  subst actual
  rcases houtput with ⟨h0, h1, h2, h3, h4, h5, hc, hs, hd, hpos, hcl, hsl, hdl, hempty, hhalt⟩
  exact ⟨rfl, h0, h1, h2, h3, h4, h5, hc, hs, hd, hpos, hcl, hsl, hdl, hempty, hhalt, hp, hqr⟩

private theorem payoff_at_budget {input output : BitStackConfig 1365 30} {fuel : ℕ}
    (hrun : ∀ extra, bitStackRun binaryPayoffProgram (fuel + extra) input = output) :
    bitStackRun binaryPayoffProgram fuel input = output := by
  simpa only [Nat.add_zero] using hrun 0

/-- The complete raw probability-domain producer, including all source padding. -/
theorem binary_payoff_execution : BinaryPayoffContract := by
  intro ns ds ks hD hND
  let N := binaryLSBValue ns
  let D := binaryLSBValue ds
  let k := binaryLSBValue ks
  let z := integerDyadicBisection (N : ℤ) D k
  let z' := integerDyadicBisection ((D - N : ℕ) : ℤ) D k
  let w := integerDyadicPayoff (N : ℤ) D k
  let fuel := binaryPayoffBudget ns ds ks
  let input := binaryPayoffInput ns ds ks
  let actual := bitStackRun binaryPayoffProgram fuel input
  let output := binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
    w.cosine.toNat w.sine.toNat w.den.toNat
  let lateRun := ∀ extra, bitStackRun binaryPayoffProgram (fuel + extra) input = output
  let reserved := ∀ j, (bitStackRun binaryPayoffProgram j input).tapes 29 = []
  let space := ∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPayoffProgram j input) ≤
    ns.length + ds.length + ks.length + fuel
  have hrun : lateRun := payoff_run_padded ns ds ks hD hND
  have hsign : 0 ≤ w.cosine ∧ 0 ≤ w.sine ∧ 0 < w.den := payoff_signs N D k hD hND
  have houtput : PayoffObservations ns ds ks w output :=
    payoff_observe ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
      w hsign.1 hsign.2.1 hsign.2.2
  have hbudget : actual = output := @payoff_at_budget input output fuel hrun
  have hspace : reserved ∧ space := payoff_space ns ds ks
  with_reducible exact (@payoff_assemble ns ds ks w actual output hbudget houtput
    lateRun reserved space hrun hspace)

/-- The three actual integer outputs are the original payoff record. -/
theorem payoff_machine_outputs : PayoffAllNatConsumer := by
  intro N D k hD hND
  have h := binary_payoff_execution N.bits D.bits k.bits
    (by simpa only [binary_lsb_value_bits] using hD)
    (by simpa only [binary_lsb_value_bits] using hND)
  have hc := h.2.2.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.2.2.1
  have hd := h.2.2.2.2.2.2.2.2.2.1
  have hw : integerDyadicPayoff (binaryLSBValue N.bits : ℤ) (binaryLSBValue D.bits) (binaryLSBValue k.bits) =
      integerDyadicPayoff (N : ℤ) D k := by simp only [binary_lsb_value_bits]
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

/-- The same actual payoff tapes decode to the original rational CS pair. -/
theorem payoff_machine_cs : PayoffRationalConsumer := by
  intro N D k hD hND
  have h := payoff_machine_outputs N D k hD hND
  generalize hr : bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
    (binaryPayoffInput N.bits D.bits k.bits) = actual at h ⊢
  have hg := integer_dyadic_generated_consumers.2.1 (N : ℤ) D k hD
  have he : integerDyadicPayoffValue (integerDyadicPayoff (N : ℤ) D k) =
      rationalPayoffCS ((N : ℚ)/(D : ℚ)) k := by
    simpa only [Int.cast_natCast] using hg.2.1
  with_reducible exact (decode_payoff (binaryLSBValue (actual.tapes 26))
    (binaryLSBValue (actual.tapes 27)) (binaryLSBValue (actual.tapes 28))
    (integerDyadicPayoff (N : ℤ) D k) ((N : ℚ)/(D : ℚ)) k h hg.1 he)

/-- G92: complete actual producer, source-only work and original CS consumer. -/
theorem binary_stack_payoff_execution : BinaryPayoffPackage :=
  ⟨binary_payoff_execution,payoff_machine_outputs,payoff_machine_cs⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

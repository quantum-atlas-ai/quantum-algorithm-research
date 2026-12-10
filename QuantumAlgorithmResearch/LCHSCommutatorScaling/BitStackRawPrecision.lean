import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPrecisionModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompare
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Exact source-preserving least dyadic precision by physical comparison and
doubling. Every counter update, copy, sign and loop edge is paid. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def frame (a0 a1 a2 a3 a4 a5 a6 a7 : List Bool) : Fin 8 → List Bool := fun i => match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | _ => a7
private def cfg (pc : Fin 93) (a0 a1 a2 a3 a4 a5 a6 a7 : List Bool) : BitStackConfig 93 9 :=
  ⟨pc,Fin.snoc (frame a0 a1 a2 a3 a4 a5 a6 a7) []⟩
private theorem cfg_vector (pc : Fin 93) (a0 a1 a2 a3 a4 a5 a6 a7 : List Bool) :
    cfg pc a0 a1 a2 a3 a4 a5 a6 a7 = ⟨pc,![a0,a1,a2,a3,a4,a5,a6,a7,[]]⟩ := by
  unfold cfg
  apply congrArg (fun ts : Fin 9 → List Bool => (⟨pc,ts⟩ : BitStackConfig 93 9))
  funext i; fin_cases i <;> simp [frame,Fin.snoc]

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 93) (ports : Fin k ↪ Fin 8)
    (target : Fin 93) (i : Fin s) :
    rawPrecisionBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (rawPrecisionPC offset h) (reservedPorts ports) (P i) := by
  unfold rawPrecisionBlock
  cases P i <;> simp

private theorem paid_call {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 93) (port : Fin k ↪ Fin 8) (target : Fin 93)
    (spec : FragmentSpec P binaryRawPrecisionProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (f : Fin 8 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (a b : BitStackConfig 93 9) (ha : embedFragment pc port x f = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes f) []⟩ : BitStackConfig 93 9) = b) :
    ∃ t ≤ budget+1, bitStackRun binaryRawPrecisionProgram t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 93 k 8 P binaryRawPrecisionProgram
    pc port (fun _ => paidJump target) spec x f budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht,he⟩

private theorem spec_copyD : FragmentSpec binaryCopyProgram binaryRawPrecisionProgram
    (rawPrecisionPC 0 (by decide)) rawPrecisionCopyD (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  change binaryRawPrecisionProgram ⟨0+i.val,_⟩ = _
  unfold binaryRawPrecisionProgram
  rw [dif_pos (show 0+i.val < 9 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) rawPrecisionCopyD 9 i

private theorem call_copyD (xs : List Bool) (a0 a2 a4 a5 a6 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryRawPrecisionProgram t
      (cfg 0 (a0) (xs) (a2) ([]) (a4) (a5) (a6) ([])) = cfg 9 (a0) (xs) (a2) (xs) (a4) (a5) (a6) ([]) := by
  let f := frame (a0) (xs) (a2) ([]) (a4) (a5) (a6) ([])
  have hf : framedTapes rawPrecisionCopyD (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (rawPrecisionCopyD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes rawPrecisionCopyD (binaryCopyOutput xs).tapes f = frame (a0) (xs) (a2) (xs) (a4) (a5) (a6) ([]) := by
    funext j; fin_cases j
    · exact framed_off rawPrecisionCopyD (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_at rawPrecisionCopyD (binaryCopyOutput xs).tapes f 0
    · exact framed_off rawPrecisionCopyD (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_at rawPrecisionCopyD (binaryCopyOutput xs).tapes f 1
    · exact framed_off rawPrecisionCopyD (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_off rawPrecisionCopyD (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off rawPrecisionCopyD (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_at rawPrecisionCopyD (binaryCopyOutput xs).tapes f 2
  have hin : embedFragment (rawPrecisionPC 0 (by decide)) rawPrecisionCopyD (binaryCopyInput xs) f =
      cfg 0 (a0) (xs) (a2) ([]) (a4) (a5) (a6) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes rawPrecisionCopyD (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 93 9) =
      cfg 9 (a0) (xs) (a2) (xs) (a4) (a5) (a6) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (rawPrecisionPC 0 (by decide))
    rawPrecisionCopyD 9 spec_copyD (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_copyN : FragmentSpec binaryCopyProgram binaryRawPrecisionProgram
    (rawPrecisionPC 9 (by decide)) rawPrecisionCopyN (fun _ => paidJump 18) := by
  intro i
  have hi := i.isLt
  change binaryRawPrecisionProgram ⟨9+i.val,_⟩ = _
  unfold binaryRawPrecisionProgram
  rw [dif_neg (show ¬ 9+i.val < 9 by omega)]
  rw [dif_pos (show 9+i.val < 18 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 9 (by decide) rawPrecisionCopyN 18 i

private theorem call_copyN (xs : List Bool) (a1 a2 a3 a5 a6 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryRawPrecisionProgram t
      (cfg 9 (xs) (a1) (a2) (a3) ([]) (a5) (a6) ([])) = cfg 18 (xs) (a1) (a2) (a3) (xs) (a5) (a6) ([]) := by
  let f := frame (xs) (a1) (a2) (a3) ([]) (a5) (a6) ([])
  have hf : framedTapes rawPrecisionCopyN (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (rawPrecisionCopyN i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes rawPrecisionCopyN (binaryCopyOutput xs).tapes f = frame (xs) (a1) (a2) (a3) (xs) (a5) (a6) ([]) := by
    funext j; fin_cases j
    · exact framed_at rawPrecisionCopyN (binaryCopyOutput xs).tapes f 0
    · exact framed_off rawPrecisionCopyN (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off rawPrecisionCopyN (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_off rawPrecisionCopyN (binaryCopyOutput xs).tapes f 3 (by decide)
    · exact framed_at rawPrecisionCopyN (binaryCopyOutput xs).tapes f 1
    · exact framed_off rawPrecisionCopyN (binaryCopyOutput xs).tapes f 5 (by decide)
    · exact framed_off rawPrecisionCopyN (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_at rawPrecisionCopyN (binaryCopyOutput xs).tapes f 2
  have hin : embedFragment (rawPrecisionPC 9 (by decide)) rawPrecisionCopyN (binaryCopyInput xs) f =
      cfg 9 (xs) (a1) (a2) (a3) ([]) (a5) (a6) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨18,Fin.snoc (framedTapes rawPrecisionCopyN (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 93 9) =
      cfg 18 (xs) (a1) (a2) (a3) (xs) (a5) (a6) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (rawPrecisionPC 9 (by decide))
    rawPrecisionCopyN 18 spec_copyN (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_copyBound : FragmentSpec binaryCopyProgram binaryRawPrecisionProgram
    (rawPrecisionPC 18 (by decide)) rawPrecisionCopyBound (fun _ => paidJump 27) := by
  intro i
  have hi := i.isLt
  change binaryRawPrecisionProgram ⟨18+i.val,_⟩ = _
  unfold binaryRawPrecisionProgram
  rw [dif_neg (show ¬ 18+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 18+i.val < 18 by omega)]
  rw [dif_pos (show 18+i.val < 27 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 18 (by decide) rawPrecisionCopyBound 27 i

private theorem call_copyBound (xs : List Bool) (a0 a1 a2 a4 a6 : List Bool) :
    ∃ t ≤ (5*xs.length+2)+1, bitStackRun binaryRawPrecisionProgram t
      (cfg 18 (a0) (a1) (a2) (xs) (a4) ([]) (a6) ([])) = cfg 27 (a0) (a1) (a2) (xs) (a4) (xs) (a6) ([]) := by
  let f := frame (a0) (a1) (a2) (xs) (a4) ([]) (a6) ([])
  have hf : framedTapes rawPrecisionCopyBound (binaryCopyInput xs).tapes f = f := by
    have hv : (binaryCopyInput xs).tapes = fun i => f (rawPrecisionCopyBound i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes rawPrecisionCopyBound (binaryCopyOutput xs).tapes f = frame (a0) (a1) (a2) (xs) (a4) (xs) (a6) ([]) := by
    funext j; fin_cases j
    · exact framed_off rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 0 (by decide)
    · exact framed_off rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 1 (by decide)
    · exact framed_off rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 2 (by decide)
    · exact framed_at rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 0
    · exact framed_off rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 4 (by decide)
    · exact framed_at rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 1
    · exact framed_off rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 6 (by decide)
    · exact framed_at rawPrecisionCopyBound (binaryCopyOutput xs).tapes f 2
  have hin : embedFragment (rawPrecisionPC 18 (by decide)) rawPrecisionCopyBound (binaryCopyInput xs) f =
      cfg 18 (a0) (a1) (a2) (xs) (a4) ([]) (a6) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨27,Fin.snoc (framedTapes rawPrecisionCopyBound (binaryCopyOutput xs).tapes f) []⟩ : BitStackConfig 93 9) =
      cfg 27 (a0) (a1) (a2) (xs) (a4) (xs) (a6) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution xs
  exact @paid_call 9 3 binaryCopyProgram (rawPrecisionPC 18 (by decide))
    rawPrecisionCopyBound 27 spec_copyBound (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_compare : FragmentSpec binarySignedLeProgram binaryRawPrecisionProgram
    (rawPrecisionPC 28 (by decide)) rawPrecisionCompare (fun _ => paidJump 64) := by
  intro i
  have hi := i.isLt
  change binaryRawPrecisionProgram ⟨28+i.val,_⟩ = _
  unfold binaryRawPrecisionProgram
  rw [dif_neg (show ¬ 28+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 28+i.val < 18 by omega)]
  rw [dif_neg (show ¬ 28+i.val < 27 by omega)]
  rw [if_neg (show ¬ 28+i.val = 27 by omega)]
  rw [dif_pos (show 28+i.val < 64 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binarySignedLeProgram 28 (by decide) rawPrecisionCompare 64 i

private theorem call_compare (nn : Bool) (ns bs : List Bool) (a0 a1 a2 a3 a7 : List Bool) :
    ∃ t ≤ (2*max ns.length bs.length+5)+1, bitStackRun binaryRawPrecisionProgram t
      (cfg 55 (a0) (a1) (a2) (a3) (nn::ns) (false::bs) ([]) (a7)) = cfg 64 (a0) (a1) (a2) (a3) ([]) ([]) ([decide (binarySignedValue nn ns ≤ (binaryLSBValue bs : ℤ))]) (a7) := by
  let f := frame (a0) (a1) (a2) (a3) (nn::ns) (false::bs) ([]) (a7)
  have hf : framedTapes rawPrecisionCompare (binarySignedLeInput nn false ns bs).tapes f = f := by
    have hv : (binarySignedLeInput nn false ns bs).tapes = fun i => f (rawPrecisionCompare i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f = frame (a0) (a1) (a2) (a3) ([]) ([]) ([decide (binarySignedValue nn ns ≤ (binaryLSBValue bs : ℤ))]) (a7) := by
    funext j; fin_cases j
    · exact framed_off rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 0 (by decide)
    · exact framed_off rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 1 (by decide)
    · exact framed_off rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 2 (by decide)
    · exact framed_off rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 3 (by decide)
    · exact framed_at rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 0
    · exact framed_at rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 1
    · exact framed_at rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 2
    · exact framed_off rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f 7 (by decide)
  have hin : embedFragment (rawPrecisionPC 28 (by decide)) rawPrecisionCompare (binarySignedLeInput nn false ns bs) f =
      cfg 55 (a0) (a1) (a2) (a3) (nn::ns) (false::bs) ([]) (a7) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨64,Fin.snoc (framedTapes rawPrecisionCompare (binarySignedLeOutput nn false ns bs).tapes f) []⟩ : BitStackConfig 93 9) =
      cfg 64 (a0) (a1) (a2) (a3) ([]) ([]) ([decide (binarySignedValue nn ns ≤ (binaryLSBValue bs : ℤ))]) (a7) := by
    rw [ho]
    rfl
  have hc := binary_stack_comparison_execution.2 nn false ns bs
  dsimp only at hc
  exact @paid_call 36 3 binarySignedLeProgram (rawPrecisionPC 28 (by decide))
    rawPrecisionCompare 64 spec_compare (binarySignedLeInput nn false ns bs) (binarySignedLeOutput nn false ns bs) f (2*max ns.length bs.length+5)
    hc.1 (by rfl) _ _ hin hout

private theorem spec_add : FragmentSpec binaryStackAddProgram binaryRawPrecisionProgram
    (rawPrecisionPC 67 (by decide)) rawPrecisionAdd (fun _ => paidJump 85) := by
  intro i
  have hi := i.isLt
  change binaryRawPrecisionProgram ⟨67+i.val,_⟩ = _
  unfold binaryRawPrecisionProgram
  rw [dif_neg (show ¬ 67+i.val < 9 by omega)]
  rw [dif_neg (show ¬ 67+i.val < 18 by omega)]
  rw [dif_neg (show ¬ 67+i.val < 27 by omega)]
  rw [if_neg (show ¬ 67+i.val = 27 by omega)]
  rw [dif_neg (show ¬ 67+i.val < 64 by omega)]
  rw [if_neg (show ¬ 67+i.val = 64 by omega)]
  rw [if_neg (show ¬ 67+i.val = 65 by omega)]
  rw [if_neg (show ¬ 67+i.val = 66 by omega)]
  rw [dif_pos (show 67+i.val < 85 by omega)]
  simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 67 (by decide) rawPrecisionAdd 85 i

private theorem call_add (xs ys : List Bool) (a0 a1 a3 a6 : List Bool) :
    ∃ t ≤ (5*max xs.length ys.length+6)+1, bitStackRun binaryRawPrecisionProgram t
      (cfg 67 (a0) (a1) (xs) (a3) ([]) (ys) (a6) ([])) = cfg 85 (a0) (a1) ([]) (a3) ((binaryLSBValue xs+binaryLSBValue ys).bits) ([]) (a6) ([]) := by
  let f := frame (a0) (a1) (xs) (a3) ([]) (ys) (a6) ([])
  have hf : framedTapes rawPrecisionAdd (binaryStackArithmeticInput xs ys).tapes f = f := by
    have hv : (binaryStackArithmeticInput xs ys).tapes = fun i => f (rawPrecisionAdd i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f = frame (a0) (a1) ([]) (a3) ((binaryLSBValue xs+binaryLSBValue ys).bits) ([]) (a6) ([]) := by
    funext j; fin_cases j
    · exact framed_off rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0 (by decide)
    · exact framed_off rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1 (by decide)
    · exact framed_at rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 0
    · exact framed_off rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3 (by decide)
    · exact framed_at rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 3
    · exact framed_at rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 1
    · exact framed_off rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 6 (by decide)
    · exact framed_at rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f 2
  have hin : embedFragment (rawPrecisionPC 67 (by decide)) rawPrecisionAdd (binaryStackArithmeticInput xs ys) f =
      cfg 67 (a0) (a1) (xs) (a3) ([]) (ys) (a6) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨85,Fin.snoc (framedTapes rawPrecisionAdd (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)).tapes f) []⟩ : BitStackConfig 93 9) =
      cfg 85 (a0) (a1) ([]) (a3) ((binaryLSBValue xs+binaryLSBValue ys).bits) ([]) (a6) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 xs ys
  dsimp only at hc
  exact @paid_call 18 4 binaryStackAddProgram (rawPrecisionPC 67 (by decide))
    rawPrecisionAdd 85 spec_add (binaryStackArithmeticInput xs ys) (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f (5*max xs.length ys.length+6)
    hc.1 (by rfl) _ _ hin hout

private theorem chain {a b c : BitStackConfig 93 9} {s t : ℕ}
    (h₁ : bitStackRun binaryRawPrecisionProgram s a = b)
    (h₂ : bitStackRun binaryRawPrecisionProgram t b = c) :
    bitStackRun binaryRawPrecisionProgram (t+s) a = c := by rw [run_add,h₁,h₂]

private theorem sign_bound (a b k bound n : List Bool) :
    bitStackRun binaryRawPrecisionProgram 1 (cfg 27 a b k bound n bound [] []) =
      cfg 55 a b k bound n (false::bound) [] [] := by
  simp [bitStackRun,bitStackStep,binaryRawPrecisionProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem flag (a b k bound : List Bool) (test : Bool) :
    bitStackRun binaryRawPrecisionProgram 1 (cfg 64 a b k bound [] [] [test] []) =
      cfg (if test then 92 else 65) a b k bound [] [] [] [] := by
  cases test <;> simp [bitStackRun,bitStackStep,binaryRawPrecisionProgram,cfg,frame,Fin.snoc]
  all_goals funext i; fin_cases i <;> rfl

private theorem double_bound (a b k bound : List Bool) :
    bitStackRun binaryRawPrecisionProgram 2 (cfg 65 a b k bound [] [] [] []) =
      cfg 67 a b k (false::bound) [] [true] [] [] := by
  simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryRawPrecisionProgram,cfg,frame,Fin.snoc]
  funext i; fin_cases i <;> rfl

private theorem reverse_out (a b k bound xs work : List Bool) :
    bitStackRun binaryRawPrecisionProgram (2*xs.length+1)
      (cfg 85 a b k bound xs work [] []) = cfg 88 a b k bound [] (xs.reverse++work) [] [] := by
  induction xs generalizing work with
  | nil =>
      simp [bitStackRun,bitStackStep,binaryRawPrecisionProgram,cfg,frame,Fin.snoc]
  | cons bit xs ih =>
      have ht : 2*(bit::xs).length+1 = (2*xs.length+1)+2 := by simp; omega
      have hs : bitStackRun binaryRawPrecisionProgram 2
          (cfg 85 a b k bound (bit::xs) work [] []) = cfg 85 a b k bound xs (bit::work) [] [] := by
        cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryRawPrecisionProgram,cfg,frame,Fin.snoc]
        all_goals funext i; fin_cases i <;> rfl
      rw [ht,run_add,hs,ih]
      simp [List.reverse_cons,List.append_assoc]

private theorem reverse_counter (a b k bound work : List Bool) :
    bitStackRun binaryRawPrecisionProgram (2*work.length+1)
      (cfg 88 a b k bound [] work [] []) = cfg 91 a b (work.reverse++k) bound [] [] [] [] := by
  induction work generalizing k with
  | nil =>
      simp [bitStackRun,bitStackStep,binaryRawPrecisionProgram,cfg,frame,Fin.snoc]
  | cons bit work ih =>
      have ht : 2*(bit::work).length+1 = (2*work.length+1)+2 := by simp; omega
      have hs : bitStackRun binaryRawPrecisionProgram 2
          (cfg 88 a b k bound [] (bit::work) [] []) = cfg 88 a b (bit::k) bound [] work [] [] := by
        cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryRawPrecisionProgram,cfg,frame,Fin.snoc]
        all_goals funext i; fin_cases i <;> rfl
      rw [ht,run_add,hs,ih]
      simp [List.reverse_cons,List.append_assoc]

private theorem backedge (a b k bound : List Bool) :
    bitStackRun binaryRawPrecisionProgram 1 (cfg 91 a b k bound [] [] [] []) =
      cfg 9 a b k bound [] [] [] [] := by
  rfl

private theorem bound_value (ds : List Bool) (j : ℕ) :
    binaryLSBValue (rawPrecisionBoundTape ds j) = binaryLSBValue ds*2^j := by
  induction j with
  | zero => simp [rawPrecisionBoundTape]
  | succ j ih =>
      simp only [rawPrecisionBoundTape,List.replicate_succ,List.cons_append,
        binaryLSBValue,Bool.toNat_false,zero_add] at ih ⊢
      rw [ih,pow_succ]
      ring

private theorem count_iff (nn : Bool) (ns ds : List Bool) (hD : 0 < binaryLSBValue ds) (j : ℕ) :
    rawPrecisionCount nn ns ds ≤ j ↔
      binarySignedValue nn ns ≤ (binaryLSBValue ds : ℤ)*(2 : ℤ)^j := by
  have hd : (0 : ℚ) < (binaryLSBValue ds : ℚ) := by exact_mod_cast hD
  rw [rawPrecisionCount,rationalPrecisionBits,Nat.clog_le_iff_le_pow (by decide),Nat.ceil_le,
    div_le_iff₀ hd]
  norm_cast
  rw [mul_comm]

private theorem count_source_bound (nn : Bool) (ns ds : List Bool) (hD : 0 < binaryLSBValue ds) :
    rawPrecisionCount nn ns ds ≤ ns.length := by
  apply (count_iff nn ns ds hD ns.length).mpr
  have hn : binarySignedValue nn ns ≤ (binaryLSBValue ns : ℤ) := by
    cases nn <;> simp [binarySignedValue]
  have hpow : (binaryLSBValue ns : ℤ) < (2 : ℤ)^ns.length := by
    exact_mod_cast binary_lsb_value_lt_pow_length ns
  have hd : (1 : ℤ) ≤ (binaryLSBValue ds : ℤ) := by exact_mod_cast hD
  have hp : (0 : ℤ) ≤ (2 : ℤ)^ns.length := by positivity
  nlinarith

private def checkBudget (n d : ℕ) : ℕ := 5*n+5*d+2*max n d+19
private def advanceBudget (j : ℕ) : ℕ := 5*max j.bits.length 1+4*(j+1).bits.length+12

private theorem check_round (nn : Bool) (ns ds ks bound : List Bool) :
    ∃ t ≤ checkBudget ns.length bound.length, bitStackRun binaryRawPrecisionProgram t
      (cfg 9 (nn::ns) ds ks bound [] [] [] []) =
      cfg (if decide (binarySignedValue nn ns ≤ (binaryLSBValue bound : ℤ)) then 92 else 65)
        (nn::ns) ds ks bound [] [] [] [] := by
  obtain ⟨tn,hn,en⟩ := call_copyN (nn::ns) ds ks bound [] []
  obtain ⟨tb,hb,eb⟩ := call_copyBound bound (nn::ns) ds ks (nn::ns) []
  have es := sign_bound (nn::ns) ds ks bound (nn::ns)
  obtain ⟨tc,hc,ec⟩ := call_compare nn ns bound (nn::ns) ds ks bound []
  have ef := flag (nn::ns) ds ks bound (decide (binarySignedValue nn ns ≤ (binaryLSBValue bound : ℤ)))
  refine ⟨1+(tc+(1+(tb+tn))),?_,?_⟩
  · simp only [List.length_cons] at hn
    unfold checkBudget
    omega
  · exact chain (chain (chain (chain en eb) es) ec) ef

private theorem advance_round (a b bound : List Bool) (j : ℕ) :
    ∃ t ≤ advanceBudget j, bitStackRun binaryRawPrecisionProgram t
      (cfg 65 a b j.bits bound [] [] [] []) =
      cfg 9 a b (j+1).bits (false::bound) [] [] [] [] := by
  have ed := double_bound a b j.bits bound
  obtain ⟨ta,ha,ea⟩ := call_add j.bits [true] a b (false::bound) []
  have ea' : bitStackRun binaryRawPrecisionProgram ta
      (cfg 67 a b j.bits (false::bound) [] [true] [] []) =
      cfg 85 a b [] (false::bound) (j+1).bits [] [] [] := by
    simpa only [binary_lsb_value_bits,binaryLSBValue,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] using ea
  have er := reverse_out a b [] (false::bound) (j+1).bits []
  have ew := reverse_counter a b [] (false::bound) (j+1).bits.reverse
  simp only [List.append_nil] at er
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at ew
  have ej := backedge a b (j+1).bits (false::bound)
  refine ⟨1+((2*(j+1).bits.length+1)+((2*(j+1).bits.length+1)+(ta+2))),?_,?_⟩
  · unfold advanceBudget
    simp only [List.length_cons,List.length_nil] at ha
    omega
  · exact chain (chain (chain (chain ed ea') er) ew) ej

private theorem check_source_bound (ns ds : List Bool) (j : ℕ) (hj : j ≤ ns.length) :
    checkBudget ns.length (rawPrecisionBoundTape ds j).length ≤ 32*(ns.length+ds.length+1) := by
  have hm : max ns.length (ds.length+j) ≤ ns.length+ds.length :=
    max_le (by omega) (by omega)
  simp only [rawPrecisionBoundTape,List.length_append,List.length_replicate] at ⊢
  unfold checkBudget
  rw [max_comm ns.length]
  have hm' : max ns.length (j+ds.length) ≤ ns.length+ds.length := by
    simpa only [Nat.add_comm] using hm
  omega

private theorem advance_source_bound (ns ds : List Bool) (j : ℕ) (hj : j ≤ ns.length) :
    advanceBudget j ≤ 32*(ns.length+ds.length+1) := by
  have h0 : j.bits.length ≤ j := by
    simpa only [Nat.size_eq_bits_len] using (show j.size ≤ j from Nat.size_le.mpr Nat.lt_two_pow_self)
  have h1 : (j+1).bits.length ≤ j+1 := by
    simpa only [Nat.size_eq_bits_len] using
      (show (j+1).size ≤ j+1 from Nat.size_le.mpr Nat.lt_two_pow_self)
  have hm : max j.bits.length 1 ≤ ns.length+1 := max_le (by omega) (by omega)
  unfold advanceBudget
  omega

private theorem output_cfg (nn : Bool) (ns ds : List Bool) :
    binaryRawPrecisionOutput nn ns ds = cfg 92 (nn::ns) ds
      (rawPrecisionCount nn ns ds).bits (rawPrecisionBoundTape ds (rawPrecisionCount nn ns ds)) [] [] [] [] := by
  rw [cfg_vector]
  rfl

private theorem loop (nn : Bool) (ns ds : List Bool) (hD : 0 < binaryLSBValue ds)
    (j m : ℕ) (hjm : j+m = rawPrecisionCount nn ns ds) :
    ∃ t ≤ 64*(m+1)*(ns.length+ds.length+1), bitStackRun binaryRawPrecisionProgram t
      (cfg 9 (nn::ns) ds j.bits (rawPrecisionBoundTape ds j) [] [] [] []) =
      binaryRawPrecisionOutput nn ns ds := by
  have hk := count_source_bound nn ns ds hD
  induction m generalizing j with
  | zero =>
      have hj : j = rawPrecisionCount nn ns ds := by omega
      have hcond : binarySignedValue nn ns ≤ (binaryLSBValue (rawPrecisionBoundTape ds j) : ℤ) := by
        rw [bound_value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hj]
        exact (count_iff nn ns ds hD _).mp le_rfl
      obtain ⟨t,ht,he⟩ := check_round nn ns ds j.bits (rawPrecisionBoundTape ds j)
      have hb := check_source_bound ns ds j (by omega)
      refine ⟨t,by simp only [Nat.zero_add,Nat.mul_one]; omega,?_⟩
      simp only [hcond,decide_true,ite_true] at he
      rw [output_cfg,← hj]
      exact he
  | succ m ih =>
      have hjk : j < rawPrecisionCount nn ns ds := by omega
      have hcond : ¬ binarySignedValue nn ns ≤ (binaryLSBValue (rawPrecisionBoundTape ds j) : ℤ) := by
        rw [bound_value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        intro h
        have hh := (count_iff nn ns ds hD j).mpr h
        omega
      obtain ⟨tc,htc,ec⟩ := check_round nn ns ds j.bits (rawPrecisionBoundTape ds j)
      have ec' : bitStackRun binaryRawPrecisionProgram tc
          (cfg 9 (nn::ns) ds j.bits (rawPrecisionBoundTape ds j) [] [] [] []) =
          cfg 65 (nn::ns) ds j.bits (rawPrecisionBoundTape ds j) [] [] [] [] := by
        simpa only [hcond,decide_false,Bool.false_eq_true,ite_false] using ec
      obtain ⟨ta,hta,ea⟩ := advance_round (nn::ns) ds (rawPrecisionBoundTape ds j) j
      have ea' : bitStackRun binaryRawPrecisionProgram ta
          (cfg 65 (nn::ns) ds j.bits (rawPrecisionBoundTape ds j) [] [] [] []) =
          cfg 9 (nn::ns) ds (j+1).bits (rawPrecisionBoundTape ds (j+1)) [] [] [] [] := by
        simpa only [rawPrecisionBoundTape,List.replicate_succ,List.cons_append] using ea
      obtain ⟨ti,hti,ei⟩ := ih (j+1) (by omega)
      have hbc := check_source_bound ns ds j (by omega)
      have hba := advance_source_bound ns ds j (by omega)
      refine ⟨ti+(ta+tc),?_,chain (chain ec' ea') ei⟩
      nlinarith

private theorem staged (nn : Bool) (ns ds : List Bool) (hD : 0 < binaryLSBValue ds) :
    ∃ t ≤ binaryRawPrecisionBudget ns ds, bitStackRun binaryRawPrecisionProgram t
      (binaryRawPrecisionInput nn ns ds) = binaryRawPrecisionOutput nn ns ds := by
  obtain ⟨td,htd,ed⟩ := call_copyD ds (nn::ns) [] [] [] []
  obtain ⟨tl,htl,el⟩ := loop nn ns ds hD 0 (rawPrecisionCount nn ns ds) (by omega)
  have el' : bitStackRun binaryRawPrecisionProgram tl
      (cfg 9 (nn::ns) ds [] ds [] [] [] []) = binaryRawPrecisionOutput nn ns ds := by
    simpa only [show (0 : ℕ).bits = [] from rfl,rawPrecisionBoundTape,List.replicate_zero,List.nil_append] using el
  have he := chain ed el'
  have hi : binaryRawPrecisionInput nn ns ds = cfg 0 (nn::ns) ds [] [] [] [] [] [] := by
    rw [cfg_vector]
    rfl
  rw [← hi] at he
  refine ⟨tl+td,?_,he⟩
  have hk := count_source_bound nn ns ds hD
  let U := ns.length+ds.length+1
  have hu : 1 ≤ U := by dsimp [U]; omega
  have hku : rawPrecisionCount nn ns ds+1 ≤ U := by dsimp [U]; omega
  have hp := Nat.mul_le_mul_right U hku
  have hu2 : U ≤ U^2 := by nlinarith [Nat.mul_le_mul_left U hu]
  have hdt : td ≤ 8*U := by dsimp [U]; omega
  change tl+td ≤ 256*U^2
  change tl ≤ 64*(rawPrecisionCount nn ns ds+1)*U at htl
  nlinarith

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 93) (ports : Fin k ↪ Fin 8)
    (target : Fin 93) (pc : Fin s) (i : Fin 9) (b : Bool) (next : Fin 93)
    (hi : rawPrecisionBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 8 := by
  cases hp : P pc with
  | halt => simp [rawPrecisionBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [rawPrecisionBlock,hp,mapInstruction] at hi
  | push j bit dest =>
      simp only [rawPrecisionBlock,hp,mapInstruction] at hi
      cases hi
      exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryRawPrecisionProgram := by
  intro pc i b next hi
  unfold binaryRawPrecisionProgram at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val < 18
    · rw [dif_pos h1] at hi
      exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · rw [dif_neg h1] at hi
      by_cases h2 : pc.val < 27
      · rw [dif_pos h2] at hi
        exact block_no_push _ _ _ _ _ _ _ _ _ hi
      · rw [dif_neg h2] at hi
        by_cases h3 : pc.val = 27
        · rw [if_pos h3] at hi
          cases hi; decide
        · rw [if_neg h3] at hi
          by_cases h4 : pc.val < 64
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val = 64
            · rw [if_pos h5] at hi
              cases hi
            · rw [if_neg h5] at hi
              by_cases h6 : pc.val = 65
              · rw [if_pos h6] at hi
                cases hi; decide
              · rw [if_neg h6] at hi
                by_cases h7 : pc.val = 66
                · rw [if_pos h7] at hi
                  cases hi; decide
                · rw [if_neg h7] at hi
                  by_cases h8 : pc.val < 85
                  · rw [dif_pos h8] at hi
                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                  · rw [dif_neg h8] at hi
                    by_cases h9 : pc.val = 85
                    · rw [if_pos h9] at hi
                      cases hi
                    · rw [if_neg h9] at hi
                      by_cases h10 : pc.val = 86
                      · rw [if_pos h10] at hi
                        cases hi; decide
                      · rw [if_neg h10] at hi
                        by_cases h11 : pc.val = 87
                        · rw [if_pos h11] at hi
                          cases hi; decide
                        · rw [if_neg h11] at hi
                          by_cases h12 : pc.val = 88
                          · rw [if_pos h12] at hi
                            cases hi
                          · rw [if_neg h12] at hi
                            by_cases h13 : pc.val = 89
                            · rw [if_pos h13] at hi
                              cases hi; decide
                            · rw [if_neg h13] at hi
                              by_cases h14 : pc.val = 90
                              · rw [if_pos h14] at hi
                                cases hi; decide
                              · rw [if_neg h14] at hi
                                by_cases h15 : pc.val = 91
                                · rw [if_pos h15] at hi
                                  cases hi
                                · rw [if_neg h15] at hi
                                  cases hi

/-- Exact raw source execution, including leastness and all primitive work. -/
theorem binary_raw_precision_execution : BinaryRawPrecisionContract := by
  intro nn ns ds hD
  dsimp only
  obtain ⟨t,ht,he⟩ := staged nn ns ds hD
  let fuel := binaryRawPrecisionBudget ns ds
  let input := binaryRawPrecisionInput nn ns ds
  let k := rawPrecisionCount nn ns ds
  have hrun : bitStackRun binaryRawPrecisionProgram fuel input = binaryRawPrecisionOutput nn ns ds := by
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryRawPrecisionProgram _ rfl _
  have hk := count_source_bound nn ns ds hD
  have hs := fresh_and_space 93 8 binaryRawPrecisionProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input = ns.length+ds.length+1 := by
    simp [input,bitStackStoredBits,binaryRawPrecisionInput,Fin.sum_univ_succ,Nat.add_assoc]
    omega
  have hdQ : (0 : ℚ) < (binaryLSBValue ds : ℚ) := by exact_mod_cast hD
  refine ⟨hrun,?_,?_,?_,?_,?_,?_,hk,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; exact binary_lsb_value_bits _
  · rw [hrun]; exact bound_value ds k
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]
    change (rawPrecisionBoundTape ds k).length = ds.length+k
    simp only [rawPrecisionBoundTape,List.length_append,List.length_replicate,Nat.add_comm]
  · apply (div_le_iff₀ hdQ).mpr
    have h := (count_iff nn ns ds hD k).mp le_rfl
    have hc : (binarySignedValue nn ns : ℚ) ≤ (binaryLSBValue ds : ℚ)*(2 : ℚ)^k := by
      exact_mod_cast h
    simpa only [mul_comm] using hc
  · intro j hj
    apply (lt_div_iff₀ hdQ).mpr
    have h : (binaryLSBValue ds : ℤ)*(2 : ℤ)^j < binarySignedValue nn ns := by
      apply lt_of_not_ge
      intro hh
      have hh' := (count_iff nn ns ds hD j).mpr hh
      omega
    have hc : (binaryLSBValue ds : ℚ)*(2 : ℚ)^j < (binarySignedValue nn ns : ℚ) := by
      exact_mod_cast h
    simpa only [mul_comm] using hc
  · rw [hrun]
    intro i hi
    fin_cases i <;> simp_all [binaryRawPrecisionOutput]
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hrun]
    exact run_halt binaryRawPrecisionProgram _ rfl _
  · intro j; exact (hs j).1
  · intro j hj
    have hh := (hs j).2
    rw [hinitial] at hh
    exact hh.trans (Nat.add_le_add_left hj _)

private theorem decode (N : ℤ) : binarySignedValue (decide (N<0)) N.natAbs.bits = N := by
  by_cases hn : N < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_neg hn]
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_nonneg (le_of_not_gt hn)]

/-- Canonical encodings of arbitrary signed integers and positive denominators. -/
theorem raw_precision_machine_outputs : RawPrecisionAllIntConsumer := by
  intro N D hD
  dsimp only
  have h := binary_raw_precision_execution (decide (N<0)) N.natAbs.bits D.bits
    (by simpa only [binary_lsb_value_bits] using hD)
  dsimp only at h
  rcases h with ⟨_,_,_,h2,_,_,hb,hk,_,_,_,_,_,_,_,_,_⟩
  simpa only [rawPrecisionCount,decode,binary_lsb_value_bits,Nat.size_eq_bits_len] using
    And.intro h2 (And.intro hb hk)

/-- G89: complete source-only exact dyadic search and its all-Int consumer. -/
theorem binary_stack_raw_precision_execution : BinaryRawPrecisionPackage :=
  ⟨binary_raw_precision_execution,raw_precision_machine_outputs⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

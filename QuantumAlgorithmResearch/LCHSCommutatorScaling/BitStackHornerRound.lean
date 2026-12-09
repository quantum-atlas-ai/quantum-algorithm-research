import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerRoundModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionPair
set_option backward.isDefEq.respectTransparency false
/-! Actual source scaling and shared-divisor rounding, with paid fragment exits. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def roundCfg (pc : Fin 864) (x y ds fs a b l r u v : List Bool) :
    BitStackConfig 864 22 :=
  ⟨pc, ![x,y,ds,fs,a,b,l,r,u,v,[],[],[],[],[],[],[],[],[],[],[],[]]⟩

private def roundTape (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits

private theorem round_decode (z : ℤ) :
    binarySignedValue (decide (z<0)) z.natAbs.bits = z := by
  by_cases hz : z < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_nonneg (le_of_not_gt hz)]

private theorem round_block_spec {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ) (h : offset+s ≤ 864)
    (ports : Fin k ↪ Fin 21) (target : Fin 864) (i : Fin s) :
    hornerRoundBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (hornerRoundPC offset h) (reservedPorts ports) (P i) := by
  unfold hornerRoundBlock
  cases P i <;> simp

private theorem round_spec_cx :
    FragmentSpec binaryCopyProgram binaryHornerRoundProgram
      (hornerRoundPC 0 (by decide)) hornerCopyXPorts (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  simpa only [binaryHornerRoundProgram,hornerRoundPC,Function.Embedding.coeFn_mk,
    show (i.val < 9) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_true,dite_false,ite_true,ite_false,
    Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel_left] using
    round_block_spec binaryCopyProgram 0 (by decide) hornerCopyXPorts 9 i

private theorem round_spec_cf0 :
    FragmentSpec binaryCopyProgram binaryHornerRoundProgram
      (hornerRoundPC 9 (by decide)) hornerCopyScalePorts (fun _ => paidJump 18) := by
  intro i
  have hi := i.isLt
  simpa only [binaryHornerRoundProgram,hornerRoundPC,Function.Embedding.coeFn_mk,
    show ¬ (9+i.val < 9) by omega,
    show (9+i.val < 18) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_true,dite_false,ite_true,ite_false,
    Nat.zero_add,Nat.add_sub_cancel_left] using
    round_block_spec binaryCopyProgram 9 (by decide) hornerCopyScalePorts 18 i

private theorem round_spec_mx :
    FragmentSpec binarySignedMulProgram binaryHornerRoundProgram
      (hornerRoundPC 19 (by decide)) hornerMulXPorts (fun _ => paidJump 208) := by
  intro i
  have hi := i.isLt
  simpa only [binaryHornerRoundProgram,hornerRoundPC,Function.Embedding.coeFn_mk,
    show ¬ (19+i.val < 9) by omega,
    show ¬ (19+i.val < 18) by omega,
    show ¬ (19+i.val = 18) by omega,
    show (19+i.val < 208) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_true,dite_false,ite_true,ite_false,
    Nat.zero_add,Nat.add_sub_cancel_left] using
    round_block_spec binarySignedMulProgram 19 (by decide) hornerMulXPorts 208 i

private theorem round_spec_cy :
    FragmentSpec binaryCopyProgram binaryHornerRoundProgram
      (hornerRoundPC 208 (by decide)) hornerCopyYPorts (fun _ => paidJump 217) := by
  intro i
  have hi := i.isLt
  simpa only [binaryHornerRoundProgram,hornerRoundPC,Function.Embedding.coeFn_mk,
    show ¬ (208+i.val < 9) by omega,
    show ¬ (208+i.val < 18) by omega,
    show ¬ (208+i.val = 18) by omega,
    show ¬ (208+i.val < 208) by omega,
    show (208+i.val < 217) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_true,dite_false,ite_true,ite_false,
    Nat.zero_add,Nat.add_sub_cancel_left] using
    round_block_spec binaryCopyProgram 208 (by decide) hornerCopyYPorts 217 i

private theorem round_spec_cf1 :
    FragmentSpec binaryCopyProgram binaryHornerRoundProgram
      (hornerRoundPC 217 (by decide)) hornerCopyScalePorts (fun _ => paidJump 226) := by
  intro i
  have hi := i.isLt
  simpa only [binaryHornerRoundProgram,hornerRoundPC,Function.Embedding.coeFn_mk,
    show ¬ (217+i.val < 9) by omega,
    show ¬ (217+i.val < 18) by omega,
    show ¬ (217+i.val = 18) by omega,
    show ¬ (217+i.val < 208) by omega,
    show ¬ (217+i.val < 217) by omega,
    show (217+i.val < 226) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_true,dite_false,ite_true,ite_false,
    Nat.zero_add,Nat.add_sub_cancel_left] using
    round_block_spec binaryCopyProgram 217 (by decide) hornerCopyScalePorts 226 i

private theorem round_spec_my :
    FragmentSpec binarySignedMulProgram binaryHornerRoundProgram
      (hornerRoundPC 227 (by decide)) hornerMulYPorts (fun _ => paidJump 416) := by
  intro i
  have hi := i.isLt
  simpa only [binaryHornerRoundProgram,hornerRoundPC,Function.Embedding.coeFn_mk,
    show ¬ (227+i.val < 9) by omega,
    show ¬ (227+i.val < 18) by omega,
    show ¬ (227+i.val = 18) by omega,
    show ¬ (227+i.val < 208) by omega,
    show ¬ (227+i.val < 217) by omega,
    show ¬ (227+i.val < 226) by omega,
    show ¬ (227+i.val = 226) by omega,
    show (227+i.val < 416) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_true,dite_false,ite_true,ite_false,
    Nat.zero_add,Nat.add_sub_cancel_left] using
    round_block_spec binarySignedMulProgram 227 (by decide) hornerMulYPorts 416 i

private theorem round_spec_div :
    FragmentSpec binaryDivisionPairProgram binaryHornerRoundProgram
      (hornerRoundPC 416 (by decide)) hornerDivisionPorts (fun _ => paidJump 863) := by
  intro i
  have hi := i.isLt
  simpa only [binaryHornerRoundProgram,hornerRoundPC,Function.Embedding.coeFn_mk,
    show ¬ (416+i.val < 9) by omega,
    show ¬ (416+i.val < 18) by omega,
    show ¬ (416+i.val = 18) by omega,
    show ¬ (416+i.val < 208) by omega,
    show ¬ (416+i.val < 217) by omega,
    show ¬ (416+i.val < 226) by omega,
    show ¬ (416+i.val = 226) by omega,
    show ¬ (416+i.val < 416) by omega,
    show (416+i.val < 863) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_true,dite_false,ite_true,ite_false,
    Nat.zero_add,Nat.add_sub_cancel_left] using
    round_block_spec binaryDivisionPairProgram 416 (by decide) hornerDivisionPorts 863 i

private theorem round_frame_hornerCopyXPorts (v : Fin 3 → List Bool) (f : Fin 21 → List Bool) :
    framedTapes hornerCopyXPorts v f =
      ![v 0,f 1,f 2,f 3,f 4,f 5,v 1,f 7,f 8,f 9,v 2,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at hornerCopyXPorts v f 0
    | exact framed_at hornerCopyXPorts v f 1
    | exact framed_at hornerCopyXPorts v f 2
    | (apply framed_off; decide)

private theorem round_frame_hornerCopyYPorts (v : Fin 3 → List Bool) (f : Fin 21 → List Bool) :
    framedTapes hornerCopyYPorts v f =
      ![f 0,v 0,f 2,f 3,f 4,f 5,v 1,f 7,f 8,f 9,v 2,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at hornerCopyYPorts v f 0
    | exact framed_at hornerCopyYPorts v f 1
    | exact framed_at hornerCopyYPorts v f 2
    | (apply framed_off; decide)

private theorem round_frame_hornerCopyScalePorts (v : Fin 3 → List Bool) (f : Fin 21 → List Bool) :
    framedTapes hornerCopyScalePorts v f =
      ![f 0,f 1,f 2,v 0,f 4,f 5,f 6,v 1,f 8,f 9,v 2,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at hornerCopyScalePorts v f 0
    | exact framed_at hornerCopyScalePorts v f 1
    | exact framed_at hornerCopyScalePorts v f 2
    | (apply framed_off; decide)

private theorem round_frame_hornerMulXPorts (v : Fin 9 → List Bool) (f : Fin 21 → List Bool) :
    framedTapes hornerMulXPorts v f =
      ![f 0,f 1,f 2,f 3,f 4,f 5,v 0,v 1,v 3,f 9,v 2,v 4,v 5,v 6,v 7,v 8,f 16,f 17,f 18,f 19,f 20] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at hornerMulXPorts v f 0
    | exact framed_at hornerMulXPorts v f 1
    | exact framed_at hornerMulXPorts v f 2
    | exact framed_at hornerMulXPorts v f 3
    | exact framed_at hornerMulXPorts v f 4
    | exact framed_at hornerMulXPorts v f 5
    | exact framed_at hornerMulXPorts v f 6
    | exact framed_at hornerMulXPorts v f 7
    | exact framed_at hornerMulXPorts v f 8
    | (apply framed_off; decide)

private theorem round_frame_hornerMulYPorts (v : Fin 9 → List Bool) (f : Fin 21 → List Bool) :
    framedTapes hornerMulYPorts v f =
      ![f 0,f 1,f 2,f 3,f 4,f 5,v 0,v 1,f 8,v 3,v 2,v 4,v 5,v 6,v 7,v 8,f 16,f 17,f 18,f 19,f 20] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at hornerMulYPorts v f 0
    | exact framed_at hornerMulYPorts v f 1
    | exact framed_at hornerMulYPorts v f 2
    | exact framed_at hornerMulYPorts v f 3
    | exact framed_at hornerMulYPorts v f 4
    | exact framed_at hornerMulYPorts v f 5
    | exact framed_at hornerMulYPorts v f 6
    | exact framed_at hornerMulYPorts v f 7
    | exact framed_at hornerMulYPorts v f 8
    | (apply framed_off; decide)

private theorem round_frame_hornerDivisionPorts (v : Fin 18 → List Bool) (f : Fin 21 → List Bool) :
    framedTapes hornerDivisionPorts v f =
      ![f 0,f 1,v 2,f 3,v 3,v 4,v 5,v 6,v 0,v 1,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at hornerDivisionPorts v f 0
    | exact framed_at hornerDivisionPorts v f 1
    | exact framed_at hornerDivisionPorts v f 2
    | exact framed_at hornerDivisionPorts v f 3
    | exact framed_at hornerDivisionPorts v f 4
    | exact framed_at hornerDivisionPorts v f 5
    | exact framed_at hornerDivisionPorts v f 6
    | exact framed_at hornerDivisionPorts v f 7
    | exact framed_at hornerDivisionPorts v f 8
    | exact framed_at hornerDivisionPorts v f 9
    | exact framed_at hornerDivisionPorts v f 10
    | exact framed_at hornerDivisionPorts v f 11
    | exact framed_at hornerDivisionPorts v f 12
    | exact framed_at hornerDivisionPorts v f 13
    | exact framed_at hornerDivisionPorts v f 14
    | exact framed_at hornerDivisionPorts v f 15
    | exact framed_at hornerDivisionPorts v f 16
    | exact framed_at hornerDivisionPorts v f 17
    | (apply framed_off; decide)

private theorem round_snoc (a b c d e f g h i j k l m n o p q r s t u z : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u] : Fin 21 → List Bool) z =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,z] := by
  funext i; fin_cases i <;> rfl

private theorem round_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 864)
    (port : Fin k ↪ Fin 21) (target : Fin 864)
    (hs : FragmentSpec P binaryHornerRoundProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 21 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryHornerRoundProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 864 k 21 P
    binaryHornerRoundProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private def roundProduct (n : Bool) (xs fs : List Bool) : ℤ :=
  binarySignedValue n xs * (binaryLSBValue fs : ℤ)

private theorem round_exec_cx (nx ny : Bool) (xs ys ds fs : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ (5*(nx::xs).length+2)+1 ∧
      bitStackRun binaryHornerRoundProgram steps
        (roundCfg 0 (nx::xs) (ny::ys) ds fs [] [] [] [] [] []) = roundCfg 9 (nx::xs) (ny::ys) ds fs [] [] (nx::xs) [] [] [] := by
  let frame : Fin 21 → List Bool := ![(nx::xs),(ny::ys),ds,fs,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := round_call binaryCopyProgram
    (hornerRoundPC 0 (by decide)) hornerCopyXPorts 9 round_spec_cx
    (binaryCopyInput (nx::xs)) (binaryCopyOutput (nx::xs)) frame (5*(nx::xs).length+2)
    (by rw [round_frame_hornerCopyXPorts]; rfl) ((binary_stack_copy_execution (nx::xs)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [round_frame_hornerCopyXPorts,frame,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binaryDivisionPairInput,binaryDivisionPairOutput,
    roundTape,hornerRoundPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.zero_add,Nat.add_zero,Matrix.cons_val,round_snoc,roundCfg] using he

private theorem round_exec_cf0 (nx ny : Bool) (xs ys ds fs : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ (5*fs.length+2)+1 ∧
      bitStackRun binaryHornerRoundProgram steps
        (roundCfg 9 (nx::xs) (ny::ys) ds fs [] [] (nx::xs) [] [] []) = roundCfg 18 (nx::xs) (ny::ys) ds fs [] [] (nx::xs) fs [] [] := by
  let frame : Fin 21 → List Bool := ![(nx::xs),(ny::ys),ds,fs,[],[],(nx::xs),[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := round_call binaryCopyProgram
    (hornerRoundPC 9 (by decide)) hornerCopyScalePorts 18 round_spec_cf0
    (binaryCopyInput fs) (binaryCopyOutput fs) frame (5*fs.length+2)
    (by rw [round_frame_hornerCopyScalePorts]; rfl) ((binary_stack_copy_execution fs).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [round_frame_hornerCopyScalePorts,frame,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binaryDivisionPairInput,binaryDivisionPairOutput,
    roundTape,hornerRoundPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,round_snoc,roundCfg] using he

private theorem round_exec_push0 (nx ny : Bool) (xs ys ds fs : List Bool) :
    bitStackRun binaryHornerRoundProgram 1 (roundCfg 18 (nx::xs) (ny::ys) ds fs [] [] (nx::xs) fs [] []) =
      roundCfg 19 (nx::xs) (ny::ys) ds fs [] [] (nx::xs) (false::fs) [] [] := by
  simp only [bitStackRun,Function.iterate_one,bitStackStep,roundCfg]
  change (⟨19, Function.update _ 7 (false::fs)⟩ : BitStackConfig 864 22) = _
  congr 1
  funext i; fin_cases i <;> rfl

private theorem round_exec_mx (nx ny : Bool) (xs ys ds fs : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ (binarySignedMulBudget xs fs)+1 ∧
      bitStackRun binaryHornerRoundProgram steps
        (roundCfg 19 (nx::xs) (ny::ys) ds fs [] [] (nx::xs) (false::fs) [] []) = roundCfg 208 (nx::xs) (ny::ys) ds fs [] [] [] [] (roundTape (roundProduct nx xs fs)) [] := by
  let frame : Fin 21 → List Bool := ![(nx::xs),(ny::ys),ds,fs,[],[],(nx::xs),(false::fs),[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := round_call binarySignedMulProgram
    (hornerRoundPC 19 (by decide)) hornerMulXPorts 208 round_spec_mx
    (binarySignedMulInput nx false xs fs) (binarySignedMulOutput (roundProduct nx xs fs)) frame (binarySignedMulBudget xs fs)
    (by rw [round_frame_hornerMulXPorts]; rfl) ((binary_stack_signed_multiplication_execution.1 nx false xs fs).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [round_frame_hornerMulXPorts,frame,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binaryDivisionPairInput,binaryDivisionPairOutput,
    roundTape,hornerRoundPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,round_snoc,roundCfg] using he

private theorem round_exec_cy (nx ny : Bool) (xs ys ds fs : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ (5*(ny::ys).length+2)+1 ∧
      bitStackRun binaryHornerRoundProgram steps
        (roundCfg 208 (nx::xs) (ny::ys) ds fs [] [] [] [] (roundTape (roundProduct nx xs fs)) []) = roundCfg 217 (nx::xs) (ny::ys) ds fs [] [] (ny::ys) [] (roundTape (roundProduct nx xs fs)) [] := by
  let frame : Fin 21 → List Bool := ![(nx::xs),(ny::ys),ds,fs,[],[],[],[],(roundTape (roundProduct nx xs fs)),[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := round_call binaryCopyProgram
    (hornerRoundPC 208 (by decide)) hornerCopyYPorts 217 round_spec_cy
    (binaryCopyInput (ny::ys)) (binaryCopyOutput (ny::ys)) frame (5*(ny::ys).length+2)
    (by rw [round_frame_hornerCopyYPorts]; rfl) ((binary_stack_copy_execution (ny::ys)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [round_frame_hornerCopyYPorts,frame,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binaryDivisionPairInput,binaryDivisionPairOutput,
    roundTape,hornerRoundPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,round_snoc,roundCfg] using he

private theorem round_exec_cf1 (nx ny : Bool) (xs ys ds fs : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ (5*fs.length+2)+1 ∧
      bitStackRun binaryHornerRoundProgram steps
        (roundCfg 217 (nx::xs) (ny::ys) ds fs [] [] (ny::ys) [] (roundTape (roundProduct nx xs fs)) []) = roundCfg 226 (nx::xs) (ny::ys) ds fs [] [] (ny::ys) fs (roundTape (roundProduct nx xs fs)) [] := by
  let frame : Fin 21 → List Bool := ![(nx::xs),(ny::ys),ds,fs,[],[],(ny::ys),[],(roundTape (roundProduct nx xs fs)),[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := round_call binaryCopyProgram
    (hornerRoundPC 217 (by decide)) hornerCopyScalePorts 226 round_spec_cf1
    (binaryCopyInput fs) (binaryCopyOutput fs) frame (5*fs.length+2)
    (by rw [round_frame_hornerCopyScalePorts]; rfl) ((binary_stack_copy_execution fs).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [round_frame_hornerCopyScalePorts,frame,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binaryDivisionPairInput,binaryDivisionPairOutput,
    roundTape,hornerRoundPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,round_snoc,roundCfg] using he

private theorem round_exec_push1 (nx ny : Bool) (xs ys ds fs : List Bool) :
    bitStackRun binaryHornerRoundProgram 1 (roundCfg 226 (nx::xs) (ny::ys) ds fs [] [] (ny::ys) fs (roundTape (roundProduct nx xs fs)) []) =
      roundCfg 227 (nx::xs) (ny::ys) ds fs [] [] (ny::ys) (false::fs) (roundTape (roundProduct nx xs fs)) [] := by
  simp only [bitStackRun,Function.iterate_one,bitStackStep,roundCfg]
  change (⟨227, Function.update _ 7 (false::fs)⟩ : BitStackConfig 864 22) = _
  congr 1
  funext i; fin_cases i <;> rfl

private theorem round_exec_my (nx ny : Bool) (xs ys ds fs : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ (binarySignedMulBudget ys fs)+1 ∧
      bitStackRun binaryHornerRoundProgram steps
        (roundCfg 227 (nx::xs) (ny::ys) ds fs [] [] (ny::ys) (false::fs) (roundTape (roundProduct nx xs fs)) []) = roundCfg 416 (nx::xs) (ny::ys) ds fs [] [] [] [] (roundTape (roundProduct nx xs fs)) (roundTape (roundProduct ny ys fs)) := by
  let frame : Fin 21 → List Bool := ![(nx::xs),(ny::ys),ds,fs,[],[],(ny::ys),(false::fs),(roundTape (roundProduct nx xs fs)),[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := round_call binarySignedMulProgram
    (hornerRoundPC 227 (by decide)) hornerMulYPorts 416 round_spec_my
    (binarySignedMulInput ny false ys fs) (binarySignedMulOutput (roundProduct ny ys fs)) frame (binarySignedMulBudget ys fs)
    (by rw [round_frame_hornerMulYPorts]; rfl) ((binary_stack_signed_multiplication_execution.1 ny false ys fs).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [round_frame_hornerMulYPorts,frame,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binaryDivisionPairInput,binaryDivisionPairOutput,
    roundTape,hornerRoundPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,round_snoc,roundCfg] using he

private theorem round_exec_div (nx ny : Bool) (xs ys ds fs : List Bool) (hd : 0 < binaryLSBValue ds) :
    ∃ steps, 0 < steps ∧ steps ≤ (binaryDivisionPairBudget (roundProduct nx xs fs).natAbs.bits (roundProduct ny ys fs).natAbs.bits ds)+1 ∧
      bitStackRun binaryHornerRoundProgram steps
        (roundCfg 416 (nx::xs) (ny::ys) ds fs [] [] [] [] (roundTape (roundProduct nx xs fs)) (roundTape (roundProduct ny ys fs))) = roundCfg 863 (nx::xs) (ny::ys) ds fs (roundTape (roundProduct nx xs fs / (binaryLSBValue ds : ℤ))) (roundTape (roundProduct ny ys fs / (binaryLSBValue ds : ℤ))) [] [] [] [] := by
  let frame : Fin 21 → List Bool := ![(nx::xs),(ny::ys),ds,fs,[],[],[],[],(roundTape (roundProduct nx xs fs)),(roundTape (roundProduct ny ys fs)),[],[],[],[],[],[],[],[],[],[],[]]
  have hlocal := (binary_stack_division_pair_execution.1
    (decide ((roundProduct nx xs fs)<0)) (decide ((roundProduct ny ys fs)<0)) (roundProduct nx xs fs).natAbs.bits (roundProduct ny ys fs).natAbs.bits ds hd).1
  rw [round_decode,round_decode] at hlocal
  obtain ⟨steps,hpos,hb,he⟩ := round_call binaryDivisionPairProgram
    (hornerRoundPC 416 (by decide)) hornerDivisionPorts 863 round_spec_div
    (binaryDivisionPairInput (decide ((roundProduct nx xs fs)<0)) (decide ((roundProduct ny ys fs)<0)) (roundProduct nx xs fs).natAbs.bits (roundProduct ny ys fs).natAbs.bits ds) (binaryDivisionPairOutput ds ((roundProduct nx xs fs)/(binaryLSBValue ds : ℤ)) ((roundProduct ny ys fs)/(binaryLSBValue ds : ℤ))) frame (binaryDivisionPairBudget (roundProduct nx xs fs).natAbs.bits (roundProduct ny ys fs).natAbs.bits ds)
    (by rw [round_frame_hornerDivisionPorts]; rfl) hlocal rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [round_frame_hornerDivisionPorts,frame,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binaryDivisionPairInput,binaryDivisionPairOutput,
    roundTape,hornerRoundPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,round_snoc,roundCfg] using he

private theorem round_pad (m n : ℕ) (nx ny : Bool) (xs ys ds fs : List Bool) (a b : ℤ)
    (he : bitStackRun binaryHornerRoundProgram n
      (binaryHornerRoundInput nx ny xs ys ds fs) = binaryHornerRoundOutput nx ny xs ys ds fs a b)
    (hn : n ≤ m) :
    bitStackRun binaryHornerRoundProgram m (binaryHornerRoundInput nx ny xs ys ds fs) =
      binaryHornerRoundOutput nx ny xs ys ds fs a b := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem round_exec (nx ny : Bool) (xs ys ds fs : List Bool)
    (hd : 0 < binaryLSBValue ds) :
    bitStackRun binaryHornerRoundProgram (binaryHornerRoundBudget xs ys ds fs)
      (binaryHornerRoundInput nx ny xs ys ds fs) =
      binaryHornerRoundOutput nx ny xs ys ds fs
        (roundProduct nx xs fs / (binaryLSBValue ds : ℤ))
        (roundProduct ny ys fs / (binaryLSBValue ds : ℤ)) := by
  obtain ⟨t0,_,h0,e0⟩ := round_exec_cx nx ny xs ys ds fs
  obtain ⟨t1,_,h1,e1⟩ := round_exec_cf0 nx ny xs ys ds fs
  obtain ⟨t3,_,h3,e3⟩ := round_exec_mx nx ny xs ys ds fs
  obtain ⟨t4,_,h4,e4⟩ := round_exec_cy nx ny xs ys ds fs
  obtain ⟨t5,_,h5,e5⟩ := round_exec_cf1 nx ny xs ys ds fs
  obtain ⟨t7,_,h7,e7⟩ := round_exec_my nx ny xs ys ds fs
  obtain ⟨t8,_,h8,e8⟩ := round_exec_div nx ny xs ys ds fs hd
  have he : bitStackRun binaryHornerRoundProgram
      (t8+(t7+(1+(t5+(t4+(t3+(1+(t1+t0))))))))
      (binaryHornerRoundInput nx ny xs ys ds fs) =
      binaryHornerRoundOutput nx ny xs ys ds fs
        (roundProduct nx xs fs / (binaryLSBValue ds : ℤ))
        (roundProduct ny ys fs / (binaryLSBValue ds : ℤ)) := by
    change bitStackRun binaryHornerRoundProgram
      (t8+(t7+(1+(t5+(t4+(t3+(1+(t1+t0))))))))
      (roundCfg 0 (nx::xs) (ny::ys) ds fs [] [] [] [] [] []) = _
    rw [run_add binaryHornerRoundProgram t8,run_add binaryHornerRoundProgram t7,
      run_add binaryHornerRoundProgram 1,run_add binaryHornerRoundProgram t5,
      run_add binaryHornerRoundProgram t4,run_add binaryHornerRoundProgram t3,
      run_add binaryHornerRoundProgram 1,run_add binaryHornerRoundProgram t1,
      e0,e1,round_exec_push0,e3,e4,e5,round_exec_push1,e7,e8]
    rfl
  apply round_pad _ _ _ _ _ _ _ _ _ _ he
  have hx := binary_signed_product_width nx false xs fs
  have hy := binary_signed_product_width ny false ys fs
  change (roundProduct nx xs fs).natAbs.size ≤ xs.length+fs.length at hx
  change (roundProduct ny ys fs).natAbs.size ≤ ys.length+fs.length at hy
  have copies : t0+t1+t4+t5 ≤ 5*(xs.length+ys.length)+10*fs.length+22 := by
    simp only [List.length_cons] at h0 h4
    omega
  have divbound : t8 ≤
      128*(xs.length+ys.length+2*fs.length+2)*(ds.length+1) +
        4*(xs.length+ys.length+2*fs.length)+2*ds.length+155 := by
    unfold binaryDivisionPairBudget binarySignedDivisionBudget binaryLongDivisionBudget at h8
    simp only [Nat.size_eq_bits_len] at h8
    have hwidth : (roundProduct nx xs fs).natAbs.size +
        (roundProduct ny ys fs).natAbs.size + 2 ≤ xs.length+ys.length+2*fs.length+2 := by omega
    have hmul := Nat.mul_le_mul_right (ds.length+1) (Nat.mul_le_mul_left 128 hwidth)
    nlinarith
  unfold binarySignedMulBudget at h3 h7
  unfold binaryHornerRoundBudget
  omega

private theorem round_block_no_push {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ) (h : offset+s ≤ 864)
    (ports : Fin k ↪ Fin 21) (target : Fin 864) (pc : Fin s)
    (i : Fin 22) (b : Bool) (next : Fin 864)
    (hi : hornerRoundBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 21 := by
  unfold hornerRoundBlock at hi
  cases hp : P pc with
  | halt => simp [hp,paidJump] at hi
  | pop j empty zero one => simp [hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem round_no_push_fresh : NoPushFresh binaryHornerRoundProgram := by
  intro pc i b next hi
  unfold binaryHornerRoundProgram at hi
  repeat' (split at hi)
  all_goals first
    | exact round_block_no_push _ _ _ _ _ _ _ _ _ hi
    | (cases hi <;> decide)

private theorem round_contract : BinaryHornerRoundContract := by
  intro nx ny xs ys ds fs hd
  dsimp only
  have he := round_exec nx ny xs ys ds fs hd
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]
    exact congrArg₂ Prod.mk (round_decode _) (round_decode _)
  · rw [he]; simp [binaryHornerRoundOutput,Nat.size_eq_bits_len,Nat.add_comm,roundProduct]
  · rw [he]; simp [binaryHornerRoundOutput,Nat.size_eq_bits_len,Nat.add_comm,roundProduct]
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binaryHornerRoundOutput]
  · rw [he]; rfl
  · intro extra
    exact round_pad _ _ _ _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 864 21 binaryHornerRoundProgram round_no_push_fresh
      (binaryHornerRoundInput nx ny xs ys ds fs) rfl k).1
  · intro k hk
    have h := (fresh_and_space 864 21 binaryHornerRoundProgram round_no_push_fresh
      (binaryHornerRoundInput nx ny xs ys ds fs) rfl k).2
    have hi : bitStackStoredBits (binaryHornerRoundInput nx ny xs ys ds fs) =
        xs.length+ys.length+ds.length+fs.length+2 := by
      simp [bitStackStoredBits,binaryHornerRoundInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G77: the single physical source-scaling and shared-divisor machine,
including literal source restoration, canonical quotients, all work cleanup,
paid exits, halt slack, prefix bounds and arbitrary physical scale/divisor tapes. -/
theorem binary_stack_horner_round_execution : BinaryHornerRoundPackage := by
  refine ⟨round_contract,?_⟩
  intro x y ds fs hd
  dsimp only
  have hx := round_decode x
  have hy := round_decode y
  have h := round_contract (decide (x<0)) (decide (y<0))
    x.natAbs.bits y.natAbs.bits ds fs hd
  dsimp only at h
  rw [hx,hy] at h
  exact ⟨h.1,h.2.2.2.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

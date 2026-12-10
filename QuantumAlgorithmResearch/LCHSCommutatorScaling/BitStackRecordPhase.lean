import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRecordPhaseModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerRound
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareLoop
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
/-! The physical 1876-state connection from an unrounded record and binary
parameters through generated scale, Horner rounding and repeated squaring. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

/-- The pushed scale has the value of the binary scale it represents. -/
theorem record_phase_scale_value (p : ℕ) :
    binaryLSBValue (recordPhaseScaleTape p) = 2^p := by
  have hz : binaryLSBValue (List.replicate p false) = 0 := by
    induction p with
    | zero => rfl
    | succ p ih => simpa [List.replicate_succ, binaryLSBValue, ih]
  rw [recordPhaseScaleTape,binary_lsb_value_append_true,hz,List.length_replicate]
  simp

/-- The physically generated scale is canonical, including the zero case. -/
theorem record_phase_scale_bits (p : ℕ) :
    recordPhaseScaleTape p = (2^p).bits := by
  rw [← record_phase_scale_value p]
  exact (binary_lsb_bits_append_true (List.replicate p false)).symm

private theorem record_phase_block_spec {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ)
    (h : offset+s ≤ 1876) (ports : Fin k ↪ Fin 30)
    (target : Fin 1876) (i : Fin s) :
    recordPhaseBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (recordPhasePC offset h) (reservedPorts ports) (P i) := by
  unfold recordPhaseBlock
  cases P i <;> simp

private theorem record_phase_block_no_push_fresh {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ)
    (h : offset+s ≤ 1876) (ports : Fin k ↪ Fin 30)
    (target : Fin 1876) (pc : Fin s) (i : Fin 31) (b : Bool) (next : Fin 1876)
    (hi : recordPhaseBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 30 := by
  cases hp : P pc with
  | halt => simp [recordPhaseBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [recordPhaseBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [recordPhaseBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem record_phase_spec_copy :
    FragmentSpec binaryCopyProgram binaryRecordPhaseProgram
      (recordPhasePC 0 (by decide)) recordPhaseCopyPorts (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  simpa only [binaryRecordPhaseProgram,recordPhasePC,Function.Embedding.coeFn_mk,
    show (i.val < 9) by omega,dif_pos,dif_neg,if_pos,if_neg,
    Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel_left] using
    record_phase_block_spec binaryCopyProgram 0 (by decide) recordPhaseCopyPorts 9 i

private theorem record_phase_spec_clock :
    FragmentSpec binaryClockProgram binaryRecordPhaseProgram
      (recordPhasePC 9 (by decide)) recordPhaseClockPorts (fun _ => paidJump 17) := by
  intro i
  have hi := i.isLt
  simpa only [binaryRecordPhaseProgram,recordPhasePC,Function.Embedding.coeFn_mk,
    show ¬ (9+i.val < 9) by omega,show (9+i.val < 17) by omega,
    dif_pos,dif_neg,if_pos,if_neg,dite_false,ite_false,Nat.add_sub_cancel_left] using
    record_phase_block_spec binaryClockProgram 9 (by decide) recordPhaseClockPorts 17 i

private theorem record_phase_spec_horner :
    FragmentSpec binaryHornerRoundProgram binaryRecordPhaseProgram
      (recordPhasePC 20 (by decide)) recordPhaseHornerPorts (fun _ => paidJump 884) := by
  intro i
  have hi := i.isLt
  simpa only [binaryRecordPhaseProgram,recordPhasePC,Function.Embedding.coeFn_mk,
    show ¬ (20+i.val < 9) by omega,show ¬ (20+i.val < 17) by omega,
    show ¬ (20+i.val = 17) by omega,show ¬ (20+i.val = 18) by omega,
    show ¬ (20+i.val = 19) by omega,show (20+i.val < 884) by omega,
    dif_pos,dif_neg,if_pos,if_neg,dite_false,ite_false,Nat.add_sub_cancel_left] using
    record_phase_block_spec binaryHornerRoundProgram 20 (by decide)
      recordPhaseHornerPorts 884 i

private theorem record_phase_spec_loop :
    FragmentSpec binarySquareLoopProgram binaryRecordPhaseProgram
      (recordPhasePC 884 (by decide)) recordPhaseLoopPorts (fun _ => paidJump 1874) := by
  intro i
  have hi := i.isLt
  simpa only [binaryRecordPhaseProgram,recordPhasePC,Function.Embedding.coeFn_mk,
    show ¬ (884+i.val < 9) by omega,show ¬ (884+i.val < 17) by omega,
    show ¬ (884+i.val = 17) by omega,show ¬ (884+i.val = 18) by omega,
    show ¬ (884+i.val = 19) by omega,show ¬ (884+i.val < 884) by omega,
    show (884+i.val < 1874) by omega,dif_pos,dif_neg,if_pos,if_neg,
    dite_false,ite_false,Nat.add_sub_cancel_left] using
    record_phase_block_spec binarySquareLoopProgram 884 (by decide)
      recordPhaseLoopPorts 1874 i

private theorem record_phase_call {s k : ℕ}
    (P : Fin s → BitStackInstruction s k)
    (pc : Fin s ↪ Fin 1876) (port : Fin k ↪ Fin 30) (target : Fin 1876)
    (hs : FragmentSpec P binaryRecordPhaseProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (frame : Fin 30 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryRecordPhaseProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump s 1876 k 30 P
    binaryRecordPhaseProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private def phaseCfg (pc : Fin 1876) (frame : Fin 30 → List Bool) :
    BitStackConfig 1876 31 := ⟨pc,Fin.snoc frame []⟩

private def phaseInputFrame (nx ny : Bool) (xs ys ds ps ks : List Bool) :
    Fin 30 → List Bool := fun i => (binaryRecordPhaseInput nx ny xs ys ds ps ks).tapes i.castSucc

private theorem phase_input_frame (nx ny : Bool) (xs ys ds ps ks : List Bool) :
    binaryRecordPhaseInput nx ny xs ys ds ps ks =
      phaseCfg 0 (phaseInputFrame nx ny xs ys ds ps ks) := by
  apply congrArg (fun ts : Fin 31 → List Bool =>
    (⟨0,ts⟩ : BitStackConfig 1876 31))
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp [phaseInputFrame,binaryRecordPhaseInput]

private theorem phase_framed_restrict {k : ℕ} (port : Fin k ↪ Fin 30)
    (v : Fin k → List Bool) (frame : Fin 30 → List Bool)
    (h : ∀ i, v i = frame (port i)) :
    framedTapes port v frame = frame := by
  have hv : v = fun i => frame (port i) := funext h
  rw [hv]
  exact framed_restrict port frame

private theorem phase_copy (nx ny : Bool) (xs ys ds ps ks : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ 5*ps.length+3 ∧
      bitStackRun binaryRecordPhaseProgram steps
        (phaseCfg 0 (phaseInputFrame nx ny xs ys ds ps ks)) =
        phaseCfg 9 (Function.update (phaseInputFrame nx ny xs ys ds ps ks) 8 ps) := by
  let f := phaseInputFrame nx ny xs ys ds ps ks
  have hf : framedTapes recordPhaseCopyPorts (binaryCopyInput ps).tapes f = f := by
    apply phase_framed_restrict recordPhaseCopyPorts (binaryCopyInput ps).tapes f
    intro i; fin_cases i <;> simp [recordPhaseCopyPorts,binaryCopyInput,f,phaseInputFrame,
      binaryRecordPhaseInput]
  have hout : framedTapes recordPhaseCopyPorts (binaryCopyOutput ps).tapes f =
      Function.update f 8 ps := by
    have hv : (binaryCopyOutput ps).tapes = Function.update (binaryCopyInput ps).tapes 1 ps := by
      funext i; fin_cases i <;> simp [binaryCopyInput,binaryCopyOutput,Function.update]
    rw [hv,framed_update,hf]
    rfl
  obtain ⟨steps,hpos,hb,he⟩ := record_phase_call binaryCopyProgram
    (recordPhasePC 0 (by decide)) recordPhaseCopyPorts 9 record_phase_spec_copy
    (binaryCopyInput ps) (binaryCopyOutput ps) f (5*ps.length+2) hf
    (binary_stack_copy_execution ps).1 ((binary_stack_copy_execution ps).2.1)
  refine ⟨steps,hpos,by omega,?_⟩
  rw [hout] at he
  simpa only [phaseCfg,recordPhasePC,binaryCopyInput,binaryCopyOutput,f,
    Function.Embedding.coeFn_mk,Fin.val_zero,Nat.zero_add,Fin.reduceFinMk] using he

private theorem phase_clock (nx ny : Bool) (xs ys ds ps ks : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ binaryClockBudget ps+1 ∧
      bitStackRun binaryRecordPhaseProgram steps
        (phaseCfg 9 (Function.update (phaseInputFrame nx ny xs ys ds ps ks) 8 ps)) =
        phaseCfg 17
          (Function.update (Function.update
            (Function.update (phaseInputFrame nx ny xs ys ds ps ks) 8 ps) 8 [])
            9 (List.replicate (binaryLSBValue ps) true)) := by
  let f := Function.update (phaseInputFrame nx ny xs ys ds ps ks) 8 ps
  have hf : framedTapes recordPhaseClockPorts (binaryClockInput ps).tapes f = f := by
    apply phase_framed_restrict recordPhaseClockPorts (binaryClockInput ps).tapes f
    intro i; fin_cases i <;> simp [recordPhaseClockPorts,binaryClockInput,Function.update,
      f,phaseInputFrame,binaryRecordPhaseInput]
  have hv : (binaryClockOutput (binaryLSBValue ps)).tapes =
      Function.update (Function.update (binaryClockInput ps).tapes 0 []) 1
        (List.replicate (binaryLSBValue ps) true) := by
    funext i; fin_cases i <;> simp [binaryClockInput,binaryClockOutput,Function.update]
  have hout : framedTapes recordPhaseClockPorts
      (binaryClockOutput (binaryLSBValue ps)).tapes f =
      Function.update (Function.update f 8 []) 9
        (List.replicate (binaryLSBValue ps) true) := by
    rw [hv,framed_update,framed_update,hf]
    simp [recordPhaseClockPorts,reservedPorts]
  obtain ⟨steps,hpos,hb,he⟩ := record_phase_call binaryClockProgram
    (recordPhasePC 9 (by decide)) recordPhaseClockPorts 17 record_phase_spec_clock
    (binaryClockInput ps) (binaryClockOutput (binaryLSBValue ps)) f
    (binaryClockBudget ps) hf (binary_stack_clock_generation_execution.1 ps).1 rfl
  refine ⟨steps,hpos,hb,?_⟩
  rw [hout] at he
  simpa only [phaseCfg,recordPhasePC,binaryClockInput,binaryClockOutput,f,
    Function.Embedding.coeFn_mk,Fin.val_zero,Nat.add_zero,Fin.reduceFinMk] using he

private theorem phase_push (pc target : Fin 1876) (i : Fin 30) (b : Bool)
    (frame : Fin 30 → List Bool)
    (h : binaryRecordPhaseProgram pc = .push i.castSucc b target) :
    bitStackRun binaryRecordPhaseProgram 1 (phaseCfg pc frame) =
      phaseCfg target (Function.update frame i (b::frame i)) := by
  change bitStackStep binaryRecordPhaseProgram (phaseCfg pc frame) = _
  unfold bitStackStep
  dsimp only [phaseCfg]
  rw [h]
  simp only [snoc_update]
  congr 1
  simp

private theorem phase_pop (pc empty zero one : Fin 1876) (i : Fin 30)
    (frame : Fin 30 → List Bool) (b : Bool) (tail : List Bool)
    (h : binaryRecordPhaseProgram pc = .pop i.castSucc empty zero one)
    (ht : frame i = b::tail) :
    bitStackRun binaryRecordPhaseProgram 1 (phaseCfg pc frame) =
      phaseCfg (if b then one else zero) (Function.update frame i tail) := by
  have hbranch := binary_stack_assembly_execution.2.2.2.1
    1876 30 binaryRecordPhaseProgram pc empty zero one i frame h
  rw [ht] at hbranch
  simpa only [phaseCfg] using hbranch

private theorem phase_pop_empty (pc empty zero one : Fin 1876) (i : Fin 30)
    (frame : Fin 30 → List Bool)
    (h : binaryRecordPhaseProgram pc = .pop i.castSucc empty zero one)
    (ht : frame i = []) :
    bitStackRun binaryRecordPhaseProgram 1 (phaseCfg pc frame) = phaseCfg empty frame := by
  have hbranch := binary_stack_assembly_execution.2.2.2.1
    1876 30 binaryRecordPhaseProgram pc empty zero one i frame h
  rw [ht] at hbranch
  simpa only [phaseCfg] using hbranch

private theorem phase_scale_two (frame : Fin 30 → List Bool) (out rest : List Bool) :
    bitStackRun binaryRecordPhaseProgram 2
      (phaseCfg 18 (Function.update (Function.update frame 5 out) 9 (true::rest))) =
      phaseCfg 18 (Function.update (Function.update frame 5 (false::out)) 9 rest) := by
  let f := Function.update frame 5 out
  let g := Function.update f 9 (true::rest)
  have hp := phase_pop 18 20 19 19 9 g true rest (by rfl)
    (show g 9 = true::rest by simp [g])
  have hu := phase_push 19 18 5 false (Function.update g 9 rest) (by rfl)
  have hc : 2 = 1+1 := rfl
  rw [hc,run_add,hp]
  simp only [if_true]
  rw [hu]
  congr 1
  simpa [f,g,Function.update] using
    (Function.update_comm (by decide : (9:Fin 30) ≠ 5)
      rest (false::out) f)

private theorem replicate_false_append (n : ℕ) (out : List Bool) :
    List.replicate n false ++ false::out = List.replicate (n+1) false ++ out := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,List.append_assoc]

private theorem phase_scale_loop (n : ℕ) (frame : Fin 30 → List Bool) (out : List Bool) :
    bitStackRun binaryRecordPhaseProgram (2*n+1)
      (phaseCfg 18 (Function.update (Function.update frame 5 out) 9
        (List.replicate n true))) =
      phaseCfg 20 (Function.update
        (Function.update frame 5 (List.replicate n false ++ out)) 9 []) := by
  induction n generalizing frame out with
  | zero =>
    let f := Function.update frame 5 out
    let g := Function.update f 9 []
    have hp := phase_pop_empty 18 20 19 19 9 g (by rfl)
      (show g 9 = [] by simp [g])
    simpa [phaseCfg,f,g,Function.update] using hp
  | succ n ih =>
    have ht : 2*(n+1)+1 = (2*n+1)+2 := by omega
    rw [ht,run_add]
    rw [show List.replicate (n+1) true = true::List.replicate n true by rfl]
    rw [phase_scale_two]
    simpa [replicate_false_append] using ih frame (false::out)

private def recordPhaseSignedTape (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits

private theorem record_phase_signed_decode (z : ℤ) :
    binarySignedTapeValue (recordPhaseSignedTape z) = z := by
  by_cases hz : z < 0
  · simp [recordPhaseSignedTape,binarySignedTapeValue,binarySignedValue,
      binary_lsb_value_bits,hz,
      abs_of_neg hz]
  · simp [recordPhaseSignedTape,binarySignedTapeValue,binarySignedValue,
      binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem phase_horner (nx ny : Bool) (xs ys ds ps ks : List Bool)
    (dpos : 0 < binaryLSBValue ds) :
    let p := binaryLSBValue ps
    let fs := recordPhaseScaleTape p
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let a := x*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
    let b := y*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
    ∀ (frame : Fin 30 → List Bool),
      (∀ i : Fin 30, i.val < 5 → frame i =
        (phaseInputFrame nx ny xs ys ds ps ks) i) →
      frame 5 = fs → (∀ i : Fin 30, 6 ≤ i.val → frame i = []) →
      ∃ steps, 0 < steps ∧ steps ≤ binaryHornerRoundBudget xs ys ds fs+1 ∧
        bitStackRun binaryRecordPhaseProgram steps (phaseCfg 20 frame) =
          phaseCfg 884
            (Function.update (Function.update frame 6 (recordPhaseSignedTape a))
              7 (recordPhaseSignedTape b)) := by
  intro p fs x y a b frame hsrc hscale hblank
  let input := binaryHornerRoundInput nx ny xs ys ds fs
  let roundOut := binaryHornerRoundOutput nx ny xs ys ds fs a b
  have hf : framedTapes recordPhaseHornerPorts input.tapes frame = frame := by
    apply phase_framed_restrict recordPhaseHornerPorts input.tapes frame
    intro i; fin_cases i <;>
      simp [input,binaryHornerRoundInput,recordPhaseHornerPorts,reservedPorts,
        phaseInputFrame,binaryRecordPhaseInput,recordPhaseScaleTape,hsrc,hscale,hblank]
  have hv : roundOut.tapes =
      Function.update (Function.update input.tapes 4 (recordPhaseSignedTape a))
        5 (recordPhaseSignedTape b) := by
    funext i; fin_cases i <;> simp [roundOut,input,binaryHornerRoundInput,
      binaryHornerRoundOutput,recordPhaseSignedTape,Function.update]
  have hout : framedTapes recordPhaseHornerPorts roundOut.tapes frame =
      Function.update (Function.update frame 6 (recordPhaseSignedTape a))
        7 (recordPhaseSignedTape b) := by
    rw [hv,framed_update,framed_update,hf]
    simp [recordPhaseHornerPorts,reservedPorts]
  have hrun := binary_stack_horner_round_execution.1 nx ny xs ys ds fs dpos
  rcases hrun with ⟨hrun,_,_,_,_,_,_,_,_,hhalt,_,_,_⟩
  rw [hrun] at hhalt
  obtain ⟨steps,hpos,hb,he⟩ := record_phase_call binaryHornerRoundProgram
    (recordPhasePC 20 (by decide)) recordPhaseHornerPorts 884 record_phase_spec_horner
    input roundOut frame (binaryHornerRoundBudget xs ys ds fs) hf hrun hhalt
  refine ⟨steps,hpos,by omega,?_⟩
  rw [hout] at he
  simpa only [phaseCfg,recordPhasePC,input,binaryHornerRoundInput,binaryHornerRoundOutput,
    Function.Embedding.coeFn_mk,Fin.val_zero,Nat.add_zero,Fin.reduceFinMk] using he

private theorem phase_square (a b : ℤ) (ps ks : List Bool)
    (frame : Fin 30 → List Bool)
    (h6 : frame 6 = recordPhaseSignedTape a) (h7 : frame 7 = recordPhaseSignedTape b)
    (hps : frame 3 = ps) (hks : frame 4 = ks)
    (hblank : ∀ i : Fin 30, 8 ≤ i.val → frame i = []) :
    ∃ steps, 0 < steps ∧
      steps ≤ binarySquareLoopBudget (decide (a<0)) (decide (b<0))
        a.natAbs.bits b.natAbs.bits ps ks+1 ∧
      bitStackRun binaryRecordPhaseProgram steps (phaseCfg 884 frame) =
        phaseCfg 1874
          (Function.update
            (Function.update frame 6
              (squareLoopTapes ps (squareLoopEncode (a,b)) (binaryLSBValue ks)).1)
            7 (squareLoopTapes ps (squareLoopEncode (a,b)) (binaryLSBValue ks)).2) := by
  let input := binarySquareLoopInput (decide (a<0)) (decide (b<0))
    a.natAbs.bits b.natAbs.bits ps ks
  let loopOut := binarySquareLoopOutput ps ks
    (squareLoopTapes ps (squareLoopEncode (a,b)) (binaryLSBValue ks))
  have ha : recordPhaseSignedTape a = (squareLoopEncode (a,b)).1 := rfl
  have hb : recordPhaseSignedTape b = (squareLoopEncode (a,b)).2 := rfl
  have hf : framedTapes recordPhaseLoopPorts input.tapes frame = frame := by
    apply phase_framed_restrict recordPhaseLoopPorts input.tapes frame
    intro i; fin_cases i <;>
      simp [input,binarySquareLoopInput,recordPhaseLoopPorts,reservedPorts,
        squareLoopEncode,recordPhaseSignedTape,h6,h7,hps,hks,hblank]
  have hv : loopOut.tapes = Function.update (Function.update input.tapes 0
      (squareLoopTapes ps (squareLoopEncode (a,b)) (binaryLSBValue ks)).1) 1
      (squareLoopTapes ps (squareLoopEncode (a,b)) (binaryLSBValue ks)).2 := by
    funext i; fin_cases i <;> simp [loopOut,input,binarySquareLoopInput,
      binarySquareLoopOutput,Function.update]
  have hout : framedTapes recordPhaseLoopPorts loopOut.tapes frame =
      Function.update (Function.update frame 6
        (squareLoopTapes ps (squareLoopEncode (a,b)) (binaryLSBValue ks)).1) 7
        (squareLoopTapes ps (squareLoopEncode (a,b)) (binaryLSBValue ks)).2 := by
    rw [hv,framed_update,framed_update,hf]
    simp [recordPhaseLoopPorts,reservedPorts]
  have hloop := (binary_stack_square_loop_execution.1
    (decide (a<0)) (decide (b<0)) a.natAbs.bits b.natAbs.bits ps ks).1
  obtain ⟨steps,hpos,hbnd,he⟩ := record_phase_call binarySquareLoopProgram
    (recordPhasePC 884 (by decide)) recordPhaseLoopPorts 1874 record_phase_spec_loop
    input loopOut frame
    (binarySquareLoopBudget (decide (a<0)) (decide (b<0))
      a.natAbs.bits b.natAbs.bits ps ks) hf hloop rfl
  refine ⟨steps,hpos,by omega,?_⟩
  rw [hout] at he
  simpa only [phaseCfg,recordPhasePC,input,binarySquareLoopInput,binarySquareLoopOutput,
    Function.Embedding.coeFn_mk,Fin.val_zero,Nat.add_zero,Fin.reduceFinMk] using he

private theorem phase_drain_aux (frame : Fin 30 → List Bool) (scale : List Bool) :
    bitStackRun binaryRecordPhaseProgram (scale.length+1)
      (phaseCfg 1874 (Function.update frame 5 scale)) =
      phaseCfg 1875 (Function.update frame 5 []) := by
  induction scale generalizing frame with
  | nil =>
    let f := Function.update frame 5 []
    have he := phase_pop_empty 1874 1875 1874 1874 5 f (by rfl)
      (show f 5 = [] by simp [f])
    simpa [f] using he
  | cons bit scale ih =>
    have hp := phase_pop 1874 1875 1874 1874 5
      (Function.update frame 5 (bit::scale)) bit scale (by rfl) (by simp)
    have ht : (bit::scale).length+1 = (scale.length+1)+1 := by simp
    rw [ht,run_add]
    rw [hp]
    cases bit <;> simpa [phaseCfg,Function.update] using ih frame

private theorem record_phase_staged (nx ny : Bool) (xs ys ds ps ks : List Bool)
    (dpos : 0 < binaryLSBValue ds) :
    ∃ scaleSteps totalSteps,
      scaleSteps ≤ binaryClockBudget ps+5*ps.length+2*binaryLSBValue ps+8 ∧
      bitStackRun binaryRecordPhaseProgram scaleSteps
        (binaryRecordPhaseInput nx ny xs ys ds ps ks) =
        binaryRecordPhaseScaleReady nx ny xs ys ds ps ks ∧
      totalSteps ≤ binaryRecordPhaseBudget nx ny xs ys ds ps ks ∧
      bitStackRun binaryRecordPhaseProgram totalSteps
        (binaryRecordPhaseInput nx ny xs ys ds ps ks) =
        binaryRecordPhaseOutput nx ny xs ys ds ps ks
          (integerDyadicSquares (2^(binaryLSBValue ps))
            (recordPhaseSeed nx ny xs ys ds ps) (binaryLSBValue ks)) := by
  let p := binaryLSBValue ps
  let k := binaryLSBValue ks
  let fs := recordPhaseScaleTape p
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let a := x*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
  let b := y*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
  let seed := recordPhaseSeed nx ny xs ys ds ps
  let z := integerDyadicSquares (2^p) (a,b) k
  let f0 := phaseInputFrame nx ny xs ys ds ps ks
  let fc := Function.update f0 8 ps
  let fclock := Function.update (Function.update fc 8 []) 9 (List.replicate p true)
  let fready := Function.update f0 5 fs
  obtain ⟨tc,hpc,hbc,hcopy⟩ := phase_copy nx ny xs ys ds ps ks
  obtain ⟨tclock,hpclock,hbclock,hclock⟩ := phase_clock nx ny xs ys ds ps ks
  have hclockCopy : bitStackRun binaryRecordPhaseProgram (tclock+tc)
      (phaseCfg 0 f0) = phaseCfg 17 fclock := by
    rw [run_add,hcopy]
    simpa [fc,fclock] using hclock
  have hf5 : fclock 5 = [] := by simp [fclock,fc,f0,phaseInputFrame,binaryRecordPhaseInput]
  have hpush := phase_push 17 18 5 true fclock (by rfl)
  have hpush' : bitStackRun binaryRecordPhaseProgram 1 (phaseCfg 17 fclock) =
      phaseCfg 18 (Function.update fclock 5 [true]) := by
    simpa [hf5] using hpush
  have hprefix : bitStackRun binaryRecordPhaseProgram (1+(tclock+tc))
      (phaseCfg 0 f0) = phaseCfg 18 (Function.update fclock 5 [true]) := by
    rw [run_add,hclockCopy]
    exact hpush'
  have hscale := phase_scale_loop p fclock [true]
  have hclockrep : fclock 9 = List.replicate p true := by
    simp [fclock,fc,Function.update]
  have hscaleInput : Function.update (Function.update fclock 5 [true]) 9
      (List.replicate p true) = Function.update fclock 5 [true] := by
    funext i
    by_cases hi : i = 9
    · subst i; simp [Function.update,hclockrep]
    · simp [Function.update,hi]
  have hreadyFrame : Function.update (Function.update fclock 5 fs) 9 [] = fready := by
    funext i; fin_cases i <;>
      simp [fready,fclock,fc,f0,fs,p,phaseInputFrame,binaryRecordPhaseInput,
        recordPhaseScaleTape,Function.update]
  let scaleSteps := (2*p+1)+(1+(tclock+tc))
  have hreadyRun : bitStackRun binaryRecordPhaseProgram scaleSteps
      (phaseCfg 0 f0) = phaseCfg 20 fready := by
    dsimp [scaleSteps]
    rw [run_add,hprefix,← hscaleInput,hscale]
    rw [show List.replicate p false ++ [true] = fs by rfl,hreadyFrame]
  have hinput : binaryRecordPhaseInput nx ny xs ys ds ps ks = phaseCfg 0 f0 :=
    phase_input_frame nx ny xs ys ds ps ks
  have hreadyState : phaseCfg 20 fready =
      binaryRecordPhaseScaleReady nx ny xs ys ds ps ks := by
    apply congrArg (fun ts : Fin 31 → List Bool =>
      (⟨20,ts⟩ : BitStackConfig 1876 31))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
      fin_cases j <;> simp [phaseCfg,fready,f0,phaseInputFrame,binaryRecordPhaseInput,
        binaryRecordPhaseScaleReady,p,fs,recordPhaseScaleTape,Function.update] <;> rfl
  have hreadyBound : scaleSteps ≤ binaryClockBudget ps+5*ps.length+2*p+8 := by
    dsimp [scaleSteps]
    omega
  have hsrc : ∀ i : Fin 30, i.val < 5 → fready i = f0 i := by
    intro i hi
    have hne : i ≠ (5:Fin 30) := by
      intro h; have hv := congrArg Fin.val h; omega
    change Function.update f0 5 fs i = f0 i
    exact Function.update_of_ne hne fs f0
  have hscaleTape : fready 5 = fs := by simp [fready]
  have hf0blank : ∀ i : Fin 30, 6 ≤ i.val → f0 i = [] := by
    intro i hi
    change (binaryRecordPhaseInput nx ny xs ys ds ps ks).tapes i.castSucc = []
    fin_cases i <;> simp_all [binaryRecordPhaseInput] <;> rfl
  have hblank : ∀ i : Fin 30, 6 ≤ i.val → fready i = [] := by
    intro i hi
    have hne : i ≠ (5:Fin 30) := by intro h; have hv := congrArg Fin.val h; omega
    change Function.update f0 5 fs i = []
    rw [Function.update_of_ne hne fs f0]
    exact hf0blank i hi
  obtain ⟨th,hpth,hbth,hhorner⟩ := phase_horner nx ny xs ys ds ps ks dpos
    fready hsrc hscaleTape hblank
  have hseed : seed = (a,b) := by
    simp [seed,recordPhaseSeed,a,b,x,y,fs,p,record_phase_scale_value]
  let fhorner := Function.update (Function.update fready 6 (recordPhaseSignedTape a))
    7 (recordPhaseSignedTape b)
  have hreadyHorner : bitStackRun binaryRecordPhaseProgram (th+scaleSteps)
      (phaseCfg 0 f0) = phaseCfg 884 fhorner := by
    rw [run_add,hreadyRun]
    simpa [fhorner] using hhorner
  have h6 : fhorner 6 = recordPhaseSignedTape a := by simp [fhorner,Function.update]
  have h7 : fhorner 7 = recordPhaseSignedTape b := by simp [fhorner,Function.update]
  have hps : fhorner 3 = ps := by
    simp [fhorner,fready,f0,phaseInputFrame,binaryRecordPhaseInput,Function.update]
  have hks : fhorner 4 = ks := by
    simp [fhorner,fready,f0,phaseInputFrame,binaryRecordPhaseInput,Function.update]
  have hblankLoop : ∀ i : Fin 30, 8 ≤ i.val → fhorner i = [] := by
    intro i hi
    have hne7 : i ≠ (7:Fin 30) := by intro h; have hv := congrArg Fin.val h; omega
    have hne6 : i ≠ (6:Fin 30) := by intro h; have hv := congrArg Fin.val h; omega
    have hne5 : i ≠ (5:Fin 30) := by intro h; have hv := congrArg Fin.val h; omega
    dsimp only [fhorner]
    have h7up : Function.update (Function.update fready 6 (recordPhaseSignedTape a))
        7 (recordPhaseSignedTape b) i =
          Function.update fready 6 (recordPhaseSignedTape a) i :=
      Function.update_of_ne hne7 (recordPhaseSignedTape b)
        (Function.update fready 6 (recordPhaseSignedTape a))
    have h6up : Function.update fready 6 (recordPhaseSignedTape a) i = fready i :=
      Function.update_of_ne hne6 (recordPhaseSignedTape a) fready
    have h5up : fready i = f0 i := Function.update_of_ne hne5 fs f0
    rw [h7up,h6up,h5up]
    exact hf0blank i (by omega)
  obtain ⟨tloop,hptloop,hbtloop,hloop⟩ := phase_square a b ps ks fhorner
    h6 h7 hps hks hblankLoop
  let t := squareLoopTapes ps (squareLoopEncode (a,b)) k
  let floop := Function.update (Function.update fhorner 6 t.1) 7 t.2
  have hhornerLoop : bitStackRun binaryRecordPhaseProgram (tloop+(th+scaleSteps))
      (phaseCfg 0 f0) = phaseCfg 1874 floop := by
    rw [run_add,hreadyHorner]
    simpa [floop,t] using hloop
  have hfloopScale : floop 5 = fs := by
    simp [floop,fhorner,fready,Function.update]
  have hdrain := phase_drain_aux floop fs
  have hfull : bitStackRun binaryRecordPhaseProgram
      ((fs.length+1)+(tloop+(th+scaleSteps))) (phaseCfg 0 f0) =
      phaseCfg 1875 (Function.update floop 5 []) := by
    rw [run_add,hhornerLoop]
    have hframe : Function.update floop 5 fs = floop := by
      funext i
      by_cases hi : i = 5
      · subst i; simp [hfloopScale]
      · simp [Function.update,hi]
    have hstart : phaseCfg 1874 floop =
        phaseCfg 1874 (Function.update floop 5 fs) :=
      congrArg (phaseCfg 1874) hframe.symm
    rw [hstart]
    exact hdrain
  have hiterate : t = squareLoopEncode
      (integerDyadicSquares (2^p) seed k) := by
    dsimp [t]
    rw [square_loop_tapes_encode]
    rw [← hseed]
  have ht1 : t.1 = recordPhaseSignedTape
      (integerDyadicSquares (2^p) seed k).1 := by
    rw [hiterate]
    rfl
  have ht2 : t.2 = recordPhaseSignedTape
      (integerDyadicSquares (2^p) seed k).2 := by
    rw [hiterate]
    rfl
  have houtput : phaseCfg 1875 (Function.update floop 5 []) =
      binaryRecordPhaseOutput nx ny xs ys ds ps ks
        (integerDyadicSquares (2^p) seed k) := by
    unfold binaryRecordPhaseOutput
    apply congrArg (fun ts : Fin 31 → List Bool =>
      (⟨1875,ts⟩ : BitStackConfig 1876 31))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
      fin_cases j <;> simp [phaseCfg,floop,fhorner,fready,f0,phaseInputFrame,
        binaryRecordPhaseInput,Function.update,recordPhaseSignedTape,ht1,ht2]
  have htotal : (fs.length+1)+(tloop+(th+scaleSteps)) ≤
      binaryRecordPhaseBudget nx ny xs ys ds ps ks := by
    have hseed' : recordPhaseSeed nx ny xs ys ds ps = (a,b) := by
      change seed = (a,b)
      exact hseed
    simp only [binaryRecordPhaseBudget,p,seed,hseed',Prod.fst,Prod.snd]
    have hfs : fs.length = p+1 := by simp [fs,recordPhaseScaleTape]
    rw [hfs]
    have hth' : th ≤ binaryHornerRoundBudget xs ys ds fs+1 := by
      simpa [p,fs] using hbth
    have hloopBudget' : tloop ≤
        binarySquareLoopBudget (decide (a<0)) (decide (b<0))
          a.natAbs.bits b.natAbs.bits ps ks+1 := by
      simpa only [Prod.fst,Prod.snd] using hbtloop
    omega
  refine ⟨scaleSteps,(fs.length+1)+(tloop+(th+scaleSteps)),?_,?_,htotal,?_⟩
  · exact hreadyBound
  · rw [← hinput] at hreadyRun
    exact hreadyRun.trans hreadyState
  · rw [← hinput] at hfull
    exact hfull.trans houtput

private theorem record_phase_no_push_fresh :
    NoPushFresh binaryRecordPhaseProgram := by
  intro pc i b next hi
  unfold binaryRecordPhaseProgram at hi
  split at hi
  · exact record_phase_block_no_push_fresh _ _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact record_phase_block_no_push_fresh _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · cases hi
        intro h
        have hv := congrArg Fin.val h
        norm_num at hv
      · split at hi
        · cases hi
        · split at hi
          · cases hi
            intro h
            have hv := congrArg Fin.val h
            norm_num at hv
          · split at hi
            · exact record_phase_block_no_push_fresh binaryHornerRoundProgram 20
                (by decide) recordPhaseHornerPorts 884 _ _ _ _ hi
            · split at hi
              · exact record_phase_block_no_push_fresh binarySquareLoopProgram 884
                  (by decide) recordPhaseLoopPorts 1874 _ _ _ _ hi
              · split at hi
                · cases hi
                · cases hi

private theorem record_phase_value_decode (z : ℤ) :
    binarySignedValue (decide (z<0)) z.natAbs.bits = z := by
  by_cases hz : z < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem record_phase_contract : BinaryRecordPhaseContract := by
  intro nx ny xs ys ds ps ks hd
  dsimp only
  obtain ⟨scaleSteps,totalSteps,hscaleBound,hscaleReach,htotal,hfinal⟩ :=
    record_phase_staged nx ny xs ys ds ps ks hd
  let fuel := binaryRecordPhaseBudget nx ny xs ys ds ps ks
  let input := binaryRecordPhaseInput nx ny xs ys ds ps ks
  let z := integerDyadicSquares (2^(binaryLSBValue ps))
    (recordPhaseSeed nx ny xs ys ds ps) (binaryLSBValue ks)
  have hrun : bitStackRun binaryRecordPhaseProgram fuel input =
      binaryRecordPhaseOutput nx ny xs ys ds ps ks z := by
    have hdecomp : fuel = (fuel-totalSteps)+totalSteps := by omega
    rw [hdecomp,run_add,hfinal]
    exact run_halt binaryRecordPhaseProgram _ rfl (fuel-totalSteps)
  have hhalt : binaryRecordPhaseProgram (binaryRecordPhaseOutput nx ny xs ys ds ps ks z).pc =
      .halt := rfl
  have hspace := fresh_and_space 1876 30 binaryRecordPhaseProgram
    record_phase_no_push_fresh input rfl
  have hinitial : bitStackStoredBits input =
      xs.length+ys.length+ds.length+ps.length+ks.length+2 := by
    simp [input,bitStackStoredBits,binaryRecordPhaseInput,Fin.sum_univ_succ]
    omega
  refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]
    change (binarySignedTapeValue (recordPhaseSignedTape z.1),
      binarySignedTapeValue (recordPhaseSignedTape z.2)) = z
    exact Prod.ext (record_phase_signed_decode z.1) (record_phase_signed_decode z.2)
  · rw [hrun]
    simp [binaryRecordPhaseOutput,Nat.size_eq_bits_len]
    simp [z,Nat.add_comm]
  · rw [hrun]
    simp [binaryRecordPhaseOutput,Nat.size_eq_bits_len]
    simp [z,Nat.add_comm]
  · rw [hrun]
    intro i hi h6 h7
    fin_cases i <;> simp_all [binaryRecordPhaseOutput]
  · rw [hrun]
    exact hhalt
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hrun]
    exact run_halt binaryRecordPhaseProgram _ hhalt extra
  · intro t
    exact (hspace t).1
  · intro t ht
    have hs : bitStackStoredBits (bitStackRun binaryRecordPhaseProgram t input) ≤
        xs.length+ys.length+ds.length+ps.length+ks.length+2+t := by
      simpa only [hinitial] using (hspace t).2
    exact hs.trans (Nat.add_le_add_left ht
      (xs.length+ys.length+ds.length+ps.length+ks.length+2))
  · exact ⟨scaleSteps,hscaleBound,hscaleReach⟩

private theorem record_phase_all_int : BinaryRecordPhaseAllIntConsumer := by
  intro x y D p k hD
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x :=
    record_phase_value_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y :=
    record_phase_value_decode y
  have hD' : 0 < binaryLSBValue D.bits := by
    simpa [binary_lsb_value_bits] using hD
  have hmain := record_phase_contract (decide (x<0)) (decide (y<0))
    x.natAbs.bits y.natAbs.bits D.bits p.bits k.bits hD'
  dsimp only at hmain
  rcases hmain with ⟨hrun,_,_,_,_,_,hval,_,_,_,_,_,_,_,_⟩
  have hseed : recordPhaseSeed (decide (x<0)) (decide (y<0))
      x.natAbs.bits y.natAbs.bits D.bits p.bits =
      (x*((2^p : ℕ) : ℤ)/(D:ℤ),y*((2^p : ℕ) : ℤ)/(D:ℤ)) := by
    simp [recordPhaseSeed,binary_lsb_value_bits,hx,hy]
  have hrun' := hrun
  have hval' := hval
  simp only [binary_lsb_value_bits] at hrun' hval'
  rw [hseed] at hrun' hval'
  exact ⟨hrun',hval'⟩

/-- G78: generated binary scale, actual source rounding, and the same rounded
outputs passed into the repeated-square program in one physical run. -/
theorem binary_stack_record_phase_execution : BinaryRecordPhasePackage :=
  ⟨record_phase_contract,record_phase_all_int⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTaylorRecordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerLoop
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
set_option backward.isDefEq.respectTransparency false
/-! Actual zero-test, predecessor and record generation for every term count. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

private theorem decode (z : ℤ) : binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]
private def cfg (pc : Fin 1033) (nn : Bool) (ns ds ps a3 a4 a5 a6 a7 a8 a9 : List Bool) :
    BitStackConfig 1033 26 :=
  ⟨pc, ![nn::ns,ds,ps,a3,a4,a5,a6,a7,a8,a9,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

private theorem copy0_spec : FragmentSpec binaryCopyProgram binaryTaylorRecordProgram
    (taylorRecordPC 0 (by decide)) taylorRecordCopyPorts (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl
private theorem compare_spec : FragmentSpec binaryUnsignedLeProgram binaryTaylorRecordProgram
    (taylorRecordPC 9 (by decide)) taylorRecordComparePorts (fun _ => paidJump 24) := by
  intro i; fin_cases i <;> rfl
private theorem copy25_spec : FragmentSpec binaryCopyProgram binaryTaylorRecordProgram
    (taylorRecordPC 25 (by decide)) taylorRecordCopyPorts (fun _ => paidJump 34) := by
  intro i; fin_cases i <;> rfl
private theorem sub_spec : FragmentSpec binaryStackSubProgram binaryTaylorRecordProgram
    (taylorRecordPC 35 (by decide)) taylorRecordSubPorts (fun _ => paidJump 53) := by
  intro i; fin_cases i <;> rfl
private theorem loop_spec : FragmentSpec binaryHornerLoopProgram binaryTaylorRecordProgram
    (taylorRecordPC 53 (by decide)) taylorRecordLoopPorts (fun _ => paidJump 1032) := by
  intro i
  have h0 : ¬ (taylorRecordPC 53 (by decide) i).val < 9 := by simp [taylorRecordPC]; omega
  have h1 : ¬ (taylorRecordPC 53 (by decide) i).val < 24 := by simp [taylorRecordPC]; omega
  have h2 : ¬ (taylorRecordPC 53 (by decide) i).val = 24 := by simp [taylorRecordPC]; omega
  have h3 : ¬ (taylorRecordPC 53 (by decide) i).val < 34 := by simp [taylorRecordPC]; omega
  have h4 : ¬ (taylorRecordPC 53 (by decide) i).val = 34 := by simp [taylorRecordPC]; omega
  have h5 : ¬ (taylorRecordPC 53 (by decide) i).val < 53 := by simp [taylorRecordPC]
  have h6 : (taylorRecordPC 53 (by decide) i).val < 1029 := by
    simp only [taylorRecordPC,Function.Embedding.coeFn_mk]; omega
  unfold binaryTaylorRecordProgram
  rw [dif_neg h0,dif_neg h1,if_neg h2,dif_neg h3,if_neg h4,dif_neg h5,dif_pos h6]
  have hi : (⟨(taylorRecordPC 53 (by decide) i).val-53,by omega⟩ : Fin 976) = i := by
    apply Fin.ext; simp [taylorRecordPC]
  rw [hi]
  cases hp : binaryHornerLoopProgram i <;> simp [taylorRecordBlock,hp]

private theorem frame_copy (v : Fin 3 → List Bool) (f : Fin 25 → List Bool) :
    framedTapes taylorRecordCopyPorts v f = ![f 0,f 1,v 0,v 1,f 4,v 2,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at taylorRecordCopyPorts v f 0
  · exact framed_at taylorRecordCopyPorts v f 1
  · apply framed_off; decide
  · exact framed_at taylorRecordCopyPorts v f 2
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide

private theorem frame_compare (v : Fin 3 → List Bool) (f : Fin 25 → List Bool) :
    framedTapes taylorRecordComparePorts v f = ![f 0,f 1,f 2,v 0,v 1,v 2,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at taylorRecordComparePorts v f 0
  · exact framed_at taylorRecordComparePorts v f 1
  · exact framed_at taylorRecordComparePorts v f 2
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide

private theorem frame_sub (v : Fin 4 → List Bool) (f : Fin 25 → List Bool) :
    framedTapes taylorRecordSubPorts v f = ![f 0,f 1,f 2,v 0,v 1,v 2,v 3,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at taylorRecordSubPorts v f 0
  · exact framed_at taylorRecordSubPorts v f 1
  · exact framed_at taylorRecordSubPorts v f 2
  · exact framed_at taylorRecordSubPorts v f 3
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide

private theorem frame_loop (v : Fin 21 → List Bool) (f : Fin 25 → List Bool) :
    framedTapes taylorRecordLoopPorts v f = ![v 0,v 1,f 2,f 3,f 4,f 5,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20] := by
  funext i; fin_cases i
  · exact framed_at taylorRecordLoopPorts v f 0
  · exact framed_at taylorRecordLoopPorts v f 1
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at taylorRecordLoopPorts v f 2
  · exact framed_at taylorRecordLoopPorts v f 3
  · exact framed_at taylorRecordLoopPorts v f 4
  · exact framed_at taylorRecordLoopPorts v f 5
  · exact framed_at taylorRecordLoopPorts v f 6
  · exact framed_at taylorRecordLoopPorts v f 7
  · exact framed_at taylorRecordLoopPorts v f 8
  · exact framed_at taylorRecordLoopPorts v f 9
  · exact framed_at taylorRecordLoopPorts v f 10
  · exact framed_at taylorRecordLoopPorts v f 11
  · exact framed_at taylorRecordLoopPorts v f 12
  · exact framed_at taylorRecordLoopPorts v f 13
  · exact framed_at taylorRecordLoopPorts v f 14
  · exact framed_at taylorRecordLoopPorts v f 15
  · exact framed_at taylorRecordLoopPorts v f 16
  · exact framed_at taylorRecordLoopPorts v f 17
  · exact framed_at taylorRecordLoopPorts v f 18
  · exact framed_at taylorRecordLoopPorts v f 19
  · exact framed_at taylorRecordLoopPorts v f 20

private theorem snoc_vec (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : List Bool) :
    Fin.snoc (![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24] : Fin 25 → List Bool) [] =
      ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,[]] := by
  funext i; fin_cases i <;> rfl
private theorem call {p k : ℕ} (P : Fin p → BitStackInstruction p k)
    (pc : Fin p ↪ Fin 1033) (port : Fin k ↪ Fin 25) (target : Fin 1033)
    (hs : FragmentSpec P binaryTaylorRecordProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 25 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, steps ≤ budget+1 ∧
      bitStackRun binaryTaylorRecordProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,_,hb,he⟩ := paid_fragment_jump p 1033 k 25 P
    binaryTaylorRecordProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hb,he⟩

private theorem copy0_run (nn : Bool) (ns ds ps : List Bool) :
    ∃ steps, steps ≤ 5*ps.length+3 ∧
      bitStackRun binaryTaylorRecordProgram steps
        (cfg 0 nn ns ds ps [] [] [] [] [] [] []) =
        cfg 9 nn ns ds ps ps [] [] [] [] [] [] := by
  let f : Fin 25 → List Bool := ![nn::ns,ds,ps,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryCopyProgram (taylorRecordPC 0 (by decide))
    taylorRecordCopyPorts 9 copy0_spec
    (binaryCopyInput ps) (binaryCopyOutput ps) f (5*ps.length+2)
    (by rw [frame_copy]; rfl) (binary_stack_copy_execution ps).1 rfl
  refine ⟨steps,by omega,?_⟩
  simpa only [frame_copy,f,binaryCopyInput,binaryCopyOutput,taylorRecordPC,
    Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,Nat.zero_add,Nat.add_zero,
    Matrix.cons_val,snoc_vec,cfg] using he

private theorem copy25_run (nn : Bool) (ns ds ps : List Bool) :
    ∃ steps, steps ≤ 5*ps.length+3 ∧
      bitStackRun binaryTaylorRecordProgram steps
        (cfg 25 nn ns ds ps [] [] [] [] [] [] []) =
        cfg 34 nn ns ds ps ps [] [] [] [] [] [] := by
  let f : Fin 25 → List Bool := ![nn::ns,ds,ps,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryCopyProgram (taylorRecordPC 25 (by decide))
    taylorRecordCopyPorts 34 copy25_spec
    (binaryCopyInput ps) (binaryCopyOutput ps) f (5*ps.length+2)
    (by rw [frame_copy]; rfl) (binary_stack_copy_execution ps).1 rfl
  refine ⟨steps,by omega,?_⟩
  simpa only [frame_copy,f,binaryCopyInput,binaryCopyOutput,taylorRecordPC,
    Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,Nat.add_zero,
    Matrix.cons_val,snoc_vec,cfg] using he

private theorem compare_run (nn : Bool) (ns ds ps : List Bool) :
    ∃ steps, steps ≤ 2*ps.length+4 ∧
      bitStackRun binaryTaylorRecordProgram steps
        (cfg 9 nn ns ds ps ps [] [] [] [] [] []) =
        cfg 24 nn ns ds ps [] [] [decide (binaryLSBValue ps ≤ 0)] [] [] [] [] := by
  let f : Fin 25 → List Bool := ![nn::ns,ds,ps,ps,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryUnsignedLeProgram (taylorRecordPC 9 (by decide))
    taylorRecordComparePorts 24 compare_spec
    (binaryUnsignedLeInput ps []) (binaryUnsignedLeOutput ps []) f (2*max ps.length 0+3)
    (by rw [frame_compare]; rfl) (binary_stack_comparison_execution.1.2 ps []).1 rfl
  refine ⟨steps,by omega,?_⟩
  simpa only [frame_compare,f,binaryUnsignedLeInput,binaryUnsignedLeOutput,List.length_nil,
    binaryLSBValue,taylorRecordPC,Function.Embedding.coeFn_mk,Fin.val_zero,
    Fin.reduceFinMk,Nat.add_zero,Matrix.cons_val,snoc_vec,cfg] using he

private theorem sub_run (nn : Bool) (ns ds ps : List Bool) :
    ∃ steps, steps ≤ 5*max ps.length 1+4 ∧
      bitStackRun binaryTaylorRecordProgram steps
        (cfg 35 nn ns ds ps ps [true] [] [] [] [] []) =
        cfg 53 nn ns ds ps [] [] [] (binaryLSBValue ps-1).bits [] [] [] := by
  let f : Fin 25 → List Bool := ![nn::ns,ds,ps,ps,[true],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryStackSubProgram (taylorRecordPC 35 (by decide))
    taylorRecordSubPorts 53 sub_spec
    (binaryStackArithmeticInput ps [true])
    (binaryStackArithmeticOutput (binaryLSBValue ps-1)) f (5*max ps.length 1+3)
    (by rw [frame_sub]; rfl) (binary_stack_arithmetic_execution.2 ps [true]).1 rfl
  refine ⟨steps,by omega,?_⟩
  simpa only [frame_sub,f,binaryStackArithmeticInput,binaryStackArithmeticOutput,
    taylorRecordPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,snoc_vec,cfg] using he

private theorem loop_run (nn : Bool) (ns ds ps : List Bool) (m : ℕ) :
    ∃ steps, steps ≤ binaryHornerLoopBudget nn ns ds m.bits+1 ∧
      bitStackRun binaryTaylorRecordProgram steps
        (cfg 53 nn ns ds ps [] [] [] m.bits [] [] []) =
        binaryTaylorRecordOutput nn ns ds ps
          (integerHornerTail (binarySignedValue nn ns) (binaryLSBValue ds) 1 m) := by
  let t := hornerLoopTapes (binarySignedValue nn ns) (binaryLSBValue ds)
    (hornerLoopSeed m.bits) (binaryLSBValue m.bits)
  have ht := binary_stack_horner_loop_execution nn ns ds m.bits
  dsimp only at ht
  let f : Fin 25 → List Bool := ![nn::ns,ds,ps,[],[],[],m.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryHornerLoopProgram (taylorRecordPC 53 (by decide))
    taylorRecordLoopPorts 1032 loop_spec
    (binaryHornerLoopInput nn ns ds m.bits) (binaryHornerLoopOutput nn ns ds t)
    f (binaryHornerLoopBudget nn ns ds m.bits)
    (by rw [frame_loop]; rfl) ht.1 rfl
  have hc : t.counter = [] := by
    change (binaryHornerLoopOutput nn ns ds t).tapes 2 = []
    rw [← ht.1,ht.2.2.2.1]
    simp only [binary_lsb_value_bits]
    split_ifs with h
    · simp [h]
    · rfl
  have ha : t.re = decide ((integerHornerTail (binarySignedValue nn ns)
        (binaryLSBValue ds) 1 m).re<0)::
        (integerHornerTail (binarySignedValue nn ns) (binaryLSBValue ds) 1 m).re.natAbs.bits := by
    change (binaryHornerLoopOutput nn ns ds t).tapes 3 = _
    rw [← ht.1]
    simpa only [binary_lsb_value_bits] using ht.2.2.2.2.1
  have him : t.im = decide ((integerHornerTail (binarySignedValue nn ns)
        (binaryLSBValue ds) 1 m).im<0)::
        (integerHornerTail (binarySignedValue nn ns) (binaryLSBValue ds) 1 m).im.natAbs.bits := by
    change (binaryHornerLoopOutput nn ns ds t).tapes 4 = _
    rw [← ht.1]
    simpa only [binary_lsb_value_bits] using ht.2.2.2.2.2.1
  have hd : t.den = (integerHornerTail (binarySignedValue nn ns)
        (binaryLSBValue ds) 1 m).den.bits := by
    change (binaryHornerLoopOutput nn ns ds t).tapes 5 = _
    rw [← ht.1]
    simpa only [binary_lsb_value_bits] using ht.2.2.2.2.2.2.1
  refine ⟨steps,hb,?_⟩
  simpa only [frame_loop,f,binaryHornerLoopInput,binaryHornerLoopOutput,taylorRecordPC,
    Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,Nat.add_zero,Matrix.cons_val,
    snoc_vec,cfg,hc,ha,him,hd,binaryTaylorRecordOutput] using he

private theorem branch_zero (nn : Bool) (ns ds ps : List Bool)
    (hp : binaryLSBValue ps = 0) :
    bitStackRun binaryTaylorRecordProgram 4
      (cfg 24 nn ns ds ps [] [] [decide (binaryLSBValue ps ≤ 0)] [] [] [] []) =
      binaryTaylorRecordOutput nn ns ds ps
        (integerTaylorRecord (binarySignedValue nn ns) (binaryLSBValue ds) 0) := by
  simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryTaylorRecordProgram,
    cfg,binaryTaylorRecordOutput,integerTaylorRecord,hp]
  funext i; fin_cases i <;> rfl
private theorem branch_positive (nn : Bool) (ns ds ps : List Bool)
    (hp : binaryLSBValue ps ≠ 0) :
    bitStackRun binaryTaylorRecordProgram 1
      (cfg 24 nn ns ds ps [] [] [decide (binaryLSBValue ps ≤ 0)] [] [] [] []) =
      cfg 25 nn ns ds ps [] [] [] [] [] [] [] := by
  have hn : ¬ binaryLSBValue ps ≤ 0 := by omega
  simp [bitStackRun,bitStackStep,binaryTaylorRecordProgram,cfg,hn]
  funext i; fin_cases i <;> rfl
private theorem push_one (nn : Bool) (ns ds ps : List Bool) :
    bitStackRun binaryTaylorRecordProgram 1
      (cfg 34 nn ns ds ps ps [] [] [] [] [] []) =
      cfg 35 nn ns ds ps ps [true] [] [] [] [] [] := by
  simp [bitStackRun,bitStackStep,binaryTaylorRecordProgram,cfg]
  funext i; fin_cases i <;> rfl

private theorem pad (m n : ℕ) (input : BitStackConfig 1033 26) (nn : Bool)
    (ns ds ps : List Bool) (z : IntegerHornerRecord)
    (he : bitStackRun binaryTaylorRecordProgram n input = binaryTaylorRecordOutput nn ns ds ps z)
    (hn : n ≤ m) :
    bitStackRun binaryTaylorRecordProgram m input = binaryTaylorRecordOutput nn ns ds ps z := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem exec (nn : Bool) (ns ds ps : List Bool) :
    bitStackRun binaryTaylorRecordProgram (binaryTaylorRecordBudget nn ns ds ps)
      (binaryTaylorRecordInput nn ns ds ps) = binaryTaylorRecordOutput nn ns ds ps
        (integerTaylorRecord (binarySignedValue nn ns) (binaryLSBValue ds) (binaryLSBValue ps)) := by
  obtain ⟨a,ha,hea⟩ := copy0_run nn ns ds ps
  obtain ⟨b,hb,heb⟩ := compare_run nn ns ds ps
  by_cases hp : binaryLSBValue ps = 0
  · have he : bitStackRun binaryTaylorRecordProgram (4+(b+a))
        (binaryTaylorRecordInput nn ns ds ps) = binaryTaylorRecordOutput nn ns ds ps
          (integerTaylorRecord (binarySignedValue nn ns) (binaryLSBValue ds) 0) := by
      change bitStackRun binaryTaylorRecordProgram (4+(b+a))
        (cfg 0 nn ns ds ps [] [] [] [] [] [] []) = _
      rw [run_add,run_add,hea,heb,branch_zero nn ns ds ps hp]
    rw [hp]
    apply pad _ _ _ _ _ _ _ _ he
    simp only [binaryTaylorRecordBudget,hp,ite_true]; omega
  · obtain ⟨c,hc,hec⟩ := copy25_run nn ns ds ps
    obtain ⟨d,hd,hed⟩ := sub_run nn ns ds ps
    obtain ⟨e,he,hee⟩ := loop_run nn ns ds ps (binaryLSBValue ps-1)
    have hrec : integerTaylorRecord (binarySignedValue nn ns) (binaryLSBValue ds) (binaryLSBValue ps) =
        integerHornerTail (binarySignedValue nn ns) (binaryLSBValue ds) 1 (binaryLSBValue ps-1) := by
      have hh : binaryLSBValue ps = (binaryLSBValue ps-1)+1 := by omega
      conv_lhs => rw [hh]
      rfl
    have hr : bitStackRun binaryTaylorRecordProgram (e+(d+(1+(c+(1+(b+a))))))
        (binaryTaylorRecordInput nn ns ds ps) = binaryTaylorRecordOutput nn ns ds ps
          (integerHornerTail (binarySignedValue nn ns) (binaryLSBValue ds) 1 (binaryLSBValue ps-1)) := by
      change bitStackRun binaryTaylorRecordProgram (e+(d+(1+(c+(1+(b+a))))))
        (cfg 0 nn ns ds ps [] [] [] [] [] [] []) = _
      rw [run_add,run_add,run_add,run_add,run_add,run_add,hea,heb,
        branch_positive nn ns ds ps hp,hec,push_one,hed,hee]
    rw [hrec]
    apply pad _ _ _ _ _ _ _ _ hr
    simp only [binaryTaylorRecordBudget,hp,ite_false]; omega

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1033) (ports : Fin k ↪ Fin 25)
    (target : Fin 1033) (pc : Fin s) (i : Fin 26) (b : Bool) (next : Fin 1033)
    (hi : taylorRecordBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 25 := by
  cases hp : P pc with
  | halt => simp [taylorRecordBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [taylorRecordBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [taylorRecordBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)
private theorem no_push_fresh : NoPushFresh binaryTaylorRecordProgram := by
  intro pc i b next hi
  unfold binaryTaylorRecordProgram at hi
  split at hi
  · exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · contradiction
      · split at hi
        · exact block_no_push _ _ _ _ _ _ _ _ _ hi
        · split at hi
          · cases hi; decide
          · split at hi
            · exact block_no_push _ _ _ _ _ _ _ _ _ hi
            · split at hi
              · exact block_no_push _ _ _ _ _ _ _ _ _ hi
              · split at hi
                · cases hi; decide
                · split at hi
                  · cases hi; decide
                  · split at hi
                    · cases hi; decide
                    · contradiction

/-- All original encodings, including padded zero term counts, with no supplied
record, predecessor or zero-test certificate. -/
theorem binary_stack_taylor_record_execution : BinaryTaylorRecordContract := by
  intro nn ns ds ps
  dsimp only
  have he := exec nn ns ds ps
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]
    exact Prod.ext (decode _) (decode _)
  · rw [he]; exact binary_lsb_value_bits _
  · intro i h0 h1 h2 h7 h8 h9
    rw [he]
    fin_cases i <;> simp_all [binaryTaylorRecordOutput]
  · rw [he]; rfl
  · intro extra
    exact pad _ _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 1033 25 binaryTaylorRecordProgram no_push_fresh
      (binaryTaylorRecordInput nn ns ds ps) rfl k).1
  · intro k hk
    have h := run_stored binaryTaylorRecordProgram (binaryTaylorRecordInput nn ns ds ps) k
    have hi : bitStackStoredBits (binaryTaylorRecordInput nn ns ds ps) =
        ns.length+ds.length+ps.length+1 := by
      simp [bitStackStoredBits,binaryTaylorRecordInput,Fin.sum_univ_succ]; omega
    rw [hi] at h
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling

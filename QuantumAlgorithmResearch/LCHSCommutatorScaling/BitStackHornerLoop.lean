import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerLoopModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerStep
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClock
set_option backward.isDefEq.respectTransparency false
/-! Actual initialization and repeated paid Horner fragments. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

private theorem decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private def cfg (pc : Fin 976) (nn : Bool) (ns ds : List Bool)
    (t : HornerLoopTapes) (clock copy : List Bool) : BitStackConfig 976 21 :=
  ⟨pc, ![nn::ns,ds,t.counter,t.re,t.im,t.den,[],[],[],[],[],[],[],[],[],[],[],[],clock,copy,[]]⟩

private theorem copy_spec : FragmentSpec binaryCopyProgram binaryHornerLoopProgram
    (hornerLoopPC 0 (by decide)) hornerLoopCopyPorts (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl
private theorem clock_spec : FragmentSpec binaryClockProgram binaryHornerLoopProgram
    (hornerLoopPC 9 (by decide)) hornerLoopClockPorts (fun _ => paidJump 17) := by
  intro i; fin_cases i <;> rfl
private theorem body_spec : FragmentSpec binaryHornerStepProgram binaryHornerLoopProgram
    (hornerLoopPC 22 (by decide)) hornerLoopBodyPorts (fun _ => paidJump 21) := by
  intro i
  have h0 : ¬ (hornerLoopPC 22 (by decide) i).val < 9 := by simp [hornerLoopPC]; omega
  have h1 : ¬ (hornerLoopPC 22 (by decide) i).val < 17 := by simp [hornerLoopPC]; omega
  have h2 : (hornerLoopPC 22 (by decide) i).val ≠ 17 := by simp [hornerLoopPC]; omega
  have h3 : (hornerLoopPC 22 (by decide) i).val ≠ 18 := by simp [hornerLoopPC]; omega
  have h4 : (hornerLoopPC 22 (by decide) i).val ≠ 19 := by simp [hornerLoopPC]; omega
  have h5 : (hornerLoopPC 22 (by decide) i).val ≠ 20 := by simp [hornerLoopPC]; omega
  have h6 : (hornerLoopPC 22 (by decide) i).val ≠ 21 := by simp [hornerLoopPC]; omega
  have h7 : (hornerLoopPC 22 (by decide) i).val < 975 := by
    simp only [hornerLoopPC,Function.Embedding.coeFn_mk]; omega
  unfold binaryHornerLoopProgram
  rw [dif_neg h0,dif_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,dif_pos h7]
  have hi : (⟨(hornerLoopPC 22 (by decide) i).val-22,by omega⟩ : Fin 953) = i := by
    apply Fin.ext; simp [hornerLoopPC]
  rw [hi]
  cases hp : binaryHornerStepProgram i <;> simp [hornerLoopBlock,hp]

private theorem frame_copy (v : Fin 3 → List Bool) (f : Fin 20 → List Bool) :
    framedTapes hornerLoopCopyPorts v f = ![f 0,f 1,v 0,f 3,f 4,f 5,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,v 1] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at hornerLoopCopyPorts v f 0
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at hornerLoopCopyPorts v f 2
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
  · exact framed_at hornerLoopCopyPorts v f 1

private theorem frame_clock (v : Fin 3 → List Bool) (f : Fin 20 → List Bool) :
    framedTapes hornerLoopClockPorts v f = ![f 0,f 1,f 2,f 3,f 4,f 5,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,v 1,v 0] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at hornerLoopClockPorts v f 2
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
  · exact framed_at hornerLoopClockPorts v f 1
  · exact framed_at hornerLoopClockPorts v f 0

private theorem frame_body (v : Fin 18 → List Bool) (f : Fin 20 → List Bool) :
    framedTapes hornerLoopBodyPorts v f = ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,f 18,f 19] := by
  funext i; fin_cases i
  · exact framed_at hornerLoopBodyPorts v f 0
  · exact framed_at hornerLoopBodyPorts v f 1
  · exact framed_at hornerLoopBodyPorts v f 2
  · exact framed_at hornerLoopBodyPorts v f 3
  · exact framed_at hornerLoopBodyPorts v f 4
  · exact framed_at hornerLoopBodyPorts v f 5
  · exact framed_at hornerLoopBodyPorts v f 6
  · exact framed_at hornerLoopBodyPorts v f 7
  · exact framed_at hornerLoopBodyPorts v f 8
  · exact framed_at hornerLoopBodyPorts v f 9
  · exact framed_at hornerLoopBodyPorts v f 10
  · exact framed_at hornerLoopBodyPorts v f 11
  · exact framed_at hornerLoopBodyPorts v f 12
  · exact framed_at hornerLoopBodyPorts v f 13
  · exact framed_at hornerLoopBodyPorts v f 14
  · exact framed_at hornerLoopBodyPorts v f 15
  · exact framed_at hornerLoopBodyPorts v f 16
  · exact framed_at hornerLoopBodyPorts v f 17
  · apply framed_off; decide
  · apply framed_off; decide

private theorem snoc_vec (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : List Bool) :
    Fin.snoc (![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19] : Fin 20 → List Bool) [] =
      ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,[]] := by
  funext i; fin_cases i <;> rfl

private theorem call {p k : ℕ} (P : Fin p → BitStackInstruction p k)
    (pc : Fin p ↪ Fin 976) (port : Fin k ↪ Fin 20) (target : Fin 976)
    (hs : FragmentSpec P binaryHornerLoopProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 20 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryHornerLoopProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 976 k 20 P
    binaryHornerLoopProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private def emptyRecord (ms : List Bool) : HornerLoopTapes := ⟨ms,[],[],[]⟩
private theorem copy_run (nn : Bool) (ns ds ms : List Bool) :
    ∃ steps, steps ≤ 5*ms.length+3 ∧
      bitStackRun binaryHornerLoopProgram steps (binaryHornerLoopInput nn ns ds ms) =
        cfg 9 nn ns ds (emptyRecord ms) [] ms := by
  let f : Fin 20 → List Bool := ![nn::ns,ds,ms,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,_,hb,he⟩ := call binaryCopyProgram
    (hornerLoopPC 0 (by decide)) hornerLoopCopyPorts 9 copy_spec
    (binaryCopyInput ms) (binaryCopyOutput ms) f (5*ms.length+2)
    (by rw [frame_copy]; rfl) (binary_stack_copy_execution ms).1 rfl
  refine ⟨steps,by omega,?_⟩
  simpa only [frame_copy,f,binaryCopyInput,binaryCopyOutput,hornerLoopPC,
    Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,Nat.zero_add,Matrix.cons_val,
    snoc_vec,cfg,emptyRecord,binaryHornerLoopInput] using he

private theorem clock_run (nn : Bool) (ns ds ms : List Bool) :
    ∃ steps, steps ≤ binaryClockBudget ms+1 ∧
      bitStackRun binaryHornerLoopProgram steps (cfg 9 nn ns ds (emptyRecord ms) [] ms) =
        cfg 17 nn ns ds (emptyRecord ms) (List.replicate (binaryLSBValue ms) true) [] := by
  let f : Fin 20 → List Bool := ![nn::ns,ds,ms,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],ms]
  obtain ⟨steps,_,hb,he⟩ := call binaryClockProgram
    (hornerLoopPC 9 (by decide)) hornerLoopClockPorts 17 clock_spec
    (binaryClockInput ms) (binaryClockOutput (binaryLSBValue ms)) f (binaryClockBudget ms)
    (by rw [frame_clock]; rfl) (binary_stack_clock_generation_execution.1 ms).1 rfl
  refine ⟨steps,hb,?_⟩
  simpa only [frame_clock,f,binaryClockInput,binaryClockOutput,hornerLoopPC,
    Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,Nat.add_zero,Matrix.cons_val,
    snoc_vec,cfg,emptyRecord] using he

private theorem seed_run (nn : Bool) (ns ds ms clock : List Bool) :
    bitStackRun binaryHornerLoopProgram 4 (cfg 17 nn ns ds (emptyRecord ms) clock []) =
      cfg 21 nn ns ds (hornerLoopSeed ms) clock [] := by
  simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryHornerLoopProgram,
    cfg,emptyRecord,hornerLoopSeed]
  funext i; fin_cases i <;> rfl

private theorem body_run (nn na nb : Bool) (ns ds js as bs qs clock : List Bool) :
    ∃ steps, steps ≤ binaryHornerStepBudget ns ds js as bs qs+1 ∧
      bitStackRun binaryHornerLoopProgram steps
        (cfg 22 nn ns ds ⟨js,na::as,nb::bs,qs⟩ clock []) =
        cfg 21 nn ns ds
          (hornerLoopNext (binarySignedValue nn ns) (binaryLSBValue ds) ⟨js,na::as,nb::bs,qs⟩)
          clock [] := by
  let q := binaryLSBValue js*binaryLSBValue ds*binaryLSBValue qs
  let a := (q : ℤ)-binarySignedValue nn ns*binarySignedValue nb bs
  let b := binarySignedValue nn ns*binarySignedValue na as
  let f : Fin 20 → List Bool := ![nn::ns,ds,js,na::as,nb::bs,qs,[],[],[],[],[],[],[],[],[],[],[],[],clock,[]]
  obtain ⟨steps,_,hb,he⟩ := call binaryHornerStepProgram
    (hornerLoopPC 22 (by decide)) hornerLoopBodyPorts 21 body_spec
    (binaryHornerStepInput nn na nb ns ds js as bs qs)
    (binaryHornerStepOutput nn ns ds (binaryLSBValue js-1) a b q) f
    (binaryHornerStepBudget ns ds js as bs qs)
    (by rw [frame_body]; rfl) (binary_stack_horner_step_execution.1 nn na nb ns ds js as bs qs).1 rfl
  refine ⟨steps,hb,?_⟩
  simpa only [frame_body,f,binaryHornerStepInput,binaryHornerStepOutput,hornerLoopPC,
    Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,Nat.add_zero,Matrix.cons_val,
    List.headD_cons,List.tail_cons,
    snoc_vec,cfg,hornerLoopNext,binarySignedTapeValue,q,a,b] using he

private theorem next_nonempty (N : ℤ) (D : ℕ) (t : HornerLoopTapes) :
    (hornerLoopNext N D t).re ≠ [] ∧ (hornerLoopNext N D t).im ≠ [] := by
  simp [hornerLoopNext]

private theorem countdown (nn : Bool) (ns ds clock : List Bool) (t : HornerLoopTapes)
    (ha : t.re ≠ []) (hb : t.im ≠ []) :
    ∃ steps, steps ≤ hornerLoopWork (binarySignedValue nn ns) (binaryLSBValue ds) ns ds t clock.length ∧
      bitStackRun binaryHornerLoopProgram steps (cfg 21 nn ns ds t clock []) =
        binaryHornerLoopOutput nn ns ds
          (hornerLoopTapes (binarySignedValue nn ns) (binaryLSBValue ds) t clock.length) := by
  induction clock generalizing t with
  | nil => exact ⟨1,by simp [hornerLoopWork],rfl⟩
  | cons bit clock ih =>
    rcases t with ⟨js,as,bs,qs⟩
    cases as with
    | nil => exact False.elim (ha rfl)
    | cons na as =>
      cases bs with
      | nil => exact False.elim (hb rfl)
      | cons nb bs =>
        have hcheck : bitStackRun binaryHornerLoopProgram 1
            (cfg 21 nn ns ds ⟨js,na::as,nb::bs,qs⟩ (bit::clock) []) =
            cfg 22 nn ns ds ⟨js,na::as,nb::bs,qs⟩ clock [] := by
          cases bit <;> simp [bitStackRun,bitStackStep,binaryHornerLoopProgram,cfg]
          all_goals funext i; fin_cases i <;> rfl
        obtain ⟨a,ha,hea⟩ := body_run nn na nb ns ds js as bs qs clock
        obtain ⟨b,hb,heb⟩ := ih
          (hornerLoopNext (binarySignedValue nn ns) (binaryLSBValue ds) ⟨js,na::as,nb::bs,qs⟩)
          (next_nonempty _ _ _).1 (next_nonempty _ _ _).2
        refine ⟨b+(a+1),?_,?_⟩
        · simp only [List.length_cons,hornerLoopWork,List.tail_cons]; omega
        · rw [run_add,run_add,hcheck,hea,heb]
          simp only [List.length_cons,hornerLoopTapes,Function.iterate_succ_apply]

private theorem pad (m n : ℕ) (input : BitStackConfig 976 21) (nn : Bool)
    (ns ds : List Bool) (t : HornerLoopTapes)
    (he : bitStackRun binaryHornerLoopProgram n input = binaryHornerLoopOutput nn ns ds t)
    (hn : n ≤ m) :
    bitStackRun binaryHornerLoopProgram m input = binaryHornerLoopOutput nn ns ds t := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem exec (nn : Bool) (ns ds ms : List Bool) :
    bitStackRun binaryHornerLoopProgram (binaryHornerLoopBudget nn ns ds ms)
      (binaryHornerLoopInput nn ns ds ms) = binaryHornerLoopOutput nn ns ds
        (hornerLoopTapes (binarySignedValue nn ns) (binaryLSBValue ds)
          (hornerLoopSeed ms) (binaryLSBValue ms)) := by
  obtain ⟨a,ha,hea⟩ := copy_run nn ns ds ms
  obtain ⟨b,hb,heb⟩ := clock_run nn ns ds ms
  obtain ⟨c,hc,hec⟩ := countdown nn ns ds (List.replicate (binaryLSBValue ms) true)
    (hornerLoopSeed ms) (by simp [hornerLoopSeed]) (by simp [hornerLoopSeed])
  simp only [List.length_replicate] at hc hec
  have he : bitStackRun binaryHornerLoopProgram (c+(4+(b+a)))
      (binaryHornerLoopInput nn ns ds ms) = binaryHornerLoopOutput nn ns ds
        (hornerLoopTapes (binarySignedValue nn ns) (binaryLSBValue ds)
          (hornerLoopSeed ms) (binaryLSBValue ms)) := by
    rw [run_add,run_add,run_add,hea,heb,seed_run,hec]
  apply pad _ _ _ _ _ _ _ he
  unfold binaryHornerLoopBudget
  omega

/-- The descending physical counter produces the existing recursively specified
record. The counter at zero iterations retains the literal padded source. -/
theorem horner_loop_record_prefix (N : ℤ) (D : ℕ) (ms : List Bool) (k : ℕ)
    (hk : k ≤ binaryLSBValue ms) :
    let n := binaryLSBValue ms
    let t := hornerLoopTapes N D (hornerLoopSeed ms) k
    let z := integerHornerTail N D (n-k+1) k
    t.counter = (if k = 0 then ms else (n-k).bits) ∧
    t.re = decide (z.re<0)::z.re.natAbs.bits ∧
    t.im = decide (z.im<0)::z.im.natAbs.bits ∧ t.den = z.den.bits := by
  induction k with
  | zero => simp [hornerLoopTapes,hornerLoopSeed,integerHornerTail]
  | succ k ih =>
    have hik := ih (by omega)
    dsimp only at hik ⊢
    let t := hornerLoopTapes N D (hornerLoopSeed ms) k
    have hc : binaryLSBValue t.counter = binaryLSBValue ms-k := by
      rw [hik.1]
      split_ifs with h
      · simp [h]
      · exact binary_lsb_value_bits _
    have hd : binaryLSBValue ms-k = binaryLSBValue ms-(k+1)+1 := by omega
    rw [hornerLoopTapes,Function.iterate_succ_apply']
    change (hornerLoopNext N D t).counter = _ ∧
      (hornerLoopNext N D t).re = _ ∧ (hornerLoopNext N D t).im = _ ∧
      (hornerLoopNext N D t).den = _
    rw [← hd]
    dsimp only [t] at hc ⊢
    simp only [hornerLoopNext,hc,hik.2.1,hik.2.2.1,hik.2.2.2,decode,
      binary_lsb_value_bits,integerHornerTail,Nat.add_one_ne_zero,ite_false]
    have hsub : binaryLSBValue ms-k-1 = binaryLSBValue ms-(k+1) := by omega
    rw [hsub]
    exact ⟨rfl,True.intro,True.intro,True.intro⟩

/-- Every actual body call is charged, together with its test and return. -/
theorem horner_loop_work_le (N : ℤ) (D : ℕ) (ns ds : List Bool)
    (t : HornerLoopTapes) (n B : ℕ)
    (h : ∀ j, j < n → binaryHornerStepBudget ns ds
      (hornerLoopTapes N D t j).counter (hornerLoopTapes N D t j).re.tail
      (hornerLoopTapes N D t j).im.tail (hornerLoopTapes N D t j).den ≤ B) :
    hornerLoopWork N D ns ds t n ≤ n*(B+2)+1 := by
  induction n generalizing t with
  | zero => simp [hornerLoopWork]
  | succ n ih =>
    have h0 := h 0 (by omega)
    change binaryHornerStepBudget ns ds t.counter t.re.tail t.im.tail t.den ≤ B at h0
    have hn := ih (hornerLoopNext N D t) (by
      intro j hj
      have hh := h (j+1) (by omega)
      simpa only [hornerLoopTapes,Function.iterate_succ_apply] using hh)
    simp only [hornerLoopWork,Nat.succ_mul]
    omega

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 976) (ports : Fin k ↪ Fin 20)
    (target : Fin 976) (pc : Fin s) (i : Fin 21) (b : Bool) (next : Fin 976)
    (hi : hornerLoopBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 20 := by
  cases hp : P pc with
  | halt => simp [hornerLoopBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [hornerLoopBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hornerLoopBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)
private theorem no_push_fresh : NoPushFresh binaryHornerLoopProgram := by
  intro pc i b next hi
  unfold binaryHornerLoopProgram at hi
  split at hi
  · exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · cases hi; decide
      · split at hi
        · cases hi; decide
        · split at hi
          · cases hi; decide
          · split at hi
            · cases hi; decide
            · split at hi
              · contradiction
              · split at hi
                · exact block_no_push _ _ _ _ _ _ _ _ _ hi
                · contradiction

/-- Full initialized loop, including the actual record, zero iterations,
source preservation, cleanup, halt absorption and every prefix resource. -/
theorem binary_stack_horner_loop_execution : BinaryHornerLoopContract := by
  intro nn ns ds ms
  dsimp only
  have he := exec nn ns ds ms
  have hv := horner_loop_record_prefix (binarySignedValue nn ns) (binaryLSBValue ds) ms
    (binaryLSBValue ms) (by omega)
  simp only [Nat.sub_self,Nat.zero_add] at hv
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; exact hv.1
  · rw [he]; exact hv.2.1
  · rw [he]; exact hv.2.2.1
  · rw [he]; exact hv.2.2.2
  · rw [he]
    exact Prod.ext ((congrArg binarySignedTapeValue hv.2.1).trans (decode _))
      ((congrArg binarySignedTapeValue hv.2.2.1).trans (decode _))
  · rw [he]
    exact (congrArg binaryLSBValue hv.2.2.2).trans (binary_lsb_value_bits _)
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binaryHornerLoopOutput]
  · rw [he]; rfl
  · intro extra
    exact pad _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 976 20 binaryHornerLoopProgram no_push_fresh
      (binaryHornerLoopInput nn ns ds ms) rfl k).1
  · intro k hk
    have h := run_stored binaryHornerLoopProgram (binaryHornerLoopInput nn ns ds ms) k
    have hi : bitStackStoredBits (binaryHornerLoopInput nn ns ds ms) =
        ns.length+ds.length+ms.length+1 := by
      simp [bitStackStoredBits,binaryHornerLoopInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling

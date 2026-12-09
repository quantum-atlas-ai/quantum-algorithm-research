import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawGeneratedPhaseModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClock
set_option backward.isDefEq.respectTransparency false
/-! Real copies, clock production and every low-zero push for D times 2^s. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def cfg (pc : Fin 29) (ds ks out copy clock scratch : List Bool) : BitStackConfig 29 7 :=
  ⟨pc,![ds,ks,out,copy,clock,scratch,[]]⟩
private theorem copyD_spec : FragmentSpec binaryCopyProgram binaryDenominatorScaleProgram
    (denominatorScalePC 0 (by decide)) denominatorScaleCopyD (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl
private theorem copyK_spec : FragmentSpec binaryCopyProgram binaryDenominatorScaleProgram
    (denominatorScalePC 9 (by decide)) denominatorScaleCopyK (fun _ => paidJump 18) := by
  intro i; fin_cases i <;> rfl
private theorem clock_spec : FragmentSpec binaryClockProgram binaryDenominatorScaleProgram
    (denominatorScalePC 18 (by decide)) denominatorScaleClock (fun _ => paidJump 26) := by
  intro i; fin_cases i <;> rfl

private theorem frame_copyD (v : Fin 3 → List Bool) (f : Fin 6 → List Bool) :
    framedTapes denominatorScaleCopyD v f = ![v 0,f 1,v 1,f 3,f 4,v 2] := by
  funext i; fin_cases i
  · exact framed_at denominatorScaleCopyD v f 0
  · apply framed_off; decide
  · exact framed_at denominatorScaleCopyD v f 1
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at denominatorScaleCopyD v f 2

private theorem frame_copyK (v : Fin 3 → List Bool) (f : Fin 6 → List Bool) :
    framedTapes denominatorScaleCopyK v f = ![f 0,v 0,f 2,v 1,f 4,v 2] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · exact framed_at denominatorScaleCopyK v f 0
  · apply framed_off; decide
  · exact framed_at denominatorScaleCopyK v f 1
  · apply framed_off; decide
  · exact framed_at denominatorScaleCopyK v f 2

private theorem frame_clock (v : Fin 3 → List Bool) (f : Fin 6 → List Bool) :
    framedTapes denominatorScaleClock v f = ![f 0,f 1,f 2,v 0,v 1,v 2] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at denominatorScaleClock v f 0
  · exact framed_at denominatorScaleClock v f 1
  · exact framed_at denominatorScaleClock v f 2

private theorem snoc_vec (a b c d e f : List Bool) :
    Fin.snoc (![a,b,c,d,e,f] : Fin 6 → List Bool) [] = ![a,b,c,d,e,f,[]] := by
  funext i; fin_cases i <;> rfl
private theorem call {p k : ℕ} (P : Fin p → BitStackInstruction p k)
    (pc : Fin p ↪ Fin 29) (port : Fin k ↪ Fin 6) (target : Fin 29)
    (hs : FragmentSpec P binaryDenominatorScaleProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 6 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, steps ≤ budget+1 ∧
      bitStackRun binaryDenominatorScaleProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,_,hb,he⟩ := paid_fragment_jump p 29 k 6 P
    binaryDenominatorScaleProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hb,he⟩

private theorem copyD_run (ds ks : List Bool) :
    ∃ steps, steps ≤ 5*ds.length+3 ∧
      bitStackRun binaryDenominatorScaleProgram steps (cfg 0 ds ks [] [] [] []) =
        cfg 9 ds ks ds [] [] [] := by
  let f : Fin 6 → List Bool := ![ds,ks,[],[],[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryCopyProgram (denominatorScalePC 0 (by decide))
    denominatorScaleCopyD 9 copyD_spec (binaryCopyInput ds) (binaryCopyOutput ds) f
    (5*ds.length+2) (by rw [frame_copyD]; rfl) (binary_stack_copy_execution ds).1 rfl
  refine ⟨steps,by omega,?_⟩
  simpa [frame_copyD,f,binaryCopyInput,binaryCopyOutput,denominatorScalePC,snoc_vec,cfg] using he
private theorem copyK_run (ds ks : List Bool) :
    ∃ steps, steps ≤ 5*ks.length+3 ∧
      bitStackRun binaryDenominatorScaleProgram steps (cfg 9 ds ks ds [] [] []) =
        cfg 18 ds ks ds ks [] [] := by
  let f : Fin 6 → List Bool := ![ds,ks,ds,[],[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryCopyProgram (denominatorScalePC 9 (by decide))
    denominatorScaleCopyK 18 copyK_spec (binaryCopyInput ks) (binaryCopyOutput ks) f
    (5*ks.length+2) (by rw [frame_copyK]; rfl) (binary_stack_copy_execution ks).1 rfl
  refine ⟨steps,by omega,?_⟩
  simpa [frame_copyK,f,binaryCopyInput,binaryCopyOutput,denominatorScalePC,snoc_vec,cfg] using he
private theorem clock_run (ds ks : List Bool) :
    ∃ steps, steps ≤ binaryClockBudget ks+1 ∧
      bitStackRun binaryDenominatorScaleProgram steps (cfg 18 ds ks ds ks [] []) =
        cfg 26 ds ks ds [] (List.replicate (binaryLSBValue ks) true) [] := by
  let f : Fin 6 → List Bool := ![ds,ks,ds,ks,[],[]]
  obtain ⟨steps,hb,he⟩ := call binaryClockProgram (denominatorScalePC 18 (by decide))
    denominatorScaleClock 26 clock_spec (binaryClockInput ks)
    (binaryClockOutput (binaryLSBValue ks)) f (binaryClockBudget ks)
    (by rw [frame_clock]; rfl) (binary_stack_clock_generation_execution.1 ks).1 rfl
  refine ⟨steps,hb,?_⟩
  simpa [frame_clock,f,binaryClockInput,binaryClockOutput,denominatorScalePC,snoc_vec,cfg] using he
private theorem replicate_append (n : ℕ) (xs : List Bool) :
    List.replicate n false ++ false::xs = List.replicate (n+1) false ++ xs := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
private theorem countdown (ds ks clock out : List Bool) :
    bitStackRun binaryDenominatorScaleProgram (2*clock.length+1)
      (cfg 26 ds ks out [] clock []) =
      cfg 28 ds ks (List.replicate clock.length false ++ out) [] [] [] := by
  induction clock generalizing out with
  | nil => rfl
  | cons b clock ih =>
    have ht : 2*(b::clock).length+1 = (2*clock.length+1)+2 := by simp; omega
    have hs : bitStackRun binaryDenominatorScaleProgram 2
        (cfg 26 ds ks out [] (b::clock) []) = cfg 26 ds ks (false::out) [] clock [] := by
      cases b <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binaryDenominatorScaleProgram,cfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih,replicate_append]
    rfl
private theorem pad (m n : ℕ) (input : BitStackConfig 29 7) (ds ks : List Bool)
    (he : bitStackRun binaryDenominatorScaleProgram n input = binaryDenominatorScaleOutput ds ks)
    (hn : n ≤ m) :
    bitStackRun binaryDenominatorScaleProgram m input = binaryDenominatorScaleOutput ds ks := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _
private theorem exec (ds ks : List Bool) :
    bitStackRun binaryDenominatorScaleProgram (binaryDenominatorScaleBudget ds ks)
      (binaryDenominatorScaleInput ds ks) = binaryDenominatorScaleOutput ds ks := by
  obtain ⟨a,ha,hea⟩ := copyD_run ds ks
  obtain ⟨b,hb,heb⟩ := copyK_run ds ks
  obtain ⟨c,hc,hec⟩ := clock_run ds ks
  have hl := countdown ds ks (List.replicate (binaryLSBValue ks) true) ds
  simp only [List.length_replicate] at hl
  have he : bitStackRun binaryDenominatorScaleProgram
      ((2*binaryLSBValue ks+1)+(c+(b+a))) (binaryDenominatorScaleInput ds ks) =
      binaryDenominatorScaleOutput ds ks := by
    change bitStackRun binaryDenominatorScaleProgram ((2*binaryLSBValue ks+1)+(c+(b+a)))
      (cfg 0 ds ks [] [] [] []) = _
    rw [run_add binaryDenominatorScaleProgram (2*binaryLSBValue ks+1) (c+(b+a)),
      run_add binaryDenominatorScaleProgram c (b+a),
      run_add binaryDenominatorScaleProgram b a,hea,heb,hec,hl]
    rfl
  apply pad _ _ _ _ _ he
  unfold binaryDenominatorScaleBudget
  omega

/-- Value of the physically emitted low-zero string; no shift oracle. -/
theorem denominator_scale_value (ds ks : List Bool) :
    binaryLSBValue (denominatorScaleTape ds ks) = binaryLSBValue ds*2^(binaryLSBValue ks) := by
  unfold denominatorScaleTape
  generalize binaryLSBValue ks = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,binaryLSBValue,Bool.toNat_false,zero_add,ih,pow_succ]
    ring

theorem denominator_scale_length (ds ks : List Bool) :
    (denominatorScaleTape ds ks).length = ds.length+binaryLSBValue ks := by
  simp only [denominatorScaleTape,List.length_append,List.length_replicate,Nat.add_comm]
private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 29) (ports : Fin k ↪ Fin 6)
    (target : Fin 29) (pc : Fin s) (i : Fin 7) (b : Bool) (next : Fin 29)
    (hi : denominatorScaleBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 6 := by
  cases hp : P pc with
  | halt => simp [denominatorScaleBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [denominatorScaleBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [denominatorScaleBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)
private theorem no_push : NoPushFresh binaryDenominatorScaleProgram := by
  intro pc i b next hi
  unfold binaryDenominatorScaleProgram at hi
  split at hi
  · exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact block_no_push _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · exact block_no_push _ _ _ _ _ _ _ _ _ hi
      · split at hi
        · contradiction
        · split at hi
          · cases hi; decide
          · contradiction

/-- Both inputs retained, every clock/zero bit paid, every scratch stack clean. -/
theorem binary_stack_denominator_scale_execution : BinaryDenominatorScaleContract := by
  intro ds ks
  dsimp only
  have he := exec ds ks
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; exact denominator_scale_value ds ks
  · rw [he]; exact denominator_scale_length ds ks
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binaryDenominatorScaleOutput]
  · rw [he]; rfl
  · intro extra
    exact pad _ _ _ _ _ he (by omega)
  · intro j
    exact (fresh_and_space 29 6 binaryDenominatorScaleProgram no_push
      (binaryDenominatorScaleInput ds ks) rfl j).1
  · intro j hj
    have hs := run_stored binaryDenominatorScaleProgram (binaryDenominatorScaleInput ds ks) j
    have hi : bitStackStoredBits (binaryDenominatorScaleInput ds ks) = ds.length+ks.length := by
      simp [bitStackStoredBits,binaryDenominatorScaleInput,Fin.sum_univ_succ]
    rw [hi] at hs
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling

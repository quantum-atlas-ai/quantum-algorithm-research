import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMulModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators
open BitStackComposition BitStackAssembly

private def mPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 89) : Fin s ↪ Fin 89 :=
  ⟨fun i => ⟨offset+i.val, by omega⟩,
    by intro i j hij; apply Fin.ext; have he := congrArg Fin.val hij; change offset+i.val = offset+j.val at he; omega⟩
private def loopPC (q : Bool) : Fin 89 := if q then 39 else 9
private def shiftPC (q : Bool) : Fin 89 := if q then 38 else 10
private def copyPC (q : Bool) : Fin 89 := if q then 40 else 11
private def addPC (q : Bool) : Fin 89 := if q then 49 else 20
private def finalPC (q : Bool) : Fin 89 := if q then 77 else 67
private def drainPC (q : Bool) : Fin 89 := if q then 86 else 76
private def accPort (q : Bool) : Fin 8 := if q then 5 else 4
private def initEmbed : Fin 9 ↪ Fin 89 := mPC 0 (by decide)
private def copyEmbed (q : Bool) : Fin 9 ↪ Fin 89 :=
  mPC (if q then 40 else 11) (by cases q <;> decide)
private def addEmbed (q : Bool) : Fin 18 ↪ Fin 89 :=
  mPC (if q then 49 else 20) (by cases q <;> decide)
private def finalEmbed (q : Bool) : Fin 9 ↪ Fin 89 :=
  mPC (if q then 77 else 67) (by cases q <;> decide)
private def initPorts : Fin 3 ↪ Fin 7 := ⟨![1,2,6],by decide⟩
private def iterPorts : Fin 3 ↪ Fin 7 := ⟨![2,3,6],by decide⟩
private def addPorts (q : Bool) : Fin 4 ↪ Fin 7 :=
  if q then ⟨![5,3,6,4],by decide⟩ else ⟨![4,3,6,5],by decide⟩
private def finalPorts (q : Bool) : Fin 3 ↪ Fin 7 :=
  if q then ⟨![5,3,6],by decide⟩ else ⟨![4,3,6],by decide⟩

private def frame (q : Bool) (xs orig ys out acc : List Bool) : Fin 7 → List Bool :=
  if q then ![xs,orig,ys,out,[],acc,[]] else ![xs,orig,ys,out,acc,[],[]]
private def config (q : Bool) (pc : Fin 89) (xs orig ys out acc : List Bool) :
    BitStackConfig 89 8 := ⟨pc,Fin.snoc (frame q xs orig ys out acc) []⟩
private def result (orig : List Bool) (a : ℕ) : BitStackConfig 89 8 :=
  config false 88 [] orig [] a.bits []

private theorem init_spec : FragmentSpec binaryCopyProgram binaryStackMulProgram
    initEmbed initPorts (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl
private theorem copy_spec (q : Bool) : FragmentSpec binaryCopyProgram binaryStackMulProgram
    (copyEmbed q) iterPorts (fun _ => paidJump (addPC q)) := by
  cases q <;> intro i <;> fin_cases i <;> rfl
private theorem add_spec (q : Bool) : FragmentSpec binaryStackAddProgram binaryStackMulProgram
    (addEmbed q) (addPorts q) (fun _ => paidJump (shiftPC (!q))) := by
  cases q <;> intro i <;> fin_cases i <;> rfl
private theorem final_spec (q : Bool) : FragmentSpec binaryCopyProgram binaryStackMulProgram
    (finalEmbed q) (finalPorts q) (fun _ => paidJump (drainPC q)) := by
  cases q <;> intro i <;> fin_cases i <;> rfl

private theorem add_width (a w : ℕ) (ys : List Bool)
    (ha : a.size ≤ w) (hy : ys.length ≤ w) : (a+binaryLSBValue ys).size ≤ w+1 := by
  apply Nat.size_le.mpr
  have hA := Nat.size_le.mp ha
  have hY := lt_of_lt_of_le (binary_lsb_value_lt_pow_length ys)
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hy)
  rw [pow_succ]
  omega

private theorem round_value (b : Bool) (xs ys : List Bool) (a : ℕ) :
    a + binaryLSBValue (b::xs)*binaryLSBValue ys =
      (if b then a+binaryLSBValue ys else a) +
        binaryLSBValue xs*binaryLSBValue (false::ys) := by
  cases b <;> simp only [binaryLSBValue,Bool.toNat_true,Bool.toNat_false,
    if_true, Bool.false_eq_true, if_false] <;> ring

private theorem round_cost (r w t u : ℕ)
    (ht : t ≤ 10*w+12) (hu : u ≤ 16*(r+1)*(w+1+r+1)) :
    u+t ≤ 16*(r+1+1)*(w+(r+1)+1) := by nlinarith
private theorem overall_cost (m n t u : ℕ)
    (ht : t ≤ 5*n+3) (hu : u ≤ 16*(m+1)*(n+m+1)) :
    u+t ≤ 64*(m+n+1)^2 := by nlinarith

private theorem run_add (m n : ℕ) (x : BitStackConfig 89 8) :
    bitStackRun binaryStackMulProgram (m+n) x =
      bitStackRun binaryStackMulProgram m (bitStackRun binaryStackMulProgram n x) :=
  Function.iterate_add_apply _ m n x

private theorem loop_empty (q : Bool) (orig ys acc : List Bool) :
    bitStackRun binaryStackMulProgram 1 (config q (loopPC q) [] orig ys [] acc) =
      config q (finalPC q) [] orig ys [] acc := by
  cases q <;> simp [bitStackRun,bitStackStep,binaryStackMulProgram,config,frame,
    loopPC,finalPC,Fin.snoc]
private theorem loop_zero (q : Bool) (xs orig ys acc : List Bool) :
    bitStackRun binaryStackMulProgram 2 (config q (loopPC q) (false::xs) orig ys [] acc) =
      config q (loopPC q) xs orig (false::ys) [] acc := by
  cases q <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
    binaryStackMulProgram,config,loopPC,frame,Fin.snoc,Function.update] <;> funext i <;> fin_cases i <;> simp
private theorem loop_one (q : Bool) (xs orig ys acc : List Bool) :
    bitStackRun binaryStackMulProgram 1 (config q (loopPC q) (true::xs) orig ys [] acc) =
      config q (copyPC q) xs orig ys [] acc := by
  cases q <;> simp [bitStackRun,bitStackStep,binaryStackMulProgram,config,
    loopPC,copyPC,frame,Fin.snoc,Function.update] <;> funext i <;> fin_cases i <;> simp
private theorem shift_run (q : Bool) (xs orig ys acc : List Bool) :
    bitStackRun binaryStackMulProgram 1 (config q (shiftPC q) xs orig ys [] acc) =
      config q (loopPC q) xs orig (false::ys) [] acc := by
  cases q <;> simp [bitStackRun,bitStackStep,binaryStackMulProgram,config,
    shiftPC,loopPC,frame,Fin.snoc,Function.update] <;> funext i <;> fin_cases i <;> simp

private theorem drain_acc (q : Bool) (orig ys out acc : List Bool) :
    bitStackRun binaryStackMulProgram (acc.length+1)
      (config q (drainPC q) [] orig ys out acc) =
      config false 87 [] orig ys out [] := by
  induction acc with
  | nil => cases q <;> simp [bitStackRun,bitStackStep,binaryStackMulProgram,
      config,drainPC,frame,Fin.snoc]
  | cons b acc ih =>
      have h : bitStackRun binaryStackMulProgram 1
          (config q (drainPC q) [] orig ys out (b::acc)) =
          config q (drainPC q) [] orig ys out acc := by
        cases q <;> cases b <;> simp [bitStackRun,bitStackStep,binaryStackMulProgram,
          config,drainPC,frame,Fin.snoc,Function.update] <;> funext i <;> fin_cases i <;> simp
      have ht : (b::acc).length+1 = (acc.length+1)+1 := by simp
      rw [ht,run_add,h,ih]

private theorem drain_shift (orig ys out : List Bool) :
    bitStackRun binaryStackMulProgram (ys.length+1) (config false 87 [] orig ys out []) =
      config false 88 [] orig [] out [] := by
  induction ys with
  | nil => simp [bitStackRun,bitStackStep,binaryStackMulProgram,config,frame,Fin.snoc]
  | cons b ys ih =>
      have h : bitStackRun binaryStackMulProgram 1 (config false 87 [] orig (b::ys) out []) =
          config false 87 [] orig ys out [] := by
        cases b <;> simp [bitStackRun,bitStackStep,binaryStackMulProgram,
          config,frame,Fin.snoc,Function.update] <;> funext i <;> fin_cases i <;> simp
      have ht : (b::ys).length+1 = (ys.length+1)+1 := by simp
      rw [ht,run_add,h,ih]


private theorem m_framed_at {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (i : Fin k) :
    framedTapes e v f (e i) = v i := e.injective.extend_apply v f i
private theorem m_framed_off {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (j : Fin h)
    (hj : ¬ ∃ i, e i = j) : framedTapes e v f j = f j :=
  Function.extend_apply' v f j hj

private theorem init_in_frame (xs ys : List Bool) :
    framedTapes initPorts (![ys,[],[]] : Fin 3 → List Bool)
      (frame false xs ys [] [] []) = frame false xs ys [] [] [] := by
  funext j; fin_cases j
  all_goals first
    | exact m_framed_at initPorts _ _ 0
    | exact m_framed_at initPorts _ _ 1
    | exact m_framed_at initPorts _ _ 2
    | (apply m_framed_off; decide)
private theorem init_out_frame (xs ys : List Bool) :
    framedTapes initPorts (![ys,ys,[]] : Fin 3 → List Bool)
      (frame false xs ys [] [] []) = frame false xs ys ys [] [] := by
  funext j; fin_cases j
  all_goals first
    | exact m_framed_at initPorts _ _ 0
    | exact m_framed_at initPorts _ _ 1
    | exact m_framed_at initPorts _ _ 2
    | (apply m_framed_off; decide)

private theorem copy_in_frame (q : Bool) (xs orig ys acc : List Bool) :
    framedTapes iterPorts (![ys,[],[]] : Fin 3 → List Bool)
      (frame q xs orig ys [] acc) = frame q xs orig ys [] acc := by
  cases q <;> funext j <;> fin_cases j
  all_goals first
    | exact m_framed_at iterPorts _ _ 0
    | exact m_framed_at iterPorts _ _ 1
    | exact m_framed_at iterPorts _ _ 2
    | (apply m_framed_off; decide)
private theorem copy_out_frame (q : Bool) (xs orig ys acc : List Bool) :
    framedTapes iterPorts (![ys,ys,[]] : Fin 3 → List Bool)
      (frame q xs orig ys [] acc) = frame q xs orig ys ys acc := by
  cases q <;> funext j <;> fin_cases j
  all_goals first
    | exact m_framed_at iterPorts _ _ 0
    | exact m_framed_at iterPorts _ _ 1
    | exact m_framed_at iterPorts _ _ 2
    | (apply m_framed_off; decide)

private theorem final_in_frame (q : Bool) (orig ys acc : List Bool) :
    framedTapes (finalPorts q) (![acc,[],[]] : Fin 3 → List Bool)
      (frame q [] orig ys [] acc) = frame q [] orig ys [] acc := by
  cases q <;> funext j <;> fin_cases j
  all_goals first
    | exact m_framed_at (finalPorts false) _ _ 0
    | exact m_framed_at (finalPorts false) _ _ 1
    | exact m_framed_at (finalPorts false) _ _ 2
    | exact m_framed_at (finalPorts true) _ _ 0
    | exact m_framed_at (finalPorts true) _ _ 1
    | exact m_framed_at (finalPorts true) _ _ 2
    | (apply m_framed_off; decide)
private theorem final_out_frame (q : Bool) (orig ys acc : List Bool) :
    framedTapes (finalPorts q) (![acc,acc,[]] : Fin 3 → List Bool)
      (frame q [] orig ys [] acc) = frame q [] orig ys acc acc := by
  cases q <;> funext j <;> fin_cases j
  all_goals first
    | exact m_framed_at (finalPorts false) _ _ 0
    | exact m_framed_at (finalPorts false) _ _ 1
    | exact m_framed_at (finalPorts false) _ _ 2
    | exact m_framed_at (finalPorts true) _ _ 0
    | exact m_framed_at (finalPorts true) _ _ 1
    | exact m_framed_at (finalPorts true) _ _ 2
    | (apply m_framed_off; decide)

private theorem add_in_frame (q : Bool) (xs orig ys acc : List Bool) :
    framedTapes (addPorts q) (![acc,ys,[],[]] : Fin 4 → List Bool)
      (frame q xs orig ys ys acc) = frame q xs orig ys ys acc := by
  cases q <;> funext j <;> fin_cases j
  all_goals first
    | exact m_framed_at (addPorts false) _ _ 0
    | exact m_framed_at (addPorts false) _ _ 1
    | exact m_framed_at (addPorts false) _ _ 2
    | exact m_framed_at (addPorts false) _ _ 3
    | exact m_framed_at (addPorts true) _ _ 0
    | exact m_framed_at (addPorts true) _ _ 1
    | exact m_framed_at (addPorts true) _ _ 2
    | exact m_framed_at (addPorts true) _ _ 3
    | (apply m_framed_off; decide)
private theorem add_out_frame (q : Bool) (xs orig ys acc out : List Bool) :
    framedTapes (addPorts q) (![[],[],[],out] : Fin 4 → List Bool)
      (frame q xs orig ys ys acc) = frame (!q) xs orig ys [] out := by
  cases q <;> funext j <;> fin_cases j
  all_goals first
    | exact m_framed_at (addPorts false) _ _ 0
    | exact m_framed_at (addPorts false) _ _ 1
    | exact m_framed_at (addPorts false) _ _ 2
    | exact m_framed_at (addPorts false) _ _ 3
    | exact m_framed_at (addPorts true) _ _ 0
    | exact m_framed_at (addPorts true) _ _ 1
    | exact m_framed_at (addPorts true) _ _ 2
    | exact m_framed_at (addPorts true) _ _ 3
    | (apply m_framed_off; decide)

private theorem init_call (xs ys : List Bool) :
    ∃ t ≤ 5*ys.length+3,
      bitStackRun binaryStackMulProgram t (binaryStackMulInput xs ys) =
        config false (loopPC false) xs ys ys [] [] := by
  have hc := binary_stack_copy_execution ys
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump 9 89 3 7
    binaryCopyProgram binaryStackMulProgram initEmbed initPorts
    (fun _ => paidJump 9) init_spec (binaryCopyInput ys)
    (frame false xs ys [] [] []) (5*ys.length+2) 9
    (by rw [hc.1]; exact hc.2.1) (by rfl)
  rw [hc.1] at he
  simp only [embedFragment,binaryCopyInput,binaryCopyOutput] at he
  rw [init_in_frame,init_out_frame] at he
  refine ⟨t,by omega,?_⟩
  simpa [config,frame,initEmbed,mPC,binaryStackMulInput,loopPC] using he

private theorem copy_call (q : Bool) (xs orig ys acc : List Bool) :
    ∃ t ≤ 5*ys.length+3,
      bitStackRun binaryStackMulProgram t (config q (copyPC q) xs orig ys [] acc) =
        config q (addPC q) xs orig ys ys acc := by
  have hc := binary_stack_copy_execution ys
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump 9 89 3 7
    binaryCopyProgram binaryStackMulProgram (copyEmbed q) iterPorts
    (fun _ => paidJump (addPC q)) (copy_spec q) (binaryCopyInput ys)
    (frame q xs orig ys [] acc) (5*ys.length+2) (addPC q)
    (by rw [hc.1]; exact hc.2.1) (by rfl)
  rw [hc.1] at he
  simp only [embedFragment,binaryCopyInput,binaryCopyOutput] at he
  rw [copy_in_frame,copy_out_frame] at he
  have hp : copyEmbed q 0 = copyPC q := by cases q <;> rfl
  exact ⟨t,by omega,by simpa only [config,hp] using he⟩

private theorem add_call (q : Bool) (xs orig ys acc : List Bool) :
    ∃ t ≤ 5*max acc.length ys.length+7,
      bitStackRun binaryStackMulProgram t (config q (addPC q) xs orig ys ys acc) =
        config (!q) (shiftPC (!q)) xs orig ys []
          (binaryLSBValue acc+binaryLSBValue ys).bits := by
  have hc := binary_stack_arithmetic_execution.1 acc ys
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump 18 89 4 7
    binaryStackAddProgram binaryStackMulProgram (addEmbed q) (addPorts q)
    (fun _ => paidJump (shiftPC (!q))) (add_spec q) (binaryStackArithmeticInput acc ys)
    (frame q xs orig ys ys acc) (5*max acc.length ys.length+6) (shiftPC (!q))
    (by rw [hc.1]; rfl) (by rfl)
  rw [hc.1] at he
  simp only [embedFragment,binaryStackArithmeticInput,binaryStackArithmeticOutput] at he
  rw [add_in_frame,add_out_frame] at he
  have hp : addEmbed q 0 = addPC q := by cases q <;> rfl
  exact ⟨t,by omega,by simpa only [config,hp] using he⟩

private theorem final_call (q : Bool) (orig ys acc : List Bool) :
    ∃ t ≤ 5*acc.length+3,
      bitStackRun binaryStackMulProgram t (config q (finalPC q) [] orig ys [] acc) =
        config q (drainPC q) [] orig ys acc acc := by
  have hc := binary_stack_copy_execution acc
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump 9 89 3 7
    binaryCopyProgram binaryStackMulProgram (finalEmbed q) (finalPorts q)
    (fun _ => paidJump (drainPC q)) (final_spec q) (binaryCopyInput acc)
    (frame q [] orig ys [] acc) (5*acc.length+2) (drainPC q)
    (by rw [hc.1]; exact hc.2.1) (by rfl)
  rw [hc.1] at he
  simp only [embedFragment,binaryCopyInput,binaryCopyOutput] at he
  rw [final_in_frame,final_out_frame] at he
  have hp : finalEmbed q 0 = finalPC q := by cases q <;> rfl
  exact ⟨t,by omega,by simpa only [config,hp] using he⟩

private theorem finish_call (q : Bool) (orig ys acc : List Bool) :
    ∃ t ≤ 6*acc.length+ys.length+6,
      bitStackRun binaryStackMulProgram t (config q (loopPC q) [] orig ys [] acc) =
        config false 88 [] orig [] acc [] := by
  obtain ⟨t,ht,he⟩ := final_call q orig ys acc
  refine ⟨(ys.length+1)+((acc.length+1)+(t+1)),by omega,?_⟩
  rw [run_add (ys.length+1) ((acc.length+1)+(t+1)),
    run_add (acc.length+1) (t+1),run_add t 1,loop_empty,he,drain_acc,drain_shift]

private theorem true_round (q : Bool) (xs orig ys : List Bool) (a w : ℕ)
    (ha : a.size ≤ w) (hy : ys.length ≤ w) :
    ∃ t ≤ 10*w+12,
      bitStackRun binaryStackMulProgram t (config q (loopPC q) (true::xs) orig ys [] a.bits) =
        config (!q) (loopPC (!q)) xs orig (false::ys) [] (a+binaryLSBValue ys).bits := by
  obtain ⟨tc,htc,hc⟩ := copy_call q xs orig ys a.bits
  obtain ⟨ta,hta,hadd⟩ := add_call q xs orig ys a.bits
  rw [binary_lsb_value_bits] at hadd
  rw [Nat.size_eq_bits_len] at hta
  refine ⟨1+(ta+(tc+1)),by omega,?_⟩
  rw [run_add,run_add,run_add,loop_one,hc,hadd,shift_run]

private theorem loop_exec (xs : List Bool) (q : Bool) (orig ys : List Bool) (a w : ℕ)
    (ha : a.size ≤ w) (hy : ys.length ≤ w) :
    ∃ t ≤ 16*(xs.length+1)*(w+xs.length+1),
      bitStackRun binaryStackMulProgram t (config q (loopPC q) xs orig ys [] a.bits) =
        result orig (a+binaryLSBValue xs*binaryLSBValue ys) := by
  induction xs generalizing q ys a w with
  | nil =>
      obtain ⟨t,ht,he⟩ := finish_call q orig ys a.bits
      rw [Nat.size_eq_bits_len] at ht
      refine ⟨t,?_,?_⟩
      · simp only [List.length_nil]
        nlinarith
      · simpa [result,binaryLSBValue] using he
  | cons b xs ih =>
      cases b with
      | false =>
          obtain ⟨u,hu,he⟩ := ih q (false::ys) a (w+1)
            (by omega) (by simp only [List.length_cons]; omega)
          refine ⟨u+2,?_,?_⟩
          · simp only [List.length_cons]
            exact round_cost xs.length w 2 u (by omega) hu
          · rw [run_add,loop_zero,he]
            exact congrArg (result orig) (round_value false xs ys a).symm
      | true =>
          obtain ⟨t,ht,hr⟩ := true_round q xs orig ys a w ha hy
          obtain ⟨u,hu,he⟩ := ih (!q) (false::ys) (a+binaryLSBValue ys) (w+1)
            (add_width a w ys ha hy) (by simp only [List.length_cons]; omega)
          refine ⟨u+t,?_,?_⟩
          · simp only [List.length_cons]
            exact round_cost xs.length w t u ht hu
          · rw [run_add,hr,he]
            exact congrArg (result orig) (round_value true xs ys a).symm

private theorem no_fresh_push : NoPushFresh binaryStackMulProgram := by
  intro pc i b next h
  fin_cases pc <;> simp [binaryStackMulProgram] at h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ <;> decide

private theorem exec (xs ys : List Bool) :
    bitStackRun binaryStackMulProgram (64*(xs.length+ys.length+1)^2)
      (binaryStackMulInput xs ys) = binaryStackMulOutput xs ys := by
  obtain ⟨t,ht,hi⟩ := init_call xs ys
  obtain ⟨u,hu,hl⟩ := loop_exec xs false ys ys 0 ys.length (by simp) le_rfl
  have he : bitStackRun binaryStackMulProgram (u+t) (binaryStackMulInput xs ys) =
      binaryStackMulOutput xs ys := by
    rw [run_add,hi]
    simpa [result,config,frame,loopPC,binaryStackMulOutput] using hl
  have hb := overall_cost xs.length ys.length t u ht hu
  have hh : bitStackStep binaryStackMulProgram (binaryStackMulOutput xs ys) =
      binaryStackMulOutput xs ys := rfl
  have hn : 64*(xs.length+ys.length+1)^2 =
      (64*(xs.length+ys.length+1)^2-(u+t))+(u+t) := by omega
  rw [hn,run_add,he]
  exact Function.iterate_fixed hh _

/-- G61: schoolbook multiplication in the existing bit-stack machine, with
paid copies, paid addition, canonical output and explicit polynomial costs. -/
theorem binary_stack_multiplication_execution : BinaryStackMultiplicationContract := by
  intro xs ys
  dsimp only
  have he := exec xs ys
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact binary_lsb_value_bits _
  · rw [he]
    exact Nat.size_eq_bits_len _
  · rw [he]
    change (binaryLSBValue (binaryLSBValue xs*binaryLSBValue ys).bits : ℤ) = _
    rw [binary_lsb_value_bits]
    simp [rawScheduleCall,IntegerDyadicCall.value]
  · rw [he]; rfl
  · intro extra
    rw [Nat.add_comm _ extra,run_add,he]
    exact Function.iterate_fixed (by rfl) extra
  · intro k
    exact (fresh_and_space 89 7 binaryStackMulProgram no_fresh_push
      (binaryStackMulInput xs ys) (by rfl) k).1
  · intro k hk
    have hb := (fresh_and_space 89 7 binaryStackMulProgram no_fresh_push
      (binaryStackMulInput xs ys) (by rfl) k).2
    have hi : bitStackStoredBits (binaryStackMulInput xs ys) = xs.length+ys.length := by
      simp [bitStackStoredBits,binaryStackMulInput,Fin.sum_univ_succ]
    rw [hi] at hb
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling

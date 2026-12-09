import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Signed arithmetic through physical sign handling and preserved operands.
All intermediate computations below refer to the fixed 106-state program. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def signedCfg (pc : Fin 106) (x y xc yc out saved : List Bool) : BitStackConfig 106 8 :=
  ⟨pc, ![x,y,[],xc,yc,out,saved,[]]⟩
private def effectiveSign (sub ny : Bool) : Bool := if sub then !ny else ny
private def signedNumber (negative : Bool) (n : ℕ) : ℤ := if negative then -(n : ℤ) else n

private theorem upd0 (a b c d e f g h z : List Bool) :
    Function.update ![a,b,c,d,e,f,g,h] (0 : Fin 8) z = ![z,b,c,d,e,f,g,h] := by
  funext i; fin_cases i <;> simp
private theorem upd1 (a b c d e f g h z : List Bool) :
    Function.update ![a,b,c,d,e,f,g,h] (1 : Fin 8) z = ![a,z,c,d,e,f,g,h] := by
  funext i; fin_cases i <;> simp
private theorem upd5 (a b c d e f g h z : List Bool) :
    Function.update ![a,b,c,d,e,f,g,h] (5 : Fin 8) z = ![a,b,c,d,e,z,g,h] := by
  funext i; fin_cases i <;> simp
private theorem upd6 (a b c d e f g h z : List Bool) :
    Function.update ![a,b,c,d,e,f,g,h] (6 : Fin 8) z = ![a,b,c,d,e,f,z,h] := by
  funext i; fin_cases i <;> simp

private theorem signed_run_add (m n : ℕ) (x : BitStackConfig 106 8) :
    bitStackRun binarySignedArithmeticProgram (m+n) x =
      bitStackRun binarySignedArithmeticProgram m (bitStackRun binarySignedArithmeticProgram n x) :=
  Function.iterate_add_apply _ _ _ _

private theorem signed_entry (sub nx ny : Bool) (xs ys : List Bool) :
    bitStackRun binarySignedArithmeticProgram 3 (binarySignedArithmeticInput sub nx ny xs ys) =
      signedCfg (if nx = effectiveSign sub ny then 52 else 19) xs ys [] [] [] [nx] := by
  cases sub <;> cases nx <;> cases ny <;>
    simp [bitStackRun,Function.iterate_succ_apply,binarySignedArithmeticInput,
      binarySignedArithmeticProgram,signedArithmeticController,effectiveSign,
      signedCfg,bitStackStep,upd0,upd1,upd6]

private theorem signed_compare_branch (nx b : Bool) (xs ys : List Bool) :
    bitStackRun binarySignedArithmeticProgram 1 (signedCfg 10 xs ys [] [] [b] [nx]) =
      signedCfg (if b then 88 else 70) xs ys [] [] [] [nx] := by
  cases b <;> simp [bitStackRun,signedCfg,bitStackStep,binarySignedArithmeticProgram,
    signedArithmeticController,upd5]

private theorem signed_finish_raw (flip neg : Bool) (bits : List Bool) :
    bitStackRun binarySignedArithmeticProgram 4
      (signedCfg (if flip then 12 else 11) [] [] [] [] bits [neg]) =
      signedCfg 18 [] [] [] []
        (if bits = [] then [false] else (if flip then !neg else neg)::bits) [] := by
  cases flip <;> cases neg <;> cases bits with
  | nil =>
    simp [bitStackRun,Function.iterate_succ_apply,signedCfg,bitStackStep,
      binarySignedArithmeticProgram,signedArithmeticController,upd5,upd6]
  | cons b bs =>
    cases b <;>
      simp [bitStackRun,Function.iterate_succ_apply,signedCfg,bitStackStep,
        binarySignedArithmeticProgram,signedArithmeticController,upd5,upd6]

private theorem bits_nil_iff (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    have hv := binary_lsb_value_bits n
    rw [h] at hv
    exact hv.symm
  · intro h; subst n; rfl

private theorem signed_canonical_bits (neg : Bool) (n : ℕ) :
    (if n.bits = [] then [false] else neg::n.bits) =
      decide (signedNumber neg n < 0)::(signedNumber neg n).natAbs.bits := by
  by_cases hn : n = 0
  · subst n; cases neg <;> simp [signedNumber]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    cases neg <;> simp [signedNumber,bits_nil_iff,hn,hp]

private theorem signed_finish (flip neg : Bool) (n : ℕ) :
    bitStackRun binarySignedArithmeticProgram 4
      (signedCfg (if flip then 12 else 11) [] [] [] [] n.bits [neg]) =
      binarySignedArithmeticOutput (signedNumber (if flip then !neg else neg) n) := by
  rw [signed_finish_raw,signed_canonical_bits]
  rfl

private theorem signed_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      Int.natCast_natAbs,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt hz)]

private theorem signed_output_fixed (z : ℤ) :
    bitStackStep binarySignedArithmeticProgram (binarySignedArithmeticOutput z) =
      binarySignedArithmeticOutput z := rfl

private theorem signed_result_same (sub nx ny : Bool) (a b : ℕ)
    (hs : nx = effectiveSign sub ny) :
    (if sub then signedNumber nx a-signedNumber ny b else signedNumber nx a+signedNumber ny b) =
      signedNumber nx (a+b) := by
  cases sub <;> cases nx <;> cases ny <;>
    simp_all [effectiveSign,signedNumber] <;> omega

private theorem signed_result_forward (sub nx ny : Bool) (a b : ℕ)
    (hs : nx ≠ effectiveSign sub ny) (hab : b ≤ a) :
    (if sub then signedNumber nx a-signedNumber ny b else signedNumber nx a+signedNumber ny b) =
      signedNumber nx (a-b) := by
  cases sub <;> cases nx <;> cases ny <;>
    simp_all [effectiveSign,signedNumber,Int.ofNat_sub hab] <;> omega

private theorem signed_result_reverse (sub nx ny : Bool) (a b : ℕ)
    (hs : nx ≠ effectiveSign sub ny) (hab : a ≤ b) :
    (if sub then signedNumber nx a-signedNumber ny b else signedNumber nx a+signedNumber ny b) =
      signedNumber (!nx) (b-a) := by
  cases sub <;> cases nx <;> cases ny <;>
    simp_all [effectiveSign,signedNumber,Int.ofNat_sub hab] <;> omega

private def portX : Fin 3 ↪ Fin 7 := ⟨![0,3,2],by decide⟩
private def portY : Fin 3 ↪ Fin 7 := ⟨![1,4,2],by decide⟩
private def portCmp : Fin 3 ↪ Fin 7 := ⟨![3,4,5],by decide⟩
private def portFwd : Fin 4 ↪ Fin 7 := ⟨![0,1,2,5],by decide⟩
private def portRev : Fin 4 ↪ Fin 7 := ⟨![1,0,2,5],by decide⟩

private theorem copy_x_spec : FragmentSpec binaryCopyProgram binarySignedArithmeticProgram
    (signedArithmeticPC 19 (by decide)) portX (fun _ => paidJump 28) := by
  intro i; fin_cases i <;> rfl
private theorem copy_y_spec : FragmentSpec binaryCopyProgram binarySignedArithmeticProgram
    (signedArithmeticPC 28 (by decide)) portY (fun _ => paidJump 37) := by
  intro i; fin_cases i <;> rfl
private theorem cmp_spec : FragmentSpec binaryUnsignedLeProgram binarySignedArithmeticProgram
    (signedArithmeticPC 37 (by decide)) portCmp (fun _ => paidJump 10) := by
  intro i; fin_cases i <;> rfl
private theorem add_spec : FragmentSpec binaryStackAddProgram binarySignedArithmeticProgram
    (signedArithmeticPC 52 (by decide)) portFwd (fun _ => paidJump 11) := by
  intro i; fin_cases i <;> rfl
private theorem sub_forward_spec : FragmentSpec binaryStackSubProgram binarySignedArithmeticProgram
    (signedArithmeticPC 70 (by decide)) portFwd (fun _ => paidJump 11) := by
  intro i; fin_cases i <;> rfl
private theorem sub_reverse_spec : FragmentSpec binaryStackSubProgram binarySignedArithmeticProgram
    (signedArithmeticPC 88 (by decide)) portRev (fun _ => paidJump 12) := by
  intro i; fin_cases i <;> rfl

private theorem snoc_vec7 (a b c d e f g h : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g] : Fin 7 → List Bool) h = ![a,b,c,d,e,f,g,h] := by
  funext i; fin_cases i <;> rfl

private theorem frameX (v : Fin 3 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes portX v f = ![v 0,f 1,v 2,v 1,f 4,f 5,f 6] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at portX v f 0
    | exact framed_at portX v f 1
    | exact framed_at portX v f 2
    | (apply framed_off; decide)
private theorem frameY (v : Fin 3 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes portY v f = ![f 0,v 0,v 2,f 3,v 1,f 5,f 6] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at portY v f 0
    | exact framed_at portY v f 1
    | exact framed_at portY v f 2
    | (apply framed_off; decide)
private theorem frameCmp (v : Fin 3 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes portCmp v f = ![f 0,f 1,f 2,v 0,v 1,v 2,f 6] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at portCmp v f 0
    | exact framed_at portCmp v f 1
    | exact framed_at portCmp v f 2
    | (apply framed_off; decide)
private theorem frameFwd (v : Fin 4 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes portFwd v f = ![v 0,v 1,v 2,f 3,f 4,v 3,f 6] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at portFwd v f 0
    | exact framed_at portFwd v f 1
    | exact framed_at portFwd v f 2
    | exact framed_at portFwd v f 3
    | (apply framed_off; decide)
private theorem frameRev (v : Fin 4 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes portRev v f = ![v 1,v 0,v 2,f 3,f 4,v 3,f 6] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at portRev v f 0
    | exact framed_at portRev v f 1
    | exact framed_at portRev v f 2
    | exact framed_at portRev v f 3
    | (apply framed_off; decide)

private theorem signed_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 106)
    (port : Fin k ↪ Fin 7) (target : Fin 106)
    (hs : FragmentSpec P binarySignedArithmeticProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 7 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps ≤ budget+1,
      bitStackRun binarySignedArithmeticProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,_,hb,he⟩ := paid_fragment_jump p 106 k 7 P binarySignedArithmeticProgram
    pc port (fun _ => paidJump target) hs x frame budget target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hb,he⟩

private theorem signed_copy_x (nx : Bool) (xs ys : List Bool) :
    ∃ steps ≤ 5*xs.length+3,
      bitStackRun binarySignedArithmeticProgram steps (signedCfg 19 xs ys [] [] [] [nx]) =
        signedCfg 28 xs ys xs [] [] [nx] := by
  let f : Fin 7 → List Bool := ![xs,ys,[],[],[],[],[nx]]
  obtain ⟨k,hk,he⟩ := signed_call binaryCopyProgram (signedArithmeticPC 19 (by decide))
    portX 28 copy_x_spec (binaryCopyInput xs) (binaryCopyOutput xs) f (5*xs.length+2)
    (by rw [frameX]; rfl) (binary_stack_copy_execution xs).1 rfl
  refine ⟨k,by omega,?_⟩
  simpa [frameX,f,binaryCopyInput,binaryCopyOutput,signedArithmeticPC,snoc_vec7,signedCfg]
    using he

private theorem signed_copy_y (nx : Bool) (xs ys : List Bool) :
    ∃ steps ≤ 5*ys.length+3,
      bitStackRun binarySignedArithmeticProgram steps (signedCfg 28 xs ys xs [] [] [nx]) =
        signedCfg 37 xs ys xs ys [] [nx] := by
  let f : Fin 7 → List Bool := ![xs,ys,[],xs,[],[],[nx]]
  obtain ⟨k,hk,he⟩ := signed_call binaryCopyProgram (signedArithmeticPC 28 (by decide))
    portY 37 copy_y_spec (binaryCopyInput ys) (binaryCopyOutput ys) f (5*ys.length+2)
    (by rw [frameY]; rfl) (binary_stack_copy_execution ys).1 rfl
  refine ⟨k,by omega,?_⟩
  simpa [frameY,f,binaryCopyInput,binaryCopyOutput,signedArithmeticPC,snoc_vec7,signedCfg]
    using he

private theorem signed_compare (nx : Bool) (xs ys : List Bool) :
    ∃ steps ≤ 2*max xs.length ys.length+4,
      bitStackRun binarySignedArithmeticProgram steps (signedCfg 37 xs ys xs ys [] [nx]) =
        signedCfg 10 xs ys [] [] [decide (binaryLSBValue xs ≤ binaryLSBValue ys)] [nx] := by
  let f : Fin 7 → List Bool := ![xs,ys,[],xs,ys,[],[nx]]
  obtain ⟨k,hk,he⟩ := signed_call binaryUnsignedLeProgram (signedArithmeticPC 37 (by decide))
    portCmp 10 cmp_spec (binaryUnsignedLeInput xs ys) (binaryUnsignedLeOutput xs ys) f
    (2*max xs.length ys.length+3) (by rw [frameCmp]; rfl)
    (binary_stack_comparison_execution.1.2 xs ys).1 rfl
  refine ⟨k,by omega,?_⟩
  simpa [frameCmp,f,binaryUnsignedLeInput,binaryUnsignedLeOutput,signedArithmeticPC,
    snoc_vec7,signedCfg] using he

private theorem signed_add (nx : Bool) (xs ys : List Bool) :
    ∃ steps ≤ 5*max xs.length ys.length+7,
      bitStackRun binarySignedArithmeticProgram steps (signedCfg 52 xs ys [] [] [] [nx]) =
        signedCfg 11 [] [] [] [] (binaryLSBValue xs+binaryLSBValue ys).bits [nx] := by
  let f : Fin 7 → List Bool := ![xs,ys,[],[],[],[],[nx]]
  obtain ⟨k,hk,he⟩ := signed_call binaryStackAddProgram (signedArithmeticPC 52 (by decide))
    portFwd 11 add_spec (binaryStackArithmeticInput xs ys)
    (binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys)) f
    (5*max xs.length ys.length+6) (by rw [frameFwd]; rfl)
    (binary_stack_arithmetic_execution.1 xs ys).1 rfl
  refine ⟨k,by omega,?_⟩
  simpa [frameFwd,f,binaryStackArithmeticInput,binaryStackArithmeticOutput,
    signedArithmeticPC,snoc_vec7,signedCfg] using he

private theorem signed_sub_forward (nx : Bool) (xs ys : List Bool) :
    ∃ steps ≤ 5*max xs.length ys.length+4,
      bitStackRun binarySignedArithmeticProgram steps (signedCfg 70 xs ys [] [] [] [nx]) =
        signedCfg 11 [] [] [] [] (binaryLSBValue xs-binaryLSBValue ys).bits [nx] := by
  let f : Fin 7 → List Bool := ![xs,ys,[],[],[],[],[nx]]
  obtain ⟨k,hk,he⟩ := signed_call binaryStackSubProgram (signedArithmeticPC 70 (by decide))
    portFwd 11 sub_forward_spec (binaryStackArithmeticInput xs ys)
    (binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys)) f
    (5*max xs.length ys.length+3) (by rw [frameFwd]; rfl)
    (binary_stack_arithmetic_execution.2 xs ys).1 rfl
  refine ⟨k,by omega,?_⟩
  simpa [frameFwd,f,binaryStackArithmeticInput,binaryStackArithmeticOutput,
    signedArithmeticPC,snoc_vec7,signedCfg] using he

private theorem signed_sub_reverse (nx : Bool) (xs ys : List Bool) :
    ∃ steps ≤ 5*max xs.length ys.length+4,
      bitStackRun binarySignedArithmeticProgram steps (signedCfg 88 xs ys [] [] [] [nx]) =
        signedCfg 12 [] [] [] [] (binaryLSBValue ys-binaryLSBValue xs).bits [nx] := by
  let f : Fin 7 → List Bool := ![xs,ys,[],[],[],[],[nx]]
  obtain ⟨k,hk,he⟩ := signed_call binaryStackSubProgram (signedArithmeticPC 88 (by decide))
    portRev 12 sub_reverse_spec (binaryStackArithmeticInput ys xs)
    (binaryStackArithmeticOutput (binaryLSBValue ys-binaryLSBValue xs)) f
    (5*max ys.length xs.length+3) (by rw [frameRev]; rfl)
    (binary_stack_arithmetic_execution.2 ys xs).1 rfl
  refine ⟨k,by omega,?_⟩
  simpa [frameRev,f,binaryStackArithmeticInput,binaryStackArithmeticOutput,
    signedArithmeticPC,snoc_vec7,signedCfg] using he

private theorem signed_run_trans (m n : ℕ) (x y z : BitStackConfig 106 8)
    (hm : bitStackRun binarySignedArithmeticProgram m x = y)
    (hn : bitStackRun binarySignedArithmeticProgram n y = z) :
    bitStackRun binarySignedArithmeticProgram (m+n) x = z := by
  rw [Nat.add_comm m n,signed_run_add,hm,hn]

private theorem signed_pad (m n : ℕ) (x : BitStackConfig 106 8) (z : ℤ)
    (he : bitStackRun binarySignedArithmeticProgram n x = binarySignedArithmeticOutput z)
    (hn : n ≤ m) : bitStackRun binarySignedArithmeticProgram m x = binarySignedArithmeticOutput z := by
  have hm : m = (m-n)+n := by omega
  rw [hm,signed_run_add,he]
  exact Function.iterate_fixed (signed_output_fixed z) (m-n)

private theorem signed_exec (sub nx ny : Bool) (xs ys : List Bool) :
    bitStackRun binarySignedArithmeticProgram (binarySignedArithmeticBudget xs ys)
      (binarySignedArithmeticInput sub nx ny xs ys) =
      binarySignedArithmeticOutput
        (if sub then binarySignedValue nx xs-binarySignedValue ny ys
          else binarySignedValue nx xs+binarySignedValue ny ys) := by
  let a := binaryLSBValue xs
  let b := binaryLSBValue ys
  have he := signed_entry sub nx ny xs ys
  by_cases hs : nx = effectiveSign sub ny
  · rw [if_pos hs] at he
    obtain ⟨k,hk,hadd⟩ := signed_add nx xs ys
    have hfinish := signed_finish false nx (a+b)
    have hrun := signed_run_trans (3+k) 4 _ _ _ (signed_run_trans 3 k _ _ _ he hadd) hfinish
    have hvalue := signed_result_same sub nx ny a b hs
    change (if sub then binarySignedValue nx xs-binarySignedValue ny ys
      else binarySignedValue nx xs+binarySignedValue ny ys) = signedNumber nx (a+b) at hvalue
    simp only [Bool.false_eq_true,eq_self_iff_true,if_false,if_true] at hrun
    rw [← hvalue] at hrun
    exact signed_pad _ _ _ _ hrun (by unfold binarySignedArithmeticBudget; omega)
  · rw [if_neg hs] at he
    obtain ⟨kx,hkx,hx⟩ := signed_copy_x nx xs ys
    obtain ⟨ky,hky,hy⟩ := signed_copy_y nx xs ys
    obtain ⟨kc,hkc,hc⟩ := signed_compare nx xs ys
    have hrun₁ := signed_run_trans (3+kx+ky) kc _ _ _
      (signed_run_trans (3+kx) ky _ _ _ (signed_run_trans 3 kx _ _ _ he hx) hy) hc
    have hb := signed_compare_branch nx (decide (a≤b)) xs ys
    have hrun₂ := signed_run_trans (3+kx+ky+kc) 1 _ _ _ hrun₁ hb
    by_cases hab : a≤b
    · simp only [hab,decide_true,if_true] at hrun₂
      obtain ⟨ks,hks,hsub⟩ := signed_sub_reverse nx xs ys
      have hf := signed_finish true nx (b-a)
      have hrun := signed_run_trans (3+kx+ky+kc+1+ks) 4 _ _ _
        (signed_run_trans (3+kx+ky+kc+1) ks _ _ _ hrun₂ hsub) hf
      have hv := signed_result_reverse sub nx ny a b hs hab
      change (if sub then binarySignedValue nx xs-binarySignedValue ny ys
        else binarySignedValue nx xs+binarySignedValue ny ys) = signedNumber (!nx) (b-a) at hv
      simp only [Bool.false_eq_true,eq_self_iff_true,if_false,if_true] at hrun
      rw [← hv] at hrun
      exact signed_pad _ _ _ _ hrun (by unfold binarySignedArithmeticBudget; omega)
    · simp only [hab,decide_false,if_false] at hrun₂
      obtain ⟨ks,hks,hsub⟩ := signed_sub_forward nx xs ys
      have hf := signed_finish false nx (a-b)
      have hrun := signed_run_trans (3+kx+ky+kc+1+ks) 4 _ _ _
        (signed_run_trans (3+kx+ky+kc+1) ks _ _ _ hrun₂ hsub) hf
      have hv := signed_result_forward sub nx ny a b hs (by omega)
      change (if sub then binarySignedValue nx xs-binarySignedValue ny ys
        else binarySignedValue nx xs+binarySignedValue ny ys) = signedNumber nx (a-b) at hv
      simp only [Bool.false_eq_true,eq_self_iff_true,if_false,if_true] at hrun
      rw [← hv] at hrun
      exact signed_pad _ _ _ _ hrun (by unfold binarySignedArithmeticBudget; omega)

private theorem signed_no_push_fresh : NoPushFresh binarySignedArithmeticProgram := by
  have ht : ∀ pc : Fin 106,
      match binarySignedArithmeticProgram pc with
      | .push i _ _ => i ≠ 7
      | _ => True := by
    intro pc
    fin_cases pc <;> simp [binarySignedArithmeticProgram,signedArithmeticController,
      signedArithmeticBlock,mapInstruction,binaryCopyProgram,binaryUnsignedLeProgram,
      binaryStackAddProgram,binaryStackSubProgram,signedCopyXPorts,signedCopyYPorts,
      signedComparePorts,signedForwardArithmeticPorts,signedReverseArithmeticPorts]
  intro pc i b next hi
  have h := ht pc
  rw [hi] at h
  exact h

/-- G62: the actual finite signed program computes all integer additions and
subtractions, including physical operand preservation and canonical signs. -/
theorem binary_stack_signed_arithmetic_execution : BinarySignedArithmeticContract := by
  intro sub nx ny xs ys
  dsimp only
  have he := signed_exec sub nx ny xs ys
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact signed_decode _
  · rw [he]
    simp [binarySignedArithmeticOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]
    rfl
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binarySignedArithmeticOutput]
  · rw [he]
    change binarySignedTapeValue (decide (_ < (0 : ℤ)) :: (Int.natAbs _).bits) = _
    rw [signed_decode]
    cases sub <;> rfl
  · rw [he]
    rfl
  · intro extra
    exact signed_pad _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 106 7 binarySignedArithmeticProgram signed_no_push_fresh
      (binarySignedArithmeticInput sub nx ny xs ys) rfl k).1
  · intro k hk
    have h := (fresh_and_space 106 7 binarySignedArithmeticProgram signed_no_push_fresh
      (binarySignedArithmeticInput sub nx ny xs ys) rfl k).2
    have hi : bitStackStoredBits (binarySignedArithmeticInput sub nx ny xs ys) =
        xs.length+ys.length+2 := by
      simp [bitStackStoredBits,binarySignedArithmeticInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    unfold binarySignedArithmeticBudget at hk
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling

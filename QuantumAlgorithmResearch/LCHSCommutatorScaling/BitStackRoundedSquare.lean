import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRoundedSquareModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockedDyadic
set_option backward.isDefEq.respectTransparency false
/-! The complete rounded square, with paid calls and physical numerator cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def roundedTape (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits

private def roundedCfg (pc : Fin 955) (x y ps a b clock re im : List Bool) :
    BitStackConfig 955 21 :=
  ⟨pc, ![x,y,ps,a,b,clock,re,im,[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

private theorem rounded_decode (z : ℤ) :
    binarySignedTapeValue (roundedTape z) = z := by
  by_cases hz : z < 0
  · simp [roundedTape,binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [roundedTape,binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem rounded_numerator_spec :
    FragmentSpec binarySquareNumeratorProgram binaryRoundedSquareProgram
      (roundedSquarePC 0 (by decide)) roundedNumeratorPorts (fun _ => paidJump 843) := by
  intro i
  have hi : (roundedSquarePC 0 (by decide) i).val < 843 := by
    change 0+i.val < 843
    omega
  unfold binaryRoundedSquareProgram
  rw [dif_pos hi]
  have he : (⟨(roundedSquarePC 0 (by decide) i).val,hi⟩ : Fin 843) = i := by
    apply Fin.ext; simp [roundedSquarePC]
  rw [he]
  unfold roundedSquareBlock
  cases binarySquareNumeratorProgram i <;> simp

private theorem rounded_clocked_spec :
    FragmentSpec binaryClockedDyadicProgram binaryRoundedSquareProgram
      (roundedSquarePC 843 (by decide)) roundedClockedPorts (fun _ => paidJump 952) := by
  intro i
  have h0 : ¬ (roundedSquarePC 843 (by decide) i).val < 843 := by
    change ¬ 843+i.val < 843; omega
  have h1 : (roundedSquarePC 843 (by decide) i).val < 952 := by
    change 843+i.val < 952; omega
  unfold binaryRoundedSquareProgram
  rw [dif_neg h0,dif_pos h1]
  have he : (⟨(roundedSquarePC 843 (by decide) i).val-843,by omega⟩ : Fin 109) = i := by
    apply Fin.ext; simp [roundedSquarePC]
  rw [he]
  unfold roundedSquareBlock
  cases binaryClockedDyadicProgram i <;> simp

private theorem rounded_frame_numerator (v : Fin 16 → List Bool) (f : Fin 20 → List Bool) :
    framedTapes roundedNumeratorPorts v f =
      ![v 0,v 1,f 2,f 3,f 4,f 5,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at roundedNumeratorPorts v f 0
    | exact framed_at roundedNumeratorPorts v f 1
    | exact framed_at roundedNumeratorPorts v f 2
    | exact framed_at roundedNumeratorPorts v f 3
    | exact framed_at roundedNumeratorPorts v f 4
    | exact framed_at roundedNumeratorPorts v f 5
    | exact framed_at roundedNumeratorPorts v f 6
    | exact framed_at roundedNumeratorPorts v f 7
    | exact framed_at roundedNumeratorPorts v f 8
    | exact framed_at roundedNumeratorPorts v f 9
    | exact framed_at roundedNumeratorPorts v f 10
    | exact framed_at roundedNumeratorPorts v f 11
    | exact framed_at roundedNumeratorPorts v f 12
    | exact framed_at roundedNumeratorPorts v f 13
    | exact framed_at roundedNumeratorPorts v f 14
    | exact framed_at roundedNumeratorPorts v f 15
    | (apply framed_off; decide)

private theorem rounded_frame_clocked (v : Fin 13 → List Bool) (f : Fin 20 → List Bool) :
    framedTapes roundedClockedPorts v f =
      ![f 0,f 1,v 2,v 4,v 5,v 3,v 0,v 1,v 6,v 7,v 8,v 9,v 10,v 11,v 12,f 15,f 16,f 17,f 18,f 19] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at roundedClockedPorts v f 0
    | exact framed_at roundedClockedPorts v f 1
    | exact framed_at roundedClockedPorts v f 2
    | exact framed_at roundedClockedPorts v f 3
    | exact framed_at roundedClockedPorts v f 4
    | exact framed_at roundedClockedPorts v f 5
    | exact framed_at roundedClockedPorts v f 6
    | exact framed_at roundedClockedPorts v f 7
    | exact framed_at roundedClockedPorts v f 8
    | exact framed_at roundedClockedPorts v f 9
    | exact framed_at roundedClockedPorts v f 10
    | exact framed_at roundedClockedPorts v f 11
    | exact framed_at roundedClockedPorts v f 12
    | (apply framed_off; decide)

private theorem rounded_snoc (a b c d e f g h i j k l m n o p q r s t u : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t] : Fin 20 → List Bool) u =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u] := by
  funext z; fin_cases z <;> rfl

private theorem rounded_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 955)
    (port : Fin k ↪ Fin 20) (target : Fin 955)
    (hs : FragmentSpec P binaryRoundedSquareProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 20 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryRoundedSquareProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 955 k 20 P
    binaryRoundedSquareProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem rounded_numerator (nx ny : Bool) (xs ys ps : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ binarySquareNumeratorBudget xs ys+1 ∧
      bitStackRun binaryRoundedSquareProgram steps (binaryRoundedSquareInput nx ny xs ys ps) =
        roundedCfg 843 (nx::xs) (ny::ys) ps [] [] []
          (roundedTape (x*x-y*y)) (roundedTape (x*y+x*y)) := by
  dsimp only
  let f : Fin 20 → List Bool := ![nx::xs,ny::ys,ps,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := rounded_call binarySquareNumeratorProgram
    (roundedSquarePC 0 (by decide)) roundedNumeratorPorts 843 rounded_numerator_spec
    (binarySquareNumeratorInput nx ny xs ys)
    (binarySquareNumeratorOutput nx ny xs ys
      (binarySignedValue nx xs*binarySignedValue nx xs-binarySignedValue ny ys*binarySignedValue ny ys)
      (binarySignedValue nx xs*binarySignedValue ny ys+binarySignedValue nx xs*binarySignedValue ny ys))
    f (binarySquareNumeratorBudget xs ys)
    (by rw [rounded_frame_numerator]; rfl)
    (binary_stack_square_numerator_execution.1 nx ny xs ys).1 rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [rounded_frame_numerator,f,binarySquareNumeratorInput,binarySquareNumeratorOutput,
    roundedSquarePC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.zero_add,Matrix.cons_val,
    rounded_snoc,roundedCfg,binaryRoundedSquareInput,roundedTape] using he

private theorem rounded_clocked (nx ny : Bool) (xs ys ps : List Bool) (re im : ℤ) :
    ∃ steps, 0 < steps ∧ steps ≤ binaryClockedDyadicBudget re.natAbs.bits im.natAbs.bits ps+1 ∧
      bitStackRun binaryRoundedSquareProgram steps
        (roundedCfg 843 (nx::xs) (ny::ys) ps [] [] [] (roundedTape re) (roundedTape im)) =
        roundedCfg 952 (nx::xs) (ny::ys) ps
          (roundedTape (re/(2 : ℤ)^(binaryLSBValue ps)))
          (roundedTape (im/(2 : ℤ)^(binaryLSBValue ps)))
          (List.replicate (binaryLSBValue ps) true) (roundedTape re) (roundedTape im) := by
  let f : Fin 20 → List Bool := ![nx::xs,ny::ys,ps,[],[],[],roundedTape re,roundedTape im,
    [],[],[],[],[],[],[],[],[],[],[],[]]
  have hr := (binary_stack_clocked_dyadic_execution.1
    (decide (re<0)) (decide (im<0)) re.natAbs.bits im.natAbs.bits ps).1
  have hre : binarySignedValue (decide (re<0)) re.natAbs.bits = re := rounded_decode re
  have him : binarySignedValue (decide (im<0)) im.natAbs.bits = im := rounded_decode im
  rw [hre,him] at hr
  obtain ⟨steps,hpos,hb,he⟩ := rounded_call binaryClockedDyadicProgram
    (roundedSquarePC 843 (by decide)) roundedClockedPorts 952 rounded_clocked_spec
    (binaryClockedDyadicInput (decide (re<0)) (decide (im<0)) re.natAbs.bits im.natAbs.bits ps)
    (binaryClockedDyadicOutput (decide (re<0)) (decide (im<0)) re.natAbs.bits im.natAbs.bits ps
      (re/(2 : ℤ)^(binaryLSBValue ps)) (im/(2 : ℤ)^(binaryLSBValue ps)))
    f (binaryClockedDyadicBudget re.natAbs.bits im.natAbs.bits ps)
    (by rw [rounded_frame_clocked]; rfl) hr rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [rounded_frame_clocked,f,binaryClockedDyadicInput,binaryClockedDyadicOutput,
    roundedSquarePC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,
    rounded_snoc,roundedCfg,roundedTape] using he

private theorem rounded_drain_re (x y ps a b clock re im : List Bool) :
    bitStackRun binaryRoundedSquareProgram (re.length+1)
      (roundedCfg 952 x y ps a b clock re im) =
        roundedCfg 953 x y ps a b clock [] im := by
  induction re with
  | nil => simp [bitStackRun,bitStackStep,binaryRoundedSquareProgram,roundedCfg]
  | cons bit re ih =>
    have ht : (bit::re).length+1 = (re.length+1)+1 := by simp
    have hs : bitStackRun binaryRoundedSquareProgram 1
        (roundedCfg 952 x y ps a b clock (bit::re) im) =
          roundedCfg 952 x y ps a b clock re im := by
      cases bit <;> simp [bitStackRun,bitStackStep,binaryRoundedSquareProgram,roundedCfg] <;> funext i <;> fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]

private theorem rounded_drain_im (x y ps a b clock im : List Bool) :
    bitStackRun binaryRoundedSquareProgram (im.length+1)
      (roundedCfg 953 x y ps a b clock [] im) =
        roundedCfg 954 x y ps a b clock [] [] := by
  induction im with
  | nil => simp [bitStackRun,bitStackStep,binaryRoundedSquareProgram,roundedCfg]
  | cons bit im ih =>
    have ht : (bit::im).length+1 = (im.length+1)+1 := by simp
    have hs : bitStackRun binaryRoundedSquareProgram 1
        (roundedCfg 953 x y ps a b clock [] (bit::im)) =
          roundedCfg 953 x y ps a b clock [] im := by
      cases bit <;> simp [bitStackRun,bitStackStep,binaryRoundedSquareProgram,roundedCfg] <;> funext i <;> fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]

private theorem rounded_width (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    (x*x-y*y).natAbs.size ≤ 2*(xs.length+ys.length)+1 ∧
    (x*y+x*y).natAbs.size ≤ 2*(xs.length+ys.length)+1 := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let s := xs.length+ys.length
  have hxx := binary_signed_product_width nx nx xs xs
  have hyy := binary_signed_product_width ny ny ys ys
  have hxy := binary_signed_product_width nx ny xs ys
  change (x*x).natAbs.size ≤ xs.length+xs.length at hxx
  change (y*y).natAbs.size ≤ ys.length+ys.length at hyy
  change (x*y).natAbs.size ≤ xs.length+ys.length at hxy
  have hxx' : (x*x).natAbs < 2^(2*s) := Nat.size_le.mp (by omega : (x*x).natAbs.size ≤ 2*s)
  have hyy' : (y*y).natAbs < 2^(2*s) := Nat.size_le.mp (by omega : (y*y).natAbs.size ≤ 2*s)
  have hxy' : (x*y).natAbs < 2^(2*s) := Nat.size_le.mp (by omega : (x*y).natAbs.size ≤ 2*s)
  constructor
  · apply Nat.size_le.mpr
    have h := Int.natAbs_sub_le (x*x) (y*y)
    change (x*x-y*y).natAbs < 2^(2*s+1)
    rw [pow_succ]
    omega
  · apply Nat.size_le.mpr
    have h := Int.natAbs_add_le (x*y) (x*y)
    change (x*y+x*y).natAbs < 2^(2*s+1)
    rw [pow_succ]
    omega

private theorem rounded_pad (m n : ℕ) (input : BitStackConfig 955 21)
    (nx ny : Bool) (xs ys ps : List Bool) (a b : ℤ)
    (he : bitStackRun binaryRoundedSquareProgram n input =
      binaryRoundedSquareOutput nx ny xs ys ps a b) (hn : n ≤ m) :
    bitStackRun binaryRoundedSquareProgram m input =
      binaryRoundedSquareOutput nx ny xs ys ps a b := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem rounded_exec (nx ny : Bool) (xs ys ps : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    bitStackRun binaryRoundedSquareProgram (binaryRoundedSquareBudget xs ys ps)
      (binaryRoundedSquareInput nx ny xs ys ps) =
      binaryRoundedSquareOutput nx ny xs ys ps
        ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps))
        ((x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let re := x*x-y*y
  let im := x*y+x*y
  obtain ⟨t,_,ht,het⟩ := rounded_numerator nx ny xs ys ps
  obtain ⟨u,_,hu,heu⟩ := rounded_clocked nx ny xs ys ps re im
  have he : bitStackRun binaryRoundedSquareProgram
      (((roundedTape im).length+1)+(((roundedTape re).length+1)+(u+t)))
      (binaryRoundedSquareInput nx ny xs ys ps) =
      binaryRoundedSquareOutput nx ny xs ys ps
        (re/(2 : ℤ)^(binaryLSBValue ps)) (im/(2 : ℤ)^(binaryLSBValue ps)) := by
    rw [run_add binaryRoundedSquareProgram ((roundedTape im).length+1),
      run_add binaryRoundedSquareProgram ((roundedTape re).length+1),
      run_add binaryRoundedSquareProgram u,het,heu,rounded_drain_re,rounded_drain_im]
    rfl
  apply rounded_pad _ _ _ _ _ _ _ _ _ _ he
  obtain ⟨hre,him⟩ := rounded_width nx ny xs ys
  change re.natAbs.size ≤ 2*(xs.length+ys.length)+1 at hre
  change im.natAbs.size ≤ 2*(xs.length+ys.length)+1 at him
  simp only [roundedTape,List.length_cons,← Nat.size_eq_bits_len] at *
  unfold binaryRoundedSquareBudget binarySquareNumeratorBudget binaryClockedDyadicBudget at *
  omega

private theorem rounded_block_no_push {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ) (h : offset+s ≤ 955)
    (ports : Fin k ↪ Fin 20) (target : Fin 955) (pc : Fin s)
    (i : Fin 21) (b : Bool) (next : Fin 955)
    (hi : roundedSquareBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 20 := by
  unfold roundedSquareBlock at hi
  cases hp : P pc with
  | halt => simp [hp,paidJump] at hi
  | pop j empty zero one => simp [hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem rounded_no_push_fresh : NoPushFresh binaryRoundedSquareProgram := by
  intro pc i b next hi
  unfold binaryRoundedSquareProgram at hi
  split at hi
  · exact rounded_block_no_push _ _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact rounded_block_no_push _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · cases hi
      · split at hi <;> cases hi

private theorem rounded_contract : BinaryRoundedSquareContract := by
  intro nx ny xs ys ps
  dsimp only
  have he := rounded_exec nx ny xs ys ps
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; exact congrArg₂ Prod.mk (rounded_decode _) (rounded_decode _)
  · rw [he]; simp [binaryRoundedSquareOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; simp [binaryRoundedSquareOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binaryRoundedSquareOutput]
  · rw [he]; rfl
  · intro extra
    exact rounded_pad _ _ _ _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 955 20 binaryRoundedSquareProgram rounded_no_push_fresh
      (binaryRoundedSquareInput nx ny xs ys ps) rfl k).1
  · intro k hk
    have h := (fresh_and_space 955 20 binaryRoundedSquareProgram rounded_no_push_fresh
      (binaryRoundedSquareInput nx ny xs ys ps) rfl k).2
    have hi : bitStackStoredBits (binaryRoundedSquareInput nx ny xs ys ps) =
        xs.length+ys.length+ps.length+2 := by
      simp [bitStackStoredBits,binaryRoundedSquareInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G70: complete execution from the original signed sources and binary precision,
including both paid fragment exits, physical cleanup and every prefix bound. -/
theorem binary_stack_rounded_square_execution : BinaryRoundedSquarePackage := by
  refine ⟨rounded_contract,?_⟩
  intro x y p
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := rounded_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := rounded_decode y
  have h := rounded_contract (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits p.bits
  dsimp only at h
  rw [hx,hy,binary_lsb_value_bits] at h
  exact ⟨h.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareWritebackModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRoundedSquare
set_option backward.isDefEq.respectTransparency false
/-! Actual paid composition and in-place cleanup for the rounded square. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def wbTape (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits

private def wbCfg (pc : Fin 971) (x y ps a b clock work : List Bool) :
    BitStackConfig 971 22 :=
  ⟨pc, ![x,y,ps,a,b,clock,work,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

private theorem wb_decode (z : ℤ) : binarySignedTapeValue (wbTape z) = z := by
  by_cases hz : z < 0
  · simp [wbTape,binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [wbTape,binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem wb_spec :
    FragmentSpec binaryRoundedSquareProgram binarySquareWritebackProgram
      squareWritebackPC squareWritebackPorts (fun _ => paidJump 955) := by
  intro i
  have hi : (squareWritebackPC i).val < 955 := i.isLt
  unfold binarySquareWritebackProgram
  rw [dif_pos hi]
  have he : (⟨(squareWritebackPC i).val,hi⟩ : Fin 955) = i := by
    apply Fin.ext; rfl
  rw [he]
  cases binaryRoundedSquareProgram i <;> simp

private theorem wb_frame (v f : Fin 21 → List Bool) :
    framedTapes squareWritebackPorts v f = v := by
  funext i
  exact framed_at squareWritebackPorts v f i

private theorem wb_snoc (a b c d e f g h i j k l m n o p q r s t u : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u] : Fin 21 → List Bool) [] =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,[]] := by
  funext z; fin_cases z <;> rfl

private theorem wb_rounded (nx ny : Bool) (xs ys ps : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ binaryRoundedSquareBudget xs ys ps+1 ∧
      bitStackRun binarySquareWritebackProgram steps (binarySquareWritebackInput nx ny xs ys ps) =
        wbCfg 955 (nx::xs) (ny::ys) ps
          (wbTape ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps)))
          (wbTape ((x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)))
          (List.replicate (binaryLSBValue ps) true) [] := by
  dsimp only
  have hr := (binary_stack_rounded_square_execution.1 nx ny xs ys ps).1
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump 955 971 21 21
    binaryRoundedSquareProgram binarySquareWritebackProgram squareWritebackPC
    squareWritebackPorts (fun _ => paidJump 955) wb_spec
    (binaryRoundedSquareInput nx ny xs ys ps)
    (binaryRoundedSquareInput nx ny xs ys ps).tapes
    (binaryRoundedSquareBudget xs ys ps) 955 (by rw [hr]; rfl) rfl
  rw [hr] at he
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [embedFragment,wb_frame,binarySquareWritebackInput,
    binaryRoundedSquareInput,binaryRoundedSquareOutput,squareWritebackPC,
    Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,wb_snoc,wbCfg,wbTape] using he

private theorem wb_drain_x (x y ps a b clock work : List Bool) :
    bitStackRun binarySquareWritebackProgram (x.length+1)
      (wbCfg 955 x y ps a b clock work) = wbCfg 956 [] y ps a b clock work := by
  induction x with
  | nil => simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
  | cons bit x ih =>
    have ht : (bit::x).length+1 = (x.length+1)+1 := by simp
    have hs : bitStackRun binarySquareWritebackProgram 1
        (wbCfg 955 (bit::x) y ps a b clock work) = wbCfg 955 x y ps a b clock work := by
      cases bit <;> simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]

private theorem wb_drain_y (x y ps a b clock work : List Bool) :
    bitStackRun binarySquareWritebackProgram (y.length+1)
      (wbCfg 956 x y ps a b clock work) = wbCfg 957 x [] ps a b clock work := by
  induction y with
  | nil => simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
  | cons bit y ih =>
    have ht : (bit::y).length+1 = (y.length+1)+1 := by simp
    have hs : bitStackRun binarySquareWritebackProgram 1
        (wbCfg 956 x (bit::y) ps a b clock work) = wbCfg 956 x y ps a b clock work := by
      cases bit <;> simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]

private theorem wb_drain_clock (x y ps a b clock work : List Bool) :
    bitStackRun binarySquareWritebackProgram (clock.length+1)
      (wbCfg 957 x y ps a b clock work) = wbCfg 958 x y ps a b [] work := by
  induction clock with
  | nil => simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
  | cons bit clock ih =>
    have ht : (bit::clock).length+1 = (clock.length+1)+1 := by simp
    have hs : bitStackRun binarySquareWritebackProgram 1
        (wbCfg 957 x y ps a b (bit::clock) work) = wbCfg 957 x y ps a b clock work := by
      cases bit <;> simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]

private theorem wb_reverse_a_work (x y ps a b clock work : List Bool) :
    bitStackRun binarySquareWritebackProgram (2*a.length+1)
      (wbCfg 958 x y ps a b clock work) = wbCfg 961 x y ps [] b clock (a.reverse++work) := by
  induction a generalizing work with
  | nil => simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
  | cons bit a ih =>
    have ht : 2*(bit::a).length+1 = (2*a.length+1)+2 := by simp; omega
    have hs : bitStackRun binarySquareWritebackProgram 2
        (wbCfg 958 x y ps (bit::a) b clock work) = wbCfg 958 x y ps a b clock (bit::work) := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySquareWritebackProgram,squareWritebackController,wbCfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem wb_reverse_work_x (x y ps a b clock work : List Bool) :
    bitStackRun binarySquareWritebackProgram (2*work.length+1)
      (wbCfg 961 x y ps a b clock work) = wbCfg 964 (work.reverse++x) y ps a b clock [] := by
  induction work generalizing x with
  | nil => simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
  | cons bit work ih =>
    have ht : 2*(bit::work).length+1 = (2*work.length+1)+2 := by simp; omega
    have hs : bitStackRun binarySquareWritebackProgram 2
        (wbCfg 961 x y ps a b clock (bit::work)) = wbCfg 961 (bit::x) y ps a b clock work := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySquareWritebackProgram,squareWritebackController,wbCfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem wb_reverse_b_work (x y ps a b clock work : List Bool) :
    bitStackRun binarySquareWritebackProgram (2*b.length+1)
      (wbCfg 964 x y ps a b clock work) = wbCfg 967 x y ps a [] clock (b.reverse++work) := by
  induction b generalizing work with
  | nil => simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
  | cons bit b ih =>
    have ht : 2*(bit::b).length+1 = (2*b.length+1)+2 := by simp; omega
    have hs : bitStackRun binarySquareWritebackProgram 2
        (wbCfg 964 x y ps a (bit::b) clock work) = wbCfg 964 x y ps a b clock (bit::work) := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySquareWritebackProgram,squareWritebackController,wbCfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem wb_reverse_work_y (x y ps a b clock work : List Bool) :
    bitStackRun binarySquareWritebackProgram (2*work.length+1)
      (wbCfg 967 x y ps a b clock work) = wbCfg 970 x (work.reverse++y) ps a b clock [] := by
  induction work generalizing y with
  | nil => simp [bitStackRun,bitStackStep,binarySquareWritebackProgram,squareWritebackController,wbCfg]
  | cons bit work ih =>
    have ht : 2*(bit::work).length+1 = (2*work.length+1)+2 := by simp; omega
    have hs : bitStackRun binarySquareWritebackProgram 2
        (wbCfg 967 x y ps a b clock (bit::work)) = wbCfg 967 x (bit::y) ps a b clock work := by
      cases bit <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySquareWritebackProgram,squareWritebackController,wbCfg]
      all_goals funext i; fin_cases i <;> rfl
    rw [ht,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem wb_suffix (x y ps a b clock : List Bool) :
    bitStackRun binarySquareWritebackProgram
      ((2*b.length+1)+((2*b.length+1)+((2*a.length+1)+((2*a.length+1)+
        ((clock.length+1)+((y.length+1)+(x.length+1)))))))
      (wbCfg 955 x y ps a b clock []) = wbCfg 970 a b ps [] [] [] [] := by
  rw [run_add binarySquareWritebackProgram (2*b.length+1),
    run_add binarySquareWritebackProgram (2*b.length+1),
    run_add binarySquareWritebackProgram (2*a.length+1),
    run_add binarySquareWritebackProgram (2*a.length+1),
    run_add binarySquareWritebackProgram (clock.length+1),
    run_add binarySquareWritebackProgram (y.length+1),
    wb_drain_x,wb_drain_y,wb_drain_clock,wb_reverse_a_work]
  simp only [List.append_nil]
  rw [← show a.reverse.length = a.length from List.length_reverse,wb_reverse_work_x]
  simp only [List.reverse_reverse,List.append_nil]
  rw [wb_reverse_b_work]
  simp only [List.append_nil]
  rw [← show b.reverse.length = b.length from List.length_reverse,wb_reverse_work_y]
  simp only [List.reverse_reverse,List.append_nil]

/-- Bounds the actual rounded outputs, for arbitrary padding and precision bits. -/
theorem binary_square_writeback_result_width (nx ny : Bool) (xs ys ps : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps)).natAbs.size ≤ 2*(xs.length+ys.length)+1 ∧
    ((x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)).natAbs.size ≤ 2*(xs.length+ys.length)+1 := by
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
  · apply (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans
    apply Nat.size_le.mpr
    have h := Int.natAbs_sub_le (x*x) (y*y)
    change (x*x-y*y).natAbs < 2^(2*s+1)
    rw [pow_succ]
    omega
  · apply (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans
    apply Nat.size_le.mpr
    have h := Int.natAbs_add_le (x*y) (x*y)
    change (x*y+x*y).natAbs < 2^(2*s+1)
    rw [pow_succ]
    omega

private theorem wb_pad (m n : ℕ) (input : BitStackConfig 971 22)
    (ps : List Bool) (a b : ℤ)
    (he : bitStackRun binarySquareWritebackProgram n input =
      binarySquareWritebackOutput ps a b) (hn : n ≤ m) :
    bitStackRun binarySquareWritebackProgram m input =
      binarySquareWritebackOutput ps a b := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem wb_exec (nx ny : Bool) (xs ys ps : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    bitStackRun binarySquareWritebackProgram (binarySquareWritebackBudget xs ys ps)
      (binarySquareWritebackInput nx ny xs ys ps) =
      binarySquareWritebackOutput ps
        ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps))
        ((x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let a := (x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps)
  let b := (x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)
  obtain ⟨t,_,ht,het⟩ := wb_rounded nx ny xs ys ps
  have he : bitStackRun binarySquareWritebackProgram
      (((2*(wbTape b).length+1)+((2*(wbTape b).length+1)+
        ((2*(wbTape a).length+1)+((2*(wbTape a).length+1)+
        (((List.replicate (binaryLSBValue ps) true).length+1)+
        (((ny::ys).length+1)+((nx::xs).length+1)))))))+t)
      (binarySquareWritebackInput nx ny xs ys ps) =
      binarySquareWritebackOutput ps a b := by
    rw [run_add,het,wb_suffix]
    rfl
  apply wb_pad _ _ _ _ _ _ he
  obtain ⟨ha,hb⟩ := binary_square_writeback_result_width nx ny xs ys ps
  change a.natAbs.size ≤ 2*(xs.length+ys.length)+1 at ha
  change b.natAbs.size ≤ 2*(xs.length+ys.length)+1 at hb
  simp only [wbTape,List.length_cons,List.length_replicate,← Nat.size_eq_bits_len] at *
  unfold binarySquareWritebackBudget
  omega

private theorem wb_no_push_fresh : NoPushFresh binarySquareWritebackProgram := by
  intro pc i b next hi
  unfold binarySquareWritebackProgram at hi
  split at hi
  · rename_i hpc
    cases hp : binaryRoundedSquareProgram ⟨pc.val,hpc⟩ with
    | halt => simp [hp,paidJump] at hi
    | pop j empty zero one => simp [hp,mapInstruction] at hi
    | push j bit dest =>
      simp only [hp,mapInstruction] at hi
      cases hi
      exact Fin.castSucc_ne_last (squareWritebackPorts j)
  · have hc : ∀ (j : Fin 16) (i : Fin 22) (b : Bool) (next : Fin 971),
        squareWritebackController j = .push i b next → i ≠ Fin.last 21 := by
      intro j i b next hj
      fin_cases j <;> simp [squareWritebackController] at hj
      all_goals obtain ⟨rfl,rfl,rfl⟩ := hj; decide
    exact hc _ _ _ _ hi

private theorem wb_contract : BinarySquareWritebackContract := by
  intro nx ny xs ys ps
  dsimp only
  have he := wb_exec nx ny xs ys ps
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact congrArg₂ Prod.mk (wb_decode _) (wb_decode _)
  · rw [he]; rfl
  · rw [he]; simp [binarySquareWritebackOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; simp [binarySquareWritebackOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binarySquareWritebackOutput]
  · rw [he]; rfl
  · intro extra
    exact wb_pad _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 971 21 binarySquareWritebackProgram wb_no_push_fresh
      (binarySquareWritebackInput nx ny xs ys ps) rfl k).1
  · intro k hk
    have h := (fresh_and_space 971 21 binarySquareWritebackProgram wb_no_push_fresh
      (binarySquareWritebackInput nx ny xs ys ps) rfl k).2
    have hi : bitStackStoredBits (binarySquareWritebackInput nx ny xs ys ps) =
        xs.length+ys.length+ps.length+2 := by
      simp [bitStackStoredBits,binarySquareWritebackInput,binaryRoundedSquareInput,
        Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G71: the complete in-place execution, including the paid exit, source and
clock drains, both actual double reversals, and every frozen prefix guarantee. -/
theorem binary_stack_square_writeback_execution : BinarySquareWritebackPackage := by
  refine ⟨wb_contract,?_⟩
  intro x y ps
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := wb_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := wb_decode y
  have h := wb_contract (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits ps
  dsimp only at h
  rw [hx,hy] at h
  exact ⟨h.1,h.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

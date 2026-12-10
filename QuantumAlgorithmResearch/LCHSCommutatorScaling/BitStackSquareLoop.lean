import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareLoopModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareWriteback
set_option backward.isDefEq.respectTransparency false
/-! Paid finite-fragment execution of the binary-count square loop. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

private theorem loop_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem loop_decode_encode (z : ℤ × ℤ) :
    (binarySignedTapeValue (squareLoopEncode z).1,
      binarySignedTapeValue (squareLoopEncode z).2) = z := by
  exact Prod.ext (loop_decode z.1) (loop_decode z.2)

/-- Canonical inputs intertwine physical tape iteration and integer squares. -/
theorem square_loop_tapes_encode (ps : List Bool) (z : ℤ × ℤ) (n : ℕ) :
    squareLoopTapes ps (squareLoopEncode z) n = squareLoopEncode
      (integerDyadicSquares (2^(binaryLSBValue ps)) z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [squareLoopTapes,Function.iterate_succ_apply']
    change squareLoopNext ps (squareLoopTapes ps (squareLoopEncode z) n) = _
    rw [ih]
    simp only [squareLoopNext,loop_decode_encode,integerDyadicSquares]

/-- A uniform bound on the actual intermediate body budgets bounds the loop. -/
theorem square_loop_work_le (ps : List Bool) (t : List Bool × List Bool) (n B : ℕ)
    (h : ∀ j, j < n → binarySquareWritebackBudget
      (squareLoopTapes ps t j).1.tail (squareLoopTapes ps t j).2.tail ps ≤ B) :
    squareLoopWork ps t n ≤ n*(B+2)+1 := by
  induction n generalizing t with
  | zero => simp [squareLoopWork]
  | succ n ih =>
    have h0 := h 0 (by omega)
    change binarySquareWritebackBudget t.1.tail t.2.tail ps ≤ B at h0
    have hn := ih (squareLoopNext ps t) (by
      intro j hj
      have hh := h (j+1) (by omega)
      simpa only [squareLoopTapes,Function.iterate_succ_apply] using hh)
    simp only [squareLoopWork,Nat.succ_mul]
    omega

private def loopCfg (pc : Fin 990) (t : List Bool × List Bool)
    (ps ks clock copy : List Bool) : BitStackConfig 990 26 :=
  ⟨pc, ![t.1,t.2,ps,ks,clock,copy,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

private theorem loop_copy_spec :
    FragmentSpec binaryCopyProgram binarySquareLoopProgram
      (squareLoopPC 0 (by decide)) squareLoopCopyPorts (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl

private theorem loop_clock_spec :
    FragmentSpec binaryClockProgram binarySquareLoopProgram
      (squareLoopPC 9 (by decide)) squareLoopClockPorts (fun _ => paidJump 17) := by
  intro i; fin_cases i <;> rfl

private theorem loop_body_spec :
    FragmentSpec binarySquareWritebackProgram binarySquareLoopProgram
      (squareLoopPC 18 (by decide)) squareLoopBodyPorts (fun _ => paidJump 17) := by
  intro i
  have h0 : ¬ (squareLoopPC 18 (by decide) i).val < 9 := by simp [squareLoopPC]; omega
  have h1 : ¬ (squareLoopPC 18 (by decide) i).val < 17 := by simp [squareLoopPC]; omega
  have h2 : (squareLoopPC 18 (by decide) i).val ≠ 17 := by simp [squareLoopPC]; omega
  have h3 : (squareLoopPC 18 (by decide) i).val < 989 := by
    simp only [squareLoopPC,Function.Embedding.coeFn_mk]; omega
  unfold binarySquareLoopProgram
  rw [dif_neg h0,dif_neg h1,if_neg h2,dif_pos h3]
  have hi : (⟨(squareLoopPC 18 (by decide) i).val-18,by omega⟩ : Fin 971) = i := by
    apply Fin.ext; simp [squareLoopPC]
  rw [hi]
  cases hp : binarySquareWritebackProgram i <;> simp [squareLoopBlock,hp]

private theorem loop_frame_copy (v : Fin 3 → List Bool) (f : Fin 25 → List Bool) :
    framedTapes squareLoopCopyPorts v f =
      ![f 0,f 1,f 2,v 0,f 4,v 1,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareLoopCopyPorts v f 0
    | exact framed_at squareLoopCopyPorts v f 1
    | exact framed_at squareLoopCopyPorts v f 2
    | (apply framed_off; decide)

private theorem loop_frame_clock (v : Fin 3 → List Bool) (f : Fin 25 → List Bool) :
    framedTapes squareLoopClockPorts v f =
      ![f 0,f 1,f 2,f 3,v 1,v 0,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareLoopClockPorts v f 0
    | exact framed_at squareLoopClockPorts v f 1
    | exact framed_at squareLoopClockPorts v f 2
    | (apply framed_off; decide)

private theorem loop_frame_body (v : Fin 22 → List Bool) (f : Fin 25 → List Bool) :
    framedTapes squareLoopBodyPorts v f =
      ![v 0,v 1,v 2,f 3,f 4,f 5,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21] := by
  funext i; fin_cases i
  all_goals first
    | (apply framed_off; decide)
    | exact framed_at squareLoopBodyPorts v f 0
    | exact framed_at squareLoopBodyPorts v f 1
    | exact framed_at squareLoopBodyPorts v f 2
    | exact framed_at squareLoopBodyPorts v f 3
    | exact framed_at squareLoopBodyPorts v f 4
    | exact framed_at squareLoopBodyPorts v f 5
    | exact framed_at squareLoopBodyPorts v f 6
    | exact framed_at squareLoopBodyPorts v f 7
    | exact framed_at squareLoopBodyPorts v f 8
    | exact framed_at squareLoopBodyPorts v f 9
    | exact framed_at squareLoopBodyPorts v f 10
    | exact framed_at squareLoopBodyPorts v f 11
    | exact framed_at squareLoopBodyPorts v f 12
    | exact framed_at squareLoopBodyPorts v f 13
    | exact framed_at squareLoopBodyPorts v f 14
    | exact framed_at squareLoopBodyPorts v f 15
    | exact framed_at squareLoopBodyPorts v f 16
    | exact framed_at squareLoopBodyPorts v f 17
    | exact framed_at squareLoopBodyPorts v f 18
    | exact framed_at squareLoopBodyPorts v f 19
    | exact framed_at squareLoopBodyPorts v f 20
    | exact framed_at squareLoopBodyPorts v f 21

private theorem loop_snoc (a b c d e f g h i j k l m n o p q r s t u v w x y : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y] : Fin 25 → List Bool) [] =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,[]] := by
  funext z; fin_cases z <;> rfl

private theorem loop_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 990)
    (port : Fin k ↪ Fin 25) (target : Fin 990)
    (hs : FragmentSpec P binarySquareLoopProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 25 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binarySquareLoopProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 990 k 25 P
    binarySquareLoopProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem loop_copy (t : List Bool × List Bool) (ps ks : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ 5*ks.length+3 ∧
      bitStackRun binarySquareLoopProgram steps (loopCfg 0 t ps ks [] []) =
        loopCfg 9 t ps ks [] ks := by
  let f : Fin 25 → List Bool := ![t.1,t.2,ps,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := loop_call binaryCopyProgram
    (squareLoopPC 0 (by decide)) squareLoopCopyPorts 9 loop_copy_spec
    (binaryCopyInput ks) (binaryCopyOutput ks) f (5*ks.length+2)
    (by rw [loop_frame_copy]; rfl) (binary_stack_copy_execution ks).1 rfl
  refine ⟨steps,hpos,by omega,?_⟩
  simpa only [loop_frame_copy,f,binaryCopyInput,binaryCopyOutput,
    squareLoopPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.zero_add,Nat.add_zero,Matrix.cons_val,loop_snoc,loopCfg] using he

private theorem loop_clock (t : List Bool × List Bool) (ps ks : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ binaryClockBudget ks+1 ∧
      bitStackRun binarySquareLoopProgram steps (loopCfg 9 t ps ks [] ks) =
        loopCfg 17 t ps ks (List.replicate (binaryLSBValue ks) true) [] := by
  let f : Fin 25 → List Bool := ![t.1,t.2,ps,ks,[],ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := loop_call binaryClockProgram
    (squareLoopPC 9 (by decide)) squareLoopClockPorts 17 loop_clock_spec
    (binaryClockInput ks) (binaryClockOutput (binaryLSBValue ks)) f
    (binaryClockBudget ks) (by rw [loop_frame_clock]; rfl)
    (binary_stack_clock_generation_execution.1 ks).1 rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [loop_frame_clock,f,binaryClockInput,binaryClockOutput,
    squareLoopPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,loop_snoc,loopCfg] using he

private theorem loop_body (nx ny : Bool) (xs ys ps ks clock : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ binarySquareWritebackBudget xs ys ps+1 ∧
      bitStackRun binarySquareLoopProgram steps
        (loopCfg 18 (nx::xs,ny::ys) ps ks clock []) =
        loopCfg 17 (squareLoopNext ps (nx::xs,ny::ys)) ps ks clock [] := by
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let a := (x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps)
  let b := (x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)
  let f : Fin 25 → List Bool := ![nx::xs,ny::ys,ps,ks,clock,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := loop_call binarySquareWritebackProgram
    (squareLoopPC 18 (by decide)) squareLoopBodyPorts 17 loop_body_spec
    (binarySquareWritebackInput nx ny xs ys ps) (binarySquareWritebackOutput ps a b) f
    (binarySquareWritebackBudget xs ys ps)
    (by rw [loop_frame_body]; rfl)
    (binary_stack_square_writeback_execution.1 nx ny xs ys ps).1 rfl
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [loop_frame_body,f,binarySquareWritebackInput,binaryRoundedSquareInput,
    binarySquareWritebackOutput,squareLoopPC,Function.Embedding.coeFn_mk,
    Fin.val_zero,Fin.reduceFinMk,Nat.add_zero,Matrix.cons_val,loop_snoc,loopCfg,squareLoopNext,
    List.headD_cons,List.tail_cons,Nat.cast_pow,Nat.cast_ofNat,
    squareLoopEncode,integerDyadicSquare,binarySignedTapeValue,x,y,a,b] using he

private theorem loop_next_nonempty (ps : List Bool) (t : List Bool × List Bool) :
    (squareLoopNext ps t).1 ≠ [] ∧ (squareLoopNext ps t).2 ≠ [] := by
  simp [squareLoopNext,squareLoopEncode]

private theorem loop_countdown (ps ks clock : List Bool) (t : List Bool × List Bool)
    (hx : t.1 ≠ []) (hy : t.2 ≠ []) :
    ∃ steps, steps ≤ squareLoopWork ps t clock.length ∧
      bitStackRun binarySquareLoopProgram steps (loopCfg 17 t ps ks clock []) =
        binarySquareLoopOutput ps ks (squareLoopTapes ps t clock.length) := by
  induction clock generalizing t with
  | nil =>
    refine ⟨1,by simp [squareLoopWork],?_⟩
    rfl
  | cons bit clock ih =>
    rcases t with ⟨tx,ty⟩
    cases tx with
    | nil => exact False.elim (hx rfl)
    | cons nx xs =>
      cases ty with
      | nil => exact False.elim (hy rfl)
      | cons ny ys =>
        have hcheck : bitStackRun binarySquareLoopProgram 1
            (loopCfg 17 (nx::xs,ny::ys) ps ks (bit::clock) []) =
            loopCfg 18 (nx::xs,ny::ys) ps ks clock [] := by
          cases bit <;> simp [bitStackRun,bitStackStep,binarySquareLoopProgram,loopCfg]
          all_goals funext i; fin_cases i <;> rfl
        obtain ⟨a,_,ha,hea⟩ := loop_body nx ny xs ys ps ks clock
        obtain ⟨b,hb,heb⟩ := ih (squareLoopNext ps (nx::xs,ny::ys))
          (loop_next_nonempty ps _).1 (loop_next_nonempty ps _).2
        refine ⟨b+(a+1),?_,?_⟩
        · simp only [List.length_cons,squareLoopWork,List.tail_cons,Prod.fst,Prod.snd]
          omega
        · rw [run_add,run_add,hcheck,hea,heb]
          simp only [List.length_cons,squareLoopTapes,Function.iterate_succ_apply]

private theorem loop_pad (m n : ℕ) (input : BitStackConfig 990 26)
    (ps ks : List Bool) (t : List Bool × List Bool)
    (he : bitStackRun binarySquareLoopProgram n input = binarySquareLoopOutput ps ks t)
    (hn : n ≤ m) :
    bitStackRun binarySquareLoopProgram m input = binarySquareLoopOutput ps ks t := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem loop_exec (nx ny : Bool) (xs ys ps ks : List Bool) :
    bitStackRun binarySquareLoopProgram (binarySquareLoopBudget nx ny xs ys ps ks)
      (binarySquareLoopInput nx ny xs ys ps ks) =
      binarySquareLoopOutput ps ks
        (squareLoopTapes ps (nx::xs,ny::ys) (binaryLSBValue ks)) := by
  obtain ⟨a,_,ha,hea⟩ := loop_copy (nx::xs,ny::ys) ps ks
  obtain ⟨b,_,hb,heb⟩ := loop_clock (nx::xs,ny::ys) ps ks
  obtain ⟨c,hc,hec⟩ := loop_countdown ps ks
    (List.replicate (binaryLSBValue ks) true) (nx::xs,ny::ys)
    (by simp) (by simp)
  simp only [List.length_replicate] at hc hec
  have he : bitStackRun binarySquareLoopProgram (c+(b+a))
      (binarySquareLoopInput nx ny xs ys ps ks) =
      binarySquareLoopOutput ps ks
        (squareLoopTapes ps (nx::xs,ny::ys) (binaryLSBValue ks)) := by
    change bitStackRun binarySquareLoopProgram (c+(b+a))
      (loopCfg 0 (nx::xs,ny::ys) ps ks [] []) = _
    rw [run_add,run_add,hea,heb,hec]
  apply loop_pad _ _ _ _ _ _ he
  unfold binarySquareLoopBudget
  omega

private theorem loop_values (ps : List Bool) (t : List Bool × List Bool) (n : ℕ) :
    (binarySignedTapeValue (squareLoopTapes ps t n).1,
      binarySignedTapeValue (squareLoopTapes ps t n).2) =
      integerDyadicSquares (2^(binaryLSBValue ps))
        (binarySignedTapeValue t.1,binarySignedTapeValue t.2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [squareLoopTapes,Function.iterate_succ_apply']
    change (binarySignedTapeValue (squareLoopNext ps (squareLoopTapes ps t n)).1,
      binarySignedTapeValue (squareLoopNext ps (squareLoopTapes ps t n)).2) = _
    rw [squareLoopNext,loop_decode_encode,ih]
    rfl

private theorem loop_positive (ps : List Bool) (t : List Bool × List Bool)
    (n : ℕ) (hn : 0 < n) :
    squareLoopTapes ps t n = squareLoopEncode
      (integerDyadicSquares (2^(binaryLSBValue ps))
        (binarySignedTapeValue t.1,binarySignedTapeValue t.2) n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [squareLoopTapes,Function.iterate_succ_apply']
    change squareLoopNext ps (squareLoopTapes ps t n) = _
    rw [squareLoopNext,loop_values]
    rfl

private theorem loop_block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 990) (ports : Fin k ↪ Fin 25)
    (target : Fin 990) (pc : Fin s) (i : Fin 26) (b : Bool) (next : Fin 990)
    (hi : squareLoopBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 25 := by
  cases hp : P pc with
  | halt => simp [squareLoopBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [squareLoopBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [squareLoopBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem loop_no_push_fresh : NoPushFresh binarySquareLoopProgram := by
  intro pc i b next hi
  unfold binarySquareLoopProgram at hi
  split at hi
  · exact loop_block_no_push _ _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact loop_block_no_push _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · contradiction
      · split at hi
        · exact loop_block_no_push _ _ _ _ _ _ _ _ _ hi
        · contradiction

private theorem loop_contract : BinarySquareLoopContract := by
  intro nx ny xs ys ps ks
  dsimp only
  have he := loop_exec nx ny xs ys ps ks
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact loop_values ps (nx::xs,ny::ys) (binaryLSBValue ks)
  · rw [he]; rfl
  · rw [he]; rfl
  · intro hn
    rw [he,hn]
    exact ⟨rfl,rfl⟩
  · intro hn
    rw [he]
    exact loop_positive ps (nx::xs,ny::ys) (binaryLSBValue ks) hn
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binarySquareLoopOutput]
  · rw [he]; rfl
  · intro extra
    exact loop_pad _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 990 25 binarySquareLoopProgram loop_no_push_fresh
      (binarySquareLoopInput nx ny xs ys ps ks) rfl k).1
  · intro k hk
    have h := run_stored binarySquareLoopProgram (binarySquareLoopInput nx ny xs ys ps ks) k
    have hi : bitStackStoredBits (binarySquareLoopInput nx ny xs ys ps ks) =
        xs.length+ys.length+ps.length+ks.length+2 := by
      simp [bitStackStoredBits,binarySquareLoopInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- The full binary-count loop contract, including arbitrary padding, literal
zero-round preservation, paid backedges, cleanup and every prefix bound. -/
theorem binary_stack_square_loop_execution : BinarySquareLoopPackage := by
  refine ⟨loop_contract,?_⟩
  intro x y p n
  dsimp only
  have h := loop_contract (decide (x<0)) (decide (y<0))
    x.natAbs.bits y.natAbs.bits p.bits n.bits
  dsimp only at h
  have ht := square_loop_tapes_encode p.bits (x,y) n
  simp only [binary_lsb_value_bits] at h ht
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := loop_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := loop_decode y
  rw [hx,hy] at h
  exact ⟨h.1.trans (congrArg (binarySquareLoopOutput p.bits n.bits) ht),h.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

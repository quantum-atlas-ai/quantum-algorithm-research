import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionPairModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedDivision
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Two signed divisions execute sequentially in one machine. The second
fragment uses the retained divisor and frames the first canonical result.
Both fragment exits pay a pop; only the final state absorbs unused fuel. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def divisionPairCfg (pc : Fin 447) (x y ds a b : List Bool) :
    BitStackConfig 447 18 :=
  ⟨pc, ![x,y,ds,a,b,[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

private theorem division_pair_first_spec :
    FragmentSpec binarySignedDivisionProgram binaryDivisionPairProgram
      (divisionPairPC 0 (by decide)) divisionPairFirstPorts (fun _ => paidJump 223) := by
  intro i; fin_cases i <;> rfl

private theorem division_pair_second_spec :
    FragmentSpec binarySignedDivisionProgram binaryDivisionPairProgram
      (divisionPairPC 223 (by decide)) divisionPairSecondPorts (fun _ => paidJump 446) := by
  intro i; fin_cases i <;> rfl

private theorem division_pair_frame_first (v : Fin 15 → List Bool)
    (f : Fin 17 → List Bool) :
    framedTapes divisionPairFirstPorts v f =
      ![v 0,f 1,v 1,v 3,f 4,v 2,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at divisionPairFirstPorts v f 0
    | exact framed_at divisionPairFirstPorts v f 1
    | exact framed_at divisionPairFirstPorts v f 2
    | exact framed_at divisionPairFirstPorts v f 3
    | exact framed_at divisionPairFirstPorts v f 4
    | exact framed_at divisionPairFirstPorts v f 5
    | exact framed_at divisionPairFirstPorts v f 6
    | exact framed_at divisionPairFirstPorts v f 7
    | exact framed_at divisionPairFirstPorts v f 8
    | exact framed_at divisionPairFirstPorts v f 9
    | exact framed_at divisionPairFirstPorts v f 10
    | exact framed_at divisionPairFirstPorts v f 11
    | exact framed_at divisionPairFirstPorts v f 12
    | exact framed_at divisionPairFirstPorts v f 13
    | exact framed_at divisionPairFirstPorts v f 14
    | (apply framed_off; decide)

private theorem division_pair_frame_second (v : Fin 15 → List Bool)
    (f : Fin 17 → List Bool) :
    framedTapes divisionPairSecondPorts v f =
      ![f 0,v 0,v 1,f 3,v 3,v 2,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at divisionPairSecondPorts v f 0
    | exact framed_at divisionPairSecondPorts v f 1
    | exact framed_at divisionPairSecondPorts v f 2
    | exact framed_at divisionPairSecondPorts v f 3
    | exact framed_at divisionPairSecondPorts v f 4
    | exact framed_at divisionPairSecondPorts v f 5
    | exact framed_at divisionPairSecondPorts v f 6
    | exact framed_at divisionPairSecondPorts v f 7
    | exact framed_at divisionPairSecondPorts v f 8
    | exact framed_at divisionPairSecondPorts v f 9
    | exact framed_at divisionPairSecondPorts v f 10
    | exact framed_at divisionPairSecondPorts v f 11
    | exact framed_at divisionPairSecondPorts v f 12
    | exact framed_at divisionPairSecondPorts v f 13
    | exact framed_at divisionPairSecondPorts v f 14
    | (apply framed_off; decide)

private theorem division_pair_snoc
    (a b c d e f g h i j k l m n o p q r : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q] : Fin 17 → List Bool) r =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r] := by
  funext t; fin_cases t <;> rfl

private theorem division_pair_call
    (pc : Fin 223 ↪ Fin 447) (port : Fin 15 ↪ Fin 17) (target : Fin 447)
    (hs : FragmentSpec binarySignedDivisionProgram binaryDivisionPairProgram
      pc port (fun _ => paidJump target))
    (neg : Bool) (xs ds : List Bool) (hd : 0 < binaryLSBValue ds)
    (frame : Fin 17 → List Bool)
    (hf : framedTapes port (binarySignedDivisionInput neg xs ds).tapes frame = frame) :
    ∃ steps, 0 < steps ∧ steps ≤ binarySignedDivisionBudget xs ds+1 ∧
      bitStackRun binaryDivisionPairProgram steps ⟨pc 0,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port
          (binarySignedDivisionOutput ds
            (binarySignedValue neg xs / (binaryLSBValue ds : ℤ))).tapes frame) []⟩ := by
  have hr := (binary_stack_signed_division_execution.1 neg xs ds hd).1
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump 223 447 15 17
    binarySignedDivisionProgram binaryDivisionPairProgram pc port
    (fun _ => paidJump target) hs (binarySignedDivisionInput neg xs ds)
    frame (binarySignedDivisionBudget xs ds) target (by rw [hr]; rfl) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem division_pair_first (nx ny : Bool) (xs ys ds : List Bool)
    (hd : 0 < binaryLSBValue ds) :
    ∃ steps, 0 < steps ∧ steps ≤ binarySignedDivisionBudget xs ds+1 ∧
      bitStackRun binaryDivisionPairProgram steps (binaryDivisionPairInput nx ny xs ys ds) =
        divisionPairCfg 223 [] (ny::ys) ds
          (decide (binarySignedValue nx xs / (binaryLSBValue ds : ℤ) < 0)::
            (binarySignedValue nx xs / (binaryLSBValue ds : ℤ)).natAbs.bits) [] := by
  let f : Fin 17 → List Bool :=
    ![nx::xs,ny::ys,ds,[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := division_pair_call (divisionPairPC 0 (by decide))
    divisionPairFirstPorts 223 division_pair_first_spec nx xs ds hd f
    (by rw [division_pair_frame_first]; rfl)
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [division_pair_frame_first,f,binarySignedDivisionInput,binarySignedDivisionOutput,
    divisionPairPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.zero_add,Matrix.cons_val,
    division_pair_snoc,divisionPairCfg,binaryDivisionPairInput] using he

/-- The actual first output and the same divisor are retained in the second frame. -/
private theorem division_pair_second (ny : Bool) (ys ds : List Bool)
    (hd : 0 < binaryLSBValue ds) (a : ℤ) :
    ∃ steps, 0 < steps ∧ steps ≤ binarySignedDivisionBudget ys ds+1 ∧
      bitStackRun binaryDivisionPairProgram steps
        (divisionPairCfg 223 [] (ny::ys) ds (decide (a<0)::a.natAbs.bits) []) =
        binaryDivisionPairOutput ds a (binarySignedValue ny ys / (binaryLSBValue ds : ℤ)) := by
  let f : Fin 17 → List Bool :=
    ![[],ny::ys,ds,decide (a<0)::a.natAbs.bits,[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := division_pair_call (divisionPairPC 223 (by decide))
    divisionPairSecondPorts 446 division_pair_second_spec ny ys ds hd f
    (by rw [division_pair_frame_second]; rfl)
  refine ⟨steps,hpos,hb,?_⟩
  simpa only [division_pair_frame_second,f,binarySignedDivisionInput,binarySignedDivisionOutput,
    divisionPairPC,Function.Embedding.coeFn_mk,Fin.val_zero,Fin.reduceFinMk,
    Nat.add_zero,Matrix.cons_val,
    division_pair_snoc,divisionPairCfg,binaryDivisionPairOutput] using he

private theorem division_pair_pad (m n : ℕ) (x : BitStackConfig 447 18)
    (ds : List Bool) (a b : ℤ)
    (he : bitStackRun binaryDivisionPairProgram n x = binaryDivisionPairOutput ds a b)
    (hn : n ≤ m) :
    bitStackRun binaryDivisionPairProgram m x = binaryDivisionPairOutput ds a b := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem division_pair_exec (nx ny : Bool) (xs ys ds : List Bool)
    (hd : 0 < binaryLSBValue ds) :
    bitStackRun binaryDivisionPairProgram (binaryDivisionPairBudget xs ys ds)
      (binaryDivisionPairInput nx ny xs ys ds) =
      binaryDivisionPairOutput ds
        (binarySignedValue nx xs / (binaryLSBValue ds : ℤ))
        (binarySignedValue ny ys / (binaryLSBValue ds : ℤ)) := by
  obtain ⟨a,_,ha,hea⟩ := division_pair_first nx ny xs ys ds hd
  obtain ⟨b,_,hb,heb⟩ := division_pair_second ny ys ds hd
    (binarySignedValue nx xs / (binaryLSBValue ds : ℤ))
  have he : bitStackRun binaryDivisionPairProgram (b+a)
      (binaryDivisionPairInput nx ny xs ys ds) =
      binaryDivisionPairOutput ds
        (binarySignedValue nx xs / (binaryLSBValue ds : ℤ))
        (binarySignedValue ny ys / (binaryLSBValue ds : ℤ)) := by
    rw [run_add,hea,heb]
  exact division_pair_pad _ _ _ _ _ _ he (by unfold binaryDivisionPairBudget; omega)

private theorem division_pair_block_no_push (offset : ℕ) (h : offset+223 ≤ 447)
    (ports : Fin 15 ↪ Fin 17) (target : Fin 447) (pc : Fin 223)
    (i : Fin 18) (b : Bool) (next : Fin 447)
    (hi : divisionPairBlock offset h ports target pc = .push i b next) :
    i ≠ Fin.last 17 := by
  unfold divisionPairBlock at hi
  cases hp : binarySignedDivisionProgram pc with
  | halt => simp [hp,paidJump] at hi
  | pop j empty zero one => simp [hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem division_pair_no_push_fresh : NoPushFresh binaryDivisionPairProgram := by
  intro pc i b next hi
  unfold binaryDivisionPairProgram at hi
  split at hi
  · exact division_pair_block_no_push _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact division_pair_block_no_push _ _ _ _ _ _ _ _ hi
    · cases hi

private theorem division_pair_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem division_pair_contract : BinaryDivisionPairContract := by
  intro nx ny xs ys ds hd
  dsimp only
  have he := division_pair_exec nx ny xs ys ds hd
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; simp [binaryDivisionPairOutput,division_pair_decode]
  · rw [he]; simp [binaryDivisionPairOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; simp [binaryDivisionPairOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · intro i h2 h3 h4
    rw [he]
    fin_cases i <;> simp_all [binaryDivisionPairOutput]
  · rw [he]; rfl
  · intro extra
    exact division_pair_pad _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 447 17 binaryDivisionPairProgram division_pair_no_push_fresh
      (binaryDivisionPairInput nx ny xs ys ds) rfl k).1
  · intro k hk
    have h := (fresh_and_space 447 17 binaryDivisionPairProgram division_pair_no_push_fresh
      (binaryDivisionPairInput nx ny xs ys ds) rfl k).2
    have hi : bitStackStoredBits (binaryDivisionPairInput nx ny xs ys ds) =
        xs.length+ys.length+ds.length+2 := by
      simp [bitStackStoredBits,binaryDivisionPairInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G76: one shared-divisor program consumes both signed numerators, returns
both canonical Euclidean quotients, restores the supplied positive divisor,
cleans all work tapes, and satisfies halt, prefix and all-integer clauses. -/
theorem binary_stack_division_pair_execution : BinaryDivisionPairPackage := by
  refine ⟨division_pair_contract,?_⟩
  intro x y ds hd
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := division_pair_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := division_pair_decode y
  have h := division_pair_contract (decide (x<0)) (decide (y<0))
    x.natAbs.bits y.natAbs.bits ds hd
  dsimp only at h
  rw [hx,hy] at h
  exact ⟨h.1,h.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

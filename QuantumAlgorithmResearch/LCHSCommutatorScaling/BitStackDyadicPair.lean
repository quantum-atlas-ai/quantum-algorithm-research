import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPairModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPreserve
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Two actual preserved divisions in one shared-clock machine. Each embedded
call pays its outer exit pop; only the final state 90 absorbs unused fuel. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def pairCfg (pc : Fin 91) (x y clock a b : List Bool) :
    BitStackConfig 91 11 := ⟨pc, ![x,y,clock,a,b,[],[],[],[],[],[]]⟩

private theorem pair_first_spec :
    FragmentSpec binaryPreservedDyadicProgram binaryDyadicPairProgram
      (dyadicPairPC 0 (by decide)) dyadicPairFirstPorts (fun _ => paidJump 45) := by
  intro i; fin_cases i <;> rfl

private theorem pair_second_spec :
    FragmentSpec binaryPreservedDyadicProgram binaryDyadicPairProgram
      (dyadicPairPC 45 (by decide)) dyadicPairSecondPorts (fun _ => paidJump 90) := by
  intro i; fin_cases i <;> rfl

private theorem pair_frame_first (v : Fin 8 → List Bool) (f : Fin 10 → List Bool) :
    framedTapes dyadicPairFirstPorts v f =
      ![v 0,f 1,v 1,v 2,f 4,v 3,v 4,v 5,v 6,v 7] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at dyadicPairFirstPorts v f 0
    | exact framed_at dyadicPairFirstPorts v f 1
    | exact framed_at dyadicPairFirstPorts v f 2
    | exact framed_at dyadicPairFirstPorts v f 3
    | exact framed_at dyadicPairFirstPorts v f 4
    | exact framed_at dyadicPairFirstPorts v f 5
    | exact framed_at dyadicPairFirstPorts v f 6
    | exact framed_at dyadicPairFirstPorts v f 7
    | (apply framed_off; decide)

private theorem pair_frame_second (v : Fin 8 → List Bool) (f : Fin 10 → List Bool) :
    framedTapes dyadicPairSecondPorts v f =
      ![f 0,v 0,v 1,f 3,v 2,v 3,v 4,v 5,v 6,v 7] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at dyadicPairSecondPorts v f 0
    | exact framed_at dyadicPairSecondPorts v f 1
    | exact framed_at dyadicPairSecondPorts v f 2
    | exact framed_at dyadicPairSecondPorts v f 3
    | exact framed_at dyadicPairSecondPorts v f 4
    | exact framed_at dyadicPairSecondPorts v f 5
    | exact framed_at dyadicPairSecondPorts v f 6
    | exact framed_at dyadicPairSecondPorts v f 7
    | (apply framed_off; decide)

private theorem pair_snoc (a b c d e f g h i j k : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j] : Fin 10 → List Bool) k =
      ![a,b,c,d,e,f,g,h,i,j,k] := by
  funext t; fin_cases t <;> rfl

private theorem pair_call
    (pc : Fin 45 ↪ Fin 91) (port : Fin 8 ↪ Fin 10) (target : Fin 91)
    (hs : FragmentSpec binaryPreservedDyadicProgram binaryDyadicPairProgram
      pc port (fun _ => paidJump target))
    (neg : Bool) (xs clock : List Bool) (frame : Fin 10 → List Bool)
    (hf : framedTapes port (binaryPreservedDyadicInput neg xs clock).tapes frame = frame) :
    ∃ steps, 0 < steps ∧ steps ≤ binaryPreservedDyadicBudget xs clock+1 ∧
      bitStackRun binaryDyadicPairProgram steps ⟨pc 0,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port
          (binaryPreservedDyadicOutput neg xs clock
            (binarySignedValue neg xs / (2 : ℤ)^clock.length)).tapes frame) []⟩ := by
  have hr := (binary_stack_preserved_dyadic_execution.1 neg xs clock).1
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump 45 91 8 10
    binaryPreservedDyadicProgram binaryDyadicPairProgram pc port
    (fun _ => paidJump target) hs (binaryPreservedDyadicInput neg xs clock)
    frame (binaryPreservedDyadicBudget xs clock) target (by rw [hr]; rfl) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem pair_first (nx ny : Bool) (xs ys clock : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ binaryPreservedDyadicBudget xs clock+1 ∧
      bitStackRun binaryDyadicPairProgram steps (binaryDyadicPairInput nx ny xs ys clock) =
        pairCfg 45 (nx::xs) (ny::ys) clock
          (decide (binarySignedValue nx xs / (2 : ℤ)^clock.length < 0)::
            (binarySignedValue nx xs / (2 : ℤ)^clock.length).natAbs.bits) [] := by
  let f : Fin 10 → List Bool := ![nx::xs,ny::ys,clock,[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := pair_call (dyadicPairPC 0 (by decide))
    dyadicPairFirstPorts 45 pair_first_spec nx xs clock f
    (by rw [pair_frame_first]; rfl)
  refine ⟨steps,hpos,hb,?_⟩
  simpa [pair_frame_first,f,binaryPreservedDyadicInput,binaryPreservedDyadicOutput,
    dyadicPairPC,pair_snoc,pairCfg,binaryDyadicPairInput] using he

/-- The second frame retains the original first source and the first result. -/
private theorem pair_second (nx ny : Bool) (xs ys clock : List Bool) (a : ℤ) :
    ∃ steps, 0 < steps ∧ steps ≤ binaryPreservedDyadicBudget ys clock+1 ∧
      bitStackRun binaryDyadicPairProgram steps
        (pairCfg 45 (nx::xs) (ny::ys) clock (decide (a<0)::a.natAbs.bits) []) =
        binaryDyadicPairOutput nx ny xs ys clock a
          (binarySignedValue ny ys / (2 : ℤ)^clock.length) := by
  let f : Fin 10 → List Bool :=
    ![nx::xs,ny::ys,clock,decide (a<0)::a.natAbs.bits,[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := pair_call (dyadicPairPC 45 (by decide))
    dyadicPairSecondPorts 90 pair_second_spec ny ys clock f
    (by rw [pair_frame_second]; rfl)
  refine ⟨steps,hpos,hb,?_⟩
  simpa [pair_frame_second,f,binaryPreservedDyadicInput,binaryPreservedDyadicOutput,
    dyadicPairPC,pair_snoc,pairCfg,binaryDyadicPairOutput] using he

private theorem pair_pad (m n : ℕ) (x : BitStackConfig 91 11)
    (nx ny : Bool) (xs ys clock : List Bool) (a b : ℤ)
    (he : bitStackRun binaryDyadicPairProgram n x =
      binaryDyadicPairOutput nx ny xs ys clock a b) (hn : n ≤ m) :
    bitStackRun binaryDyadicPairProgram m x =
      binaryDyadicPairOutput nx ny xs ys clock a b := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem pair_exec (nx ny : Bool) (xs ys clock : List Bool) :
    bitStackRun binaryDyadicPairProgram (binaryDyadicPairBudget xs ys clock)
      (binaryDyadicPairInput nx ny xs ys clock) =
      binaryDyadicPairOutput nx ny xs ys clock
        (binarySignedValue nx xs / (2 : ℤ)^clock.length)
        (binarySignedValue ny ys / (2 : ℤ)^clock.length) := by
  obtain ⟨a,_,ha,hea⟩ := pair_first nx ny xs ys clock
  obtain ⟨b,_,hb,heb⟩ := pair_second nx ny xs ys clock
    (binarySignedValue nx xs / (2 : ℤ)^clock.length)
  have he : bitStackRun binaryDyadicPairProgram (b+a)
      (binaryDyadicPairInput nx ny xs ys clock) =
      binaryDyadicPairOutput nx ny xs ys clock
        (binarySignedValue nx xs / (2 : ℤ)^clock.length)
        (binarySignedValue ny ys / (2 : ℤ)^clock.length) := by
    rw [run_add,hea,heb]
  apply pair_pad _ _ _ _ _ _ _ _ _ _ he
  simp only [binaryPreservedDyadicBudget,binaryDyadicPairBudget] at *
  omega

private theorem pair_block_no_push (offset : ℕ) (h : offset+45 ≤ 91)
    (ports : Fin 8 ↪ Fin 10) (target : Fin 91) (pc : Fin 45)
    (i : Fin 11) (b : Bool) (next : Fin 91)
    (hi : dyadicPairBlock offset h ports target pc = .push i b next) :
    i ≠ Fin.last 10 := by
  unfold dyadicPairBlock at hi
  cases hp : binaryPreservedDyadicProgram pc with
  | halt => simp [hp,paidJump] at hi
  | pop j empty zero one => simp [hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem pair_no_push_fresh : NoPushFresh binaryDyadicPairProgram := by
  intro pc i b next hi
  unfold binaryDyadicPairProgram at hi
  split at hi
  · exact pair_block_no_push _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact pair_block_no_push _ _ _ _ _ _ _ _ hi
    · cases hi

private theorem pair_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem pair_contract : BinaryDyadicPairContract := by
  intro nx ny xs ys clock
  dsimp only
  have he := pair_exec nx ny xs ys clock
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; simp [binaryDyadicPairOutput,pair_decode]
  · rw [he]; simp [binaryDyadicPairOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; simp [binaryDyadicPairOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binaryDyadicPairOutput]
  · rw [he]; rfl
  · intro extra
    exact pair_pad _ _ _ _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 91 10 binaryDyadicPairProgram pair_no_push_fresh
      (binaryDyadicPairInput nx ny xs ys clock) rfl k).1
  · intro k hk
    have h := (fresh_and_space 91 10 binaryDyadicPairProgram pair_no_push_fresh
      (binaryDyadicPairInput nx ny xs ys clock) rfl k).2
    have hi : bitStackStoredBits (binaryDyadicPairInput nx ny xs ys clock) =
        xs.length+ys.length+clock.length+2 := by
      simp [bitStackStoredBits,binaryDyadicPairInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G66: one actual sequential program retains both sources and its original
clock, returns both canonical quotients, cleans all scratch, and satisfies
the prefix invariants and all-integer consumer without additional promises. -/
theorem binary_stack_shared_clock_dyadic_execution : BinaryDyadicPairPackage := by
  refine ⟨pair_contract,?_⟩
  intro x y clock
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := pair_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := pair_decode y
  have h := pair_contract (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits clock
  dsimp only at h
  rw [hx,hy] at h
  exact ⟨h.1,h.2.2.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

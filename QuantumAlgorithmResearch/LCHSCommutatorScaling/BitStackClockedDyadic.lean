import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockedDyadicModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClock
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPair
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Three physical calls in one machine: copy precision, generate its clock,
then divide both preserved sources using that generated tape. Every fragment
exit pays one connector pop; only final state 108 absorbs unused fuel. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def clockedCfg (pc : Fin 109) (x y ps clock copy : List Bool) :
    BitStackConfig 109 13 :=
  ⟨pc, ![x,y,ps,clock,[],[],copy,[],[],[],[],[],[]]⟩

private theorem clocked_copy_spec :
    FragmentSpec binaryCopyProgram binaryClockedDyadicProgram
      (clockedDyadicPC 0 (by decide)) clockedCopyPorts (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl

private theorem clocked_generate_spec :
    FragmentSpec binaryClockProgram binaryClockedDyadicProgram
      (clockedDyadicPC 9 (by decide)) clockedGeneratePorts (fun _ => paidJump 17) := by
  intro i; fin_cases i <;> rfl

private theorem clocked_pair_spec :
    FragmentSpec binaryDyadicPairProgram binaryClockedDyadicProgram
      (clockedDyadicPC 17 (by decide)) clockedPairPorts (fun _ => paidJump 108) := by
  intro i; fin_cases i <;> rfl

private theorem clocked_frame_copy (v : Fin 3 → List Bool) (f : Fin 12 → List Bool) :
    framedTapes clockedCopyPorts v f =
      ![f 0,f 1,v 0,f 3,f 4,f 5,v 1,v 2,f 8,f 9,f 10,f 11] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at clockedCopyPorts v f 0
    | exact framed_at clockedCopyPorts v f 1
    | exact framed_at clockedCopyPorts v f 2
    | (apply framed_off; decide)

private theorem clocked_frame_generate (v : Fin 3 → List Bool) (f : Fin 12 → List Bool) :
    framedTapes clockedGeneratePorts v f =
      ![f 0,f 1,f 2,v 1,f 4,f 5,v 0,v 2,f 8,f 9,f 10,f 11] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at clockedGeneratePorts v f 0
    | exact framed_at clockedGeneratePorts v f 1
    | exact framed_at clockedGeneratePorts v f 2
    | (apply framed_off; decide)

private theorem clocked_frame_pair (v : Fin 11 → List Bool) (f : Fin 12 → List Bool) :
    framedTapes clockedPairPorts v f =
      ![v 0,v 1,f 2,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at clockedPairPorts v f 0
    | exact framed_at clockedPairPorts v f 1
    | exact framed_at clockedPairPorts v f 2
    | exact framed_at clockedPairPorts v f 3
    | exact framed_at clockedPairPorts v f 4
    | exact framed_at clockedPairPorts v f 5
    | exact framed_at clockedPairPorts v f 6
    | exact framed_at clockedPairPorts v f 7
    | exact framed_at clockedPairPorts v f 8
    | exact framed_at clockedPairPorts v f 9
    | exact framed_at clockedPairPorts v f 10
    | (apply framed_off; decide)

private theorem clocked_snoc (a b c d e f g h i j k l m : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l] : Fin 12 → List Bool) m =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m] := by
  funext t; fin_cases t <;> rfl

private theorem clocked_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 109)
    (port : Fin k ↪ Fin 12) (target : Fin 109)
    (hs : FragmentSpec P binaryClockedDyadicProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 12 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryClockedDyadicProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 109 k 12 P
    binaryClockedDyadicProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem clocked_copy (x y ps : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ 5*ps.length+3 ∧
      bitStackRun binaryClockedDyadicProgram steps (clockedCfg 0 x y ps [] []) =
        clockedCfg 9 x y ps [] ps := by
  let f : Fin 12 → List Bool := ![x,y,ps,[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := clocked_call binaryCopyProgram
    (clockedDyadicPC 0 (by decide)) clockedCopyPorts 9 clocked_copy_spec
    (binaryCopyInput ps) (binaryCopyOutput ps) f (5*ps.length+2)
    (by rw [clocked_frame_copy]; rfl) (binary_stack_copy_execution ps).1 rfl
  refine ⟨steps,hpos,by omega,?_⟩
  convert he using 1 <;>
    simp [clocked_frame_copy, f, binaryCopyInput, binaryCopyOutput,
      clockedDyadicPC, clocked_snoc, clockedCfg]

private theorem clocked_generate (x y ps : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ binaryClockBudget ps+1 ∧
      bitStackRun binaryClockedDyadicProgram steps (clockedCfg 9 x y ps [] ps) =
        clockedCfg 17 x y ps (List.replicate (binaryLSBValue ps) true) [] := by
  let f : Fin 12 → List Bool := ![x,y,ps,[],[],[],ps,[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := clocked_call binaryClockProgram
    (clockedDyadicPC 9 (by decide)) clockedGeneratePorts 17 clocked_generate_spec
    (binaryClockInput ps) (binaryClockOutput (binaryLSBValue ps)) f
    (binaryClockBudget ps) (by rw [clocked_frame_generate]; rfl)
    (binary_stack_clock_generation_execution.1 ps).1 rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;>
    simp [clocked_frame_generate, f, binaryClockInput, binaryClockOutput,
      clockedDyadicPC, clocked_snoc, clockedCfg]

private theorem clocked_pair (nx ny : Bool) (xs ys ps : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤
        13*(xs.length+ys.length+2*binaryLSBValue ps)+75 ∧
      bitStackRun binaryClockedDyadicProgram steps
        (clockedCfg 17 (nx::xs) (ny::ys) ps (List.replicate (binaryLSBValue ps) true) []) =
        binaryClockedDyadicOutput nx ny xs ys ps
          (binarySignedValue nx xs / (2 : ℤ)^(binaryLSBValue ps))
          (binarySignedValue ny ys / (2 : ℤ)^(binaryLSBValue ps)) := by
  let clock := List.replicate (binaryLSBValue ps) true
  let f : Fin 12 → List Bool := ![nx::xs,ny::ys,ps,clock,[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := clocked_call binaryDyadicPairProgram
    (clockedDyadicPC 17 (by decide)) clockedPairPorts 108 clocked_pair_spec
    (binaryDyadicPairInput nx ny xs ys clock)
    (binaryDyadicPairOutput nx ny xs ys clock
      (binarySignedValue nx xs / (2 : ℤ)^clock.length)
      (binarySignedValue ny ys / (2 : ℤ)^clock.length)) f
    (binaryDyadicPairBudget xs ys clock) (by rw [clocked_frame_pair]; rfl)
    (binary_stack_shared_clock_dyadic_execution.1 nx ny xs ys clock).1 rfl
  refine ⟨steps,hpos,by simpa [binaryDyadicPairBudget,clock] using hb,?_⟩
  convert he using 1 <;>
    simp [clocked_frame_pair, f, binaryDyadicPairInput, binaryDyadicPairOutput,
      clockedDyadicPC, clocked_snoc, clockedCfg, binaryClockedDyadicOutput, clock,
      List.length_replicate]

private theorem clocked_pad (m n : ℕ) (x : BitStackConfig 109 13)
    (nx ny : Bool) (xs ys ps : List Bool) (a b : ℤ)
    (he : bitStackRun binaryClockedDyadicProgram n x =
      binaryClockedDyadicOutput nx ny xs ys ps a b) (hn : n ≤ m) :
    bitStackRun binaryClockedDyadicProgram m x =
      binaryClockedDyadicOutput nx ny xs ys ps a b := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem clocked_exec (nx ny : Bool) (xs ys ps : List Bool) :
    bitStackRun binaryClockedDyadicProgram (binaryClockedDyadicBudget xs ys ps)
      (binaryClockedDyadicInput nx ny xs ys ps) =
      binaryClockedDyadicOutput nx ny xs ys ps
        (binarySignedValue nx xs / (2 : ℤ)^(binaryLSBValue ps))
        (binarySignedValue ny ys / (2 : ℤ)^(binaryLSBValue ps)) := by
  obtain ⟨a,_,ha,hea⟩ := clocked_copy (nx::xs) (ny::ys) ps
  obtain ⟨b,_,hb,heb⟩ := clocked_generate (nx::xs) (ny::ys) ps
  obtain ⟨c,_,hc,hec⟩ := clocked_pair nx ny xs ys ps
  have he : bitStackRun binaryClockedDyadicProgram (c+(b+a))
      (binaryClockedDyadicInput nx ny xs ys ps) =
      binaryClockedDyadicOutput nx ny xs ys ps
        (binarySignedValue nx xs / (2 : ℤ)^(binaryLSBValue ps))
        (binarySignedValue ny ys / (2 : ℤ)^(binaryLSBValue ps)) := by
    change bitStackRun binaryClockedDyadicProgram (c+(b+a))
      (clockedCfg 0 (nx::xs) (ny::ys) ps [] []) = _
    rw [run_add binaryClockedDyadicProgram c,run_add binaryClockedDyadicProgram b,
      hea,heb,hec]
  apply clocked_pad _ _ _ _ _ _ _ _ _ _ he
  unfold binaryClockedDyadicBudget
  omega

private theorem clocked_block_no_push {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ) (h : offset+s ≤ 109)
    (ports : Fin k ↪ Fin 12) (target : Fin 109) (pc : Fin s)
    (i : Fin 13) (b : Bool) (next : Fin 109)
    (hi : clockedDyadicBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 12 := by
  unfold clockedDyadicBlock at hi
  cases hp : P pc with
  | halt => simp [hp,paidJump] at hi
  | pop j empty zero one => simp [hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem clocked_no_push_fresh : NoPushFresh binaryClockedDyadicProgram := by
  intro pc i b next hi
  unfold binaryClockedDyadicProgram at hi
  split at hi
  · exact clocked_block_no_push _ _ _ _ _ _ _ _ _ hi
  · split at hi
    · exact clocked_block_no_push _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · exact clocked_block_no_push _ _ _ _ _ _ _ _ _ hi
      · cases hi

private theorem clocked_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem clocked_contract : BinaryClockedDyadicContract := by
  intro nx ny xs ys ps
  dsimp only
  have he := clocked_exec nx ny xs ys ps
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; simp [binaryClockedDyadicOutput]
  · rw [he]; exact congrArg₂ Prod.mk (clocked_decode _) (clocked_decode _)
  · rw [he]; simp [binaryClockedDyadicOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; simp [binaryClockedDyadicOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binaryClockedDyadicOutput]
  · rw [he]; rfl
  · intro extra
    exact clocked_pad _ _ _ _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 109 12 binaryClockedDyadicProgram clocked_no_push_fresh
      (binaryClockedDyadicInput nx ny xs ys ps) rfl k).1
  · intro k hk
    have h := (fresh_and_space 109 12 binaryClockedDyadicProgram clocked_no_push_fresh
      (binaryClockedDyadicInput nx ny xs ys ps) rfl k).2
    have hi : bitStackStoredBits (binaryClockedDyadicInput nx ny xs ys ps) =
        xs.length+ys.length+ps.length+2 := by
      simp [bitStackStoredBits,binaryClockedDyadicInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G68: the actual 109-state machine preserves the three arbitrary inputs,
physically generates its precision clock, and returns both canonical signed
quotients, with cleanup, prefix invariants, paid runtime and all-int/nat use. -/
theorem binary_stack_clocked_dyadic_execution : BinaryClockedDyadicPackage := by
  refine ⟨clocked_contract,?_⟩
  intro x y p
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := clocked_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := clocked_decode y
  have h := clocked_contract (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits p.bits
  dsimp only at h
  rw [hx,hy,binary_lsb_value_bits] at h
  exact ⟨h.1,h.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

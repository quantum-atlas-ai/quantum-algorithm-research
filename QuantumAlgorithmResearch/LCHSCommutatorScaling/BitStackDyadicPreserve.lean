import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPreserveModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Actual preservation of both supplied tapes by two physical COPY calls.
Each call reaches its first real exit and pays one connector pop. Only the
final state 44 absorbs slack; input padding, sign and clock order are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def preserveCfg (pc : Fin 45) (input clock out copyInput copyClock : List Bool) :
    BitStackConfig 45 8 := ⟨pc, ![input,clock,out,copyInput,copyClock,[],[],[]]⟩

private theorem preserve_copy_input_spec :
    FragmentSpec binaryCopyProgram binaryPreservedDyadicProgram
      (dyadicPreservePC 0 (by decide)) dyadicPreserveCopyInputPorts
      (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl

private theorem preserve_copy_clock_spec :
    FragmentSpec binaryCopyProgram binaryPreservedDyadicProgram
      (dyadicPreservePC 9 (by decide)) dyadicPreserveCopyClockPorts
      (fun _ => paidJump 18) := by
  intro i; fin_cases i <;> rfl

private theorem preserve_floor_spec :
    FragmentSpec binarySignedDyadicProgram binaryPreservedDyadicProgram
      (dyadicPreservePC 18 (by decide)) dyadicPreserveFloorPorts
      (fun _ => paidJump 44) := by
  intro i; fin_cases i <;> rfl

private theorem preserve_frame_input (v : Fin 3 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes dyadicPreserveCopyInputPorts v f =
      ![v 0,f 1,f 2,v 1,f 4,v 2,f 6] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at dyadicPreserveCopyInputPorts v f 0
    | exact framed_at dyadicPreserveCopyInputPorts v f 1
    | exact framed_at dyadicPreserveCopyInputPorts v f 2
    | (apply framed_off; decide)

private theorem preserve_frame_clock (v : Fin 3 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes dyadicPreserveCopyClockPorts v f =
      ![f 0,v 0,f 2,f 3,v 1,v 2,f 6] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at dyadicPreserveCopyClockPorts v f 0
    | exact framed_at dyadicPreserveCopyClockPorts v f 1
    | exact framed_at dyadicPreserveCopyClockPorts v f 2
    | (apply framed_off; decide)

private theorem preserve_frame_floor (v : Fin 5 → List Bool) (f : Fin 7 → List Bool) :
    framedTapes dyadicPreserveFloorPorts v f =
      ![f 0,f 1,v 3,v 0,v 1,v 2,v 4] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at dyadicPreserveFloorPorts v f 0
    | exact framed_at dyadicPreserveFloorPorts v f 1
    | exact framed_at dyadicPreserveFloorPorts v f 2
    | exact framed_at dyadicPreserveFloorPorts v f 3
    | exact framed_at dyadicPreserveFloorPorts v f 4
    | (apply framed_off; decide)

private theorem preserve_snoc (a b c d e f g h : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g] : Fin 7 → List Bool) h = ![a,b,c,d,e,f,g,h] := by
  funext i; fin_cases i <;> rfl

/-- G60 supplies the real first exit and exactly one paid continuation pop. -/
private theorem preserve_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 45)
    (port : Fin k ↪ Fin 7) (target : Fin 45)
    (hs : FragmentSpec P binaryPreservedDyadicProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 7 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryPreservedDyadicProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 45 k 7 P
    binaryPreservedDyadicProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem preserve_copy_input (input clock : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ 5*input.length+3 ∧
      bitStackRun binaryPreservedDyadicProgram steps (preserveCfg 0 input clock [] [] []) =
        preserveCfg 9 input clock [] input [] := by
  let f : Fin 7 → List Bool := ![input,clock,[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := preserve_call binaryCopyProgram
    (dyadicPreservePC 0 (by decide)) dyadicPreserveCopyInputPorts 9
    preserve_copy_input_spec (binaryCopyInput input) (binaryCopyOutput input) f
    (5*input.length+2) (by rw [preserve_frame_input]; rfl)
    (binary_stack_copy_execution input).1 rfl
  refine ⟨steps,hpos,by omega,?_⟩
  simpa [preserve_frame_input,f,binaryCopyInput,binaryCopyOutput,
    dyadicPreservePC,preserve_snoc,preserveCfg] using he

private theorem preserve_copy_clock (input clock : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ 5*clock.length+3 ∧
      bitStackRun binaryPreservedDyadicProgram steps (preserveCfg 9 input clock [] input []) =
        preserveCfg 18 input clock [] input clock := by
  let f : Fin 7 → List Bool := ![input,clock,[],input,[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := preserve_call binaryCopyProgram
    (dyadicPreservePC 9 (by decide)) dyadicPreserveCopyClockPorts 18
    preserve_copy_clock_spec (binaryCopyInput clock) (binaryCopyOutput clock) f
    (5*clock.length+2) (by rw [preserve_frame_clock]; rfl)
    (binary_stack_copy_execution clock).1 rfl
  refine ⟨steps,hpos,by omega,?_⟩
  simpa [preserve_frame_clock,f,binaryCopyInput,binaryCopyOutput,
    dyadicPreservePC,preserve_snoc,preserveCfg] using he

private theorem preserve_floor (neg : Bool) (xs clock : List Bool) :
    ∃ steps, 0 < steps ∧ steps ≤ 8*(xs.length+clock.length+1)+17 ∧
      bitStackRun binaryPreservedDyadicProgram steps
        (preserveCfg 18 (neg::xs) clock [] (neg::xs) clock) =
        binaryPreservedDyadicOutput neg xs clock
          (binarySignedValue neg xs / (2 : ℤ)^clock.length) := by
  let f : Fin 7 → List Bool := ![neg::xs,clock,[],neg::xs,clock,[],[]]
  have hr := (binary_stack_signed_dyadic_execution.1 neg xs clock).1
  obtain ⟨steps,hpos,hb,he⟩ := preserve_call binarySignedDyadicProgram
    (dyadicPreservePC 18 (by decide)) dyadicPreserveFloorPorts 44
    preserve_floor_spec (binarySignedDyadicInput neg xs clock)
    (binarySignedDyadicOutput (binarySignedValue neg xs / (2 : ℤ)^clock.length)) f
    (binarySignedDyadicBudget xs clock) (by rw [preserve_frame_floor]; rfl) hr rfl
  refine ⟨steps,hpos,by simpa [binarySignedDyadicBudget] using hb,?_⟩
  simpa [preserve_frame_floor,f,binarySignedDyadicInput,binarySignedDyadicOutput,
    dyadicPreservePC,preserve_snoc,preserveCfg,binaryPreservedDyadicOutput] using he

private theorem preserve_pad (m n : ℕ) (x : BitStackConfig 45 8)
    (neg : Bool) (xs clock : List Bool) (z : ℤ)
    (he : bitStackRun binaryPreservedDyadicProgram n x =
      binaryPreservedDyadicOutput neg xs clock z) (hn : n ≤ m) :
    bitStackRun binaryPreservedDyadicProgram m x = binaryPreservedDyadicOutput neg xs clock z := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem preserve_exec (neg : Bool) (xs clock : List Bool) :
    bitStackRun binaryPreservedDyadicProgram (binaryPreservedDyadicBudget xs clock)
      (binaryPreservedDyadicInput neg xs clock) =
      binaryPreservedDyadicOutput neg xs clock
        (binarySignedValue neg xs / (2 : ℤ)^clock.length) := by
  obtain ⟨a,_,ha,hea⟩ := preserve_copy_input (neg::xs) clock
  obtain ⟨b,_,hb,heb⟩ := preserve_copy_clock (neg::xs) clock
  obtain ⟨c,_,hc,hec⟩ := preserve_floor neg xs clock
  have he : bitStackRun binaryPreservedDyadicProgram (c+(b+a))
      (binaryPreservedDyadicInput neg xs clock) =
      binaryPreservedDyadicOutput neg xs clock
        (binarySignedValue neg xs / (2 : ℤ)^clock.length) := by
    change bitStackRun binaryPreservedDyadicProgram (c+(b+a))
      (preserveCfg 0 (neg::xs) clock [] [] []) = _
    rw [run_add binaryPreservedDyadicProgram c,run_add binaryPreservedDyadicProgram b,
      hea,heb,hec]
  apply preserve_pad _ _ _ _ _ _ _ he
  simp only [List.length_cons,binaryPreservedDyadicBudget] at *
  omega

private theorem preserve_no_push_fresh : NoPushFresh binaryPreservedDyadicProgram := by
  have ht : ∀ pc : Fin 45,
      match binaryPreservedDyadicProgram pc with
      | .push i _ _ => i ≠ 7
      | _ => True := by
    intro pc
    fin_cases pc <;> simp [binaryPreservedDyadicProgram,dyadicPreserveBlock,
      mapInstruction,binaryCopyProgram,binarySignedDyadicProgram,
      dyadicPreserveCopyInputPorts,dyadicPreserveCopyClockPorts,
      dyadicPreserveFloorPorts,reservedPorts,paidJump]
  intro pc i b next hi
  have h := ht pc
  rw [hi] at h
  exact h

private theorem preserve_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem preserve_contract : BinaryPreservedDyadicContract := by
  intro neg xs clock
  dsimp only
  have he := preserve_exec neg xs clock
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; exact preserve_decode _
  · rw [he]; simp [binaryPreservedDyadicOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; rfl
  · intro i hi0 hi1 hi2
    rw [he]
    fin_cases i <;> simp_all [binaryPreservedDyadicOutput]
  · rw [he]; rfl
  · intro extra
    exact preserve_pad _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 45 7 binaryPreservedDyadicProgram preserve_no_push_fresh
      (binaryPreservedDyadicInput neg xs clock) rfl k).1
  · intro k hk
    have h := (fresh_and_space 45 7 binaryPreservedDyadicProgram preserve_no_push_fresh
      (binaryPreservedDyadicInput neg xs clock) rfl k).2
    have hi : bitStackStoredBits (binaryPreservedDyadicInput neg xs clock) =
        xs.length+clock.length+1 := by
      simp [bitStackStoredBits,binaryPreservedDyadicInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G65: two paid physical copies and signed dyadic floor, exact original tapes,
canonical output, clean work, fresh connector at every prefix, storage bounds,
final halt extension, and the all-integer consumer. -/
theorem binary_stack_preserved_dyadic_execution : BinaryPreservedDyadicPackage := by
  refine ⟨preserve_contract,?_⟩
  intro x clock
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := preserve_decode x
  have h := preserve_contract (decide (x<0)) x.natAbs.bits clock
  dsimp only at h
  rw [hx] at h
  exact ⟨h.1,h.2.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

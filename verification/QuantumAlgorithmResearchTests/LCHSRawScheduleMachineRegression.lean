import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Independent complete G105 contract and actual original-input consumers.
Small literal machines check nonzero boot entry, all pop outcomes, real stopping,
exact sweep clocks and stack direction. Both complete22-field fixtures use one
actual raw machine, without evaluating its enormous source-step allowance. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.LCHSRawScheduleMachine
open Turing
open QuantumAlgorithmResearch.LCHSCommutatorScaling


def G105 : Prop :=
  ((∀ (states stackCount : ℕ) (P : Fin states → BitStackInstruction states stackCount)
      (entry : Fin states),
      (∀ label, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (BitStackTM2.program P entry label) ≤ 1) ∧
      (∀ (x : BitStackConfig states stackCount) (v : BitStackTM2.Local), P x.pc ≠ .halt →
        ∃ w : BitStackTM2.Local,
          TM2.step (BitStackTM2.program P entry) (BitStackTM2.real x v) =
            some (BitStackTM2.real (bitStackStep P x) w)) ∧
      (∀ (x : BitStackConfig states stackCount) (v : BitStackTM2.Local), P x.pc = .halt →
        TM2.step (BitStackTM2.program P entry) (BitStackTM2.real x v) =
          some (BitStackTM2.stopped x v)) ∧
      (∀ (x : BitStackConfig states stackCount) (v : BitStackTM2.Local),
        TM2.step (BitStackTM2.program P entry) (BitStackTM2.stopped x v) = none) ∧
      (∀ tapes : Fin stackCount → List Bool,
        TM2.step (BitStackTM2.program P entry)
          (BitStackTM2.boot (⟨entry,tapes⟩ : BitStackConfig states stackCount)) =
            some (BitStackTM2.real (⟨entry,tapes⟩ : BitStackConfig states stackCount) none))) ∧
    (∀ (states stackCount : ℕ) (P : Fin states → BitStackInstruction states stackCount)
      (entry : Fin states) (tapes : Fin stackCount → List Bool) (fuel height : ℕ),
      let x : BitStackConfig states stackCount := ⟨entry,tapes⟩
      let M := BitStackTM2.program P entry
      P (bitStackRun P fuel x).pc = .halt →
      (∀ i ≤ fuel, bitStackStoredBits (bitStackRun P i x) ≤ height) →
      ∃ (j : ℕ) (v : BitStackTM2.Local),
        j ≤ fuel ∧ bitStackRun P j x = bitStackRun P fuel x ∧
        (∀ i < j, P (bitStackRun P i x).pc ≠ .halt) ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (j+2) (BitStackTM2.boot x) =
          some (BitStackTM2.stopped (bitStackRun P fuel x) v) ∧
        TM2.step M (BitStackTM2.stopped (bitStackRun P fuel x) v) = none ∧
        (∀ i < j+2, ∃ c : BitStackTM2.Config states stackCount,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M i (BitStackTM2.boot x) = some c ∧ c.l ≠ none) ∧
        (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (j+3+extra) (BitStackTM2.boot x) = none) ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M (j+2) (BitStackTM2.boot x) ≤ (j+2)*(2*height+5) ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M (j+2) (BitStackTM2.boot x) ≤ 2*height+5 ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M (j+2) (BitStackTM2.boot x) ≤ height)) ∧
  (∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    ∃ (steps : ℕ) (v : RawScheduleMachine.Local),
      0 < steps ∧ steps ≤ C*W^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun RawScheduleMachine.rawScheduleTM2 steps
        (RawScheduleMachine.initial A Ω T E Z) = some (RawScheduleMachine.final r v) ∧
      TM2.step RawScheduleMachine.rawScheduleTM2 (RawScheduleMachine.final r v) = none ∧
      (∀ j < steps, ∃ c : RawScheduleMachine.StackConfig,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun RawScheduleMachine.rawScheduleTM2 j
          (RawScheduleMachine.initial A Ω T E Z) = some c ∧ c.l ≠ none) ∧
      (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun RawScheduleMachine.rawScheduleTM2 (steps+1+extra)
        (RawScheduleMachine.initial A Ω T E Z) = none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RawScheduleMachine.rawScheduleTM2 steps
        (RawScheduleMachine.initial A Ω T E Z) ≤ C*W^6 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock RawScheduleMachine.rawScheduleTM2 steps
        (RawScheduleMachine.initial A Ω T E Z) ≤ C*W^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight RawScheduleMachine.rawScheduleTM2 steps
        (RawScheduleMachine.initial A Ω T E Z) ≤ C*W^3) ∧
  (∃ (q : ℕ) (N : TM0.Machine (Option Bool) (Fin (q+1))) (Ctime Cspace : ℕ),
    0 < Ctime ∧ 0 < Cspace ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (rawScheduleInputStream A Ω T E Z) (rawScheduleOutputStream r)
      (Ctime*W^6) (Cspace*W^3))


example : G105 ↔ RawScheduleMachine.RawScheduleMachinePackage := Iff.rfl
example : G105 := RawScheduleMachine.raw_schedule_machine_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine.raw_schedule_machine_execution

-- The deliberately nonzero entry is pop at2; the ordinary Fin default0 is halt.
private def branchProgram : Fin 4 → BitStackInstruction 4 1 :=
  ![.halt, .push 0 false 0, .pop 0 0 1 3, .push 0 true 0]
private def branchMachine := BitStackTM2.program branchProgram 2
private def branchInput (xs : List Bool) : BitStackTM2.Config 4 1 :=
  BitStackTM2.boot (⟨2,![xs]⟩ : BitStackConfig 4 1)
private def branchResult (xs : List Bool) (v : BitStackTM2.Local) :
    BitStackTM2.Config 4 1 :=
  BitStackTM2.stopped (⟨0,![xs]⟩ : BitStackConfig 4 1) v

theorem nonzero_entry_boot :
    TM2.step branchMachine (branchInput [false,true]) =
      some (BitStackTM2.real (⟨2,![[false,true]]⟩ : BitStackConfig 4 1) none) := by
  rfl

theorem pop_branches :
    TM2.step branchMachine
        (BitStackTM2.real (⟨2,![[]]⟩ : BitStackConfig 4 1) (some true)) =
      some (BitStackTM2.real (⟨0,![[]]⟩ : BitStackConfig 4 1) none) ∧
    TM2.step branchMachine
        (BitStackTM2.real (⟨2,![[false,true]]⟩ : BitStackConfig 4 1) none) =
      some (BitStackTM2.real (⟨1,![[true]]⟩ : BitStackConfig 4 1) (some false)) ∧
    TM2.step branchMachine
        (BitStackTM2.real (⟨2,![[true,false]]⟩ : BitStackConfig 4 1) none) =
      some (BitStackTM2.real (⟨3,![[false]]⟩ : BitStackConfig 4 1) (some true)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (some (0 : Fin 4))) (none : BitStackTM2.Local))
    funext i
    fin_cases i
    rfl
  · apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (some (1 : Fin 4))) (some false : BitStackTM2.Local))
    funext i
    fin_cases i
    rfl
  · apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (some (3 : Fin 4))) (some true : BitStackTM2.Local))
    funext i
    fin_cases i
    rfl

/-- Actual push direction and dispatch-plus-sweep cost on a non-palindrome. -/
theorem push_direction_clock :
    let x := BitStackTM2.real (⟨1,![[true,false]]⟩ : BitStackConfig 4 1) none
    TM2.step branchMachine x =
      some (BitStackTM2.real (⟨0,![[false,true,false]]⟩ : BitStackConfig 4 1) none) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock branchMachine 1 x = 8 := by
  refine ⟨?_, by decide⟩
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (some (0 : Fin 4))) (none : BitStackTM2.Local))
  funext i
  fin_cases i
  rfl

/-- Empty branch: boot1 + empty-pop3 + halt1 =5 sweep ticks. -/
theorem empty_pop_run_clock :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun branchMachine 3 (branchInput []) = some (branchResult [] none) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock branchMachine 3 (branchInput []) = 5 ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock branchMachine 3 (branchInput []) = 3 ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight branchMachine 3 (branchInput []) = 0 ∧
    (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun branchMachine (4+extra) (branchInput []) = none) := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · apply congrArg some
    apply congrArg (TM2.Cfg.mk none (none : BitStackTM2.Local))
    funext i
    fin_cases i
    rfl
  · intro extra
    rw [Nat.add_comm]
    rfl

/-- Nonempty branches: boot1 + pop6 + restoring push6 + halt1 =14 ticks. -/
theorem nonempty_pop_run_clock :
    ∀ b : Bool,
      let xs := [b,!b]
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun branchMachine 4 (branchInput xs) =
        some (branchResult xs (some b)) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock branchMachine 4 (branchInput xs) = 14 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock branchMachine 4 (branchInput xs) = 6 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight branchMachine 4 (branchInput xs) = 2 ∧
      (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun branchMachine (5+extra) (branchInput xs) = none) := by
  intro b
  cases b with
  | false =>
    refine ⟨?_, by decide, by decide, by decide, ?_⟩
    · apply congrArg some
      apply congrArg (TM2.Cfg.mk none (some false : BitStackTM2.Local))
      funext i
      fin_cases i
      rfl
    · intro extra
      rw [Nat.add_comm]
      rfl
  | true =>
    refine ⟨?_, by decide, by decide, by decide, ?_⟩
    · apply congrArg some
      apply congrArg (TM2.Cfg.mk none (some true : BitStackTM2.Local))
      funext i
      fin_cases i
      rfl
    · intro extra
      rw [Nat.add_comm]
      rfl

private def haltMachine := BitStackTM2.program branchProgram 0
private def haltInput : BitStackTM2.Config 4 1 :=
  BitStackTM2.boot (⟨0,![[true,false]]⟩ : BitStackConfig 4 1)
private def haltResult : BitStackTM2.Config 4 1 :=
  BitStackTM2.stopped (⟨0,![[true,false]]⟩ : BitStackConfig 4 1) none

/-- Immediate source halt still pays boot and halt; the next iteration is none. -/
theorem immediate_halt_paid_stop :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun haltMachine 2 haltInput = some haltResult ∧
    TM2.step haltMachine haltResult = none ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock haltMachine 2 haltInput = 2 ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock haltMachine 2 haltInput = 1 ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight haltMachine 2 haltInput = 2 ∧
    (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun haltMachine (3+extra) haltInput = none) := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro extra
  rw [Nat.add_comm]
  rfl

private def halfInput : BinaryRationalInput := ⟨1,2⟩
private def oneInput : BinaryRationalInput := ⟨1,1⟩
private def timeInput (negative : Bool) : BinaryRationalInput :=
  if negative then ⟨-1,1⟩ else ⟨0,1⟩

private def expectedPayloads (negative : Bool) : List ℤ :=
  if negative then
    [3,4,3,4,18,6,306,54,444,512,-444,512,443,512,2422,886,9,1,12,14,5,8]
  else
    [3,4,3,4,18,6,144,54,111,128,0,128,110,128,604,220,7,0,10,14,5,8]

private def expectedSources (negative : Bool) : List (List Bool) :=
  [[false,true],[false,true],[false,true],[true],
    if negative then [true,true] else [false],
    [true],[false,true],[true],[false,true],[false,true]]

private def expectedInputStream (negative : Bool) : List Bool :=
  (expectedSources negative).flatMap rawScheduleFrame
private def expectedOutputStream (negative : Bool) : List Bool :=
  ((expectedPayloads negative).map rawScheduleSignedEncoding).flatMap rawScheduleFrame
private def expectedW (negative : Bool) : ℕ := if negative then 27 else 24

theorem original_literal_data (negative : Bool) :
    let r := (computedRawSchedule halfInput oneInput (timeInput negative) oneInput halfInput).value
    r.integers = expectedPayloads negative ∧
    rawScheduleInputStream halfInput oneInput (timeInput negative) oneInput halfInput =
      expectedInputStream negative ∧
    rawScheduleOutputStream r = expectedOutputStream negative ∧
    (rawScheduleInputStream halfInput oneInput (timeInput negative) oneInput halfInput).length =
      (if negative then 44 else 42) ∧
    halfInput.bits+oneInput.bits+(timeInput negative).bits+oneInput.bits+halfInput.bits+
      r.frequencyBits+1 = expectedW negative := by
  cases negative <;> decide

private theorem fixture_domain :
    0 < halfInput.value ∧ halfInput.value < oneInput.value ∧
    0 < oneInput.value ∧ oneInput.value ≤ 1 ∧
    0 < halfInput.value ∧ halfInput.value < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [halfInput, BinaryRationalInput.value]
  · norm_num [halfInput, oneInput, BinaryRationalInput.value]
    change ((1 : ℚ) + 1)⁻¹ < 1
    norm_num
  · norm_num [oneInput, BinaryRationalInput.value]
  · norm_num [oneInput, BinaryRationalInput.value]
  · norm_num [halfInput, BinaryRationalInput.value]
  · norm_num [halfInput, BinaryRationalInput.value]
    change ((1 : ℚ) + 1)⁻¹ < 1
    norm_num

/-- One actual finite raw machine handles both complete22-field literal streams. -/
theorem two_full_raw_runs :
    ∃ (q : ℕ) (N : TM0.Machine (Option Bool) (Fin (q+1))) (Ctime Cspace : ℕ),
      0 < Ctime ∧ 0 < Cspace ∧ ∀ negative : Bool,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (expectedInputStream negative) (expectedOutputStream negative)
          (Ctime*(expectedW negative)^6) (Cspace*(expectedW negative)^3) := by
  obtain ⟨q,N,Ctime,Cspace,hCt,hCs,hN⟩ :=
    (show G105 from RawScheduleMachine.raw_schedule_machine_execution).2.2
  refine ⟨q,N,Ctime,Cspace,hCt,hCs,?_⟩
  intro negative
  have h := hN halfInput oneInput (timeInput negative) oneInput halfInput
    fixture_domain.1 fixture_domain.2.1 fixture_domain.2.2.1
    fixture_domain.2.2.2.1 fixture_domain.2.2.2.2.1 fixture_domain.2.2.2.2.2
  dsimp only at h
  have hlit := original_literal_data negative
  dsimp only at hlit
  rw [hlit.2.1,hlit.2.2.1,hlit.2.2.2.2] at h
  exact h

/-- The same actual TM2 trace produces each whole literal output with its clocks. -/
theorem two_full_tm2_runs :
    ∃ C : ℕ, 0 < C ∧ ∀ negative : Bool,
      ∃ (steps : ℕ) (v : BitStackTM2.Local),
        0 < steps ∧ steps ≤ C*(expectedW negative)^3 ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun RawScheduleMachine.rawScheduleTM2 steps
          (TM2.init (184 : Fin 191) (expectedInputStream negative).reverse) =
            some ⟨none,v,Function.update (fun _ : Fin 191 => []) 185
              (expectedOutputStream negative).reverse⟩ ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RawScheduleMachine.rawScheduleTM2 steps
          (TM2.init (184 : Fin 191) (expectedInputStream negative).reverse) ≤
            C*(expectedW negative)^6 ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock RawScheduleMachine.rawScheduleTM2 steps
          (TM2.init (184 : Fin 191) (expectedInputStream negative).reverse) ≤
            C*(expectedW negative)^3 ∧
        (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun RawScheduleMachine.rawScheduleTM2 (steps+1+extra)
          (TM2.init (184 : Fin 191) (expectedInputStream negative).reverse) = none) := by
  obtain ⟨C,hC,hM⟩ :=
    (show G105 from RawScheduleMachine.raw_schedule_machine_execution).2.1
  refine ⟨C,hC,?_⟩
  intro negative
  obtain ⟨steps,v,hpos,hbound,hr,_,_,hextra,hclock,hmax,_⟩ :=
    hM halfInput oneInput (timeInput negative) oneInput halfInput
      fixture_domain.1 fixture_domain.2.1 fixture_domain.2.2.1
      fixture_domain.2.2.2.1 fixture_domain.2.2.2.2.1 fixture_domain.2.2.2.2.2
  have hlit := original_literal_data negative
  dsimp only at hlit
  refine ⟨steps,v,hpos,?_,?_,?_,?_,?_⟩
  · simpa only [hlit.2.2.2.2] using hbound
  · simpa only [RawScheduleMachine.initial,RawScheduleMachine.final,
      hlit.2.1,hlit.2.2.1] using hr
  · simpa only [RawScheduleMachine.initial,hlit.2.1,hlit.2.2.2.2] using hclock
  · simpa only [RawScheduleMachine.initial,hlit.2.1,hlit.2.2.2.2] using hmax
  · simpa only [RawScheduleMachine.initial,hlit.2.1] using hextra

#print axioms nonzero_entry_boot
#print axioms pop_branches
#print axioms push_direction_clock
#print axioms empty_pop_run_clock
#print axioms nonempty_pop_run_clock
#print axioms immediate_halt_paid_stop
#print axioms original_literal_data
#print axioms two_full_raw_runs
#print axioms two_full_tm2_runs

end Qatlib.Tests.LCHSRawScheduleMachine

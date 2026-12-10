module

public import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Mathlib.Tactic

/-! # Exact shared-head bill of the original FrameCopy subroutine -/

public section

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeStaticFrameCost

open Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-- The charged carry and restore of an increment on its real counter. -/
@[expose] def incrementBill (bits : Bits) : ℕ :=
  let ones := (bits.takeWhile id).length
  let n := bits.length
  if ones = n then
    n * (2*n+5) + (n+2) * (2*n+7) + 2
  else
    (2*ones+2) * (2*n+5) + 3

private theorem ones_before_false (j : ℕ) (rest : Bits) :
    ((List.replicate j true ++ false :: rest).takeWhile id).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [List.replicate_succ, List.cons_append, List.takeWhile, ih]

private theorem ones_all (j : ℕ) : ((List.replicate j true).takeWhile id).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, List.takeWhile, ih]

private theorem increment_exact (bits : Bits) (v : Symbol) :
    ∃ ticks,
      stackRun Increment.program ticks ⟨some .carry, v, stackPair bits []⟩ =
        some ⟨none, none, stackPair (Increment.word bits) []⟩ ∧
      stackRunClock Increment.program ticks ⟨some .carry, v, stackPair bits []⟩ =
        incrementBill bits := by
  rcases Increment.true_split bits with ⟨j, rest, rfl⟩ | h
  · have hn : j ≠ (List.replicate j true ++ false :: rest).length := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    refine ⟨2*j+3, ?_, ?_⟩
    · simpa only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append,
        Increment.finite_word] using Increment.finite_carry_run j rest [] v
    · have hk := Increment.finite_carry_clock j rest [] v
      simp only [List.length_nil, Nat.add_zero] at hk
      rw [hk, incrementBill, ones_before_false, if_neg hn]
      simp only [List.length_append, List.length_replicate, List.length_cons] <;> ring
  · let j := bits.length
    have hb : bits = List.replicate j true := h
    refine ⟨2*j+3, ?_, ?_⟩
    · rw [hb]
      simpa only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append,
        Increment.overflow_word] using Increment.overflow_run j [] v
    · rw [hb]
      have hk := Increment.overflow_clock j [] v
      simp only [List.length_nil, Nat.add_zero] at hk
      rw [hk, incrementBill, ones_all, List.length_replicate, if_pos rfl]

/-- Actual counting fees with a binary counter and the original unary
marker tape. Word content matters only through length. -/
@[expose] def lengthBill : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 3
  | n, m+1, markers =>
    2*m + 2*markers + 7 + incrementBill n.bits + lengthBill (n+1) m (markers+1)

private theorem length_increment_exact (n : ℕ) (markers bits : Bits) (v : Symbol) :
    ∃ ticks,
      stackRun LengthCounter.program ticks
        ⟨some (.increment .carry), v, Preparation.quad n.bits [] markers bits⟩ =
        some ⟨some .count, none, Preparation.quad (n+1).bits [] markers bits⟩ ∧
      stackRunClock LengthCounter.program ticks
        ⟨some (.increment .carry), v, Preparation.quad n.bits [] markers bits⟩ =
        incrementBill n.bits := by
  obtain ⟨ticks, hr, hc⟩ := increment_exact n.bits v
  rw [Increment.word_bits] at hr
  obtain ⟨h, hclock⟩ := StackCall.execution (Fin.castAdd 2) LengthCounter.Label.increment .count
    id (fun _ u => u) (Preparation.transferFrame markers bits) (Preparation.transferFrame_at markers bits)
    (Preparation.transferFrame_update markers bits) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Increment.program LengthCounter.program (fun _ => rfl) v ticks _ _ hr
  simp only [StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    Preparation.transferFrame, stackPair_zero, stackPair_one] at h hclock
  exact ⟨ticks, h, hclock.trans hc⟩

/-- The incumbent LengthCounter has the same cost for all strings of
the same length at a fixed starting count and marker height. -/
theorem length_counter_exact (n : ℕ) (bits markers : Bits) (v : Symbol) :
    ∃ ticks,
      stackRun LengthCounter.program ticks ⟨some .count, v, Preparation.quad n.bits [] markers bits⟩ =
        some ⟨none, none, Preparation.quad (n+bits.length).bits [] (List.replicate bits.length true ++ markers) []⟩ ∧
      stackRunClock LengthCounter.program ticks ⟨some .count, v, Preparation.quad n.bits [] markers bits⟩ =
        lengthBill n bits.length markers.length := by
  induction bits generalizing n markers v with
  | nil =>
    refine ⟨1, ?_, ?_⟩
    · simp [run_one, TM2.step, LengthCounter.program, TM2.stepAux]
    · simp [stackRunClock, LengthCounter.program, stackClock, lengthBill]
  | cons bit bits ih =>
    have hS := LengthCounter.count_step n bits markers bit v
    obtain ⟨i, hI, hcI⟩ := length_increment_exact n (true::markers) bits (some bit)
    obtain ⟨k, hR, hcR⟩ := ih (n+1) (true::markers) none
    have hSI : stackRun LengthCounter.program (1+i) ⟨some .count, v, Preparation.quad n.bits [] markers (bit::bits)⟩ =
        some ⟨some .count, none, Preparation.quad (n+1).bits [] (true::markers) bits⟩ := by
      rw [run_add, hS, Option.bind_some, hI]
    refine ⟨1+i+k, ?_, ?_⟩
    · rw [run_add, hSI, Option.bind_some]
      have he : n + 1 + bits.length = n + (bit::bits).length := by simp; omega
      rw [he] at hR
      simpa only [List.length_cons, List.replicate_succ, List.cons_append, Parsing.marker_cons] using hR
    · rw [clock_add _ _ _ _ _ hSI, clock_add _ _ _ _ _ hS,
        LengthCounter.count_clock, hcI, hcR] <;> rfl

private theorem frame_length_exact (bits source out : Bits) (v : Symbol) :
    ∃ ticks,
      stackRun FrameCopy.program ticks ⟨some (.length .count), v, FrameCopy.store source bits [] [] [] out⟩ =
        some ⟨some (.header .count), none, FrameCopy.store source [] bits.length.bits (List.replicate bits.length true) [] out⟩ ∧
      stackRunClock FrameCopy.program ticks ⟨some (.length .count), v, FrameCopy.store source bits [] [] [] out⟩ =
        lengthBill 0 bits.length 0 := by
  let S := FrameCopy.store source bits [] [] [] out
  let D := Preparation.quad bits.length.bits [] (List.replicate bits.length true) []
  let code := FrameCopy.lengthCode
  have hinj := FrameCopy.lengthCode_injective
  have hbefore : StackCall.frame code S (Preparation.quad [] [] [] bits) = S := by
    apply StackCall.frame_same _ _ _ hinj
    intro i
    fin_cases i <;> rfl
  have hafter : StackCall.frame code S D = FrameCopy.store source [] bits.length.bits (List.replicate bits.length true) [] out := by
    funext k
    cases k
    all_goals first
      | exact StackCall.frame_at code S D hinj 0
      | exact StackCall.frame_at code S D hinj 1
      | exact StackCall.frame_at code S D hinj 2
      | exact StackCall.frame_at code S D hinj 3
      | rw [WordValidator.frame_outside code S D _ (by intro i; fin_cases i <;> simp [code, FrameCopy.lengthCode])] <;> rfl
  obtain ⟨ticks, hr, hc⟩ := length_counter_exact 0 bits [] v
  simp only [Nat.zero_bits, Nat.zero_add, List.append_nil, List.length_nil] at hr hc
  obtain ⟨h, hclock⟩ := StackCall.execution code FrameCopy.Label.length (.header .count)
    id (fun _ u => u) (StackCall.frame code S)
    (fun data i => StackCall.frame_at _ _ data hinj i)
    (fun data i bs => StackCall.frame_update _ _ data hinj i bs)
    (fun _ _ => rfl) (fun _ _ _ => rfl) LengthCounter.program FrameCopy.program (fun _ => rfl)
    v ticks _ _ hr
  simp only [StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    hbefore] at h hclock
  change stackRun FrameCopy.program ticks _ =
    some ⟨some (.header .count), none, StackCall.frame code S D⟩ at h
  rw [hafter] at h
  exact ⟨ticks, h, hclock.trans hc⟩

/-- A source-consuming sweep on two banks of total height `m+o`,
including the final empty-source check. -/
@[expose] def transferBill (m o : ℕ) : ℕ := m * (2*(m+o)+5)+3

/-- The original normalizer's exact price for emptying one tape. -/
@[expose] def drainBill (m : ℕ) : ℕ := m^2+3*m+3

/-- The complete price of a read-only length-framed copy. The output
height is charged where the operation actually appends to that bank. -/
@[expose] def frameBill (m o : ℕ) : ℕ :=
  let w := m.bits.length
  let header := (natBits m).length
  (m*(5*m+12)+7) + lengthBill 0 m 0 + (w*(12*w+28)+16) +
    drainBill w + drainBill m + (m*(5*m+2*o+12)+7) +
    transferBill header (m+o) + 1

/-- The actual public FrameCopy emits the canonical frame and consumes
exactly the stated shared-head clock, for every payload and destination. -/
theorem frame_copy_exact (bits out : Bits) (v : Symbol) :
    ∃ ticks,
      stackRun FrameCopy.program ticks ⟨some (.copy false .emit), v, FrameCopy.store bits.reverse [] [] [] [] out⟩ =
        some ⟨none, none, FrameCopy.store bits.reverse [] [] [] [] (framed bits ++ out)⟩ ∧
      stackRunClock FrameCopy.program ticks ⟨some (.copy false .emit), v, FrameCopy.store bits.reverse [] [] [] [] out⟩ =
        frameBill bits.length out.length := by
  let m := bits.length
  let w := m.bits.length
  let markers := List.replicate m true
  let header := natBits m
  obtain ⟨hC, cC⟩ := FrameCopy.copy_call false bits [] [] [] out v
  obtain ⟨j, hL, cL⟩ := frame_length_exact bits bits.reverse out none
  obtain ⟨hH, cH⟩ := FrameCopy.header_call m bits.reverse markers out none
  obtain ⟨hN, cN⟩ := FrameCopy.drain_call false
    (FrameCopy.store bits.reverse [] m.bits markers header.reverse out) none
  obtain ⟨hM, cM⟩ := FrameCopy.drain_call true
    (FrameCopy.store bits.reverse [] [] markers header.reverse out) none
  obtain ⟨hO, cO⟩ := FrameCopy.copy_call true bits [] [] header.reverse out none
  obtain ⟨hT, cT⟩ := FrameCopy.transfer_call header bits.reverse (bits ++ out) none
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.mul_zero, Nat.add_zero] at hC cC hO cO
  have cw : (FrameCopy.store bits.reverse [] [] markers header.reverse out (FrameCopy.drainKey true)).length = m := by
    simp [FrameCopy.drainKey, FrameCopy.store, markers]
  rw [cw] at hM cM
  change stackRun FrameCopy.program (w+1) _ =
    some ⟨some (.drain true 0), none, Function.update _ .count []⟩ at hN
  change stackRun FrameCopy.program (m+1) _ =
    some ⟨some (.copy true .emit), none, Function.update _ .markers []⟩ at hM
  simp only [FrameCopy.store_update_count] at hN
  simp only [FrameCopy.store_update_markers] at hM
  change stackRunClock FrameCopy.program (w + 1) _ = w^2+3*w+3 at cN
  let a := 2*m+3
  let b := 4*w+5
  let d := header.length+1
  let P := FrameCopy.program
  let C₀ := (⟨some (.copy false .emit), v, FrameCopy.store bits.reverse [] [] [] [] out⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  let C₁ := (⟨some (.length .count), none, FrameCopy.store bits.reverse bits [] [] [] out⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  let C₂ := (⟨some (.header .count), none, FrameCopy.store bits.reverse [] m.bits markers [] out⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  let C₃ := (⟨some (.drain false 0), none, FrameCopy.store bits.reverse [] m.bits markers header.reverse out⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  let C₄ := (⟨some (.drain true 0), none, FrameCopy.store bits.reverse [] [] markers header.reverse out⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  let C₅ := (⟨some (.copy true .emit), none, FrameCopy.store bits.reverse [] [] [] header.reverse out⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  let C₆ := (⟨some (.transfer 0), none, FrameCopy.store bits.reverse [] [] [] header.reverse (bits++out)⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  let C₇ := (⟨some .done, none, FrameCopy.store bits.reverse [] [] [] [] (header++(bits++out))⟩ :
    TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol)
  have h1 : stackRun P a C₀ = some C₁ := hC
  have h2 : stackRun P j C₁ = some C₂ := hL
  have h3 : stackRun P b C₂ = some C₃ := hH
  have h4 : stackRun P (w+1) C₃ = some C₄ := hN
  have h5 : stackRun P (m+1) C₄ = some C₅ := hM
  have h6 : stackRun P a C₅ = some C₆ := hO
  have h7 : stackRun P d C₆ = some C₇ := hT
  have he : stackRun P 1 C₇ = some ⟨none, none, FrameCopy.store bits.reverse [] [] [] [] (framed bits++out)⟩ := by
    change some (⟨none, none, FrameCopy.store bits.reverse [] [] [] [] (header++(bits++out))⟩ :
      TM2.Cfg (fun _ : FrameCopy.Slot => Bool) FrameCopy.Label Symbol) = _
    simp [header, m, framed, List.append_assoc]
  have ce : stackRunClock P 1 C₇ = 1 := rfl
  refine ⟨a+(j+(b+((w+1)+((m+1)+(a+(d+1)))))), ?_, ?_⟩
  · change stackRun P _ C₀ = _
    rw [run_add,h1,Option.bind_some,run_add,h2,Option.bind_some,run_add,h3,Option.bind_some,
      run_add,h4,Option.bind_some,run_add,h5,Option.bind_some,run_add,h6,Option.bind_some,
      run_add,h7,Option.bind_some,he]
  · change stackRunClock P _ C₀ = _
    rw [clock_add _ _ _ _ _ h1, clock_add _ _ _ _ _ h2, clock_add _ _ _ _ _ h3,
      clock_add _ _ _ _ _ h4, clock_add _ _ _ _ _ h5, clock_add _ _ _ _ _ h6,
      clock_add _ _ _ _ _ h7, ce]
    dsimp only [P, a, b, d, C₀, C₁, C₂, C₃, C₄, C₅, C₆]
    rw [cC, cL, cH, cN, cM, cO, cT, List.length_append]
    simp only [frameBill, m, w, header, drainBill, transferBill] <;> omega

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeStaticFrameCost

module

public import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Mathlib.Tactic.FinCases

/-! # Paid installation into disjoint forward and backward SELECT banks -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeSelectInstallation

open Turing Turing.TM2to1
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-- The direction selects a pair of banks. Within each pair the source is
bank zero and the resident word is bank one. -/
abbrev Bank := Bool × Fin 2

/-- Labels zero and one load the forward and backward words. Label two is the
continuation at which both words are resident. -/
abbrev Label := Fin 3

/-- A configuration of the two actual load phases on the four banks. -/
abbrev Config := TM2.Cfg (fun _ : Bank => Bool) Label (Option Bool)

/-- The single-head translation of the four-bank loader. -/
abbrev PhysicalConfig :=
  TM1.Cfg (Γ' Bank (fun _ : Bank => Bool))
    (Λ' Bank (fun _ : Bank => Bool) Label (Option Bool)) (Option Bool)

private def ports (side : Bool) (i : Fin 2) : Bank := (side, i)

private def extend (side : Bool) (other active : Fin 2 → Bits) (j : Bank) : Bits :=
  if j.1 = side then active j.2 else other j.2

private def phase (side : Bool) (entry exit : Label) :
    TM2.Stmt (fun _ : Bank => Bool) Label (Option Bool) :=
  StackCall.stmt (ports side) (fun _ => entry) exit id (fun _ v => v) (transferProgram 0)

/-- A fixed source table transfers the two staged words to distinct resident
banks, with no phase that reads the other direction's contents. -/
def program (l : Label) : TM2.Stmt (fun _ : Bank => Bool) Label (Option Bool) :=
  if l = 0 then phase false 0 1 else if l = 1 then phase true 1 2 else .halt

/-- Place the physical stack contents in forward and backward source-resident
pairs. Staged chronological records will be reversed by the loader. -/
@[expose] def store (front back frontTail backTail : Bits) : Bank → Bits :=
  fun j => if j.1 = false then stackPair front frontTail j.2 else stackPair back backTail j.2

/-- The selected resident bank projects to its exact stored word. -/
theorem store_resident (front back frontTail backTail : Bits) (side : Bool) :
    store front back frontTail backTail (side, 1) = if side then backTail else frontTail := by
  cases side <;> rfl

/-- Updating one resident bank leaves both staging banks and the opposite
resident bank in the same four-bank representation. -/
theorem store_update_resident (front back frontTail backTail : Bits)
    (side : Bool) (word : Bits) :
    Function.update (store front back frontTail backTail) (side, 1) word =
      if side then store front back frontTail word else store front back word backTail := by
  funext k
  rcases k with ⟨direction, index⟩
  cases side <;> cases direction <;> fin_cases index <;> rfl

private theorem store_other (front back frontTail backTail : Bits) :
    store front back frontTail backTail =
      extend true (stackPair front frontTail) (stackPair back backTail) := by
  funext j
  rcases j with ⟨side, i⟩
  cases side <;> rfl

private theorem load_phase (side : Bool) (entry exit : Label)
    (hcode : program entry = phase side entry exit)
    (input tail : Bits) (other : Fin 2 → Bits) (v : Option Bool) :
    let first : Config := ⟨some entry, v, extend side other (stackPair input tail)⟩
    let last : Config := ⟨some exit, none, extend side other (stackPair [] (input.reverse ++ tail))⟩
    stackRun program (input.length + 1) first = some last ∧
      stackRunClock program (input.length + 1) first =
        input.length * (2 * (input.length + tail.length) + 5) + 3 := by
  have hr := transfer_run input tail v
  have hAt (S : Fin 2 → Bits) (i : Fin 2) : extend side other S (ports side i) = S i := by
    simp [extend, ports]
  have hWrite (S : Fin 2 → Bits) (i : Fin 2) (bits : Bits) :
      extend side other (Function.update S i bits) =
        Function.update (extend side other S) (ports side i) bits := by
    funext j
    rcases j with ⟨dir, j⟩
    by_cases h : dir = side
    · subst dir
      simp [extend, ports, Function.update_apply, Prod.mk.injEq]
    · simp [extend, ports, Function.update_apply, Prod.mk.injEq, h]
  obtain ⟨hRun, hClock⟩ := StackCall.execution (ports side) (fun _ : Fin 1 => entry)
    exit id (fun _ w => w) (extend side other) hAt hWrite
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    transferProgram program (fun _ => hcode) v (input.length + 1) _ _ hr
  dsimp only
  exact ⟨by simpa only [StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none] using hRun,
    by simpa only [StackCall.cfg, Option.map_some, Option.getD_some] using
      hClock.trans (transfer_clock input tail v)⟩

/-- The forward-only consumer can enter its continuation before the backward
load. The backward staging and resident contents retain their exact values. -/
theorem load_forward_exact (front back frontTail backTail : Bits) (v : Option Bool) :
    let first : Config := ⟨some 0, v, store front back frontTail backTail⟩
    let next : Config := ⟨some 1, none, store [] back (front.reverse ++ frontTail) backTail⟩
    stackRun program (front.length + 1) first = some next ∧
      stackRunClock program (front.length + 1) first =
        front.length * (2 * (front.length + frontTail.length) + 5) + 3 :=
  load_phase false 0 1 rfl front frontTail (stackPair back backTail) v

/-- Destructively load the two possibly unequal SELECT bodies. Both resident
suffixes survive, and the exact clock charges each direction for its own
suffix length even if the other bank is already full. -/
theorem load_exact (front back frontTail backTail : Bits) (v : Option Bool) :
    let first : Config := ⟨some 0, v, store front back frontTail backTail⟩
    let last : Config := ⟨some 2, none,
      store [] [] (front.reverse ++ frontTail) (back.reverse ++ backTail)⟩
    let ticks := (front.length + 1) + (back.length + 1)
    stackRun program ticks first = some last ∧
      stackRunClock program ticks first =
        (front.length * (2 * (front.length + frontTail.length) + 5) + 3) +
        (back.length * (2 * (back.length + backTail.length) + 5) + 3) := by
  obtain ⟨hFront, cFront⟩ := load_forward_exact front back frontTail backTail v
  obtain ⟨hBack, cBack⟩ := load_phase true 1 2 rfl back backTail
    (stackPair [] (front.reverse ++ frontTail)) none
  have hBack' : stackRun program (back.length + 1)
      ⟨some 1, none, store [] back (front.reverse ++ frontTail) backTail⟩ =
      some ⟨some 2, none, store [] [] (front.reverse ++ frontTail) (back.reverse ++ backTail)⟩ := by
    simpa only [store_other] using hBack
  have cBack' : stackRunClock program (back.length + 1)
      ⟨some 1, none, store [] back (front.reverse ++ frontTail) backTail⟩ =
      back.length * (2 * (back.length + backTail.length) + 5) + 3 := by
    simpa only [store_other] using cBack
  dsimp only
  constructor
  · rw [Stacks.run_add, hFront, Option.bind_some]
    exact hBack'
  · rw [Stacks.clock_add _ _ _ _ _ hFront, cBack']
    exact congrArg (fun n : ℕ => n + (back.length * (2 * (back.length + backTail.length) + 5) + 3))
      cFront

/-- The shared-head machine has a physical execution of the exact length
charged by the two destructive transfers, returning to the original origin. -/
theorem load_physical (front back frontTail backTail : Bits) (v : Option Bool)
    (first : PhysicalConfig)
    (hFirst : TrCfg (⟨some 0, v, store front back frontTail backTail⟩ : Config) first) :
    ∃ last,
      TrCfg (⟨some 2, none,
        store [] [] (front.reverse ++ frontTail) (back.reverse ++ backTail)⟩ : Config) last ∧
      SourceTrace (tr program) first last
        ((front.length * (2 * (front.length + frontTail.length) + 5) + 3) +
         (back.length * (2 * (back.length + backTail.length) + 5) + 3)) 0 := by
  obtain ⟨hRun, hClock⟩ := load_exact front back frontTail backTail v
  simpa only [hClock] using
    stack_execution_trace program ((front.length + 1) + (back.length + 1)) _ _ first hFirst hRun

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeSelectInstallation

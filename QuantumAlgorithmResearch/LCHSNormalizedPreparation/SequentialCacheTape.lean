module

public import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # Sequential replay on an already loaded physical cache tape -/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation

open Turing Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

private abbrev scan := mapProgram id

/-- The fixed bit scanner returns to its entry after restoring the tape head. -/
def sequentialCacheProgram (l : Fin 2) : TM1.Stmt Symbol (Fin 2) (Unit × Unit) :=
  Call.stmt id 0 (scan l)

/-- The cache is already loaded with its head at the beginning. -/
def sequentialCacheEntry (word : List Bool) : TM1.Cfg Symbol (Fin 2) (Unit × Unit) :=
  ⟨some 0, ((), ()), Tape.mk₁ (word.map some)⟩

private def readEvent {σ : Type} (c : TM1.Cfg Symbol (Fin 2) σ) : List Bool :=
  if c.l = some 0 then c.Tape.head.toList else []

private def observations {σ : Type} (M : Fin 2 → TM1.Stmt Symbol (Fin 2) σ) :
    ℕ → TM1.Cfg Symbol (Fin 2) σ → List Bool
  | 0, _ => []
  | n + 1, c => match TM1.step M c with
    | none => []
    | some next => readEvent c ++ observations M n next

/-- Ordered bits read on the forward passes of the actual TM1 run. The observer
returns no bits on the rewind and never writes an output stack. -/
def sequentialCacheReads (n : ℕ) (c : TM1.Cfg Symbol (Fin 2) (Unit × Unit)) : List Bool :=
  observations sequentialCacheProgram n c

private theorem observations_add {σ : Type} (M : Fin 2 → TM1.Stmt Symbol (Fin 2) σ)
    (a b : ℕ) (first mid : TM1.Cfg Symbol (Fin 2) σ)
    (h : tm1Run M a first = some mid) :
    observations M (a + b) first = observations M a first ++ observations M b mid := by
  induction a generalizing first with
  | zero =>
    have he : first = mid := Option.some.inj h
    subst first
    simp [observations]
  | succ a ih =>
    cases hs : TM1.step M first with
    | none => simp [tm1Run, hs] at h
    | some next =>
      have hn : tm1Run M a next = some mid := by
        simpa only [tm1Run, hs, Option.bind_some] using h
      simp only [Nat.succ_add, observations, hs, ih next hn, List.append_assoc]

private theorem rewind_step {first next : TM1.Cfg Symbol (Fin 2) Unit}
    (hfirst : first.l ≠ some 0) (h : TM1.step scan first = some next) :
    next.l ≠ some 0 := by
  rcases first with ⟨l, v, tape⟩
  cases l with
  | none => simp [TM1.step] at h
  | some l =>
    have hl : l = 1 := by
      fin_cases l
      · exact (hfirst rfl).elim
      · rfl
    subst l
    have one : (1 : Fin 2) ≠ 0 := by decide
    cases hb : ((tape.move .left).head).isSome
    · simp only [TM1.step, mapProgram, one, ite_false, TM1.stepAux,
        hb, Bool.cond_false, Option.some.injEq] at h
      subst next
      simp
    · simp only [TM1.step, mapProgram, one, ite_false, TM1.stepAux,
        hb, Bool.cond_true, Option.some.injEq] at h
      subst next
      simp [one]

private theorem rewind_reads_empty (n : ℕ) (first : TM1.Cfg Symbol (Fin 2) Unit)
    (hl : first.l ≠ some 0) :
    observations scan n first = [] := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    cases hs : TM1.step scan first with
    | none => simp only [observations, hs]
    | some next =>
      simp only [observations, hs, readEvent, if_neg hl, List.nil_append]
      exact ih next (rewind_step hl hs)

private theorem scan_reads (left rest : List Bool) :
    observations scan (left.length + 2 * rest.length + 2)
      ⟨some 0, (), Tape.mk₂ (left.map some) (rest.map some)⟩ = rest := by
  induction rest generalizing left with
  | nil =>
    let tape := Tape.mk₂ (left.map some) []
    have hs : TM1.step scan ⟨some 0, (), tape⟩ = some ⟨some 1, (), tape⟩ := by rfl
    have hn : left.length + 2 * ([] : List Bool).length + 2 = (left.length + 1) + 1 := by
      simp
    rw [hn]
    change observations scan ((left.length + 1) + 1) ⟨some 0, (), tape⟩ = []
    rw [observations, hs]
    change observations scan (left.length + 1) ⟨some 1, (), tape⟩ = []
    refine rewind_reads_empty _ _ ?_
    change some (1 : Fin 2) ≠ some 0
    decide
  | cons x rest ih =>
    let tape := Tape.mk₂ (left.map some) ((x :: rest).map some)
    have hm : (tape.write (some x)).move .right =
        Tape.mk₂ ((x :: left).map some) (rest.map some) := by
      simp [tape, Tape.mk₂, Tape.write_mk', Tape.move_right_mk', ListBlank.cons_mk]
    have hs : TM1.step scan ⟨some 0, (), tape⟩ =
        some ⟨some 0, (), Tape.mk₂ ((x :: left).map some) (rest.map some)⟩ := by
      change some (TM1.Cfg.mk (some 0) () ((tape.write (some x)).move .right)) = _
      rw [hm]
    have hn : left.length + 2 * (x :: rest).length + 2 =
        ((x :: left).length + 2 * rest.length + 2) + 1 := by
      simp only [List.length_cons]
      omega
    rw [hn, observations, hs]
    change x :: observations scan ((x :: left).length + 2 * rest.length + 2)
      ⟨some 0, (), Tape.mk₂ ((x :: left).map some) (rest.map some)⟩ = x :: rest
    rw [ih]

private theorem loop_reads (n : ℕ) (first last : TM1.Cfg Symbol (Fin 2) Unit)
    (h : tm1Run scan n first = some last) :
    observations sequentialCacheProgram n (Call.cfg id 0 () first) = observations scan n first := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    rcases first with ⟨l, v, tape⟩
    cases l with
    | none => simp [tm1Run, TM1.step] at h
    | some l =>
      let next := TM1.stepAux (scan l) v tape
      have hs : TM1.step scan ⟨some l, v, tape⟩ = some next := rfl
      have hn : tm1Run scan n next = some last := by
        simpa only [tm1Run, hs, Option.bind_some] using h
      have hlo : TM1.step sequentialCacheProgram (Call.cfg id 0 () ⟨some l, v, tape⟩) =
          some (Call.cfg id 0 () next) := by
        change some (TM1.stepAux (Call.stmt id 0 (scan l)) (v, ()) tape) = _
        rw [Call.stmt_step] <;> rfl
      have he : readEvent (Call.cfg id 0 () ⟨some l, v, tape⟩) =
          readEvent (⟨some l, v, tape⟩ : TM1.Cfg Symbol (Fin 2) Unit) := rfl
      simp only [observations, hlo, hs, he, ih next hn]

private theorem replay_once (word : List Bool) :
    SourceTrace sequentialCacheProgram (sequentialCacheEntry word) (sequentialCacheEntry word)
        (2 * word.length + 2) 0 ∧
      sequentialCacheReads (2 * word.length + 2) (sequentialCacheEntry word) = word := by
  let original : TM1.Cfg Symbol (Fin 2) Unit := ⟨some 0, (), Tape.mk₁ (word.map some)⟩
  let stopped : TM1.Cfg Symbol (Fin 2) Unit := ⟨none, (), Tape.mk₁ (word.map some)⟩
  have h : SourceTrace scan original stopped (2 * word.length + 2) 0 := by
    simpa [original, stopped, Tape.mk₁] using mapProgram_scan id word []
  have ho := loop_reads (2 * word.length + 2) original stopped h.reached
  refine ⟨Call.trace scan sequentialCacheProgram id 0 () (fun _ => rfl) h, ?_⟩
  change observations sequentialCacheProgram _ (Call.cfg id 0 () original) = word
  rw [ho]
  simpa [original, Tape.mk₁] using scan_reads [] word

private theorem replay_many (word : List Bool) (r : ℕ) :
    SourceTrace sequentialCacheProgram (sequentialCacheEntry word) (sequentialCacheEntry word)
        (r * (2 * word.length + 2)) 0 ∧
      sequentialCacheReads (r * (2 * word.length + 2)) (sequentialCacheEntry word) =
        (List.replicate r word).flatten := by
  let first := sequentialCacheEntry word
  let len := 2 * word.length + 2
  have once := replay_once word
  induction r with
  | zero =>
    refine ⟨by simpa only [zero_mul] using
      SourceTrace.refl sequentialCacheProgram (sequentialCacheEntry word), ?_⟩
    simp [sequentialCacheReads, observations]
  | succ r ih =>
    change SourceTrace sequentialCacheProgram first first ((r + 1) * len) 0 ∧
      observations sequentialCacheProgram ((r + 1) * len) first = (List.replicate (r + 1) word).flatten
    have hn : (r + 1) * len = len + r * len := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hn]
    refine ⟨by simpa only [Int.zero_add] using once.1.trans ih.1, ?_⟩
    have ha := observations_add sequentialCacheProgram len (r * len) first first once.1.reached
    change sequentialCacheReads (len + r * len) first =
      sequentialCacheReads len first ++ sequentialCacheReads (r * len) first at ha
    rw [once.2, ih.2] at ha
    simpa only [sequentialCacheReads, List.replicate_succ, List.flatten_cons] using ha

private theorem cache_tick_bound : tm1TickBound sequentialCacheProgram ≤ 3 := by
  apply Finset.sup_le
  intro l _
  fin_cases l <;> decide

/-- From one resident cache tape, any number of consecutive actual replays
read the word in order and restore the same head and contents. The finite TM0
trace implementing these replays also has a linear physical clock bound. -/
theorem sequentialCache_replay (word : List Bool) (r : ℕ) :
    let first := sequentialCacheEntry word
    let steps := r * (2 * word.length + 2)
    SourceTrace sequentialCacheProgram first first steps 0 ∧
      sequentialCacheReads steps first = (List.replicate r word).flatten ∧
      ∃ ticks, steps ≤ ticks ∧ ticks ≤ r * (6 * word.length + 6) ∧
        Trace (tm1Machine sequentialCacheProgram)
          (tm1Cfg sequentialCacheProgram first) (tm1Cfg sequentialCacheProgram first) ticks 0 := by
  dsimp only
  obtain ⟨hs, ho⟩ := replay_many word r
  obtain ⟨ticks, hmin, hmax, htrace⟩ := tm1_finite_trace sequentialCacheProgram
    _ _ _ hs.reached
  rw [hs.shift_eq] at htrace
  refine ⟨hs, ho, ticks, hmin, ?_, htrace⟩
  calc
    ticks ≤ (r * (2 * word.length + 2)) * tm1TickBound sequentialCacheProgram := hmax
    _ ≤ (r * (2 * word.length + 2)) * 3 := Nat.mul_le_mul_left _ cache_tick_bound
    _ = r * (6 * word.length + 6) := by ring

open Turing.TM2to1

/-- In the actual TM2-to-TM1 encoding, a reverse-serialized cache bank is
already readable in chronological order by moving the single head right. Its
first bit shares the stack bottom marker cell. -/
theorem residentCache_track_from_stack {K Λ σ : Type}
    (first : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (physical : TM1.Cfg (Γ' K (fun _ : K => Bool)) (Λ' K (fun _ : K => Bool) Λ σ) σ)
    (linked : TrCfg first physical) (bank : K) (word : List Bool)
    (stored : first.stk bank = word.reverse) (i : ℕ) :
    (((Tape.move .right)^[i] physical.Tape).head.2 bank) = word[i]? := by
  rcases linked with @⟨l, v, S, L, hL⟩
  change S bank = word.reverse at stored
  rw [Tape.move_right_n_head, Tape.mk'_nth_nat, addBottom_nth_snd,
    stk_nth_val i (hL bank), stored, List.reverse_reverse]

end QuantumAlgorithmResearch.LCHSNormalizedPreparation

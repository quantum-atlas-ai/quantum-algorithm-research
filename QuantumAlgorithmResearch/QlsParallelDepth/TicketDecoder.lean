module

public import QuantumAlgorithmResearch.QlsParallelDepth.TicketClock
public import QuantumAlgorithmResearch.QlsParallelDepth.ThresholdWord

/-!

An interval guard uses two reversible unsigned comparisons. Each
ticket label is identified by its unique cumulative interval.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.TicketDecoder

open FixedGates

/-- Compute interval membership by XORing its upper- and lower-prefix
predicates into the same answer bit. The extra ticket bit represents the
exact upper endpoint of the entire ticket register. -/
def intervalWord (w start stop : ℕ) : List (Gate (ThresholdWord.Wires (w + 1))) :=
  ThresholdWord.word (BitVec.ofNat (w + 1) stop) ++
    ThresholdWord.word (BitVec.ofNat (w + 1) start)

private theorem change_bound {w : ℕ} (x y z : BitVec w) (out : Bool) :
    ThresholdWord.basis x y 0 out = ThresholdWord.basis x z 0 out := by
  funext j
  by_cases hj : j.val ≤ w
  · have hd : j.val - w = 0 := by omega
    simp [ThresholdWord.basis, hd, ThresholdWord.lowLT, Nat.mod_one]
  · simp [ThresholdWord.basis, hj]

/-- Each elementary interval guard computes its predicate on every
ticket and every caller bit, with all of its comparison carries clean. -/
theorem interval_correct (w start stop : ℕ) (hstart : start ≤ stop) (hstop : stop ≤ 2 ^ w)
    (t : Fin (2 ^ w)) (out : Bool) :
    let x := BitVec.ofNat (w + 1) t.val
    run (intervalWord w start stop) (Ket (ThresholdWord.basis x 0 0 out)) =
      Ket (ThresholdWord.basis x 0 0 (out ^^ decide (start ≤ t.val ∧ t.val < stop))) := by
  dsimp only
  let x := BitVec.ofNat (w + 1) t.val
  let s := BitVec.ofNat (w + 1) stop
  let r := BitVec.ofNat (w + 1) start
  have ht₂ : 2 ^ w < 2 ^ (w + 1) := by
    rw [pow_succ]
    have ht := Nat.two_pow_pos w
    omega
  have hx : x.toNat = t.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (t.isLt.trans ht₂)]
  have hs : s.toNat = stop := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hstop.trans_lt ht₂)]
  have hr : r.toNat = start := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((hstart.trans hstop).trans_lt ht₂)]
  change run (ThresholdWord.word s ++ ThresholdWord.word r) (Ket (ThresholdWord.basis x 0 0 out)) = _
  rw [FixedGates.run_append, change_bound x 0 s out, ThresholdWord.word_correct, hs, hx,
    change_bound x s r, ThresholdWord.word_correct, hr, hx, change_bound x r 0]
  change Ket (ThresholdWord.basis x 0 0 (out ^^ decide (t.val < stop) ^^ decide (t.val < start))) =
    Ket (ThresholdWord.basis x 0 0 (out ^^ decide (start ≤ t.val ∧ t.val < stop)))
  by_cases ht : t.val < stop
  · by_cases hb : t.val < start
    · simp [ht, hb, show ¬ start ≤ t.val by omega]
    · have hb' : start ≤ t.val := by omega
      cases out <;> simp [ht, hb, hb']
  · have hb : ¬ t.val < start := by omega
    simp [ht, hb]

/-- The physical interval guard is a serial word with linear depth and
work in its ticket width. -/
theorem interval_resources (w start stop : ℕ) :
    reflectionLegal ((intervalWord w start stop).map denote) ∧
      (intervalWord w start stop).length ≤ 68 * (w + 1) + 2 := by
  have h1 := ThresholdWord.word_resources (BitVec.ofNat (w + 1) stop)
  have h2 := ThresholdWord.word_resources (BitVec.ofNat (w + 1) start)
  rw [gateCount_reflectionCompile, List.length_map] at h1 h2
  unfold intervalWord
  rw [List.map_append, reflectionLegal_append, List.length_append]
  exact ⟨⟨h1.1, h2.1⟩, by have ha := h1.2.1; have hb := h2.2.1; omega⟩

/-- Emit one labelled integer interval per retained mode, with a
running endpoint updated once per count. -/
def intervals {L : Type} : ℕ → List (L × ℕ) → List (L × ℕ × ℕ)
  | _, [] => []
  | start, (l, n) :: rest => (l, start, start + n) :: intervals (start + n) rest

/-- Lookup in the interval tape uses the first active half-open range. -/
def lookup {L : Type} (ticket : ℕ) : List (L × ℕ × ℕ) → Option L
  | [] => none
  | (label, start, stop) :: rest =>
    if start ≤ ticket ∧ ticket < stop then some label else lookup ticket rest

private theorem lookup_early {L : Type} (start t : ℕ) (ls : List (L × ℕ)) (h : t < start) :
    lookup t (intervals start ls) = none := by
  induction ls generalizing start with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨l, n⟩
    have hn : t < start + n := by omega
    simp [intervals, lookup, Nat.not_le_of_gt h, ih _ hn]

/-- The interval tape computes the very same label as the ticket
semantics, including zero-length modes and the unused final interval. -/
theorem lookup_eq {L : Type} (start t : ℕ) (ls : List (L × ℕ)) (ht : start ≤ t) :
    lookup t (intervals start ls) = TicketClock.label ls (t - start) := by
  induction ls generalizing start with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨l, n⟩
    by_cases h : t < start + n
    · have he : t - start < n := by omega
      simp [intervals, lookup, TicketClock.label, ht, h, he]
    · have he : ¬ t - start < n := by omega
      have hj : start + n ≤ t := by omega
      simp [intervals, lookup, TicketClock.label, h, he, ih _ hj, Nat.sub_sub]

/-- The half-open boundaries in the tape never overflow the ticket
register. -/
theorem interval_bounds {L : Type} (start : ℕ) (ls : List (L × ℕ)) :
    ∀ e ∈ intervals start ls, start ≤ e.2.1 ∧ e.2.1 ≤ e.2.2 ∧
      e.2.2 ≤ start + (ls.map Prod.snd).sum := by
  induction ls generalizing start with
  | nil => simp [intervals]
  | cons l ls ih =>
    rcases l with ⟨l, n⟩
    intro e he
    simp only [intervals, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · obtain ⟨h1, h2, h3⟩ := ih (start + n) e he
      simp only [List.map_cons, List.sum_cons]
      exact ⟨by omega, h2, by omega⟩

/-- Emit the actual gate words for every interval using the public
ticket size. Their flags determine the branch, with no table access
to the problem instance. -/
def decoderWords {L : Type} (w : ℕ) (ls : List (L × ℕ)) :
    List (L × List (Gate (ThresholdWord.Wires (w + 1)))) :=
  (intervals 0 ls).map fun (l, start, stop) => (l, intervalWord w start stop)

private theorem interval_length {L : Type} (start : ℕ) (ls : List (L × ℕ)) :
    (intervals start ls).length = ls.length := by
  induction ls generalizing start with
  | nil => rfl
  | cons l ls ih => cases l; simp [intervals, ih]

/-- Total work charged to the explicit list of interval computations
is linear in the number of retained labels and the ticket width. -/
theorem decoder_work {L : Type} (w : ℕ) (ls : List (L × ℕ)) :
    ((decoderWords w ls).map (fun e => e.2.length)).sum ≤ ls.length * (68 * (w + 1) + 2) := by
  have h (xs : List (L × ℕ × ℕ)) :
      (xs.map fun e => (intervalWord w e.2.1 e.2.2).length).sum ≤
        xs.length * (68 * (w + 1) + 2) := by
    induction xs with
    | nil => simp
    | cons e rest ih =>
      let b := 68 * (w + 1) + 2
      change (intervalWord w e.2.1 e.2.2).length + _ ≤ (rest.length + 1) * b
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * b) b]
      exact Nat.add_le_add (interval_resources _ _ _).2 ih
  unfold decoderWords
  rw [← interval_length 0 ls, List.map_map]
  exact h _

/-- The transition amplitude to the true flag is the interval bit
computed by the emitted fixed gates, on a clean ticket input. -/
noncomputable def flagAmplitude (w start stop : ℕ) (t : Fin (2 ^ w)) : ℂ :=
  let x := BitVec.ofNat (w + 1) t.val
  run (intervalWord w start stop) (Ket (ThresholdWord.basis x 0 0 false))
    (ThresholdWord.basis x 0 0 true)

theorem flagAmplitude_eq (w start stop : ℕ) (hstart : start ≤ stop) (hstop : stop ≤ 2 ^ w)
    (t : Fin (2 ^ w)) :
    flagAmplitude w start stop t = if start ≤ t.val ∧ t.val < stop then 1 else 0 := by
  dsimp only [flagAmplitude]
  have hr := interval_correct w start stop hstart hstop t false
  dsimp only at hr
  rw [hr]
  let x := BitVec.ofNat (w + 1) t.val
  have hne : ThresholdWord.basis x 0 0 true ≠ ThresholdWord.basis x 0 0 false := by
    intro h
    have hh := congrFun h (ThresholdWord.flag (w + 1))
    have hlt : ¬ (ThresholdWord.flag (w + 1)).val < w + 1 := by
      change ¬ 2 * (w + 1) + 1 < w + 1
      omega
    simp [ThresholdWord.basis, hlt] at hh
  by_cases he : start ≤ t.val ∧ t.val < stop
  · simp [he]
  · simpa only [he, decide_false, Bool.false_xor, ite_false] using ket_ne hne

/-- Interpret the actual guard output as a control for the retained
branch. The zero branch has zero success amplitude. -/
noncomputable def controlledBlock {L W : Type} (w : ℕ)
    (ls : List (L × ℕ)) (branch : L → Matrix W W ℂ) :
    Matrix (Fin (2 ^ w) × W) (Fin (2 ^ w) × W) ℂ :=
  Matrix.of fun (s, i) (t, j) =>
    if s = t then
      ((intervals 0 ls).map (fun (l, left, right) =>
        flagAmplitude w left right t * branch l i j)).sum
    else 0

private theorem sum_flags {L : Type} (w start : ℕ) (ls : List (L × ℕ)) (t : Fin (2 ^ w))
    (hcap : start + (ls.map Prod.snd).sum ≤ 2 ^ w) (f : L → ℂ) :
    ((intervals start ls).map (fun e =>
      flagAmplitude w e.2.1 e.2.2 t * f e.1)).sum = ((lookup t.val (intervals start ls)).map f).getD 0 := by
  induction ls generalizing start with
  | nil => simp [intervals, lookup]
  | cons e es ih =>
    rcases e with ⟨l, n⟩
    have ht : start + n + (es.map Prod.snd).sum ≤ 2 ^ w := by
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hcap
    simp only [intervals, List.map_cons, List.sum_cons, lookup]
    rw [flagAmplitude_eq w start (start + n) (Nat.le_add_right _ _) (by omega), ih _ ht]
    by_cases hopen : start ≤ t.val ∧ t.val < start + n
    · rw [ite_eq_left hopen, lookup_early _ _ _ hopen.2]
      simp [hopen]
    · simp [hopen]

/-- The common-ticket SELECT matrix uses the emitted interval gate
words, and its clean block is exactly the supplied ticket schedule. -/
theorem controlledBlock_eq {L W : Type} (w : ℕ)
    (ls : List (L × ℕ)) (branch : L → Matrix W W ℂ) (hcap : (ls.map Prod.snd).sum ≤ 2 ^ w) :
    controlledBlock w ls branch = TicketClock.selectBlock w ls branch := by
  ext ⟨s, i⟩ ⟨t, j⟩
  simp only [controlledBlock, TicketClock.selectBlock, Matrix.of_apply]
  by_cases hs : s = t
  · subst s
    simp only [ite_true]
    rw [sum_flags w 0 ls t (by simpa using hcap) (fun l => branch l i j),
      lookup_eq 0 t.val ls (Nat.zero_le _), Nat.sub_zero]
    cases TicketClock.label ls t.val <;> simp
  · simp [hs]

end QuantumAlgorithmResearch.QlsParallelDepth.TicketDecoder

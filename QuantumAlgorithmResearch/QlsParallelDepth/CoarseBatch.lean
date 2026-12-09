module

public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseDensity
public import Mathlib.Data.List.OfFn

/-!

Parallel coarse attempts occupy explicit, disjoint lane positions.
A final short wave pays only for its active lanes. The first-success
output is evaluated using the same repetition schedule.
-/

@[expose] public section

open Matrix

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.CoarseBatch

/-- Keep a nonempty lane bank even when the supplied width is zero. -/
def capacity (width : ℕ) : ℕ := max 1 width

/-- Fill complete waves, followed by the remaining live lanes. -/
def widths (width count : ℕ) : List ℕ :=
  let w := capacity width
  let r := count % w
  List.replicate (count / w) w ++ if r = 0 then [] else [r]

/-- The schedule contains exactly the trials and fits the reusable bank. -/
theorem widths_exact (width count : ℕ) :
    (widths width count).sum = count ∧
      (widths width count).length = count / capacity width +
        (if count % capacity width = 0 then 0 else 1) ∧
      ∀ k ∈ widths width count, 0 < k ∧ k ≤ capacity width := by
  have hw : 0 < capacity width := lt_of_lt_of_le (by decide) (le_max_left _ _)
  have hmod := Nat.mod_lt count hw
  have hquot := Nat.mod_add_div count (capacity width)
  rw [Nat.mul_comm (capacity width)] at hquot
  refine ⟨?_, ?_, ?_⟩
  · unfold widths
    rw [List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul]
    by_cases hr : count % capacity width = 0
    · rw [ite_eq_left hr, List.sum_nil, Nat.add_zero]
      simpa only [hr, Nat.zero_add] using hquot
    · rw [ite_eq_right hr, List.sum_singleton]
      exact (Nat.add_comm _ _).trans hquot
  · unfold widths
    rw [List.length_append, List.length_replicate]
    split <;> rfl
  · intro k hk
    unfold widths at hk
    rcases List.mem_append.mp hk with hk | hk
    · have he := List.eq_of_mem_replicate hk
      subst k
      exact ⟨hw, le_rfl⟩
    · by_cases hr : count % capacity width = 0
      · simp [hr] at hk
      · have he : k = count % capacity width := by simpa [hr] using hk
        subst k
        exact ⟨Nat.pos_of_ne_zero hr, hmod.le⟩

/-- One physical word per wave executes the same per-lane word on
separate lane-labelled registers, in instruction order. -/
def wave {Op : Type} (lanes : ℕ) (word : List Op) : List (List (Nat × Op)) :=
  word.map fun op => List.ofFn (fun i : Fin lanes => (i.val, op))

/-- Each emitted layer has a unique register lane for every instruction. -/
theorem wave_disjoint {Op : Type} (lanes : ℕ) (word : List Op) :
    ∀ layer ∈ wave lanes word, (layer.map Prod.fst).Nodup ∧ layer.length = lanes := by
  intro layer h
  obtain ⟨op, _, rfl⟩ := List.mem_map.mp h
  simp [List.map_ofFn, List.nodup_ofFn, Function.comp_def, Fin.val_injective]

/-- Resource counts are read from the physical list of layers. -/
def executed {Op : Type} (width count : ℕ) (word : List Op) : List (List (Nat × Op)) :=
  (widths width count).flatMap fun k => wave k word

private theorem wave_work {Op : Type} (k : ℕ) (word : List Op) :
    ((wave k word).map List.length).sum = k * word.length := by
  induction word with
  | nil => simp [wave]
  | cons op rest ih =>
      simp only [wave, List.map_cons, List.sum_cons, List.length_ofFn, List.length_cons]
      change k + ((wave k rest).map List.length).sum = k * (rest.length + 1)
      rw [ih, Nat.mul_succ, Nat.add_comm]

theorem executed_resources {Op : Type} (width count : ℕ) (word : List Op) :
    (executed width count word).length = (widths width count).length * word.length ∧
      ((executed width count word).map List.length).sum = count * word.length ∧
      ∀ layer ∈ executed width count word,
        (layer.map Prod.fst).Nodup ∧ layer.length ≤ capacity width := by
  have h (ns : List ℕ) :
      (ns.flatMap fun k => wave k word).length = ns.length * word.length ∧
        ((ns.flatMap fun k => wave k word).map List.length).sum = ns.sum * word.length := by
    induction ns with
    | nil => simp
    | cons k ks ih =>
        have hlen : (wave k word).length = word.length := List.length_map _
        simp only [List.flatMap_cons, List.length_append, hlen, ih.1, List.length_cons, Nat.succ_mul,
          List.map_append, List.sum_append, wave_work, ih.2, List.sum_cons, Nat.add_mul]
        exact ⟨Nat.add_comm _ _, trivial⟩
  have hexact := widths_exact width count
  refine ⟨(h _).1, (h _).2.trans (by rw [hexact.1]), ?_⟩
  intro layer hl
  obtain ⟨k, hk, hkl⟩ := List.mem_flatMap.mp hl
  obtain ⟨hd, hlen⟩ := wave_disjoint k word layer hkl
  exact ⟨hd, hlen.trans_le (hexact.2.2 k hk).2⟩

/-- A wave fails exactly when all its independent physical lanes fail.
A later wave is visited only on that accumulated failure branch. -/
noncomputable def failure (p : ℝ) : List ℕ → ℝ
  | [] => 1
  | lanes :: tail => (1 - p) ^ lanes * failure p tail

theorem failure_eq (p : ℝ) (ns : List ℕ) : failure p ns = (1 - p) ^ ns.sum := by
  induction ns with
  | nil => simp [failure]
  | cons k ks ih => simp [failure, ih, pow_add]

/-- The selected state from the first batch with a successful lane. The
unnormalized successful vector is taken from one run of the trial. -/
noncomputable def output {I : Type} [Fintype I] (width budget : ℕ)
    (y b : EuclideanSpace ℂ I) : Matrix I I ℂ :=
  let p := ‖y‖ ^ 2
  let f := failure p (widths width (12 * budget * budget))
  (((1 - f) / p : ℝ) : ℂ) • Postselection.solutionProjector y.ofLp +
    (f : ℂ) • Postselection.solutionProjector b.ofLp

theorem output_eq {I : Type} [Fintype I] (width budget : ℕ)
    (y b : EuclideanSpace ℂ I) :
    output width budget y b = CoarseDensity.output budget y b := by
  unfold output CoarseDensity.output
  simp only [failure_eq, (widths_exact _ _).1, CoarseTrials.failure, List.map_replicate,
    List.prod_replicate, sub_sub_cancel]

end QuantumAlgorithmResearch.QlsParallelDepth.CoarseBatch

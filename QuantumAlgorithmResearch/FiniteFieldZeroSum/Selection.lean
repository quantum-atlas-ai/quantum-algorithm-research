module

public import QuantumAlgorithmResearch.FiniteFieldZeroSum.Basic

/-!
# R2 first block: a computable selection rule from the pigeonhole proof

Problem statement as recorded in the research draft of the source repository,
route R2 ("turn the existence proof into a computable selection rule; first
goal: prove that one selection step is computable and preserves a nonempty
solution"). Rounds 1–8 closed the existence-threshold side of the problem statement's model
(`D ((ZMod p) ^ d) = 1 + d * (p - 1)`, `Basic.lean` + `Olson.lean` +
`OlsonFiltration.lean`); this module takes the first algorithm-facing step on
top of that base: extracting an *explicit, executable* selection rule from the
prefix-sum pigeonhole argument of `exists_zeroSumInterval` (the
`D (G) ≤ #G` bound: among `M ≥ #G` vectors some nonempty contiguous interval
sums to zero).

The extraction is the certificate pattern "raw computable search + soundness
decoration":

* `prefixSum` / `repeatedPrefix`: the pigeonhole observable — the `k`-th
  prefix sum `∑ i < k, w i`, and the boolean "some strictly earlier prefix
  sum equals the `k`-th" (a decidable re-statement of the collision that
  `Fintype.exists_ne_map_eq_of_card_lt` produces nonconstructively inside
  `exists_zeroSumInterval`).
* `firstCollisionData`: the raw search — the first `k ≤ M` (in increasing
  order) whose prefix sum repeats an earlier one, paired with the first
  matching earlier index `a`. Pure list `find?`/`any` over `List.range`,
  `DecidableEq G` only; no recursion, no choice, fully `#eval`-able.
* `firstCollisionData_spec` (**soundness of the raw search**): every returned
  pair `(a, k)` satisfies `a < k`, `k ≤ M` and `∑ i ∈ Ico a k, w i = 0`
  (through `Finset.sum_Ico_eq_sub`: the interval sum is the difference of the
  two equal prefix sums).
* `firstCollision`: the decorated selection — `firstCollisionData` lifted
  into `Option (Σ' a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Ico a b, w i = 0)`, so the
  witness's validity is *carried by the type* (the decoration re-proves the
  three properties with `firstCollisionData_spec` at `match` time).
* `firstCollisionData_isSome_of_exists` / `firstCollision_isSome_of_exists`
  (**completeness, threshold-free**): whenever *any* zero-sum interval exists
  (equivalently, whenever any two prefix sums coincide), the search returns
  one — the constructive content of the pigeonhole step, with no cardinality
  hypothesis at all.
* `firstCollision_isSome` (**the statement-facing completeness theorem**): at
  `Fintype.card G ≤ M` the decorated search returns `some`, the existence
  input being literally `exists_zeroSumInterval`.
* `selectStep` / `selectStep_iff` / `selectStep_isSome_of_card_le` (**R2's
  "one selection step" in its minimal prefix-collision form**): `selectStep`
  is the one-step selection operator of route R2 specialized to the
  prefix-collision case (it takes `firstCollision`'s output); `selectStep_iff`
  states that deciding `selectStep` is *equivalent* to
  `exists_zeroSumInterval` — the computational version of that theorem — and
  `selectStep_isSome_of_card_le` is the threshold corollary.
* `finOneSeq` / `selectStep_isSome_fin_one_iff` (Round 13): the
  **threshold–selection duality at `d = 1`** — the exact threshold
  `exists_zeroSumSubset_fin_one_iff` of `Basic` (`p ≤ M ↔ every `M`-family in
  `(ZMod p) ^ 1` has a nonempty zero-sum index set`) holds verbatim with the
  executed search's success in place of the existence statement: `p ≤ M` iff
  `selectStep` returns `some` on the scalarization `finOneSeq v` of *every*
  `M`-family. The forward direction runs the search at `#(ZMod p) = p`; the
  reverse direction transports an interval certificate back to a witness of the problem statement
  (the round-1 `% M` image transport), so the threshold's own lower side
  applies.

Usage discipline (mirrored in the workspace README and the research draft,
Round 9): this module makes **no complexity claim whatsoever**. No running
time, no step count, no cost model is formalized here; the naive cost of the
implemented two-level `find?` (which *recomputes* prefix sums from scratch at
every probe) is an informal natural-number count recorded in the research
draft only — polynomial in `M`, but `M ≥ #G = p ^ d` is exponential in the
problem statement's input parameters, so nothing here approaches the problem statement's uniform
`poly(np)` target. What *is* claimed: the selection rule is computable
(`DecidableEq G` suffices; verified by `#eval` on `ZMod 7`, `ZMod 5` and
`(ZMod 2) ^ 2` in the round-9 scratch probe, on both the raw search and the
decorated rule's `isSome`) and correct in both directions (soundness by the
return type, completeness by the `_isSome` theorems). The remaining R2
questions — a selection rule at the Olson length `1 + d * (p - 1)` (where no
computable certificate is known), conditional selection beyond the
prefix-collision case, rank compression, and every complexity bound — are
untouched.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.FiniteFieldZeroSum

open Finset

section Selection

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### The pigeonhole observable and the raw collision search -/

/-- The `k`-th prefix sum `∑ i < k, w i` of a sequence `w : ℕ → G` — the
quantity on which the pigeonhole argument of `exists_zeroSumInterval`
collides. Computable: on `ZMod p` it evaluates by `#eval`. -/
def prefixSum (w : ℕ → G) (k : ℕ) : G := ∑ i ∈ Finset.range k, w i

omit [DecidableEq G] in
/-- Definitional unfolding of `prefixSum` (a `rfl`-lemma kept for clean
rewriting in the proofs below). -/
theorem prefixSum_eq (w : ℕ → G) (k : ℕ) :
    prefixSum w k = ∑ i ∈ Finset.range k, w i := rfl

/-- `true` at `k` iff some *strictly earlier* prefix sum equals the `k`-th:
the decidable, executable form of the collision that
`Fintype.exists_ne_map_eq_of_card_lt` produces by pure existence inside
`exists_zeroSumInterval`. Needs only `DecidableEq G`. -/
def repeatedPrefix (w : ℕ → G) (k : ℕ) : Bool :=
  (List.range k).any (fun j => decide (prefixSum w j = prefixSum w k))

/-- The raw first-collision search: scan `k = 0, 1, …, M` in order; the first
`k` whose prefix sum repeats a strictly earlier one is returned together with
the first matching earlier index `a`, as the pair `(a, k)` — so the returned
interval is the one ending at the *earliest possible* collision index. A
two-level `List.find?` over `List.range`; no recursion, no choice. This is
the bare computational skeleton; the certificate-carrying version is
`firstCollision` below. -/
def firstCollisionData (w : ℕ → G) (M : ℕ) : Option (ℕ × ℕ) :=
  match (List.range (M + 1)).find? (repeatedPrefix w) with
  | none => none
  | some k =>
    match (List.range k).find? (fun j => decide (prefixSum w j = prefixSum w k)) with
    | none => none
    | some a => some (a, k)

/-- **Soundness of the raw search.** Every pair `(a, k)` returned by
`firstCollisionData` is a valid zero-sum interval witness: `a < k` (`a` is
found strictly inside `range k`), `k ≤ M` (`k` is found inside
`range (M + 1)`), and `∑ i ∈ Ico a k, w i = 0` (the interval sum is the
difference `prefixSum w k - prefixSum w a` of two equal prefix sums, by
`Finset.sum_Ico_eq_sub`). This is the proof consumed by the `firstCollision`
decoration; the completeness direction is
`firstCollisionData_isSome_of_exists`. -/
theorem firstCollisionData_spec (w : ℕ → G) (M : ℕ) :
    ∀ a k : ℕ, firstCollisionData w M = some (a, k) →
      a < k ∧ k ≤ M ∧ ∑ i ∈ Finset.Ico a k, w i = 0 := by
  intro A K h
  unfold firstCollisionData at h
  rcases hout : (List.range (M + 1)).find? (repeatedPrefix w) with _ | k
  · simp [hout] at h
  · rcases hin : (List.range k).find?
        (fun j => decide (prefixSum w j = prefixSum w k)) with _ | a
    · simp [hout, hin] at h
    · simp only [hout, hin] at h
      have hpair : a = A ∧ k = K := by
        have hinj := Option.some.inj h
        simpa only [Prod.mk.injEq] using hinj
      obtain ⟨rfl, rfl⟩ := hpair
      have hkm : k ≤ M :=
        Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some hout))
      have hak : a < k := List.mem_range.mp (List.mem_of_find?_eq_some hin)
      have hdec := List.find?_some hin
      have hsum : prefixSum w a = prefixSum w k := decide_eq_true_iff.mp hdec
      refine ⟨hak, hkm, ?_⟩
      rw [prefixSum_eq, prefixSum_eq] at hsum
      rw [Finset.sum_Ico_eq_sub w (Nat.le_of_lt hak), sub_eq_zero]
      exact hsum.symm

/-- The certificate-carrying selection rule: `firstCollisionData` decorated
with its soundness proofs, so that a returned witness is valid *by type*. The
`match h : …` equation feeds `firstCollisionData_spec` at decoration time;
the proofs live in `Prop` and are erased by the compiler, so the definition
remains executable (the `isSome` of the decorated rule is checked by `#eval`
on small groups in the round-9 scratch probe). Threshold-free: at any `M` it
may return `none`; completeness needs either the existence of a collision
(`firstCollision_isSome_of_exists`) or the cardinality hypothesis
(`firstCollision_isSome`). -/
def firstCollision (w : ℕ → G) (M : ℕ) :
    Option (Σ' a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Finset.Ico a b, w i = 0) :=
  match h : firstCollisionData w M with
  | none => none
  | some p =>
    some ⟨p.1, p.2, (firstCollisionData_spec w M p.1 p.2 h).1,
      (firstCollisionData_spec w M p.1 p.2 h).2.1,
      (firstCollisionData_spec w M p.1 p.2 h).2.2⟩

/-- The decoration preserves search success: if the raw search finds a
collision, so does the certificate-carrying `firstCollision`. (The converse
failure mode — `firstCollision` succeeding while the raw search fails — is
impossible by construction.) -/
theorem firstCollision_isSome_of_data (w : ℕ → G) (M : ℕ)
    (h : (firstCollisionData w M).isSome = true) :
    (firstCollision w M).isSome = true := by
  unfold firstCollision
  split
  · rename_i hnone
    rw [hnone] at h
    simp at h
  · rfl

/-- **Completeness of the raw search, threshold-free.** If *any* nonempty
zero-sum interval `[a, b) ⊆ [0, M]` exists — equivalently, if any two prefix
sums coincide — then `firstCollisionData` returns `some`. This is the
constructive content of the pigeonhole step: no cardinality hypothesis is
needed, because the hypothesis already *is* the collision whose existence
`Fintype.exists_ne_map_eq_of_card_lt` would otherwise produce. -/
theorem firstCollisionData_isSome_of_exists (w : ℕ → G) (M : ℕ)
    (h : ∃ a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Finset.Ico a b, w i = 0) :
    (firstCollisionData w M).isSome = true := by
  obtain ⟨a, b, hab, hbM, hsum⟩ := h
  have hsum2 : ∑ i ∈ Finset.Ico a b, w i
      = ∑ i ∈ Finset.range b, w i - ∑ i ∈ Finset.range a, w i :=
    Finset.sum_Ico_eq_sub w (Nat.le_of_lt hab)
  rw [hsum2, sub_eq_zero] at hsum
  have hps : prefixSum w a = prefixSum w b := by
    rw [prefixSum_eq, prefixSum_eq]
    exact hsum.symm
  have hbtrue : repeatedPrefix w b = true := by
    rw [repeatedPrefix, List.any_eq_true]
    exact ⟨a, List.mem_range.mpr hab, decide_eq_true_iff.mpr hps⟩
  have hfind : ((List.range (M + 1)).find? (repeatedPrefix w)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨b, List.mem_range.mpr (Nat.lt_succ_of_le hbM), hbtrue⟩
  unfold firstCollisionData
  rcases hout : (List.range (M + 1)).find? (repeatedPrefix w) with _ | k
  · rw [hout] at hfind
    simp at hfind
  · have hrep : repeatedPrefix w k = true := List.find?_some hout
    rw [repeatedPrefix, List.any_eq_true] at hrep
    obtain ⟨j, hjmem, hjdec⟩ := hrep
    have hkin : ((List.range k).find?
        (fun j => decide (prefixSum w j = prefixSum w k))).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨j, hjmem, hjdec⟩
    rcases hin : (List.range k).find?
        (fun j => decide (prefixSum w j = prefixSum w k)) with _ | a
    · rw [hin] at hkin
      simp at hkin
    · simp only [hin, Option.isSome_some]

/-- **Completeness of the raw search, decorated.** The certificate-carrying
`firstCollision` returns `some` whenever a zero-sum interval exists. -/
theorem firstCollision_isSome_of_exists (w : ℕ → G) (M : ℕ)
    (h : ∃ a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Finset.Ico a b, w i = 0) :
    (firstCollision w M).isSome = true :=
  firstCollision_isSome_of_data w M (firstCollisionData_isSome_of_exists w M h)

/-- **The statement-facing completeness theorem.** At the Davenport threshold
`Fintype.card G ≤ M` (in particular at `M = #G = p ^ d` for
`G = (ZMod p) ^ d`), the decorated selection rule `firstCollision` returns
`some`, whose witness is a zero-sum interval *by type*. This is
`exists_zeroSumInterval` with its existence argument replaced by an executed
search; no complexity bound is claimed. -/
theorem firstCollision_isSome {M : ℕ} [Fintype G] (hcard : Fintype.card G ≤ M)
    (w : ℕ → G) : (firstCollision w M).isSome = true :=
  firstCollision_isSome_of_exists w M (exists_zeroSumInterval hcard w)

/-! ### The R2 one-step selection operator (prefix-collision case) -/

/-- **The R2 "one selection step" in its minimal form.** Route R2 asks for a
selection rule that is computable and preserves a nonempty solution; in the
prefix-collision case the step is exactly `firstCollision`'s output: select
the first collision interval. `selectStep` names that operator as the
extensible surface for R2 — richer cases (conditional selection over other
certificate types, rank compression) would extend this definition, and the
correctness statements below (`selectStep_iff`,
`selectStep_isSome_of_card_le`) are phrased against it. Computability:
`DecidableEq G` suffices; correctness: `selectStep_iff` is the computational
equivalent of `exists_zeroSumInterval`. **No complexity claim.** -/
def selectStep (w : ℕ → G) (M : ℕ) :
    Option (Σ' a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Finset.Ico a b, w i = 0) :=
  firstCollision w M

/-- **The computational equivalent of `exists_zeroSumInterval`.** A zero-sum
interval within `[0, M]` exists *iff* the one-step selection `selectStep`
returns `some`. Forward: the search is complete whenever a collision exists
(`firstCollision_isSome_of_exists`); backward: a returned witness is valid by
its type. Together with `exists_zeroSumInterval` this makes "run `selectStep`
and read the witness" a decision procedure equivalent to the pigeonhole
theorem — at any `M`, with or without the threshold hypothesis. -/
theorem selectStep_iff (w : ℕ → G) (M : ℕ) :
    (∃ a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Finset.Ico a b, w i = 0) ↔
      (selectStep w M).isSome = true := by
  refine ⟨fun h => firstCollision_isSome_of_exists w M h, fun h => ?_⟩
  unfold selectStep at h
  rcases hf : firstCollision w M with _ | q
  · rw [hf] at h
    simp at h
  · exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩

/-- **The R2 threshold corollary: one computable step preserves the nonempty
solution.** At the Davenport threshold `Fintype.card G ≤ M` (in particular at
`M = #G = p ^ d` for `G = (ZMod p) ^ d`), the one-step selection `selectStep`
returns `some`, whose witness is a zero-sum interval by type. This is
`exists_zeroSumInterval` with its existence argument replaced by an executed
search. No complexity bound is claimed. -/
theorem selectStep_isSome_of_card_le {M : ℕ} [Fintype G]
    (hcard : Fintype.card G ≤ M) (w : ℕ → G) :
    (selectStep w M).isSome = true :=
  (selectStep_iff w M).mp (exists_zeroSumInterval hcard w)

/-! ### Round 13: the `d = 1` threshold–selection duality

The exact `d = 1` threshold `exists_zeroSumSubset_fin_one_iff` of `Basic`
(`p ≤ M ↔ every `M`-family in `(ZMod p) ^ 1` has a nonempty zero-sum index
set`) is paired here with the executed search: the same iff holds with the
one-step selection's success in place of the existence statement. The forward
direction *runs* the search at the threshold (`#(ZMod p) = p ≤ M`), and the
reverse direction transports a `some` result's interval certificate back to a
witness of the problem statement, so the threshold's own lower side applies. No complexity claim:
the scan's cost in `M` remains the informal count of the module docstring. -/

/-- The scalarization of a `d = 1` input of the problem statement into a `ℕ`-indexed sequence of
`ZMod p` values: read the single coordinate of `v ⟨i, _⟩` below `M`, pad with
`0` from `M` on. This is the bridge through which the prefix-collision search
of this module reads a `Fin M`-indexed family (the same padding as in
`exists_zeroSumSubset_of_card_le`). -/
def finOneSeq {p M : ℕ} (v : Fin M → Fin 1 → ZMod p) : ℕ → ZMod p :=
  fun i => if h : i < M then v ⟨i, h⟩ 0 else 0

/-- **The `d = 1` threshold–selection duality (both sides).** For every
`p ≥ 2` and `M`: `p ≤ M` holds if and only if, for *every* family `v` of `M`
vectors in `(ZMod p) ^ 1`, the one-step selection `selectStep` on the
scalarized input `finOneSeq v` returns `some`. Forward: `#(ZMod p) = p ≤ M`,
so `selectStep_isSome_of_card_le` runs the search to success — the
executed-search form of the pigeonhole side of
`exists_zeroSumSubset_fin_one_iff`. Backward: a `some` result is a zero-sum
interval certificate (`selectStep_iff`), whose image under `i ↦ i % M` is a
nonempty zero-sum index set for `v` (the round-1 transport of
`exists_zeroSumSubset_of_card_le`), so the threshold's reverse direction
applies. Together this is the computational strengthening of the exact
threshold `D (ZMod p) = p`: the threshold iff holds *with the executed search
in place of the existence quantifier*. Still no complexity claim — the scan's
cost in `M` is the informal count of the module docstring, and `M ≥ p` is not
a `poly(np)` bound in the problem statement's parameters. -/
theorem selectStep_isSome_fin_one_iff {p : ℕ} (hp : 2 ≤ p) {M : ℕ} :
    p ≤ M ↔ ∀ v : Fin M → Fin 1 → ZMod p,
      (selectStep (finOneSeq v) M).isSome = true := by
  refine ⟨fun hM v => ?_, fun hall => ?_⟩
  · have hne : NeZero p := ⟨by omega⟩
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    exact selectStep_isSome_of_card_le (by omega) (finOneSeq v)
  · refine (exists_zeroSumSubset_fin_one_iff hp).mpr fun v => ?_
    obtain ⟨a, b, hab, hbM, hsum⟩ := (selectStep_iff (finOneSeq v) M).mpr (hall v)
    have hMpos : 0 < M := by omega
    have hlt : ∀ i ∈ Finset.Ico a b, i < M := fun i hi =>
      Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hbM
    set g : ℕ → Fin M := fun i => ⟨i % M, Nat.mod_lt i hMpos⟩ with hg
    have hinj : Set.InjOn g (Finset.Ico a b : Set ℕ) := by
      intro i hi j hj hij
      have hiM : i < M := hlt i (Finset.mem_coe.mp hi)
      have hjM : j < M := hlt j (Finset.mem_coe.mp hj)
      simp only [hg, Fin.mk.injEq] at hij
      rw [Nat.mod_eq_of_lt hiM, Nat.mod_eq_of_lt hjM] at hij
      exact hij
    refine ⟨(Finset.Ico a b).image g, (Finset.nonempty_Ico.mpr hab).image g, ?_⟩
    rw [Finset.sum_image hinj]
    have hsum' : ∑ i ∈ Finset.Ico a b, finOneSeq v i
        = ∑ i ∈ Finset.Ico a b, v (g i) 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiM : i < M := hlt i hi
      simp only [finOneSeq, dite_eq_left hiM, hg, Nat.mod_eq_of_lt hiM]
    funext j
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    simpa [Finset.sum_apply] using hsum'.symm.trans hsum

end Selection

end QuantumAlgorithmResearch.FiniteFieldZeroSum

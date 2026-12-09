module

public import QuantumAlgorithmResearch.FiniteFieldZeroSum.Basic
public import QuantumAlgorithmResearch.FiniteFieldZeroSum.R1Recursion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# EGZ block search: the computable shell and its enumeration cost model

Problem statement as recorded in the research draft of the source repository,
quantitative bottleneck 1 of the Round 13 gap analysis (the `poly(np)` gap):
the EGZ block search — the S1 supply step. `exists_pairwise_disjoint_zeroSum_blocks`
invokes `ZMod.erdos_ginzburg_ziv` per peel, and Mathlib's EGZ goes through
Chevalley–Warning, a *counting* argument whose proof does not exhibit the
sub-family; an explicit scan is `C(2p−1, p) ≈ 4^p/√(πp)` subsets per block.
This module makes the first formal block of that cost model: a *computable*
EGZ block searcher with its enumeration count pinned exactly, plus the
binomial lower bounds — the account any future two-phase potential must pay
its supply bills in.

The certificate pattern is the one of `Selection.lean` (round 9): raw
computable search + soundness decoration, with the non-constructive existence
theorem attached to the computational shell for completeness. The carrier is
`Fin M` — the problem statement's own index type (`Fin M`-families, as in
`exists_zeroSumSubset_of_card_le`) — and the enumeration source is **boolean
vectors**, not `Finset.toList`: `Finset.toList` is `noncomputable` at this
pin (it chooses a list representative from the quotient), so the candidate
source must be built by plain recursion (the round's central lesson).

* `allBools`: the enumeration base — every boolean vector over `Fin M`, by a
  `Fin.snoc` recursion (`true`/`false` branches, `map` + `append`), fully
  computable; `allBools_length` pins its size at exactly `2 ^ M`, and
  `mem_allBools` shows it covers *every* vector (completeness of the
  enumeration).
* `egzBlockTest`: the executable test of a vector `v` against the block
  specification: the filtered set `s.filter (fun i => v i = true)`
  (automatically ⊆ `s` — no subset reasoning needed anywhere) has cardinality
  `p` and `f`-sum zero; `egzBlockTest_iff` bridges the test to the Prop
  statement.
* `egzBlockData`: the raw search — `List.find?` over `allBools` with
  `egzBlockTest`, the found vector returned as the *set* `s.filter v`. No
  recursion beyond `allBools`, no choice, `#eval`-able.
* `egzBlockData_spec` (**soundness of the raw search**): every returned `t`
  satisfies `t ⊆ s` (`Finset.filter_subset`), `#t = p` and `∑ i ∈ t, f i = 0`
  (the found test was `true`, through `egzBlockTest_iff`).
* `egzBlockData_isSome_of_exists` (**completeness, threshold-free**):
  whenever *any* `p`-element zero-sum subset of `s` exists, the raw search
  returns one — the characteristic vector of the witness passes the test
  (`s.filter (fun i => decide (i ∈ t)) = t`, the `filter_charFun` identity),
  the enumeration covers every vector, so `find?` cannot miss it.
* `egzBlockSearch`: the decorated search — `egzBlockData` lifted into
  `Option (Σ' t : Finset (Fin M), t ⊆ s ∧ #t = p ∧ ∑ i ∈ t, f i = 0)`, so
  the witness's validity is *carried by the type* (the decoration re-proves
  the three properties at `match` time; the proofs are erased by the
  compiler, so the definition remains executable).
* `egzBlockSearch_isSome_of_data` / `egzBlockSearch_isSome_of_exists` /
  `egzBlockSearch_isSome`: the decoration preserves success; completeness
  transports; and at the EGZ window `2 * p - 1 ≤ #s` the search returns
  `some` — the existence input being literally Mathlib's
  `ZMod.erdos_ginzburg_ziv` (the composite version at this pin: **no
  primality, no `2 ≤ p` needed** — the threshold theorem holds for every
  `p`).
* `egzBlockSearch_iff`: the computational equivalent of the block-existence
  statement — a `p`-element zero-sum subset of `s` exists *iff* the decorated
  search returns `some`, at any `s`, with or without the window hypothesis.
* `egzSearch_cost_length` / `egzSearch_cost_choose_le` /
  `egzSearch_cost_min_le` (**the cost model's formal half**): the
  enumeration base has exactly `2 ^ M` vectors; it is at least
  `Nat.choose M p` (the p-element subsets inject into the vectors — via
  `powersetCard ⊆ powerset` and `Finset.card_powersetCard` /
  `Finset.card_powerset`); and at the EGZ window `2 * p - 1 ≤ #s` (so
  `2 * p - 1 ≤ M`) it is at least `Nat.choose (2 * p - 1) p` — the
  `C(2p−1, p)` per-peel number of the gap analysis, from below.
* `exists_r1State_noReuse_of_egzSearch` (**the supply pipe into the R1 state
  machine**): a successful search output loads directly as a no-reuse boot
  state — `used` is the found block, `blocks` the singleton family — with
  the block-size and zero-vector-sum bookkeeping of
  `exists_r1State_noReuse_of_egz` at `k = 1`: the supply upgraded from
  existence to *search + certification*.

Round 15 lifts the supply pipe from one block to any block count (the
k > 1 computable supply) and formalizes the traversal half of the informal
ledger:

* `egzPeelBlocks` / `egzPeelData`: the **multi-block iterative peeling
  searcher** — `k` rounds of the round-14 block search over the shrinking
  pool (round 1 scans `s`, round `j + 1` scans the remainder after
  subtracting the block just claimed), the family assembled by `Fin.snoc`
  (first-peeled block at `Fin.last`, the indexing convention of
  `exists_pairwise_disjoint_zeroSum_blocks`). A failing round aborts with
  `none`; no choice, `#eval`-able.
* `egzPeelData_spec` (**soundness**): every returned family is a valid
  k-block supply — pairwise disjoint, each block of size `p` with `f`-sum
  zero, each inside `s` — by induction on `k`, the round-4 argument of the
  existence supply with each block certified by `egzBlockData_spec`.
* `egzPeelData_isSome` / `egzPeelBlocks_isSome` (**completeness at the
  supply window**): at `k * (2 * p - 1) ≤ #s` the peel returns `some` —
  each round's search succeeds (composite `ZMod.erdos_ginzburg_ziv`), each
  found block claims exactly `p` indices, so the remainder still carries
  the remaining budget. This is `exists_pairwise_disjoint_zeroSum_blocks`
  with every existence invocation replaced by an executed search; the
  certificate-carrying version's witness is a valid supply *by type*
  (`egzPeelBlocks_isSome_of_data` transports).
* `exists_blocks_of_egzPeelBlocks`: the extraction half — a successful peel
  certifies the existence of the k-block supply, so *at the window* the
  executed search and the existence statement agree. Without the window
  the honest gap stays: greedy peeling is not complete for arbitrary block
  systems (a wrong first block can starve later rounds), which is why the
  completeness theorem carries the window hypothesis.
* `takeWhile_scan_le` / `egzScanTests` / `egzScanTests_le`: **the formal
  traversal count of one scan** — the `takeWhile` failing prefix plus the
  deciding test (charged exactly when the scan hits, via `List.any`),
  bounded by the enumeration length. This formalizes the round-14 informal
  line "`find?` applies the test to a prefix, at most `2 ^ M` tests".
* `egzPeelTests` / `egzPeelTests_le`: **the total traversal bound of the
  peeling** — the instrumented twin of `egzPeelData` summing the per-round
  scan counts along the recursion, bounded by `k * 2 ^ M`. The per-round
  base does *not* shrink with the pool (the enumeration lives on `Fin M`,
  not on the remaining pool): the "sum of `2 ^ #pool`" shape is not what
  this shell executes — a pool-indexed (combinadic) enumeration would be
  needed for that, still open.

Round 16 delivers exactly that pool-indexed enumeration (the round-15
residual), plus the formal arithmetic cost of one test (the other
round-15 residual):

* `poolCands` / `poolCands_length`: the **pool enumeration base** — every
  sublist of the pool list `l`, read as a `Finset` (`List.sublists.map
  List.toFinset`). The carrier is `List.sublists`, a plain `foldr`/
  `flatMap` recursion — fully computable, no quotient representative ever
  extracted (the round-14 `Finset.toList` trap), and the count is exactly
  `2 ^ #l` *with no injectivity work* (`List.map` preserves the count over
  `List.length_sublists`).
* `poolTest` / `poolBlockData` / `poolBlockData_spec` /
  `poolBlockData_isSome_of_exists` / `poolBlockData_isSome_iff` /
  `exists_of_poolBlockData`: the pool twin of the round-14 searcher —
  candidates are *sets*, so the test has no inner filter; soundness gives
  `t ⊆ pool ∧ #t = p ∧ ∑ = 0`, completeness is threshold-free, and the
  iff is the pool-level computational equivalent.
* `egzBlockData_isSome_iff` /
  `poolBlockData_isSome_iff_egzBlockData`: the **bridge** — on the same
  pool (`l` against `l.toFinset`) the pool search and the boolean-vector
  search agree exactly; what differs is the enumeration base.
* `poolScanTests` / `poolScanTests_le` / `poolScanTests_le_card`: **the
  per-scan pool traversal bound `≤ 2 ^ #pool`** (for a duplicate-free pool
  list, `#l.toFinset = #l`) — the round's headline: the traversal depends
  on the pool, not on the ambient `M`.
* `egzTestAdds` / `egzTestAdds_le` / `egzTestAdds_le'` /
  `sum_map_le_length_mul` / `egzScanAdds` / `egzScanAdds_le_tests` /
  `egzScanAdds_le` / `egzPeelAdds` / `egzPeelAdds_le`: **the formal
  arithmetic cost** — one `egzBlockTest` executes at most `#s` (loosely
  `M`) ring additions (the `f`-sum over the filtered set), and the product
  bound assembles it with the traversal: one scan `≤ 2 ^ M * M` additions,
  a k-round peel `≤ k * 2 ^ M * M` — the round-14/15 informal ledger lines,
  now theorems. The pool versions (`poolTestAdds` / `poolScanAdds` /
  `poolScanAdds_le_tests` / `poolScanAdds_le` / `poolPeelAdds` /
  `poolPeelAdds_le`) carry the same account to the pool search: one scan
  `≤ 2 ^ #pool * #pool`, a k-round pool peel `≤ k * 2 ^ #pool * #pool`.
* `toFinset_filter_notMem` / `length_filter_pool` / `poolPeelData` /
  `poolPeelData_spec` / `poolPeelData_isSome`: the **pool-shrinking
  peeling** — each round scans the *current pool list* (the remainder after
  filtering out the claimed block, of length `#pool − p` exactly, by the
  shrink identity), sound at every pool and complete at the supply window
  `k * (2 * p - 1) ≤ #pool`.
* `poolPeelTests` / `poolPeelTests_le` / `poolPeelTests_le_sum` /
  `two_pow_range_sum_le` / `poolPeelTests_le_two`: **the shrinking-pool
  traversal account** — the floor `k * 2 ^ #pool`; the exact shape
  `∑ j < k, 2 ^ (#pool − j * p)` (round 15's "not what this shell
  executes", now executed); and the geometric closure `≤ 2 ^ (#pool + 1)`
  — *independent of the block count* — under the fitting hypothesis
  `k * p ≤ #pool + p` (implied by the supply window), each round of size
  `p ≥ 1` at most halving the remaining budget.

Usage discipline (mirrored in the workspace README and the research draft,
Rounds 14–16): the cost model formalized here is the **enumeration count**
(the boolean-vector search visits exactly the `2 ^ M` vectors — every
window meeting the EGZ threshold forces at least `C(2p−1, p)` of the ideal
cardinality-correct candidates below that count; the pool search visits
exactly `2 ^ #pool`), the **traversal count** (one scan ≤ `2 ^ M` tests, a
k-round peel ≤ `k * 2 ^ M` tests, round 15; the pool versions `≤ 2 ^ #pool`
per scan and `∑ j < k, 2 ^ (#pool − j * p)` ≤ `2 ^ (#pool + 1)` total at a
fitting block count, round 16), and — since round 16 — the **arithmetic
cost** (one test ≤ `#pool` ring additions; one scan ≤ `2 ^ M * M`; a
k-round peel ≤ `k * 2 ^ M * M`; the pool scan `≤ 2 ^ #pool * #pool`). What
remains informal: the comparison with the combinadic ideal (a
cardinality-indexed enumeration would probe only the `C(M, p)` candidates
of the right size — `2 ^ M ≥ C(M, p)` is exactly the gap between this
shell and the ideal scan; both ends are exponential in `p`; even the pool
enumeration pays `2 ^ #pool` for the `C(#pool, p)` ideal at each round).
**No uniform `poly(np)` claim is made or approached**: at the minimal
window `M = 2p−1` the count `2 ^ M = 2^(2p−1)` already dwarfs `(2p−1)^p`,
and the true bottleneck `C(2p−1, p) ≈ 4^p/√(πp)` sits below it — this
module pins
the cost, it does not remove it. The `d = 1` prefix-collision rule of
`Selection.lean` (threshold `p`, `poly(M)` scan) remains the only piece
meeting the problem statement's uniform target, at `n = 1` only.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.FiniteFieldZeroSum

open Finset

/-! ### The boolean-vector enumeration base -/

/-- Every boolean vector over `Fin M`, by a `Fin.snoc` recursion: one vector
at `M = 0`, and at `M + 1` each vector of length `M` extended by `true` and
by `false`. Fully computable — the enumeration source of the raw EGZ block
search. (`Finset.toList` is the obvious alternative carrier and is
`noncomputable` at this pin: it chooses a list representative from the
multiset quotient, which would kill `#eval`. The boolean-vector source pays
for computability with a larger base: `2 ^ M` vectors instead of the
`Nat.choose M p` p-element subsets — see the cost theorems below.) -/
def allBools : (M : ℕ) → List (Fin M → Bool)
  | 0 => [fun _ => true]
  | M + 1 =>
    (allBools M).map (fun g => Fin.snoc g true) ++
      (allBools M).map (fun g => Fin.snoc g false)

/-- **The enumeration count is exactly `2 ^ M`.** The boolean-vector
enumeration base of the raw search has `2 ^ M` entries — the exact cost
identity of this cost model (one `map`/`append` doubling per coordinate). -/
theorem allBools_length (M : ℕ) : (allBools M).length = 2 ^ M := by
  induction M with
  | zero => decide
  | succ M ih =>
    simp only [allBools, List.length_append, List.length_map, ih]
    omega

/-- **The enumeration covers every vector.** Every `v : Fin M → Bool`
appears in `allBools M` — by induction on `M`, splitting `v` into its `snoc`
components (`Fin.snoc_castSucc` / `Fin.snoc_last` after
`Fin.eq_castSucc_or_eq_last`). This is what makes the raw search complete
whenever a block exists, with no cardinality hypothesis. -/
theorem mem_allBools {M : ℕ} (v : Fin M → Bool) : v ∈ allBools M := by
  induction M with
  | zero =>
    have hv : v = fun _ => true := by funext i; exact i.elim0
    subst hv
    exact List.Mem.head _
  | succ M ih =>
    have hmem : (fun i => v i.castSucc) ∈ allBools M := ih _
    cases hb : v (Fin.last M) with
    | true =>
      have hv : Fin.snoc (fun i => v i.castSucc) true = v := by
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · rw [Fin.snoc_castSucc]
        · rw [Fin.snoc_last, hb]
      rw [← hv]
      simp only [allBools, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, hmem, rfl⟩
    | false =>
      have hv : Fin.snoc (fun i => v i.castSucc) false = v := by
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · rw [Fin.snoc_castSucc]
        · rw [Fin.snoc_last, hb]
      rw [← hv]
      simp only [allBools, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, hmem, rfl⟩

/-! ### The raw block search over the boolean vectors -/

/-- The executed test of a boolean vector `v` against the block
specification: the filtered set `s.filter (fun i => v i = true)` (a subset of
`s` *by construction* — `Finset.filter_subset`) has exactly `p` elements and
`f`-sum zero. A named function (not an inline lambda) so that every
`List.find?`-lemma application below is first-order. -/
def egzBlockTest {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M))
    (v : Fin M → Bool) : Bool :=
  decide ((s.filter (fun i => v i = true)).card = p ∧
    ∑ i ∈ s.filter (fun i => v i = true), f i = 0)

/-- `true` test = the block specification holds for the filtered set (the
bridge between the executed test and the Prop statement, consumed in both
directions). -/
theorem egzBlockTest_iff {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M))
    (v : Fin M → Bool) :
    egzBlockTest f s v = true ↔
      (s.filter (fun i => v i = true)).card = p ∧
        ∑ i ∈ s.filter (fun i => v i = true), f i = 0 := by
  simp only [egzBlockTest, decide_eq_true_iff]

/-- The raw EGZ block search: the first boolean vector (in `allBools` order)
whose filtered set is a `p`-element zero-sum subset of `s`, returned *as that
set*. A single `List.find?` over the enumeration base; no choice, and the
only decidability input is `DecidableEq (ZMod p)` (which holds for every
`p`) — so the definition evaluates by `#eval` on concrete `M` and `p`. This
is the bare computational skeleton; the certificate-carrying version is
`egzBlockSearch` below. -/
def egzBlockData {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    Option (Finset (Fin M)) :=
  match (allBools M).find? (egzBlockTest f s) with
  | none => none
  | some v => some (s.filter (fun i => v i = true))

/-- **Soundness of the raw search.** Every `t` returned by `egzBlockData` is
a valid EGZ block witness: `t ⊆ s` (it is a filter of `s`), `#t = p` and
`∑ i ∈ t, f i = 0` (the found test was `true`, through `egzBlockTest_iff`).
Consumed by the `egzBlockSearch` decoration; the completeness direction is
`egzBlockData_isSome_of_exists`. -/
theorem egzBlockData_spec {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M))
    {t : Finset (Fin M)} (h : egzBlockData f s = some t) :
    t ⊆ s ∧ t.card = p ∧ ∑ i ∈ t, f i = 0 := by
  unfold egzBlockData at h
  rcases hout : ((allBools M).find? (egzBlockTest f s)) with _ | v
  · rw [hout] at h
    simp at h
  · rw [hout] at h
    have htv : s.filter (fun i => v i = true) = t := Option.some.inj h
    subst htv
    obtain ⟨hcard, hsum⟩ := (egzBlockTest_iff f s v).mp (List.find?_some hout)
    exact ⟨Finset.filter_subset _ s, hcard, hsum⟩

/-- The characteristic-vector identity: filtering `s` by the characteristic
function of a subset `t ⊆ s` returns `t` (membership in the filter is
membership in `t` inside `s`, through `decide_eq_true_eq`). This is the
completeness half of the raw search. -/
theorem filter_charFun {M : ℕ} {s t : Finset (Fin M)} (hts : t ⊆ s) :
    s.filter (fun i => decide (i ∈ t) = true) = t := by
  ext i
  simp only [Finset.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hi => ⟨hts hi, hi⟩⟩

/-- **Completeness of the raw search, threshold-free.** If *any* `p`-element
zero-sum subset of `s` exists, then `egzBlockData` returns `some`: the
characteristic vector of the witness passes the test (`filter_charFun`) and
the enumeration covers every vector (`mem_allBools`), so `find?` cannot miss
it. No window or cardinality hypothesis — the hypothesis already *is* the
certificate the search looks for. -/
theorem egzBlockData_isSome_of_exists {M p : ℕ} (f : Fin M → ZMod p)
    (s : Finset (Fin M))
    (h : ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, f i = 0) :
    (egzBlockData f s).isSome = true := by
  obtain ⟨t, hsub, hcard, hsum⟩ := h
  have hfilt : s.filter (fun i => decide (i ∈ t) = true) = t :=
    filter_charFun hsub
  have hconj : (s.filter (fun i => decide (i ∈ t) = true)).card = p ∧
      ∑ i ∈ s.filter (fun i => decide (i ∈ t) = true), f i = 0 := by
    rw [hfilt]
    exact ⟨hcard, hsum⟩
  have htest : egzBlockTest f s (fun i => decide (i ∈ t)) = true :=
    (egzBlockTest_iff f s (fun i => decide (i ∈ t))).mpr hconj
  have hfind : ((allBools M).find? (egzBlockTest f s)).isSome = true :=
    List.find?_isSome.mpr ⟨_, mem_allBools _, htest⟩
  unfold egzBlockData
  rcases hout : ((allBools M).find? (egzBlockTest f s)) with _ | v
  · rw [hout] at hfind
    simp at hfind
  · rfl

/-! ### The certificate-carrying search and the EGZ window -/

/-- The certificate-carrying EGZ block search: `egzBlockData` decorated with
its soundness proofs, so that a returned witness is valid *by type*. The
`match h : …` equation feeds `egzBlockData_spec` at decoration time; the
proofs live in `Prop` and are erased by the compiler, so the definition
remains executable (the `isSome` of the decorated search is checked by
`#eval` on small cases in the round-14 scratch probe). Below the EGZ window
it may return `none`; completeness needs the existence of a block
(`egzBlockSearch_isSome_of_exists`) or the window hypothesis
(`egzBlockSearch_isSome`). -/
def egzBlockSearch {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    Option (Σ' t : Finset (Fin M), t ⊆ s ∧ t.card = p ∧ ∑ i ∈ t, f i = 0) :=
  match h : egzBlockData f s with
  | none => none
  | some t =>
    some ⟨t, (egzBlockData_spec f s h).1,
      (egzBlockData_spec f s h).2.1,
      (egzBlockData_spec f s h).2.2⟩

/-- The decoration preserves search success: if the raw search finds a block,
so does the certificate-carrying `egzBlockSearch`. (The converse failure mode
is impossible by construction.) -/
theorem egzBlockSearch_isSome_of_data {M p : ℕ} (f : Fin M → ZMod p)
    (s : Finset (Fin M)) (h : (egzBlockData f s).isSome = true) :
    (egzBlockSearch f s).isSome = true := by
  unfold egzBlockSearch
  split
  · rename_i hnone
    rw [hnone] at h
    simp at h
  · rfl

/-- **Completeness of the decorated search, threshold-free.** The
certificate-carrying `egzBlockSearch` returns `some` whenever a `p`-element
zero-sum subset of `s` exists. -/
theorem egzBlockSearch_isSome_of_exists {M p : ℕ} (f : Fin M → ZMod p)
    (s : Finset (Fin M)) (h : ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, f i = 0) :
    (egzBlockSearch f s).isSome = true :=
  egzBlockSearch_isSome_of_data f s (egzBlockData_isSome_of_exists f s h)

/-- **The statement-facing completeness theorem: the EGZ window.** At
`2 * p - 1 ≤ #s` the decorated search returns `some`, whose witness is a
`p`-element zero-sum subset of `s` *by type*. The existence input is
literally Mathlib's `ZMod.erdos_ginzburg_ziv` — the composite version at
this pin, so the theorem holds for **every** `p` (no primality, no `2 ≤ p`).
This is `exists_pairwise_disjoint_zeroSum_blocks` at `k = 1` with its
existence argument replaced by an executed search; no complexity bound is
claimed beyond the cost theorems below. -/
theorem egzBlockSearch_isSome {M p : ℕ} (f : Fin M → ZMod p)
    (s : Finset (Fin M)) (hs : 2 * p - 1 ≤ s.card) :
    (egzBlockSearch f s).isSome = true :=
  egzBlockSearch_isSome_of_exists f s (ZMod.erdos_ginzburg_ziv (s := s) f hs)

/-- **The computational equivalent of the block-existence statement.** A
`p`-element zero-sum subset of `s` exists *iff* the decorated search
`egzBlockSearch` returns `some`. Forward: the search is complete whenever a
block exists; backward: a returned witness is valid by its type. Together
with `ZMod.erdos_ginzburg_ziv` this makes "run `egzBlockSearch` and read the
witness" a decision procedure equivalent to the EGZ existence statement at
block size `p` — at any `s`, with or without the window hypothesis. -/
theorem egzBlockSearch_iff {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    (∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, f i = 0) ↔
      (egzBlockSearch f s).isSome = true := by
  refine ⟨egzBlockSearch_isSome_of_exists f s, fun h => ?_⟩
  rcases hout : egzBlockSearch f s with _ | q
  · rw [hout] at h
    simp at h
  · exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩

/-! ### The enumeration cost model (formal half) -/

/-- **The cost identity: the search enumerates exactly `2 ^ M` vectors.**
The enumeration base of the raw search is `allBools M`, of length exactly
`2 ^ M` (`allBools_length`). This is the executed-search cost account: every
run of `egzBlockData` visits (a prefix of) these `2 ^ M` candidates, testing
each with `egzBlockTest`. -/
theorem egzSearch_cost_length (M : ℕ) :
    (allBools M).length = 2 ^ M :=
  allBools_length M

/-- **The binomial lower bound: the enumeration is at least the ideal
count.** `Nat.choose M p ≤ 2 ^ M = (allBools M).length`: the `p`-element
subsets of `Fin M` inject into the boolean vectors (their characteristic
functions), so no enumeration covering all blocks can be smaller than the
binomial — formalized through `Finset.powersetCard ⊆ Finset.powerset`,
`Finset.card_powersetCard` and `Finset.card_powerset`. The boolean-vector
enumeration pays exactly the gap `2 ^ M − C(M, p)` for its computability
(see the module docstring: `Finset.toList`-style combinadic enumeration is
noncomputable at this pin). -/
theorem egzSearch_cost_choose_le {M p : ℕ} :
    Nat.choose M p ≤ (allBools M).length := by
  have hsub : ((univ : Finset (Fin M)).powersetCard p) ⊆ (univ : Finset (Fin M)).powerset :=
    fun t ht => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ht).1
  have h1 : Nat.choose M p ≤ 2 ^ M := by
    have h2 := Finset.card_mono hsub
    rwa [Finset.card_powersetCard, Finset.card_powerset, Finset.card_univ,
      Fintype.card_fin] at h2
  rwa [allBools_length]

/-- **The per-peel lower bound at the EGZ window.** If the pool `s` meets
the EGZ window (`2 * p - 1 ≤ #s ⊆ M`), the enumeration cost is at least
`Nat.choose (2 * p - 1) p` (`Nat.choose_le_choose` — the binomial is
monotone in the pool size): every window that meets the EGZ threshold
forces at least the `C(2p−1, p)` candidates of the gap analysis's
bottleneck 1. Combined with `egzSearch_cost_length`, the per-block search
cost is pinned to the interval `[C(2p−1, p), 2 ^ M]` — exponential in `p`
at both ends, which is the quantitative content of the bottleneck. -/
theorem egzSearch_cost_min_le {M p : ℕ} (hs : 2 * p - 1 ≤ M) :
    Nat.choose (2 * p - 1) p ≤ (allBools M).length :=
  (Nat.choose_le_choose p hs).trans (egzSearch_cost_choose_le (M := M) (p := p))

/-! ### The supply pipe: loading a search output into the R1 machine -/

/-- **A successful search output is an R1 boot state.** If the decorated
search on the scalarization `fun i => v i 0` of a `d = 1` vector family
returns `some`, its block loads directly as a no-reuse state of the R1
recursion: `used` is the found block `t`, `blocks` is the singleton family
`{t}` (pairwise disjoint trivially — a singleton has no distinct pair), with
`used ⊆ s`, `#used = p` and every block a `p`-element zero-vector-sum block
(the scalar sum lifted through the single coordinate, as in
`exists_r1State_noReuse_of_egz`). This is the `k = 1` instance of that
theorem with the supply upgraded from *existence* to *search +
certification*: chained with `egzBlockSearch_isSome` (window
`2 * p - 1 ≤ #s`) it converts the EGZ existence input of the R1 boot into an
executed search whose output is the initial state. -/
theorem exists_r1State_noReuse_of_egzSearch {M p : ℕ}
    (v : Fin M → Fin 1 → ZMod p) (s : Finset (Fin M))
    (h : (egzBlockSearch (fun i => v i 0) s).isSome = true) :
    ∃ st : R1State (Fin M), R1NoReuse st ∧ st.used ⊆ s ∧ st.used.card = p ∧
      ∀ B ∈ st.blocks, B.card = p ∧ ∑ i ∈ B, v i = 0 := by
  rcases hout : egzBlockSearch (fun i => v i 0) s with _ | q
  · rw [hout] at h
    simp at h
  · refine ⟨⟨q.1, {q.1}⟩, ?_, q.2.1, q.2.2.1, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro X hX Y hY hXY
        rw [Function.onFun_apply]
        have hx : X = q.1 := Finset.mem_singleton.mp hX
        have hy : Y = q.1 := Finset.mem_singleton.mp hY
        rw [hx, hy] at hXY
        exact absurd rfl hXY
      · intro i hi
        simpa using hi
    · intro B hB
      obtain rfl := Finset.mem_singleton.mp hB
      refine ⟨q.2.2.1, ?_⟩
      funext j
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0
      simpa [Finset.sum_apply] using q.2.2.2

/-! ### The multi-block iterative peeling searcher (k > 1 supply) -/

/-- The raw multi-block peeling search: `k` rounds of the round-14 block
searcher over the shrinking pool — round 1 scans `s` itself, round `j + 1`
scans the remainder `s \ t₀` after subtracting the block `t₀` the previous
round claimed. Each round is one `egzBlockData` launch (a `List.find?` over
`allBools M`); a failing round aborts the whole peel with `none`. The
family is assembled by `Fin.snoc`, so the *first*-peeled block sits at
index `Fin.last k` — the indexing convention of
`exists_pairwise_disjoint_zeroSum_blocks`. No recursion beyond the round
structure, no choice, `#eval`-able on small `M` (the return value is a
function family; the round-15 probe prints it by listing its values). -/
def egzPeelData {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    (k : ℕ) → Option ((i : Fin k) → Finset (Fin M))
  | 0 => some (fun i => i.elim0)
  | k + 1 =>
    match egzBlockData f s with
    | none => none
    | some t₀ =>
      match egzPeelData f (s \ t₀) k with
      | none => none
      | some t' => some (Fin.snoc t' t₀)

/-- **Soundness of the raw peeling.** Every family `t` returned by
`egzPeelData` is a valid k-block supply: pairwise disjoint on `univ`, each
block of size exactly `p` with `f`-sum zero, each inside `s`. Induction on
`k` (generalizing the pool): each round's found block is certified by
`egzBlockData_spec`, the recursive family lives in the remainder `s \ t₀`
(inside `s`, and disjoint from `t₀` since `s \ t₀` is), and the `Fin.snoc`
assembly of pairwise disjointness is the round-4 argument of
`exists_pairwise_disjoint_zeroSum_blocks` verbatim. -/
theorem egzPeelData_spec {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    ∀ (k : ℕ) (t : Fin k → Finset (Fin M)), egzPeelData f s k = some t →
      Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k)) t ∧
        (∀ i, (t i).card = p) ∧ (∀ i, ∑ x ∈ t i, f x = 0) ∧ (∀ i, t i ⊆ s) := by
  intro k
  induction k generalizing s with
  | zero =>
    intro t h
    have ht : (fun i => i.elim0) = t := Option.some.inj h
    subst ht
    exact ⟨fun a _ _ _ _ => a.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ k ih =>
    intro t h
    simp only [egzPeelData] at h
    rcases hout : egzBlockData f s with _ | u₀
    · rw [hout] at h; simp at h
    · simp only [hout] at h
      rcases hrec : egzPeelData f (s \ u₀) k with _ | t'
      · rw [hrec] at h; simp at h
      · simp only [hrec] at h
        have hte : Fin.snoc t' u₀ = t := Option.some.inj h
        subst hte
        obtain ⟨hdisj', hcard', hsum', hsub'⟩ := ih (s \ u₀) t' hrec
        obtain ⟨hu₀s, hu₀card, hu₀sum⟩ := egzBlockData_spec f s hout
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a _ b _ hab
          rw [Function.onFun_apply]
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hdisj' (Finset.mem_coe.mpr (Finset.mem_univ a'))
                (Finset.mem_coe.mpr (Finset.mem_univ b'))
                (fun he => hab (congrArg Fin.castSucc he))
            · rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact Finset.disjoint_of_subset_left (hsub' a')
                Finset.sdiff_disjoint
          · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · rw [Fin.snoc_last, Fin.snoc_castSucc]
              exact (Finset.disjoint_of_subset_left (hsub' b')
                Finset.sdiff_disjoint).symm
            · exact absurd rfl hab
        · intro a
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc]; exact hcard' a'
          · rw [Fin.snoc_last]; exact hu₀card
        · intro a
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc]; exact hsum' a'
          · rw [Fin.snoc_last]; exact hu₀sum
        · intro a
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc]; exact (hsub' a').trans Finset.sdiff_subset
          · rw [Fin.snoc_last]; exact hu₀s

/-- **Completeness of the raw peeling at the supply window.** At
`k * (2 * p - 1) ≤ #s` the peeling returns `some`: by induction on `k`
(generalizing the pool), each round's `egzBlockData` launch succeeds — the
existence input is Mathlib's composite `ZMod.erdos_ginzburg_ziv`, threshold
`2 * p - 1 ≤ #s` — and each found block claims exactly `p` indices
(`egzBlockData_spec`), so the remainder still carries the remaining budget
`k * (2 * p - 1) ≤ #s - p`. This is the induction of
`exists_pairwise_disjoint_zeroSum_blocks` with every existence invocation
replaced by an executed search; like the round-14 window theorem, no `2 ≤ p`
hypothesis (the composite EGZ and the truncated-subtraction arithmetic hold
at every `p`). -/
theorem egzPeelData_isSome {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    ∀ (k : ℕ), k * (2 * p - 1) ≤ s.card → (egzPeelData f s k).isSome = true := by
  intro k
  induction k generalizing s with
  | zero => intro _; rfl
  | succ k ih =>
    intro hs
    have hone : 1 * (2 * p - 1) ≤ (k + 1) * (2 * p - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsEGZ : 2 * p - 1 ≤ s.card := by simpa using hone.trans hs
    obtain ⟨w, hws, hwcard, hwsum⟩ := ZMod.erdos_ginzburg_ziv (s := s) f hsEGZ
    have hdata : (egzBlockData f s).isSome = true :=
      egzBlockData_isSome_of_exists f s ⟨w, hws, hwcard, hwsum⟩
    simp only [egzPeelData]
    rcases hout : egzBlockData f s with _ | u₀
    · rw [hout] at hdata; simp at hdata
    · have hu := egzBlockData_spec f s hout
      have hkey : k * (2 * p - 1) + p ≤ (k + 1) * (2 * p - 1) := by
        have hrw : (k + 1) * (2 * p - 1) = k * (2 * p - 1) + (2 * p - 1) := by
          ring
        rw [hrw]
        exact Nat.add_le_add_left (show p ≤ 2 * p - 1 by omega) _
      have htsub : ∀ a b c : ℕ, a + b ≤ c → a ≤ c - b := fun _ _ _ h => by omega
      have hs' : k * (2 * p - 1) ≤ (s \ u₀).card := by
        rw [Finset.card_sdiff_of_subset hu.1, hu.2.1]
        exact htsub _ _ _ (hkey.trans hs)
      have hrec := ih (s \ u₀) hs'
      show (match egzPeelData f (s \ u₀) k with
        | none => (none : Option (Fin (k + 1) → Finset (Fin M)))
        | some t' => some (Fin.snoc t' u₀)).isSome = true
      rcases hrecout : egzPeelData f (s \ u₀) k with _ | t'
      · rw [hrecout] at hrec; simp at hrec
      · rfl

/-- The certificate-carrying multi-block peel: `egzPeelData` decorated
with its soundness proofs, so that a returned family is a valid k-block
supply *by type* (the decoration re-proves the four supply properties at
`match` time; the proofs live in `Prop` and are erased by the compiler, so
the definition remains executable — `#eval`-checked in the round-15 probe).
This is `egzBlockSearch`'s certificate pattern lifted from one block to the
whole peel: the R1 supply pipeline now runs *search + certification* at any
block count `k`, not just `k = 1`. -/
def egzPeelBlocks {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) (k : ℕ) :
    Option (Σ' t : Fin k → Finset (Fin M),
      Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k)) t ∧
        (∀ i, (t i).card = p) ∧ (∀ i, ∑ x ∈ t i, f x = 0) ∧ (∀ i, t i ⊆ s)) :=
  match h : egzPeelData f s k with
  | none => none
  | some t =>
    some ⟨t, (egzPeelData_spec f s k t h).1, (egzPeelData_spec f s k t h).2.1,
      (egzPeelData_spec f s k t h).2.2.1, (egzPeelData_spec f s k t h).2.2.2⟩

/-- The decoration preserves peeling success: if the raw peeling collects a
family, so does the certificate-carrying `egzPeelBlocks` (the round-14
transport, one level up). -/
theorem egzPeelBlocks_isSome_of_data {M p : ℕ} (f : Fin M → ZMod p)
    (s : Finset (Fin M)) (k : ℕ) (h : (egzPeelData f s k).isSome = true) :
    (egzPeelBlocks f s k).isSome = true := by
  unfold egzPeelBlocks
  split
  · rename_i hnone
    rw [hnone] at h
    simp at h
  · rfl

/-- **The statement-facing completeness theorem: the supply window.** At
`k * (2 * p - 1) ≤ #s` the decorated peeling search returns `some`, whose
witness is a family of `k` pairwise-disjoint `p`-element zero-sum blocks
inside `s` — *by type*. The existence content is the per-round induction of
`egzPeelData_isSome` (Mathlib's composite `ZMod.erdos_ginzburg_ziv`, no
primality, no `2 ≤ p`); this is `exists_pairwise_disjoint_zeroSum_blocks`
with the supply upgraded from existence to *search + certification* at
every `k` — round 14 closed `k = 1`, this closes the iteration. -/
theorem egzPeelBlocks_isSome {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M))
    (k : ℕ) (hs : k * (2 * p - 1) ≤ s.card) :
    (egzPeelBlocks f s k).isSome = true :=
  egzPeelBlocks_isSome_of_data f s k (egzPeelData_isSome f s k hs)

/-- **The extraction half of the window equivalence.** A successful peel
returns a certified family, so `k` disjoint `p`-element zero-sum blocks
inside `s` exist — the backward direction of an `egzBlockSearch_iff`-style
equivalence. Together with `egzPeelBlocks_isSome` (and behind it
`exists_pairwise_disjoint_zeroSum_blocks`): *at the supply window* the
existence statement and the executed peel agree. Without the window the
converse stays open honestly: greedy peeling is not complete for arbitrary
block systems (the first block found can starve later rounds), which is
exactly why the completeness theorem carries the window hypothesis. -/
theorem exists_blocks_of_egzPeelBlocks {M p : ℕ} (f : Fin M → ZMod p)
    (s : Finset (Fin M)) (k : ℕ) (h : (egzPeelBlocks f s k).isSome = true) :
    ∃ t : Fin k → Finset (Fin M),
      Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k)) t ∧
        (∀ i, (t i).card = p) ∧ (∀ i, ∑ x ∈ t i, f x = 0) ∧ (∀ i, t i ⊆ s) := by
  rcases hout : egzPeelBlocks f s k with _ | q
  · rw [hout] at h; simp at h
  · exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩

/-! ### The traversal cost of the peeling (formal half) -/

/-- **The prefix-scan bound.** The number of tests a `find?`-style scan
performs, counted exactly as "failing `takeWhile` prefix plus the deciding
test" (the deciding test charged `1` exactly when the scan ever hits, via
`List.any`), never exceeds the list's length — by induction on the list,
in both cases of the head's test outcome. This is the formal
traversal-count content that was informal in the round-14 ledger: the scan
visits a *prefix* of the enumeration, and even charging the deciding test
the count stays within the enumeration base. -/
theorem takeWhile_scan_le {α : Type*} (p : α → Bool) (l : List α) :
    ((l.takeWhile (fun x => !p x)).length + (if l.any p then 1 else 0)) ≤
      l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a with
    | true =>
      have h1 : (a :: as).takeWhile (fun x => !p x) = [] :=
        List.takeWhile_cons_of_neg (by simp [hpa])
      have h2 : (a :: as).any p = true := by rw [List.any_cons, hpa]; rfl
      rw [h1, h2]
      show (0 : ℕ) + 1 ≤ List.length as + 1
      omega
    | false =>
      have h1 : (a :: as).takeWhile (fun x => !p x) =
          a :: as.takeWhile (fun x => !p x) :=
        List.takeWhile_cons_of_pos (by simp [hpa])
      have h2 : (a :: as).any p = as.any p := by rw [List.any_cons, hpa]; rfl
      rw [h1, h2]
      simp only [List.length_cons]
      omega

/-- The executed test count of one raw block search: the `takeWhile` failing
prefix of the enumeration plus the deciding test, charged `1` exactly when
the scan hits (`List.any`). Exact by construction — `find?` applies its
predicate to the failing prefix and to the first hit, nothing else. -/
def egzScanTests {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) : ℕ :=
  ((allBools M).takeWhile (fun v => !egzBlockTest f s v)).length +
    (if (allBools M).any (egzBlockTest f s) then 1 else 0)

/-- **The per-round traversal bound.** One raw block search tests at most
`2 ^ M` candidate vectors: the failing prefix plus the deciding test, over
the full enumeration base (`takeWhile_scan_le` over `allBools`, whose
length `allBools_length` pins at exactly `2 ^ M`). This formalizes the
"traversal of `find?` ≤ `2 ^ M` tests" line of the round-14 informal
ledger. -/
theorem egzScanTests_le {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    egzScanTests f s ≤ 2 ^ M := by
  rw [egzScanTests, ← allBools_length M]
  exact takeWhile_scan_le (egzBlockTest f s) (allBools M)

/-- The executed test count of the whole raw peeling: the sum of the
per-round scan counts along the recursion — the instrumented twin of
`egzPeelData` (the same matches on the same discriminants, counting
`egzScanTests` instead of collecting blocks, so the counts agree with the
search's actual behavior by construction). One `egzBlockData` launch per
round until the first failure, which is charged its own (exhausted) scan. -/
def egzPeelTests {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    (k : ℕ) → ℕ
  | 0 => 0
  | k + 1 =>
    match egzBlockData f s with
    | none => egzScanTests f s
    | some t₀ => egzScanTests f s + egzPeelTests f (s \ t₀) k

/-- **The total traversal bound of the peeling.** The raw peeling search
tests at most `k * 2 ^ M` candidate vectors in total: one full enumeration
base per round, `k` rounds (`egzScanTests_le` per round, induction over the
recursion). This is the k-round refinement of the round-14 informal
"≤ `2 ^ M` tests per block", now formal at any block count. Note honestly:
the per-round bound does *not* shrink with the pool — the enumeration base
lives on `Fin M`, not on the remaining pool, so the "sum of `2 ^ #pool`
over shrinking pools" shape is *not* what this shell executes; a
pool-indexed (combinadic) enumeration would be needed for that, still
open. -/
theorem egzPeelTests_le {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    ∀ (k : ℕ), egzPeelTests f s k ≤ k * 2 ^ M := by
  intro k
  induction k generalizing s with
  | zero => simp only [egzPeelTests]; omega
  | succ k ih =>
    simp only [egzPeelTests]
    rcases hout : egzBlockData f s with _ | t₀
    · show egzScanTests f s ≤ (k + 1) * 2 ^ M
      have h1 := egzScanTests_le f s
      have h2 : (k + 1) * 2 ^ M = k * 2 ^ M + 2 ^ M := by ring
      omega
    · show egzScanTests f s + egzPeelTests f (s \ t₀) k ≤ (k + 1) * 2 ^ M
      have h1 := egzScanTests_le f s
      have h2 := ih (s \ t₀)
      have h3 : (k + 1) * 2 ^ M = k * 2 ^ M + 2 ^ M := by ring
      omega

/-! ### The pool-indexed enumeration base (round 16, main line a) -/

/-- The executed test of a candidate block *given as a set*: cardinality `p`
and `f`-sum zero. The pool-indexed search below enumerates candidates as
*sets* (the `toFinset` images of the sublists of the pool list), so the test
needs no inner filter — unlike `egzBlockTest`, which reads a boolean vector
through `s.filter`. A named function (round-14 lesson) so that every
`List.find?`-lemma application stays first-order. -/
def poolTest {M p : ℕ} (f : Fin M → ZMod p) (t : Finset (Fin M)) : Bool :=
  decide (t.card = p ∧ ∑ i ∈ t, f i = 0)

/-- `true` test = the block specification holds for the set (the Bool/Prop
bridge, consumed in both directions). -/
theorem poolTest_iff {M p : ℕ} (f : Fin M → ZMod p) (t : Finset (Fin M)) :
    poolTest f t = true ↔ t.card = p ∧ ∑ i ∈ t, f i = 0 := by
  simp only [poolTest, decide_eq_true_iff]

/-- The pool-indexed candidate list: every sublist of the pool list `l`,
read as a `Finset`. The carrier is `List.sublists` — a plain `foldr`/`flatMap`
recursion, fully computable (the round-14 `Finset.toList` noncomputability
trap does not apply: no quotient representative is ever extracted). The
count is `2 ^ l.length` by `List.length_sublists`, with *no* injectivity
work: `List.map` never collapses the count, so the enumeration-count theorem
below is one rewrite. -/
def poolCands {M : ℕ} (l : List (Fin M)) : List (Finset (Fin M)) :=
  l.sublists.map List.toFinset

/-- **The pool enumeration count is exactly `2 ^ #l`.** The candidate list has
`2 ^ l.length` entries (`List.length_map` over `List.length_sublists`) — the
pool version of `allBools_length`: the enumeration base now depends on the
*pool*, not on the ambient index type `Fin M`. -/
theorem poolCands_length {M : ℕ} (l : List (Fin M)) :
    (poolCands l).length = 2 ^ l.length := by
  simp only [poolCands, List.length_map, List.length_sublists]

/-- **The pool enumeration covers every sub-pool set.** Every `t ⊆ l.toFinset`
appears in `poolCands l`: the sublist `l.filter (fun i => decide (i ∈ t))`
represents it (its `toFinset` is `t` inside `l.toFinset`, membership-wise),
and every sublist is enumerated (`List.mem_sublists` through
`List.filter_sublist`). This is the completeness half of the pool search. -/
theorem mem_poolCands {M : ℕ} {t : Finset (Fin M)} {l : List (Fin M)}
    (hts : t ⊆ l.toFinset) : t ∈ poolCands l := by
  refine List.mem_map.mpr ⟨l.filter (fun i => decide (i ∈ t)),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hi => ⟨List.mem_toFinset.mp (hts hi), hi⟩⟩

/-- The raw pool-indexed block search: the first candidate set (in
`poolCands` order) passing `poolTest`. A single `List.find?`, no choice,
`#eval`-able — the pool twin of `egzBlockData`. -/
def poolBlockData {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    Option (Finset (Fin M)) :=
  (poolCands l).find? (poolTest f)

/-- **Soundness of the raw pool search.** Every `t` returned by
`poolBlockData` is a valid block witness *inside the pool*: `t ⊆ l.toFinset`
(it is the `toFinset` of a sublist of `l`, and `Sublist.subset` +
`List.mem_toFinset` put every element in the pool), `#t = p` and
`∑ i ∈ t, f i = 0` (the found test was `true`). -/
theorem poolBlockData_spec {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M))
    {t : Finset (Fin M)} (h : poolBlockData f l = some t) :
    t ⊆ l.toFinset ∧ t.card = p ∧ ∑ i ∈ t, f i = 0 := by
  simp only [poolBlockData] at h
  obtain ⟨hcard, hsum⟩ := (poolTest_iff f t).mp (List.find?_some h)
  refine ⟨?_, hcard, hsum⟩
  obtain ⟨u, hu, hut⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  intro i hi
  have his : i ∈ u.toFinset := by rw [hut]; exact hi
  exact List.mem_toFinset.mpr ((List.mem_sublists.mp hu).subset (by
    simpa using his))

/-- **Completeness of the raw pool search, threshold-free.** If *any*
`p`-element zero-sum subset of the pool exists, then `poolBlockData` returns
`some`: the witness itself is a candidate (`mem_poolCands`) and passes the
test, so `find?` cannot miss it. -/
theorem poolBlockData_isSome_of_exists {M p : ℕ} (f : Fin M → ZMod p)
    (l : List (Fin M))
    (h : ∃ t ⊆ l.toFinset, t.card = p ∧ ∑ i ∈ t, f i = 0) :
    (poolBlockData f l).isSome = true := by
  obtain ⟨t, hsub, hcard, hsum⟩ := h
  show ((poolCands l).find? (poolTest f)).isSome = true
  exact List.find?_isSome.mpr ⟨t, mem_poolCands hsub,
    (poolTest_iff f t).mpr ⟨hcard, hsum⟩⟩

/-- **The extraction half.** A successful pool search certifies the existence
statement — the missing direction for the iff below. -/
theorem exists_of_poolBlockData {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M))
    (h : (poolBlockData f l).isSome = true) :
    ∃ t ⊆ l.toFinset, t.card = p ∧ ∑ i ∈ t, f i = 0 := by
  rcases hout : poolBlockData f l with _ | t
  · rw [hout] at h; simp at h
  · exact ⟨t, (poolBlockData_spec f l hout).1, (poolBlockData_spec f l hout).2.1,
      (poolBlockData_spec f l hout).2.2⟩

/-- **The computational equivalent at the pool level.** A `p`-element
zero-sum subset of the pool exists *iff* the raw pool search returns `some` —
at any pool, with or without any window hypothesis. -/
theorem poolBlockData_isSome_iff {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    (∃ t ⊆ l.toFinset, t.card = p ∧ ∑ i ∈ t, f i = 0) ↔
      (poolBlockData f l).isSome = true :=
  ⟨poolBlockData_isSome_of_exists f l, exists_of_poolBlockData f l⟩

/-- **The raw-level iff for the round-14 searcher** (assembled here for the
bridge; round 14 stated the iff at the decorated level only). -/
theorem egzBlockData_isSome_iff {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    (∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, f i = 0) ↔ (egzBlockData f s).isSome = true := by
  refine ⟨egzBlockData_isSome_of_exists f s, fun h => ?_⟩
  rcases hout : egzBlockData f s with _ | t
  · rw [hout] at h; simp at h
  · exact ⟨t, (egzBlockData_spec f s hout).1, (egzBlockData_spec f s hout).2.1,
      (egzBlockData_spec f s hout).2.2⟩

/-- **The equivalence/bridge between the two searchers.** On the same pool —
the pool list `l` against the pool finset `l.toFinset` — the pool-indexed
search and the round-14 boolean-vector search succeed on exactly the same
inputs: both are equivalent to the existence statement. What differs is the
*enumeration base* (`2 ^ #l` versus `2 ^ M`), which the traversal theorems
below pin. -/
theorem poolBlockData_isSome_iff_egzBlockData {M p : ℕ} (f : Fin M → ZMod p)
    (l : List (Fin M)) :
    (poolBlockData f l).isSome = true ↔ (egzBlockData f l.toFinset).isSome = true :=
  (poolBlockData_isSome_iff f l).symm.trans (egzBlockData_isSome_iff f l.toFinset)

/-- The executed test count of one raw pool search — the pool twin of
`egzScanTests`: the failing `takeWhile` prefix plus the deciding test,
charged `1` exactly when the scan hits. -/
def poolScanTests {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) : ℕ :=
  ((poolCands l).takeWhile (fun t => !poolTest f t)).length +
    (if (poolCands l).any (poolTest f) then 1 else 0)

/-- **The per-scan pool traversal bound.** One raw pool search tests at most
`2 ^ l.length` candidate sets (`takeWhile_scan_le` over `poolCands`, whose
length `poolCands_length` pins at exactly `2 ^ l.length`). This is the round's
headline improvement over `egzScanTests_le`: the base is the **pool**, not
the ambient `M`. -/
theorem poolScanTests_le {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    poolScanTests f l ≤ 2 ^ l.length := by
  rw [poolScanTests, ← poolCands_length l]
  exact takeWhile_scan_le (poolTest f) (poolCands l)

/-- **The statement-faced pool traversal bound.** For a duplicate-free pool list
`l` (so `#l.toFinset = #l`), one pool search tests at most `2 ^ #pool`
candidates — the target shape of the round: the traversal depends on the
pool size, not on the ambient index type. -/
theorem poolScanTests_le_card {M p : ℕ} (f : Fin M → ZMod p) {l : List (Fin M)}
    (hl : l.Nodup) : poolScanTests f l ≤ 2 ^ l.toFinset.card := by
  rw [List.toFinset_card_of_nodup hl]
  exact poolScanTests_le f l

/-! ### The arithmetic cost of one test (round 16, main line b) -/

/-- The ring-addition count of one executed `egzBlockTest`: the filtered set
`s.filter (fun i => v i = true)` has that many elements, and the test's
`f`-sum accumulates one `ZMod p` addition per element of the set it sums
over. The count does not depend on the values of `f` — only on the vector's
support inside `s` — hence the `_f` binder (round-15 linter discipline). -/
def egzTestAdds {M p : ℕ} (_f : Fin M → ZMod p) (s : Finset (Fin M))
    (v : Fin M → Bool) : ℕ :=
  (s.filter (fun i => v i = true)).card

/-- One test sums over a subset of the pool: at most `#s` ring additions
(`Finset.card_filter_le`). -/
theorem egzTestAdds_le {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M))
    (v : Fin M → Bool) : egzTestAdds f s v ≤ s.card :=
  Finset.card_filter_le s (fun i => v i = true)

/-- The loose ambient bound: one test costs at most `M` ring additions
(every subset of `s ⊆ univ` has at most `#(Fin M) = M` elements). This is
the version the product bound below consumes. -/
theorem egzTestAdds_le' {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M))
    (v : Fin M → Bool) : egzTestAdds f s v ≤ M := by
  have h1 : s.card ≤ Fintype.card (Fin M) := Finset.card_le_univ s
  rw [Fintype.card_fin] at h1
  have h2 := egzTestAdds_le f s v
  omega

/-- Generic helper: a list of counts, each bounded by `B`, sums to at most
`l.length * B` — the product shape of "traversal × per-test cost" for the
prefix of a scan. -/
theorem sum_map_le_length_mul {α : Type*} (g : α → ℕ) (B : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, g x ≤ B) → (l.map g).sum ≤ l.length * B := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a as ih =>
      intro h
      have h1 : g a ≤ B := h a (by simp)
      have h2 := ih (fun x hx => h x (by simp [hx]))
      have hrw : (as.length + 1) * B = as.length * B + B := by ring
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- The executed ring-addition count of one raw block search: the per-test
addition counts (`egzTestAdds`) summed over the failing `takeWhile` prefix,
plus the deciding test's own count (charged exactly when the scan hits, via
`find?`). The instrumented twin of `egzScanTests` — same matches, same
discriminants, counting additions instead of tests. -/
def egzScanAdds {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) : ℕ :=
  (((allBools M).takeWhile (fun v => !egzBlockTest f s v)).map
      (egzTestAdds f s)).sum +
    (match (allBools M).find? (egzBlockTest f s) with
      | some v => egzTestAdds f s v
      | none => 0)

/-- **The product bound: one scan costs ≤ traversal × per-test cost.** The
addition count of one raw block search is at most `egzScanTests f s * M`:
the prefix sum is bounded by prefix-length × `M`
(`sum_map_le_length_mul` with `egzTestAdds_le'`), and the deciding test adds
at most `M` more — matching the `if … then 1 else 0` charge of
`egzScanTests` one-to-one. -/
theorem egzScanAdds_le_tests {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    egzScanAdds f s ≤ egzScanTests f s * M := by
  simp only [egzScanAdds, egzScanTests]
  have hsum := sum_map_le_length_mul (egzTestAdds f s) M
    ((allBools M).takeWhile (fun v => !egzBlockTest f s v))
    (fun v _ => egzTestAdds_le' f s v)
  rcases hfind : (allBools M).find? (egzBlockTest f s) with _ | v
  · have hany : (allBools M).any (egzBlockTest f s) = false := by
      refine List.any_eq_false.mpr fun x hx hxtest => ?_
      have hsome : ((allBools M).find? (egzBlockTest f s)).isSome = true :=
        List.find?_isSome.mpr ⟨x, hx, hxtest⟩
      rw [hfind] at hsome
      simp at hsome
    have hite : (if (allBools M).any (egzBlockTest f s) then 1 else 0) = 0 := by
      simp [hany]
    show (((allBools M).takeWhile (fun v => !egzBlockTest f s v)).map
        (egzTestAdds f s)).sum + 0 ≤
      (((allBools M).takeWhile (fun v => !egzBlockTest f s v)).length +
        (if (allBools M).any (egzBlockTest f s) then 1 else 0)) * M
    rw [hite]
    simp only [Nat.add_zero]
    omega
  · have hany : (allBools M).any (egzBlockTest f s) = true :=
      List.any_eq_true.mpr ⟨v, List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
    have hv : egzTestAdds f s v ≤ M := egzTestAdds_le' f s v
    have hite : (if (allBools M).any (egzBlockTest f s) then 1 else 0) = 1 := by
      simp [hany]
    show (((allBools M).takeWhile (fun v => !egzBlockTest f s v)).map
        (egzTestAdds f s)).sum + egzTestAdds f s v ≤
      (((allBools M).takeWhile (fun v => !egzBlockTest f s v)).length +
        (if (allBools M).any (egzBlockTest f s) then 1 else 0)) * M
    rw [hite]
    have hrw : (((allBools M).takeWhile (fun v => !egzBlockTest f s v)).length + 1) * M =
        ((allBools M).takeWhile (fun v => !egzBlockTest f s v)).length * M + M := by ring
    omega

/-- **The per-scan arithmetic bound.** One raw block search executes at most
`2 ^ M * M` ring additions in `ZMod p` (the product bound composed with
`egzScanTests_le`) — the formal version of the round-14 informal ledger's
"`≤ 2 ^ M · M` additions per block". -/
theorem egzScanAdds_le {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    egzScanAdds f s ≤ 2 ^ M * M :=
  calc egzScanAdds f s ≤ egzScanTests f s * M := egzScanAdds_le_tests f s
    _ ≤ 2 ^ M * M := Nat.mul_le_mul_right M (egzScanTests_le f s)

/-- The executed ring-addition count of the whole raw peeling: the sum of
the per-round scan counts along the `egzPeelData` recursion — the
instrumented twin of `egzPeelTests`, counting additions instead of tests. -/
def egzPeelAdds {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    (k : ℕ) → ℕ
  | 0 => 0
  | k + 1 =>
    match egzBlockData f s with
    | none => egzScanAdds f s
    | some t₀ => egzScanAdds f s + egzPeelAdds f (s \ t₀) k

/-- **The k-round arithmetic bound.** The raw peeling executes at most
`k * 2 ^ M * M` ring additions in total — the product bound per round
(`egzScanAdds_le`), summed along the recursion (`egzPeelTests_le`'s
induction). This formalizes the informal `≤ k · 2^M · M` line of the
round-15 ledger. -/
theorem egzPeelAdds_le {M p : ℕ} (f : Fin M → ZMod p) (s : Finset (Fin M)) :
    ∀ (k : ℕ), egzPeelAdds f s k ≤ k * 2 ^ M * M := by
  intro k
  induction k generalizing s with
  | zero => simp only [egzPeelAdds]; omega
  | succ k ih =>
      simp only [egzPeelAdds]
      rcases hout : egzBlockData f s with _ | t₀
      · show egzScanAdds f s ≤ (k + 1) * 2 ^ M * M
        have h1 := egzScanAdds_le f s
        have h2 : (k + 1) * 2 ^ M * M = k * 2 ^ M * M + 2 ^ M * M := by ring
        omega
      · show egzScanAdds f s + egzPeelAdds f (s \ t₀) k ≤ (k + 1) * 2 ^ M * M
        have h1 := egzScanAdds_le f s
        have h2 := ih (s \ t₀)
        have h3 : (k + 1) * 2 ^ M * M = k * 2 ^ M * M + 2 ^ M * M := by ring
        omega

/-- The ring-addition count of one executed `poolTest`: the test sums over
the candidate set `t` itself (no inner filter), so the count is `#t` —
again independent of the values of `f` (`_f` binder). -/
def poolTestAdds {M p : ℕ} (_f : Fin M → ZMod p) (t : Finset (Fin M)) : ℕ := t.card

/-- One pool test on the pool list `l` costs at most `#l` ring additions:
every candidate is the `toFinset` of a sublist, and both `toFinset_card_le`
and `Sublist.length_le` squeeze its cardinality under the pool length. -/
theorem poolTestAdds_le {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M))
    {t : Finset (Fin M)} (ht : t ∈ poolCands l) : poolTestAdds f t ≤ l.length := by
  obtain ⟨u, hu, hut⟩ := List.mem_map.mp ht
  simp only [poolTestAdds]
  rw [← hut]
  exact (List.toFinset_card_le u).trans (List.mem_sublists.mp hu).length_le

/-- The executed ring-addition count of one raw pool search (the instrumented
twin of `poolScanTests`). -/
def poolScanAdds {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) : ℕ :=
  (((poolCands l).takeWhile (fun t => !poolTest f t)).map (poolTestAdds f)).sum +
    (match (poolCands l).find? (poolTest f) with
      | some t => poolTestAdds f t
      | none => 0)

/-- **The pool product bound: one pool scan costs ≤ traversal × per-test
cost.** The addition count of one raw pool search is at most
`poolScanTests f l * l.length` — the pool twin of `egzScanAdds_le_tests`
(per-test cost `≤ #pool` by `poolTestAdds_le` on every candidate of the
prefix, via `List.takeWhile_subset`). -/
theorem poolScanAdds_le_tests {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    poolScanAdds f l ≤ poolScanTests f l * l.length := by
  simp only [poolScanAdds, poolScanTests]
  have hsum := sum_map_le_length_mul (poolTestAdds f) l.length
    ((poolCands l).takeWhile (fun t => !poolTest f t))
    (fun t ht => poolTestAdds_le f l (List.takeWhile_subset _ ht))
  rcases hfind : (poolCands l).find? (poolTest f) with _ | t
  · have hany : (poolCands l).any (poolTest f) = false := by
      refine List.any_eq_false.mpr fun x hx hxtest => ?_
      have hsome : ((poolCands l).find? (poolTest f)).isSome = true :=
        List.find?_isSome.mpr ⟨x, hx, hxtest⟩
      rw [hfind] at hsome
      simp at hsome
    have hite : (if (poolCands l).any (poolTest f) then 1 else 0) = 0 := by
      simp [hany]
    show (((poolCands l).takeWhile (fun t => !poolTest f t)).map
        (poolTestAdds f)).sum + 0 ≤
      (((poolCands l).takeWhile (fun t => !poolTest f t)).length +
        (if (poolCands l).any (poolTest f) then 1 else 0)) * l.length
    rw [hite]
    simp only [Nat.add_zero]
    omega
  · have hany : (poolCands l).any (poolTest f) = true :=
      List.any_eq_true.mpr ⟨t, List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
    have ht : poolTestAdds f t ≤ l.length :=
      poolTestAdds_le f l (List.mem_of_find?_eq_some hfind)
    have hite : (if (poolCands l).any (poolTest f) then 1 else 0) = 1 := by
      simp [hany]
    show (((poolCands l).takeWhile (fun t => !poolTest f t)).map
        (poolTestAdds f)).sum + poolTestAdds f t ≤
      (((poolCands l).takeWhile (fun t => !poolTest f t)).length +
        (if (poolCands l).any (poolTest f) then 1 else 0)) * l.length
    rw [hite]
    have hrw : (((poolCands l).takeWhile (fun t => !poolTest f t)).length + 1) *
        l.length =
        ((poolCands l).takeWhile (fun t => !poolTest f t)).length * l.length +
          l.length := by ring
    omega

/-- **The pool arithmetic bound.** One raw pool search executes at most
`2 ^ l.length * l.length` ring additions — the pool version of
`egzScanAdds_le`: traversal `≤ 2 ^ #pool` (`poolScanTests_le`) × per-test
cost `≤ #pool`. -/
theorem poolScanAdds_le {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    poolScanAdds f l ≤ 2 ^ l.length * l.length :=
  calc poolScanAdds f l ≤ poolScanTests f l * l.length :=
      poolScanAdds_le_tests f l
    _ ≤ 2 ^ l.length * l.length :=
      Nat.mul_le_mul_right _ (poolScanTests_le f l)

/-- The executed ring-addition count of the whole pool peeling — the pool
twin of `egzPeelAdds`: the per-round `poolScanAdds` summed along the
`poolPeelData` recursion. -/
def poolPeelAdds {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    (k : ℕ) → ℕ
  | 0 => 0
  | k + 1 =>
    match poolBlockData f l with
    | none => poolScanAdds f l
    | some t₀ =>
      poolScanAdds f l +
        poolPeelAdds f (l.filter (fun i => !(decide (i ∈ t₀)))) k

/-- **The pool k-round arithmetic bound.** The pool peeling executes at most
`k * 2 ^ #pool * #pool` ring additions in total — the pool version of the
k-round product bound: per round `≤ 2 ^ #pool * #pool` (`poolScanAdds_le`,
monotone in the pool length since filtering only shortens), summed over the
recursion. -/
theorem poolPeelAdds_le {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    ∀ (k : ℕ), poolPeelAdds f l k ≤ k * 2 ^ l.length * l.length := by
  intro k
  induction k generalizing l with
  | zero => simp only [poolPeelAdds]; omega
  | succ k ih =>
      simp only [poolPeelAdds]
      rcases hout : poolBlockData f l with _ | t₀
      · show poolScanAdds f l ≤ (k + 1) * 2 ^ l.length * l.length
        have h1 := poolScanAdds_le f l
        have h2 : (k + 1) * 2 ^ l.length * l.length =
            k * 2 ^ l.length * l.length + 2 ^ l.length * l.length := by ring
        omega
      · show poolScanAdds f l +
          poolPeelAdds f (l.filter (fun i => !(decide (i ∈ t₀)))) k ≤
          (k + 1) * 2 ^ l.length * l.length
        have hf : (l.filter (fun i => !(decide (i ∈ t₀)))).length ≤ l.length :=
          List.length_filter_le _ l
        have h1 : poolScanAdds f l ≤ 2 ^ l.length * l.length :=
          poolScanAdds_le f l
        have h2 : poolPeelAdds f (l.filter (fun i => !(decide (i ∈ t₀)))) k ≤
            k * 2 ^ l.length * l.length := by
          have hih := ih (l.filter (fun i => !(decide (i ∈ t₀))))
          have hpow : 2 ^ (l.filter (fun i => !(decide (i ∈ t₀)))).length ≤
              2 ^ l.length := Nat.pow_le_pow_right (by omega) hf
          have hmul1 : k * 2 ^ (l.filter (fun i => !(decide (i ∈ t₀)))).length ≤
              k * 2 ^ l.length := Nat.mul_le_mul_left k hpow
          have hmul2 : k * 2 ^ (l.filter (fun i => !(decide (i ∈ t₀)))).length *
              (l.filter (fun i => !(decide (i ∈ t₀)))).length ≤
              k * 2 ^ l.length * l.length :=
            Nat.mul_le_mul hmul1 hf
          omega
        have h3 : (k + 1) * 2 ^ l.length * l.length =
            k * 2 ^ l.length * l.length + 2 ^ l.length * l.length := by ring
        omega

/-! ### The pool-shrinking peeling (round 16, main line c) -/

/-- The pool-remainder identity: filtering the pool list by non-membership in
the claimed block `t₀` reads, as a finset, exactly as the pool minus `t₀`
(membership on both sides: `List.mem_toFinset` through `List.mem_filter`,
the boolean negation through `Bool.not_eq_true'` and
`decide_eq_false_iff_not`). -/
theorem toFinset_filter_notMem {M : ℕ} {l : List (Fin M)} {t₀ : Finset (Fin M)} :
    (l.filter (fun i => !(decide (i ∈ t₀)))).toFinset = l.toFinset \ t₀ := by
  ext i
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff,
    Bool.not_eq_true', decide_eq_false_iff_not]

/-- **The per-round shrink identity.** A duplicate-free pool list loses
exactly `#t₀` entries when the claimed block `t₀ ⊆ l.toFinset` is filtered
out: the remainder's `toFinset` is `l.toFinset \ t₀`
(`toFinset_filter_notMem`), both sides' cardinalities are their lengths
(`toFinset_card_of_nodup`, preserved by `Nodup.filter`), and
`card_sdiff_of_subset` closes the arithmetic. This is what makes the peel's
enumeration base genuinely *decrease* by the block size every round. -/
theorem length_filter_pool {M : ℕ} {l : List (Fin M)} (hl : l.Nodup)
    {t₀ : Finset (Fin M)} (htsub : t₀ ⊆ l.toFinset) :
    (l.filter (fun i => !(decide (i ∈ t₀)))).length = l.length - t₀.card := by
  have h1 : (l.filter (fun i => !(decide (i ∈ t₀)))).Nodup := List.Nodup.filter _ hl
  rw [← List.toFinset_card_of_nodup h1, toFinset_filter_notMem,
    ← List.toFinset_card_of_nodup hl, Finset.card_sdiff_of_subset htsub]

/-- The raw pool-indexed peeling search: `k` rounds of the pool searcher over
the *shrinking pool list* — round 1 scans `l`, round `j + 1` scans the
remainder after filtering out the block the previous round claimed. A failing
round aborts with `none`; the family is assembled by `Fin.snoc` (the
`egzPeelData` convention). No choice, `#eval`-able — and unlike `egzPeelData`
the per-round enumeration base is the *current pool*, not the ambient `M`. -/
def poolPeelData {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    (k : ℕ) → Option ((i : Fin k) → Finset (Fin M))
  | 0 => some (fun i => i.elim0)
  | k + 1 =>
    match poolBlockData f l with
    | none => none
    | some t₀ =>
      match poolPeelData f (l.filter (fun i => !(decide (i ∈ t₀)))) k with
      | none => none
      | some t' => some (Fin.snoc t' t₀)

/-- **Soundness of the raw pool peeling.** Every family returned by
`poolPeelData` is a valid k-block supply inside the pool: pairwise disjoint,
each block of size `p` with `f`-sum zero, each inside `l.toFinset`. The
`egzPeelData_spec` induction with each round certified by
`poolBlockData_spec`, the recursive blocks living in the remainder
`l.toFinset \ t₀` (`toFinset_filter_notMem`) — inside the pool and disjoint
from `t₀` since the difference is. -/
theorem poolPeelData_spec {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    ∀ (k : ℕ) (t : Fin k → Finset (Fin M)), poolPeelData f l k = some t →
      Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k)) t ∧
        (∀ i, (t i).card = p) ∧ (∀ i, ∑ x ∈ t i, f x = 0) ∧ (∀ i, t i ⊆ l.toFinset) := by
  intro k
  induction k generalizing l with
  | zero =>
    intro t h
    have ht : (fun i => i.elim0) = t := Option.some.inj h
    subst ht
    exact ⟨fun a _ _ _ _ => a.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ k ih =>
    intro t h
    simp only [poolPeelData] at h
    rcases hout : poolBlockData f l with _ | u₀
    · rw [hout] at h; simp at h
    · simp only [hout] at h
      rcases hrec : poolPeelData f (l.filter (fun i => !(decide (i ∈ u₀)))) k with _ | t'
      · rw [hrec] at h; simp at h
      · simp only [hrec] at h
        have hte : Fin.snoc t' u₀ = t := Option.some.inj h
        subst hte
        obtain ⟨hdisj', hcard', hsum', hsub'⟩ :=
          ih (l.filter (fun i => !(decide (i ∈ u₀)))) t' hrec
        obtain ⟨hu₀s, hu₀card, hu₀sum⟩ := poolBlockData_spec f l hout
        have hpool : (l.filter (fun i => !(decide (i ∈ u₀)))).toFinset =
            l.toFinset \ u₀ := toFinset_filter_notMem
        have hsub2 : ∀ i, t' i ⊆ l.toFinset \ u₀ :=
          fun i => by rw [← hpool]; exact hsub' i
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a _ b _ hab
          rw [Function.onFun_apply]
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hdisj' (Finset.mem_coe.mpr (Finset.mem_univ a'))
                (Finset.mem_coe.mpr (Finset.mem_univ b'))
                (fun he => hab (congrArg Fin.castSucc he))
            · rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact Finset.disjoint_of_subset_left (hsub2 a') Finset.sdiff_disjoint
          · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · rw [Fin.snoc_last, Fin.snoc_castSucc]
              exact (Finset.disjoint_of_subset_left (hsub2 b')
                Finset.sdiff_disjoint).symm
            · exact absurd rfl hab
        · intro a
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc]; exact hcard' a'
          · rw [Fin.snoc_last]; exact hu₀card
        · intro a
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc]; exact hsum' a'
          · rw [Fin.snoc_last]; exact hu₀sum
        · intro a
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc]; exact (hsub2 a').trans Finset.sdiff_subset
          · rw [Fin.snoc_last]; exact hu₀s

/-- **Completeness of the raw pool peeling at the supply window.** For a
duplicate-free pool list, at `k * (2 * p - 1) ≤ #l.toFinset` the pool peeling
returns `some` — the `egzPeelData_isSome` induction with the search in the
pool: each round's pool search succeeds (Mathlib's composite
`ZMod.erdos_ginzburg_ziv` through `poolBlockData_isSome_of_exists`), the
found block claims exactly `p` pool members, and the remainder — of
cardinality `#pool − p`, by `toFinset_filter_notMem` and
`card_sdiff_of_subset` — still carries the remaining budget. The `Nodup`
hypothesis is what identifies the pool *list* with the pool *finset*; it is
preserved by `List.Nodup.filter` along the recursion (hence the per-round
re-introduction below, mirroring the round-15 generalizing pattern). -/
theorem poolPeelData_isSome {M p : ℕ} (f : Fin M → ZMod p) :
    ∀ (k : ℕ) (l : List (Fin M)), l.Nodup →
      k * (2 * p - 1) ≤ l.toFinset.card → (poolPeelData f l k).isSome = true := by
  intro k
  induction k with
  | zero => intro l _ _; rfl
  | succ k ih =>
      intro l hl hs
      have hone : 1 * (2 * p - 1) ≤ (k + 1) * (2 * p - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsEGZ : 2 * p - 1 ≤ l.toFinset.card := by simpa using hone.trans hs
      obtain ⟨w, hws, hwcard, hwsum⟩ := ZMod.erdos_ginzburg_ziv (s := l.toFinset) f hsEGZ
      have hdata : (poolBlockData f l).isSome = true :=
        poolBlockData_isSome_of_exists f l ⟨w, hws, hwcard, hwsum⟩
      simp only [poolPeelData]
      rcases hout : poolBlockData f l with _ | u₀
      · rw [hout] at hdata; simp at hdata
      · have hu := poolBlockData_spec f l hout
        have hkey : k * (2 * p - 1) + p ≤ (k + 1) * (2 * p - 1) := by
          have hrw : (k + 1) * (2 * p - 1) = k * (2 * p - 1) + (2 * p - 1) := by ring
          rw [hrw]
          exact Nat.add_le_add_left (show p ≤ 2 * p - 1 by omega) _
        have hcardL : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
        have hs' : k * (2 * p - 1) ≤
            (l.filter (fun i => !(decide (i ∈ u₀)))).toFinset.card := by
          rw [toFinset_filter_notMem, Finset.card_sdiff_of_subset hu.1, hcardL]
          omega
        have hrec := ih (l.filter (fun i => !(decide (i ∈ u₀))))
          (List.Nodup.filter _ hl) hs'
        show (match poolPeelData f (l.filter (fun i => !(decide (i ∈ u₀)))) k with
          | none => (none : Option (Fin (k + 1) → Finset (Fin M)))
          | some t' => some (Fin.snoc t' u₀)).isSome = true
        rcases hrecout : poolPeelData f (l.filter (fun i => !(decide (i ∈ u₀)))) k with _ | t'
        · rw [hrecout] at hrec; simp at hrec
        · rfl

/-- The executed test count of the whole pool peeling: the sum of the
per-round pool-scan counts along the recursion — the instrumented twin of
`poolPeelData` (same matches on the same discriminants), mirroring
`egzPeelTests`. -/
def poolPeelTests {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    (k : ℕ) → ℕ
  | 0 => 0
  | k + 1 =>
    match poolBlockData f l with
    | none => poolScanTests f l
    | some t₀ =>
      poolScanTests f l + poolPeelTests f (l.filter (fun i => !(decide (i ∈ t₀)))) k

/-- **The floor total-traversal bound of the pool peeling.** The pool peeling
tests at most `k * 2 ^ l.length` candidates — one full *pool* enumeration per
round (`poolScanTests_le`; filtering only shortens the pool list, so every
round's base stays under the initial one). Already strictly better-shaped
than `egzPeelTests_le`'s `k * 2 ^ M` when the pool is smaller than the
ambient index type — and no `Nodup` hypothesis is needed for this floor. -/
theorem poolPeelTests_le {M p : ℕ} (f : Fin M → ZMod p) (l : List (Fin M)) :
    ∀ (k : ℕ), poolPeelTests f l k ≤ k * 2 ^ l.length := by
  intro k
  induction k generalizing l with
  | zero => simp only [poolPeelTests]; omega
  | succ k ih =>
      simp only [poolPeelTests]
      rcases hout : poolBlockData f l with _ | t₀
      · show poolScanTests f l ≤ (k + 1) * 2 ^ l.length
        have h1 := poolScanTests_le f l
        have h2 : (k + 1) * 2 ^ l.length = k * 2 ^ l.length + 2 ^ l.length := by ring
        omega
      · show poolScanTests f l +
          poolPeelTests f (l.filter (fun i => !(decide (i ∈ t₀)))) k ≤
          (k + 1) * 2 ^ l.length
        have h1 : poolScanTests f l ≤ 2 ^ l.length := poolScanTests_le f l
        have h2 : poolPeelTests f (l.filter (fun i => !(decide (i ∈ t₀)))) k ≤
            k * 2 ^ l.length := by
          have hf : (l.filter (fun i => !(decide (i ∈ t₀)))).length ≤ l.length :=
            List.length_filter_le _ l
          have hih := ih (l.filter (fun i => !(decide (i ∈ t₀))))
          have hpow : 2 ^ (l.filter (fun i => !(decide (i ∈ t₀)))).length ≤ 2 ^ l.length :=
            Nat.pow_le_pow_right (by omega) hf
          have hmul : k * 2 ^ (l.filter (fun i => !(decide (i ∈ t₀)))).length ≤
              k * 2 ^ l.length := Nat.mul_le_mul_left k hpow
          omega
        have h3 : (k + 1) * 2 ^ l.length = k * 2 ^ l.length + 2 ^ l.length := by ring
        omega

/-- **The shrinking-pool traversal bound.** For a duplicate-free pool, the
pool peeling tests at most `∑ j ∈ range k, 2 ^ (#pool − j * p)` candidates:
round `j + 1` enumerates a pool of size `#pool − j * p`, because each round
removes exactly `p` pool members (`length_filter_pool` — the found block has
size `p` and lies in the pool). This is the formal "sum of `2 ^ #pool_i`
over shrinking pools" that round 15 could only state as *not what its shell
executes* — the pool-indexed enumeration now runs it. -/
theorem poolPeelTests_le_sum {M p : ℕ} (f : Fin M → ZMod p) :
    ∀ (k : ℕ) (l : List (Fin M)), l.Nodup →
      poolPeelTests f l k ≤ ∑ j ∈ Finset.range k, 2 ^ (l.length - j * p) := by
  intro k
  induction k with
  | zero => intro l _; simp only [poolPeelTests]; simp
  | succ k ih =>
      intro l hl
      simp only [poolPeelTests]
      rcases hout : poolBlockData f l with _ | t₀
      · show poolScanTests f l ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ (l.length - j * p)
        have h1 : poolScanTests f l ≤ 2 ^ l.length := poolScanTests_le f l
        rw [Finset.sum_range_succ']
        have h0 : 2 ^ (l.length - 0 * p) = 2 ^ l.length := by simp
        rw [h0]
        have hnneg : 0 ≤ ∑ j ∈ Finset.range k, 2 ^ (l.length - (j + 1) * p) :=
          Finset.sum_nonneg (fun j _ => Nat.zero_le _)
        omega
      · obtain ⟨hu₀s, hu₀card, _⟩ := poolBlockData_spec f l hout
        have hlen : (l.filter (fun i => !(decide (i ∈ t₀)))).length =
            l.length - t₀.card := length_filter_pool hl hu₀s
        show poolScanTests f l +
            poolPeelTests f (l.filter (fun i => !(decide (i ∈ t₀)))) k ≤
            ∑ j ∈ Finset.range (k + 1), 2 ^ (l.length - j * p)
        have h1 : poolScanTests f l ≤ 2 ^ l.length := poolScanTests_le f l
        have h2 := ih (l.filter (fun i => !(decide (i ∈ t₀)))) (List.Nodup.filter _ hl)
        have hre : ∑ j ∈ Finset.range k,
            2 ^ ((l.filter (fun i => !(decide (i ∈ t₀)))).length - j * p) =
            ∑ j ∈ Finset.range k, 2 ^ (l.length - (j + 1) * p) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hj : (j + 1) * p = p + j * p := by ring
          omega
        rw [Finset.sum_range_succ']
        have h0 : 2 ^ (l.length - 0 * p) = 2 ^ l.length := by simp
        rw [h0]
        rw [hre] at h2
        omega

/-- **The geometric-sum closure bound** (generic helper): for step `p ≥ 1`
and a *fitting* horizon (`k * p ≤ n + p`, i.e. the `k` steps of size `p`
fit into `n` up to one boundary slack),
`∑ j < k, 2 ^ (n - j * p) + 2 ^ (n + 1 - k * p) ≤ 2 ^ (n + 1)` — the
truncated-ℕ form of the geometric series estimate: each step of size `p ≥ 1`
at most halves the remaining budget, so the total is one doubling of the
head. Induction on `k`: the new head `2 ^ (n - k * p)` and the new tail
`2 ^ (n + 1 - (k + 1) * p)` are together at most the old tail `2 ^ (n + 1 -
k * p)` (the new tail's exponent is the smaller one — `Nat.pow_le_pow_right`
over an `omega` exponent comparison along the `k * p` atom — and
`2 ^ (n + 1 - k * p) = 2 ^ (n - k * p) + 2 ^ (n - k * p)` by `Nat.pow_succ`,
the no-truncation regime being exactly what `k * p ≤ n` buys). The fitting
hypothesis is load-bearing: without it the truncated exponents clamp at `0`
and each late round contributes `2 ^ 0 = 1`, so no `k`-independent bound
exists — the supply window `k * (2 * p - 1) ≤ #pool` implies it (`p ≥ 1`
gives `2 * p - 1 ≥ p`, so `k * p ≤ k * (2 * p - 1) ≤ #pool`). -/
theorem two_pow_range_sum_le (n p : ℕ) (hp : 1 ≤ p) :
    ∀ (k : ℕ), k * p ≤ n + p →
      (∑ j ∈ Finset.range k, 2 ^ (n - j * p)) + 2 ^ (n + 1 - k * p) ≤
        2 ^ (n + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hfit
      have hlink : (k + 1) * p = p + k * p := by ring
      have hfitk : k * p ≤ n + p := by omega
      have hkn : k * p ≤ n := by omega
      have ih' := ih hfitk
      have hA : n + 1 - k * p = (n - k * p) + 1 := by omega
      have hEpow : 2 ^ (n + 1 - (k + 1) * p) ≤ 2 ^ (n - k * p) := by
        refine Nat.pow_le_pow_right (n := 2) (by omega) ?_
        omega
      have hsplit : 2 ^ (n + 1 - k * p) = 2 ^ (n - k * p) + 2 ^ (n - k * p) := by
        rw [hA, Nat.pow_succ]; omega
      rw [Finset.sum_range_succ]
      omega

/-- **The k-independent pool-peeling traversal bound.** For a duplicate-free
pool, block size `p ≥ 1`, and a fitting block count (`k * p ≤ #pool + p`,
implied by the supply window `k * (2 * p - 1) ≤ #pool`), the whole `k`-round
pool peeling tests at most `2 ^ (#pool + 1)` candidates — *independent of the
block count*: the shrinking sum of `poolPeelTests_le_sum` is closed by
`two_pow_range_sum_le`. This is the formal payoff of the pool-indexed
enumeration: the greedy peel's total traversal is one doubling of the
*initial* pool, no matter how many blocks it supplies. -/
theorem poolPeelTests_le_two {M p : ℕ} (f : Fin M → ZMod p) {l : List (Fin M)}
    (hl : l.Nodup) (hp : 1 ≤ p) (k : ℕ) (hfit : k * p ≤ l.length + p) :
    poolPeelTests f l k ≤ 2 ^ (l.length + 1) := by
  have h1 := poolPeelTests_le_sum f k l hl
  have h2 := two_pow_range_sum_le l.length p hp k hfit
  exact h1.trans ((Nat.le_add_right _ _).trans h2)


end QuantumAlgorithmResearch.FiniteFieldZeroSum

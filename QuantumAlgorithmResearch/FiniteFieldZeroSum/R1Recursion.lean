module

public import QuantumAlgorithmResearch.FiniteFieldZeroSum.Basic

/-!
# R1 first block: the recursion state machine and single-step merge cost ledger

Problem statement as recorded in the research draft of the source repository,
route R1 ("coefficient elimination by a uniform recursion"). Rounds 3 and 4
formalized the certified *merge steps* of that recursion as free-standing
combinators — the opposite-sums and equal-sums bridges
`zeroSum_of_opposite_sums` / `zeroSum_of_equal_sums` (with the disjoint-union
sum transport `sum_biUnion_of_pairwise_disjoint`) and the iterated-EGZ block
supply `exists_pairwise_disjoint_zeroSum_blocks`. This module installs them
into an explicit recursion *state machine* and adds the first cost accounting:
the last item of the problem statement's suggested formalization order (finite-field
vectors, nonempty index sets, disjoint-union summation identities — rounds
1–3 — and now the recursion cost).

* `R1State`: the recursion state — `used`, the set of input indices claimed by
  the recursion so far, and `blocks`, the finite family of live blocks built
  from them.
* `R1NoReuse`: the no-reuse invariant — the live blocks are pairwise disjoint
  (`Set.PairwiseDisjoint … id`) and all lie inside `used` (`⋃ blocks ⊆ used`).
  An index outside `used` has never been touched; every merge step is required
  to absorb blocks disjoint from `used`, which is what makes the emitted
  witnesses of different steps pairwise disjoint.
* `r1NoReuse_empty`: the empty boot state trivially satisfies the invariant.
* `r1Step_opposite` / `r1Step_equal`: the single-step merge lemmas M1/M2 of
  the research draft's cost ledger (Round 3 draft, formalized in Round 10): a
  state satisfying the invariant, plus a fresh opposite-sums pair resp. a
  fresh pairwise-disjoint equal-sums `p`-tuple whose index sets avoid every
  claimed index, merges to a state still satisfying the invariant — with the
  certified zero-sum output of the round-3 bridge returned alongside. This is
  the draft's M1/M2 with the problem statement's "each merge must not reuse original
  indices" obligation carried by the freshness hypothesis.
* `R1Cost` / `r1Cost_step_opposite` / `r1Cost_step_equal`: the cost function
  `#used` — the number of input indices consumed so far — and the single-step
  increment identities: one M1 step adds exactly `#A + #B`, one M2 step
  exactly `∑ k, #(A k)`. Additivity is exactly the no-reuse hypothesis
  (disjointness from `used`), through `Finset.card_union_of_disjoint` and the
  pairwise-disjoint `Finset.card_biUnion`.
* `r1NoReuse_of_pairwise_disjoint` / `exists_r1State_noReuse_of_egz`: the
  supply connection — any pairwise-disjoint block family loads into a
  no-reuse state whose claimed set is exactly the family's union, and the
  round-4 iterated-EGZ supply at `d = 1` therefore constructs an initial
  no-reuse state with `k` blocks of size exactly `p`, zero block sums, claimed
  set inside the input window and of size exactly `k * p`.

## Round 11: multi-step runs and the additive cost ledger

* `R1Emit` / `R1Absorbs` / `R1Run`: the run layer — the emitted witness of a
  step is the union of its block family; the abstract absorb step is exactly
  the state extension shared by M1 and M2 (so the round-10 single-step
  theorems chain directly, via `r1Absorbs_of_opposite` / `r1Absorbs_of_equal`);
  a run is a state sequence whose every step absorbs.
* `r1Step_absorb`: the abstract single-step no-reuse preservation (one proof
  covering both M1 and M2 shapes).
* `r1Run_absorb_noReuse`: the invariant propagates along any finite run.
* `r1Run_emitted_disjoint`: the no-reuse reading of freshness — each step's
  emitted witness is disjoint from the pre-state's claimed set, hence from
  every earlier emission; the emitted witnesses of a run are pairwise
  disjoint.
* `r1Cost_step_absorb` / `r1Run_cost`: the cost ledger is additive along a
  run — final cost = initial cost + the sum of the per-step emitted sizes.
* `r1Run_cost_le` / `r1Run_cost_le_fin`: the monotone accumulation bound —
  the cost never exceeds the size of the index pool the steps live in.
* `r1Cost_boot_egz`: the supply cost bookkeeping — the EGZ boot state costs
  exactly `k * p` claimed indices, all inside the input window.

## Round 12: the termination measure — length bound and the full-load stop

* `r1Emit_nonempty_of_mem`: the bridge from block-level to emission-level
  nonemptiness (a nonempty member block makes the emitted witness nonempty;
  M1's `A` and M2's nonempty union both qualify).
* `r1Run_length_le` / `r1Run_length_le_fin`: the **termination measure** —
  a fresh run whose every emission is nonempty has at most `#s` resp. `M`
  steps: each step adds at least one claimed index, the cost ledger is
  additive, and the cost never exceeds the pool size.
* `r1NoFreshAbsorb_of_used_eq_univ`: the **full-load stop** — at
  `used = univ` no nonempty emission is fresh; the fresh supply of the pool
  is exhausted.
* `r1Run_prestate_ne_univ_of_emits_nonempty` /
  `r1Run_exists_emptyEmit_of_length_lt`: the synthesis — a live run never
  sits at a full state, and a run longer than the pool must contain an
  empty-emission step: within `M` steps the recursion reaches full load or
  stops emitting.
* `egz_supply_budget`: the per-EGZ-peel supply budget, raw side — the EGZ
  boot claims exactly `k * p` indices while its hypothesis consumes
  `k * (2 * p - 1)` raw ones; claimed plus discarded slack `k * (p - 1)`
  is exactly the raw budget.

Usage discipline (mirrored in the workspace README and the research draft,
Rounds 10–12): this module formalizes the state machine, its single-step and
multi-step semantics, the cost *identities* (per-step increments, chain
additivity, the monotone pool bound, the boot ledger of the EGZ supply) and,
since round 12, the *termination measure* for executions with nonempty
emissions (the length bound `k ≤ M` and the full-load stop). **No
per-EGZ-block search cost, no uniform bound on finding the blocks any
strategy absorbs, and no polynomial bound of any kind is claimed** — the
uniform `poly(np)` question of the problem statement remains open, and the two failed
potential functions of the Round 3 draft stay failed.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.FiniteFieldZeroSum

open Finset

/-! ### The recursion state and the no-reuse invariant -/

/-- The state of the R1 recursion. `used` is the set of input indices claimed
by the recursion so far — every index ever absorbed into a block — and
`blocks` is the finite family of live blocks built from them. The no-reuse
discipline is a separate predicate, `R1NoReuse`; the bare structure permits
ill-formed states on purpose, so that the invariant is a hypothesis to state
and prove, not a hidden side condition. -/
structure R1State (ι : Type*) where
  /-- the input indices claimed by the recursion so far -/
  used : Finset ι
  /-- the finite family of live blocks -/
  blocks : Finset (Finset ι)

/-- The no-reuse invariant of an `R1State`: the live blocks are pairwise
disjoint (in Mathlib's preferred `Set.PairwiseDisjoint … id` spelling) and all
of them consist of already-claimed indices (`⋃ blocks ⊆ used`). A merge step
that absorbs only blocks disjoint from `used` preserves the invariant
(`r1Step_opposite`, `r1Step_equal`); since each step's emitted witness is the
union of its absorbed blocks, the invariant is what makes the recursion reuse
no input index. -/
def R1NoReuse {ι : Type*} [DecidableEq ι] (st : R1State ι) : Prop :=
  Set.PairwiseDisjoint (↑st.blocks : Set (Finset ι)) id ∧
    st.blocks.biUnion id ⊆ st.used

/-- The empty boot state of the recursion trivially satisfies the no-reuse
invariant: with no blocks there is nothing to be disjoint from, and the empty
union claims nothing. -/
theorem r1NoReuse_empty {ι : Type*} [DecidableEq ι] :
    R1NoReuse ⟨(∅ : Finset ι), ∅⟩ := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp at ha
  · intro i hi
    simp at hi

/-! ### Single-step merge lemmas M1/M2 (invariant preservation) -/

/-- **M1: the opposite-sums single-step merge.** Given a state satisfying the
no-reuse invariant and a fresh opposite-sums witness — index sets `A`, `B`
with `A` nonempty, `A` and `B` disjoint, `∑ i ∈ A, v i = -∑ i ∈ B, v i`, and
`(A ∪ B)` disjoint from every index claimed so far — the merge step (i) emits
the certified zero-sum index set of the round-3 bridge
`zeroSum_of_opposite_sums` and (ii) extends the state by the blocks `A` and
`B`, preserving the no-reuse invariant. The freshness hypothesis is the
no-reuse obligation of the problem statement's route R1 in state-machine form: the emitted
witness is exactly `A ∪ B`, it lies inside the extended claimed set, and every
later step must avoid that set, so no input index is ever reused across
steps. -/
theorem r1Step_opposite {d p : ℕ} {ι : Type*} [DecidableEq ι] (v : ι → Fin d → ZMod p)
    {st : R1State ι} (hst : R1NoReuse st) {A B : Finset ι} (hA : A.Nonempty)
    (hAB : Disjoint A B) (hsum : ∑ i ∈ A, v i = -∑ i ∈ B, v i)
    (hfresh : Disjoint (A ∪ B) st.used) :
    HasZeroSumSubsetOn v ∧
      R1NoReuse ⟨st.used ∪ (A ∪ B), insert B (insert A st.blocks)⟩ := by
  refine ⟨zeroSum_of_opposite_sums v hA hAB hsum, ?_, ?_⟩
  · -- pairwise disjointness of the extended block family
    have hpd : ∀ X ∈ st.blocks, ∀ Y ∈ st.blocks, X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hXY
      have h := hst.1 hX hY hXY
      rw [Function.onFun_apply] at h
      exact h
    have hsub : ∀ X ∈ st.blocks, X ⊆ st.used := fun X hX =>
      (Finset.subset_biUnion_of_mem id hX).trans hst.2
    intro X hX Y hY hXY
    rw [Function.onFun_apply]
    rcases Finset.mem_insert.mp hX with rfl | hX
    · -- X = B
      rcases Finset.mem_insert.mp hY with rfl | hY₁
      · exact absurd rfl hXY
      · rcases Finset.mem_insert.mp hY₁ with rfl | hY
        · exact hAB.symm
        · exact Finset.disjoint_of_subset_left Finset.subset_union_right
            (Finset.disjoint_of_subset_right (hsub Y hY) hfresh)
    · rcases Finset.mem_insert.mp hX with rfl | hX₁
      · -- X = A
        rcases Finset.mem_insert.mp hY with rfl | hY₁
        · exact hAB
        · rcases Finset.mem_insert.mp hY₁ with rfl | hY
          · exact absurd rfl hXY
          · exact Finset.disjoint_of_subset_left Finset.subset_union_left
              (Finset.disjoint_of_subset_right (hsub Y hY) hfresh)
      · -- X ∈ st.blocks
        rcases Finset.mem_insert.mp hY with rfl | hY₁
        · exact (Finset.disjoint_of_subset_left Finset.subset_union_right
            (Finset.disjoint_of_subset_right (hsub X hX₁) hfresh)).symm
        · rcases Finset.mem_insert.mp hY₁ with rfl | hY
          · exact (Finset.disjoint_of_subset_left Finset.subset_union_left
              (Finset.disjoint_of_subset_right (hsub X hX₁) hfresh)).symm
          · exact hpd X hX₁ Y hY hXY
  · -- every extended block consists of claimed indices
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    show B ∪ (A ∪ st.blocks.biUnion id) ⊆ st.used ∪ (A ∪ B)
    have hB : B ⊆ st.used ∪ (A ∪ B) :=
      Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
    have hA : A ⊆ st.used ∪ (A ∪ B) :=
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
    have hU : st.blocks.biUnion id ⊆ st.used ∪ (A ∪ B) :=
      Finset.Subset.trans hst.2 Finset.subset_union_left
    exact Finset.union_subset hB (Finset.union_subset hA hU)

/-- **M2: the equal-sums single-step merge.** Given a state satisfying the
no-reuse invariant and a fresh equal-sums witness — a `Fin p`-tuple of index
sets, pairwise disjoint on `univ` (`NeZero p`), all with the same vector sum
`s`, nonempty union, and union disjoint from every index claimed so far — the
merge step (i) emits the certified zero-sum index set of the round-3 bridge
`zeroSum_of_equal_sums` (whose proof is the disjoint-union sum transport
`sum_biUnion_of_pairwise_disjoint` plus `p • s = 0` over `ZMod p`) and
(ii) extends the state by the whole tuple as block family, preserving the
no-reuse invariant. Same no-reuse reading as `r1Step_opposite`; at `p = 2`
the two merges coincide (`-s = s` over `ZMod 2`). -/
theorem r1Step_equal {d p : ℕ} [NeZero p] {ι : Type*} [DecidableEq ι]
    (v : ι → Fin d → ZMod p) {st : R1State ι} (hst : R1NoReuse st)
    {A : Fin p → Finset ι}
    (hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin p)) : Set (Fin p)) A)
    {s : Fin d → ZMod p} (heq : ∀ k, ∑ i ∈ A k, v i = s)
    (hne : ((univ : Finset (Fin p)).biUnion A).Nonempty)
    (hfresh : Disjoint ((univ : Finset (Fin p)).biUnion A) st.used) :
    HasZeroSumSubsetOn v ∧
      R1NoReuse ⟨st.used ∪ (univ : Finset (Fin p)).biUnion A,
        st.blocks ∪ (univ : Finset (Fin p)).image A⟩ := by
  refine ⟨zeroSum_of_equal_sums v A hdisj heq hne, ?_, ?_⟩
  · -- pairwise disjointness of the extended family: old blocks pairwise
    -- disjoint by the invariant, new blocks pairwise disjoint because
    -- distinct images come from distinct indices, and old vs new disjoint
    -- because old blocks consist of claimed indices while the new union is
    -- fresh
    have hsub : ∀ X ∈ st.blocks, X ⊆ st.used := fun X hX =>
      (Finset.subset_biUnion_of_mem id hX).trans hst.2
    have hpd : ∀ X ∈ st.blocks, ∀ Y ∈ st.blocks, X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hXY
      have h := hst.1 hX hY hXY
      rw [Function.onFun_apply] at h
      exact h
    have hmem : ∀ Z : Finset ι, Z ∈ st.blocks ∪ (univ : Finset (Fin p)).image A →
        Z ∈ st.blocks ∨ ∃ a : Fin p, (a : Fin p) ∈ univ ∧ A a = Z := by
      intro Z hZ
      rcases Finset.mem_union.mp hZ with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_image.mp h)
    intro X hX Y hY hXY
    rw [Function.onFun_apply]
    rcases hmem X hX with hX | ⟨a, ha, rfl⟩
    · rcases hmem Y hY with hY | ⟨b, hb, rfl⟩
      · exact hpd X hX Y hY hXY
      · -- X old, Y = A b
        exact (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem A hb)
          (Finset.disjoint_of_subset_right (hsub X hX) hfresh)).symm
    · rcases hmem Y hY with hY | ⟨b, hb, rfl⟩
      · -- X = A a, Y old
        exact Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem A ha)
          (Finset.disjoint_of_subset_right (hsub Y hY) hfresh)
      · -- both new
        have hab : a ≠ b := fun h => hXY (congrArg A h)
        have h := hdisj ha hb hab
        rw [Function.onFun_apply] at h
        exact h
  · -- every extended block consists of claimed indices
    have hsub : ∀ X ∈ st.blocks, X ⊆ st.used := fun X hX =>
      (Finset.subset_biUnion_of_mem id hX).trans hst.2
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨X, hX, hiX⟩
    rcases Finset.mem_union.mp hX with hX | hX
    · exact Finset.mem_union_left _ (hsub X hX hiX)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hX
      exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem A ha hiX)

/-! ### The cost function and single-step increments -/

/-- The cost of an R1 state: the number of input indices claimed so far. This
is the accumulation-side ledger of the research draft's cost accounting
(Round 3 draft, Round 10 formalization): one merge step adds exactly the
cardinalities of the absorbed blocks (`r1Cost_step_opposite`,
`r1Cost_step_equal`), so `R1Cost` counts total input consumption of the
recursion; additivity is precisely the no-reuse hypothesis. No polynomial
bound on the number of steps or on total cost is claimed anywhere in this
module. -/
def R1Cost {ι : Type*} (st : R1State ι) : ℕ := st.used.card

/-- **Cost increment of one M1 step.** Absorbing a fresh opposite-sums pair
`A`, `B` (pairwise disjoint, disjoint from `used`) increases the cost by
exactly `#A + #B`. The identity is pure no-reuse bookkeeping:
`Finset.card_union_of_disjoint` twice, once against the claimed set
(`hfresh.symm`), once within the pair (`hAB`). No sum condition is needed —
the cost ledger accounts the step's input consumption, not its output. -/
theorem r1Cost_step_opposite {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (hAB : Disjoint A B) {st : R1State ι} (hfresh : Disjoint (A ∪ B) st.used) :
    R1Cost ⟨st.used ∪ (A ∪ B), insert B (insert A st.blocks)⟩
      = R1Cost st + (A.card + B.card) := by
  simp only [R1Cost]
  rw [Finset.card_union_of_disjoint hfresh.symm, Finset.card_union_of_disjoint hAB]

/-- **Cost increment of one M2 step.** Absorbing a fresh pairwise-disjoint
`p`-tuple of blocks increases the cost by exactly `∑ k, #(A k)`: the union of
the tuple is counted blockwise by `Finset.card_biUnion` (whose hypothesis is
exactly the pairwise-disjointness `hdisj` of the bridge) and against the
claimed set by `Finset.card_union_of_disjoint` (`hfresh.symm`). Together with
`r1Cost_step_opposite` this is the "recursion cost" first block of the problem statement's
suggested order — per-step identities only, no total bound. -/
theorem r1Cost_step_equal {p : ℕ} {ι : Type*} [DecidableEq ι] {A : Fin p → Finset ι}
    (hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin p)) : Set (Fin p)) A)
    {st : R1State ι} (hfresh : Disjoint ((univ : Finset (Fin p)).biUnion A) st.used) :
    R1Cost ⟨st.used ∪ (univ : Finset (Fin p)).biUnion A,
      st.blocks ∪ (univ : Finset (Fin p)).image A⟩
      = R1Cost st + ∑ k, (A k).card := by
  simp only [R1Cost]
  rw [Finset.card_union_of_disjoint hfresh.symm, Finset.card_biUnion hdisj]

/-! ### The supply connection: loading blocks into the machine -/

/-- **Loading a pairwise-disjoint block family into a no-reuse state.** Any
`Fintype`-indexed family of pairwise-disjoint blocks, together with its union
as the claimed set, is a state satisfying the no-reuse invariant. (Distinct
image elements come from distinct indices, so pairwise disjointness survives
the passage from family to image; the image's union is the family's union by
`Finset.image_biUnion`.) This is the loading half of the supply connection;
combined with the round-4 iterated-EGZ supply it initializes the state
machine (`exists_r1State_noReuse_of_egz`). -/
theorem r1NoReuse_of_pairwise_disjoint {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (A : κ → Finset ι)
    (hdisj : Set.PairwiseDisjoint (↑(univ : Finset κ) : Set κ) A) :
    R1NoReuse ⟨(univ : Finset κ).biUnion A, (univ : Finset κ).image A⟩ := by
  refine ⟨?_, ?_⟩
  · intro X hX Y hY hXY
    rw [Function.onFun_apply]
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hY
    have hab : a ≠ b := fun h => hXY (congrArg A h)
    have h := hdisj ha hb hab
    rw [Function.onFun_apply] at h
    exact h
  · rw [Finset.image_biUnion]
    intro i hi
    exact hi

/-- **The iterated-EGZ supply initializes the state machine (at `d = 1`).**
With `k * (2 * p - 1) ≤ #s`, the round-4 supply
`exists_pairwise_disjoint_zeroSum_blocks` produces `k` pairwise-disjoint
`p`-element zero-sum blocks inside `s`; loading them through
`r1NoReuse_of_pairwise_disjoint` yields a state satisfying the no-reuse
invariant whose claimed set stays inside `s`, has size exactly `k * p`
(blockwise counting via `Finset.card_biUnion` and `Finset.sum_const_nat`),
and whose blocks all have `p` elements and zero vector sums. At `d = 1` each
such block is itself already a witness of the problem statement (round 4's remark); the point of
this lemma is the plumbing: the supply is a boot step of the R1 state
machine, and every later merge step consumes fresh indices on top of it. -/
theorem exists_r1State_noReuse_of_egz {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 2 ≤ p)
    (v : ι → Fin 1 → ZMod p) (k : ℕ) (s : Finset ι)
    (hs : k * (2 * p - 1) ≤ s.card) :
    ∃ st : R1State ι, R1NoReuse st ∧ st.used ⊆ s ∧ st.used.card = k * p ∧
      ∀ B ∈ st.blocks, B.card = p ∧ ∑ i ∈ B, v i = 0 := by
  obtain ⟨t, hdisj, hcard, hsum, hsub⟩ :=
    exists_pairwise_disjoint_zeroSum_blocks hp (fun i => v i 0) k s hs
  have hcardsum : ∑ i ∈ (univ : Finset (Fin k)), (t i).card = k * p := by
    rw [Finset.sum_const_nat (fun i _ => hcard i), Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨(univ : Finset (Fin k)).biUnion t, (univ : Finset (Fin k)).image t⟩,
    r1NoReuse_of_pairwise_disjoint t hdisj, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun i _ => hsub i
  · rw [Finset.card_biUnion hdisj, hcardsum]
  · intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨hcard i, ?_⟩
    funext j
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    simpa [Finset.sum_apply] using hsum i

/-! ### Multi-step runs: the abstract absorb step, chains, cost additivity -/

/-- The emitted witness of a step: the union of the step's block family. Both
round-10 merge steps emit exactly this set — M1 emits `A ∪ B` (the family
`{A, B}`), M2 emits `⋃ k, A k` (the family `image A univ`) — and the certified
zero-sum output of the corresponding bridge is witnessed by it. -/
def R1Emit {ι : Type*} [DecidableEq ι] (F : Finset (Finset ι)) : Finset ι := F.biUnion id

/-- The abstract absorb step: `st'` is exactly `st` extended by the block
family `F` — the state extension shared by the M1 and M2 single-step merges
of round 10 (connector lemmas `r1Absorbs_of_opposite`, `r1Absorbs_of_equal`).
Keeping it abstract (a plain block family with pairwise disjointness and
freshness as separate hypotheses) is what lets chains mix M1- and M2-shaped
steps without a dependent step type: the per-step sum certification that
distinguishes M1 from M2 is irrelevant to the state extension, the invariant
and the cost ledger. -/
def R1Absorbs {ι : Type*} [DecidableEq ι] (F : Finset (Finset ι)) (st st' : R1State ι) : Prop :=
  st' = ⟨st.used ∪ R1Emit F, st.blocks ∪ F⟩

/-- A `k`-step run of the state machine from `st₀`: the state sequence starts
at `st₀` and the `j`-th step absorbs the block family `steps j`, taking
`states j` to `states (j + 1)`. The freshness discipline is *not* part of the
run — it is a hypothesis of the chain theorems, stated against the
pre-state's claimed set (`hfresh : Disjoint (R1Emit (steps j)) (states j).used`)
exactly as in the single-step lemmas. -/
def R1Run {ι : Type*} [DecidableEq ι] {k : ℕ} (st₀ : R1State ι)
    (steps : Fin k → Finset (Finset ι)) (states : Fin (k + 1) → R1State ι) : Prop :=
  states 0 = st₀ ∧ ∀ j : Fin k, R1Absorbs (steps j) (states j.castSucc) (states j.succ)

/-- The emitted witness of a two-block family is the union of the pair — the
M1 reading of `R1Emit`. -/
theorem r1Emit_pair {ι : Type*} [DecidableEq ι] (A B : Finset ι) : R1Emit {A, B} = A ∪ B := by
  simp [R1Emit, Finset.biUnion_insert]

/-- **Connector: the M1 step is an abstract absorb.** The output state of
round-10's `r1Step_opposite` — `used` extended by `A ∪ B`, blocks extended by
`A` and `B` — is exactly the abstract absorb of the family `{A, B}`. Together
with `r1Emit_pair`, the hypotheses of the chain theorems specialize to M1's:
pairwise disjointness of `{A, B}` is `Disjoint A B`, freshness is `Disjoint
(A ∪ B) st.used`. -/
theorem r1Absorbs_of_opposite {ι : Type*} [DecidableEq ι] (st : R1State ι) (A B : Finset ι) :
    R1Absorbs {A, B} st ⟨st.used ∪ (A ∪ B), insert B (insert A st.blocks)⟩ := by
  have h2 : insert B (insert A st.blocks) = st.blocks ∪ {A, B} := by
    simp only [Finset.insert_eq]
    ac_rfl
  unfold R1Absorbs
  rw [r1Emit_pair, h2]

/-- **Connector: the M2 step is an abstract absorb.** The output state of
round-10's `r1Step_equal` — `used` extended by the tuple's union, blocks
extended by the tuple's image — is the abstract absorb of the family
`image A univ`; `R1Emit (image A univ) = ⋃ A` by `Finset.image_biUnion`
(up to the defeq `id ∘ A = A`). The hypotheses of the chain theorems
specialize to M2's pairwise-disjointness and freshness verbatim. -/
theorem r1Absorbs_of_equal {p : ℕ} {ι : Type*} [DecidableEq ι] (st : R1State ι) (A : Fin p → Finset ι) :
    R1Absorbs ((univ : Finset (Fin p)).image A) st
      ⟨st.used ∪ (univ : Finset (Fin p)).biUnion A, st.blocks ∪ (univ : Finset (Fin p)).image A⟩ := by
  unfold R1Absorbs R1Emit
  rw [Finset.image_biUnion]
  rfl

/-- **The abstract single-step merge (one proof for M1 and M2).** A state
satisfying the no-reuse invariant, plus a block family that is pairwise
disjoint and whose emitted union is fresh, extends to a state still
satisfying the invariant. The proof is round-10's M2 argument verbatim with
the family abstracted: old×old pairs by the invariant, old×new pairs by
freshness (old blocks consist of claimed indices, the new union is fresh),
new×new pairs by the family's own pairwise disjointness. Via the connectors,
the M1 and M2 conclusions of round 10 are instances. -/
theorem r1Step_absorb {ι : Type*} [DecidableEq ι] {st : R1State ι} (hst : R1NoReuse st)
    {F : Finset (Finset ι)} (hpd : Set.PairwiseDisjoint (↑F : Set (Finset ι)) id)
    (hfresh : Disjoint (R1Emit F) st.used) :
    R1NoReuse ⟨st.used ∪ R1Emit F, st.blocks ∪ F⟩ := by
  have hsub : ∀ X ∈ st.blocks, X ⊆ st.used := fun X hX =>
    (Finset.subset_biUnion_of_mem id hX).trans hst.2
  have hpdold : ∀ X ∈ st.blocks, ∀ Y ∈ st.blocks, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hXY
    have h := hst.1 hX hY hXY
    rw [Function.onFun_apply] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro X hX Y hY hXY
    rw [Function.onFun_apply]
    rcases Finset.mem_union.mp hX with hX | hX
    · rcases Finset.mem_union.mp hY with hY | hY
      · exact hpdold X hX Y hY hXY
      · -- X old, Y new: Y ⊆ the fresh union, X ⊆ used
        exact (Finset.disjoint_of_subset_right (hsub X hX)
          (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem id hY) hfresh)).symm
    · rcases Finset.mem_union.mp hY with hY | hY
      · -- X new, Y old
        exact Finset.disjoint_of_subset_right (hsub Y hY)
          (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem id hX) hfresh)
      · -- both new
        have h := hpd hX hY hXY
        rw [Function.onFun_apply] at h
        exact h
  · intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨X, hX, hiX⟩
    rcases Finset.mem_union.mp hX with hX | hX
    · exact Finset.mem_union_left _ (hsub X hX hiX)
    · exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem id hX hiX)

/-- **Cost increment of one abstract absorb step.** Absorbing a fresh block
family increases the cost by exactly the size of the emitted union — the
single-step identities of round 10 (`#A + #B` for M1, `∑ k, #(A k)` for M2,
via `r1Cost_step_absorb_blocks`) are the blockwise readings of this one. Only
freshness enters: the ledger accounts input consumption, not output. -/
theorem r1Cost_step_absorb {ι : Type*} [DecidableEq ι] {F : Finset (Finset ι)}
    {st : R1State ι} (hfresh : Disjoint (R1Emit F) st.used) :
    R1Cost ⟨st.used ∪ R1Emit F, st.blocks ∪ F⟩ = R1Cost st + (R1Emit F).card := by
  simp only [R1Cost, R1Emit]
  exact Finset.card_union_of_disjoint hfresh.symm

/-- **Blockwise reading of the cost increment.** Under the family's pairwise
disjointness, the increment is the sum of the block sizes (`Finset.card_biUnion`
applied to the family with `id`). -/
theorem r1Cost_step_absorb_blocks {ι : Type*} [DecidableEq ι] {F : Finset (Finset ι)}
    (hpd : Set.PairwiseDisjoint (↑F : Set (Finset ι)) id)
    {st : R1State ι} (hfresh : Disjoint (R1Emit F) st.used) :
    R1Cost ⟨st.used ∪ R1Emit F, st.blocks ∪ F⟩ = R1Cost st + ∑ X ∈ F, X.card := by
  rw [r1Cost_step_absorb hfresh]
  congr 1
  simp only [R1Emit]
  exact Finset.card_biUnion hpd

/-- Splitting a finite union of emitted witnesses at the last index — the
`biUnion` companion of `Fin.sum_univ_castSucc`, specialized to `R1Emit`
families so the rewrite leaves no beta-redexes. -/
theorem r1Emit_biUnion_univ_castSucc {ι : Type*} [DecidableEq ι] {n : ℕ}
    (steps : Fin (n + 1) → Finset (Finset ι)) :
    (univ : Finset (Fin (n + 1))).biUnion (fun j => R1Emit (steps j))
      = ((univ : Finset (Fin n)).biUnion fun j => R1Emit (steps j.castSucc))
        ∪ R1Emit (steps (Fin.last n)) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ]
  constructor
  · rintro ⟨j, -, hij⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨a, rfl⟩ | rfl
    · exact Or.inl ⟨a, trivial, hij⟩
    · exact Or.inr hij
  · rintro (⟨a, -, hij⟩ | hij)
    · exact ⟨a.castSucc, trivial, hij⟩
    · exact ⟨Fin.last n, trivial, hij⟩

/-- **The claimed set of a run's final state.** It is the initial claimed set
together with all emitted witnesses: every step contributes exactly its
emitted union to the accumulation. This is the bookkeeping behind the pool
bound `r1Run_cost_le`. -/
theorem r1Run_used_char {ι : Type*} [DecidableEq ι] {k : ℕ} {st₀ : R1State ι}
    {steps : Fin k → Finset (Finset ι)} {states : Fin (k + 1) → R1State ι}
    (hrun : R1Run st₀ steps states) :
    (states (Fin.last k)).used
      = st₀.used ∪ (univ : Finset (Fin k)).biUnion (fun j => R1Emit (steps j)) := by
  induction k generalizing st₀ with
  | zero =>
      have hstart : states (Fin.last 0) = st₀ := hrun.1
      rw [hstart]
      simp
  | succ k ih =>
      have hrunpre : R1Run st₀ (fun j => steps j.castSucc)
          (fun m => states m.castSucc) := ⟨hrun.1, fun j => hrun.2 j.castSucc⟩
      have hpre : ((fun m => states m.castSucc) (Fin.last k)).used
          = st₀.used ∪ (univ : Finset (Fin k)).biUnion (fun j => R1Emit (steps j.castSucc)) :=
        ih hrunpre
      have hlast := hrun.2 (Fin.last k)
      have hlastu : (states (Fin.last (k + 1))).used
          = (states (Fin.last k).castSucc).used ∪ R1Emit (steps (Fin.last k)) :=
        congrArg R1State.used hlast
      rw [hlastu, hpre, r1Emit_biUnion_univ_castSucc]
      ac_rfl

/-- **Multi-step invariant propagation.** The no-reuse invariant holds at the
end of any finite run whose every step absorbs a pairwise-disjoint family
fresh against the pre-state's claimed set — the multi-step lift of round-10's
M1/M2 (`r1Step_opposite`, `r1Step_equal`) through the abstract step
`r1Step_absorb`; the connectors `r1Absorbs_of_opposite` / `r1Absorbs_of_equal`
make chains of M1/M2 steps instances. -/
theorem r1Run_absorb_noReuse {ι : Type*} [DecidableEq ι] {k : ℕ} {st₀ : R1State ι}
    {steps : Fin k → Finset (Finset ι)} {states : Fin (k + 1) → R1State ι}
    (hrun : R1Run st₀ steps states) (h₀ : R1NoReuse st₀)
    (hpd : ∀ j : Fin k, Set.PairwiseDisjoint (↑(steps j) : Set (Finset ι)) id)
    (hfresh : ∀ j : Fin k, Disjoint (R1Emit (steps j)) (states j.castSucc).used) :
    R1NoReuse (states (Fin.last k)) := by
  induction k generalizing st₀ with
  | zero =>
      have hstart : states (Fin.last 0) = st₀ := hrun.1
      rw [hstart]
      exact h₀
  | succ k ih =>
      have hrunpre : R1Run st₀ (fun j => steps j.castSucc)
          (fun m => states m.castSucc) := ⟨hrun.1, fun j => hrun.2 j.castSucc⟩
      have hpre : R1NoReuse ((fun m => states m.castSucc) (Fin.last k)) :=
        ih hrunpre h₀ (fun j => hpd j.castSucc) (fun j => hfresh j.castSucc)
      have hlast := hrun.2 (Fin.last k)
      have hlaststate : states (Fin.last (k + 1))
          = ⟨(states (Fin.last k).castSucc).used ∪ R1Emit (steps (Fin.last k)),
              (states (Fin.last k).castSucc).blocks ∪ steps (Fin.last k)⟩ := hlast
      rw [hlaststate]
      exact r1Step_absorb hpre (hpd (Fin.last k)) (hfresh (Fin.last k))

/-- **Freshness implies no reuse across steps — the emitted witnesses of a
run are pairwise disjoint.** Step `j`'s emission is disjoint from the
pre-state's claimed set, and every earlier emission is contained in it
(`r1Run_used_char` applied to the prefix run), so no input index is ever
emitted twice. This is the multi-step reading of the problem statement's "each merge must
not reuse original indices" obligation. -/
theorem r1Run_emitted_disjoint {ι : Type*} [DecidableEq ι] {k : ℕ} {st₀ : R1State ι}
    {steps : Fin k → Finset (Finset ι)} {states : Fin (k + 1) → R1State ι}
    (hrun : R1Run st₀ steps states)
    (hfresh : ∀ j : Fin k, Disjoint (R1Emit (steps j)) (states j.castSucc).used) :
    ∀ i j : Fin k, (i : ℕ) < (j : ℕ) → Disjoint (R1Emit (steps i)) (R1Emit (steps j)) := by
  intro i j hij
  have hkj : (j : ℕ) ≤ k := Nat.le_of_lt j.isLt
  have hrunpre : R1Run st₀ (fun m => steps (m.castLE hkj))
      (fun m => states (m.castLE (by omega))) := ⟨hrun.1, fun m => hrun.2 (m.castLE hkj)⟩
  have hchar : (states j.castSucc).used
      = st₀.used ∪ (univ : Finset (Fin (j : ℕ))).biUnion
          (fun m => R1Emit (steps (m.castLE hkj))) :=
    r1Run_used_char hrunpre
  have hsub : R1Emit (steps i) ⊆ (states j.castSucc).used := by
    rw [hchar]
    refine Finset.Subset.trans ?_ Finset.subset_union_right
    have hmem : (⟨(i : ℕ), show (i : ℕ) < (j : ℕ) by omega⟩ : Fin (j : ℕ))
        ∈ (univ : Finset (Fin (j : ℕ))) := Finset.mem_univ _
    exact Finset.subset_biUnion_of_mem (fun m => R1Emit (steps (m.castLE hkj))) hmem
  exact (Finset.disjoint_of_subset_right hsub (hfresh j)).symm

/-- **Cost additivity along a run.** The final cost is the initial cost plus
the sum of the per-step emitted sizes — induction on the run length, each
step contributing exactly its increment (`r1Cost_step_absorb`). The ledger is
additive because the steps are fresh; this is the accumulation-side ledger of
the research draft (Round 3 draft, Rounds 10–11 formalization). -/
theorem r1Run_cost {ι : Type*} [DecidableEq ι] {k : ℕ} {st₀ : R1State ι}
    {steps : Fin k → Finset (Finset ι)} {states : Fin (k + 1) → R1State ι}
    (hrun : R1Run st₀ steps states)
    (hfresh : ∀ j : Fin k, Disjoint (R1Emit (steps j)) (states j.castSucc).used) :
    R1Cost (states (Fin.last k)) = R1Cost st₀ + ∑ j : Fin k, (R1Emit (steps j)).card := by
  induction k generalizing st₀ with
  | zero =>
      have hstart : states (Fin.last 0) = st₀ := hrun.1
      rw [hstart]
      simp
  | succ k ih =>
      have hrunpre : R1Run st₀ (fun j => steps j.castSucc)
          (fun m => states m.castSucc) := ⟨hrun.1, fun j => hrun.2 j.castSucc⟩
      have hpre : R1Cost ((fun m => states m.castSucc) (Fin.last k))
          = R1Cost st₀ + ∑ j : Fin k, (R1Emit (steps j.castSucc)).card :=
        ih hrunpre (fun j => hfresh j.castSucc)
      have hlast := hrun.2 (Fin.last k)
      have hlaststate : states (Fin.last (k + 1))
          = ⟨(states (Fin.last k).castSucc).used ∪ R1Emit (steps (Fin.last k)),
              (states (Fin.last k).castSucc).blocks ∪ steps (Fin.last k)⟩ := hlast
      have hsumsplit : ∑ j : Fin (k + 1), (R1Emit (steps j)).card
          = (∑ j : Fin k, (R1Emit (steps j.castSucc)).card)
            + (R1Emit (steps (Fin.last k))).card :=
        Fin.sum_univ_castSucc fun j => (R1Emit (steps j)).card
      rw [hlaststate, r1Cost_step_absorb (hfresh (Fin.last k)), hpre, hsumsplit,
        Nat.add_assoc]

/-- **The monotone accumulation bound.** If the initial claimed set and every
emitted witness live in a pool `s`, the run's cost never exceeds the pool
size — `#used ≤ #s` through `r1Run_used_char`. This is a bookkeeping bound
only: it bounds what a given run consumes, not how many steps any strategy
can or must take. -/
theorem r1Run_cost_le {ι : Type*} [DecidableEq ι] {k : ℕ} {st₀ : R1State ι}
    {steps : Fin k → Finset (Finset ι)} {states : Fin (k + 1) → R1State ι}
    (hrun : R1Run st₀ steps states) {s : Finset ι}
    (hsub₀ : st₀.used ⊆ s) (hsub : ∀ j : Fin k, R1Emit (steps j) ⊆ s) :
    R1Cost (states (Fin.last k)) ≤ s.card := by
  have hall : (states (Fin.last k)).used ⊆ s := by
    rw [r1Run_used_char hrun]
    exact Finset.union_subset hsub₀ (Finset.biUnion_subset.mpr fun j _ => hsub j)
  exact Finset.card_le_card hall

/-- **The statement-facing pool bound: over `Fin M`, a run costs at most `M`.**
The claimed set is a subset of the universe, so its cardinality — the cost —
is at most `#univ = M`. No-reuse makes the cost *countable* by the pool
size; it does not bound the number of steps. -/
theorem r1Run_cost_le_fin {M k : ℕ} {st₀ : R1State (Fin M)}
    {steps : Fin k → Finset (Finset (Fin M))} {states : Fin (k + 1) → R1State (Fin M)}
    (hrun : R1Run st₀ steps states) :
    R1Cost (states (Fin.last k)) ≤ M := by
  have h := r1Run_cost_le hrun (s := univ) (Finset.subset_univ _)
    (fun _ => Finset.subset_univ _)
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- **The supply cost of the EGZ boot (main line c).** The round-4
iterated-EGZ supply at `d = 1` initializes the machine at cost exactly
`k * p` claimed indices — all of them inside the input window `s` — so the
boot ledger enters the additive chain ledger as its initial term
(`r1Run_cost` from this state). The supply's own price is *not* accounted
here: the EGZ peels are existential (each consumes `2 * p - 1` raw indices
to claim `p`), and no uniform search cost, hence no `poly(np)` bound, is
claimed — the per-EGZ-block cost analysis stays in the research draft
(Round 11). -/
theorem r1Cost_boot_egz {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 2 ≤ p)
    (v : ι → Fin 1 → ZMod p) (k : ℕ) (s : Finset ι)
    (hs : k * (2 * p - 1) ≤ s.card) :
    ∃ st₀ : R1State ι, R1NoReuse st₀ ∧ st₀.used ⊆ s ∧ R1Cost st₀ = k * p ∧ k * p ≤ s.card ∧
      ∀ B ∈ st₀.blocks, B.card = p ∧ ∑ i ∈ B, v i = 0 := by
  obtain ⟨st, hNR, hsub, hcard, hblocks⟩ := exists_r1State_noReuse_of_egz hp v k s hs
  refine ⟨st, hNR, hsub, hcard, ?_, hblocks⟩
  rw [← hcard]
  exact Finset.card_le_card hsub

/-! ### Round 12: the termination measure — length bound and the full-load stop -/

/-- **Block nonemptiness implies emission nonemptiness (the M1/M2 bridge).**
If some member block of the absorbed family is nonempty, the step's emitted
witness — the union of the family — is nonempty. Both single-step merges
qualify: an M1 step has `A` nonempty with `A ∈ {A, B}`, and an M2 step's
nonempty union hypothesis (`hne` of `r1Step_equal`) yields a nonempty member
block through `Finset.mem_biUnion`. This is the bridge through which the
round-12 length bound reads the two concrete merge shapes. -/
theorem r1Emit_nonempty_of_mem {ι : Type*} [DecidableEq ι] {F : Finset (Finset ι)}
    {B : Finset ι} (hB : B ∈ F) (hneB : B.Nonempty) : (R1Emit F).Nonempty :=
  hneB.mono (Finset.subset_biUnion_of_mem id hB)

/-- **The termination measure: a run with nonempty emissions is at most as
long as the pool is large.** In a fresh run whose every emission is
nonempty, each step adds at least one claimed index to the cost — the cost
ledger is additive (`r1Run_cost`) and the per-step increment is the emitted
size — so `k ≤ final cost`, and the final cost never exceeds the pool size
(`r1Run_cost_le`). The length bound is the *termination measure* of the
recursion: the fresh supply of a finite pool is exhausted, at the latest,
after `#s` nonempty emissions. -/
theorem r1Run_length_le {ι : Type*} [DecidableEq ι] {k : ℕ} {st₀ : R1State ι}
    {steps : Fin k → Finset (Finset ι)} {states : Fin (k + 1) → R1State ι}
    (hrun : R1Run st₀ steps states)
    (hfresh : ∀ j : Fin k, Disjoint (R1Emit (steps j)) (states j.castSucc).used)
    {s : Finset ι} (hsub₀ : st₀.used ⊆ s) (hsub : ∀ j : Fin k, R1Emit (steps j) ⊆ s)
    (hne : ∀ j : Fin k, (R1Emit (steps j)).Nonempty) :
    k ≤ s.card := by
  have hcost := r1Run_cost hrun hfresh
  have hle := r1Run_cost_le hrun hsub₀ hsub
  have hsum1 : ∑ j : Fin k, 1 = k := by
    rw [Finset.sum_const_nat (fun j _ => rfl), Finset.card_univ, Fintype.card_fin,
      Nat.mul_one]
  have hkle : k ≤ ∑ j : Fin k, (R1Emit (steps j)).card :=
    (Nat.le_of_eq hsum1.symm).trans
      (Finset.sum_le_sum fun j _ => Finset.one_le_card.mpr (hne j))
  omega

/-- **The statement-facing termination measure: over `Fin M`, a run with nonempty
emissions has at most `M` steps.** Specialization of `r1Run_length_le` to
the universe pool (`#univ = M`). Together with the full-load stop
`r1NoFreshAbsorb_of_used_eq_univ` this is the formal termination content of
the recursion: a live chain (every emission nonempty) is at most `M` steps
long, and within those `M` steps it reaches full load or stops emitting. -/
theorem r1Run_length_le_fin {M k : ℕ} {st₀ : R1State (Fin M)}
    {steps : Fin k → Finset (Finset (Fin M))} {states : Fin (k + 1) → R1State (Fin M)}
    (hrun : R1Run st₀ steps states)
    (hfresh : ∀ j : Fin k, Disjoint (R1Emit (steps j)) (states j.castSucc).used)
    (hne : ∀ j : Fin k, (R1Emit (steps j)).Nonempty) :
    k ≤ M := by
  have h := r1Run_length_le hrun hfresh (Finset.subset_univ _)
    (fun _ => Finset.subset_univ _) hne
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- **The full-load stop.** At a state whose claimed set is the whole pool
(`used = univ` over `Fin M`), no nonempty emitted witness is fresh: the
emission lies inside the universe, hence inside `used`, so disjointness from
`used` forces it to be empty — contradicting nonemptiness. This is the
formal "fresh supply exhausted" statement of the research draft: a state
that has claimed everything admits no further absorb step with a nonempty
emission — full load *is* termination. -/
theorem r1NoFreshAbsorb_of_used_eq_univ {M : ℕ} {st : R1State (Fin M)}
    (hfull : st.used = univ) {F : Finset (Finset (Fin M))}
    (hne : (R1Emit F).Nonempty) : ¬ Disjoint (R1Emit F) st.used := by
  intro hd
  rw [hfull] at hd
  have h1 : R1Emit F ∩ univ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd
  rw [Finset.inter_univ] at h1
  exact hne.ne_empty h1

/-- **A live run never sits at a full state (synthesis, positive half).** If
every emission of a fresh run is nonempty, no pre-state of the run has
claimed the whole pool: at a full pre-state, the next step's nonempty
emission could not be fresh (`r1NoFreshAbsorb_of_used_eq_univ`). Paired
with `r1Run_length_le_fin` (the run is at most `M` steps), this is the
positive reading of "within `M` steps the recursion reaches full load or
stops emitting". Only the freshness and nonemptiness hypotheses are
consumed — the statement therefore holds for any steps/states pairing with
these hypotheses, in particular along every `R1Run`. -/
theorem r1Run_prestate_ne_univ_of_emits_nonempty {M k : ℕ}
    {steps : Fin k → Finset (Finset (Fin M))} {states : Fin (k + 1) → R1State (Fin M)}
    (hfresh : ∀ j : Fin k, Disjoint (R1Emit (steps j)) (states j.castSucc).used)
    (hne : ∀ j : Fin k, (R1Emit (steps j)).Nonempty) :
    ∀ j : Fin k, (states j.castSucc).used ≠ univ :=
  fun j hfull => r1NoFreshAbsorb_of_used_eq_univ hfull (hne j) (hfresh j)

/-- **A run longer than the pool must contain an empty-emission step
(synthesis, dichotomy half).** Contrapositive of `r1Run_length_le_fin`:
over `Fin M`, any fresh run of `k > M` steps has some step whose emitted
witness is empty. Together with `r1Run_prestate_ne_univ_of_emits_nonempty`
this formalizes the dichotomy "reaches full load or stops emitting within
`M` steps": a genuinely live chain cannot be longer than the pool. -/
theorem r1Run_exists_emptyEmit_of_length_lt {M k : ℕ} (hM : M < k)
    {st₀ : R1State (Fin M)}
    {steps : Fin k → Finset (Finset (Fin M))} {states : Fin (k + 1) → R1State (Fin M)}
    (hrun : R1Run st₀ steps states)
    (hfresh : ∀ j : Fin k, Disjoint (R1Emit (steps j)) (states j.castSucc).used) :
    ∃ j : Fin k, R1Emit (steps j) = ∅ := by
  by_contra hcon
  have hne : ∀ j : Fin k, (R1Emit (steps j)).Nonempty := by
    intro j
    rcases Finset.eq_empty_or_nonempty (R1Emit (steps j)) with h | h
    · exact absurd ⟨j, h⟩ hcon
    · exact h
  have hle := r1Run_length_le_fin hrun hfresh hne
  omega

/-- **The per-EGZ-peel supply budget (main line c, raw side).** The
iterated-EGZ boot of `r1Cost_boot_egz` claims exactly `k * p` indices,
while its hypothesis consumes `k * (2 * p - 1)` *raw* pool indices: each of
the `k` peels scans `2 * p - 1` raw indices to claim a `p`-element block,
so the claimed budget plus the discarded slack `k * (p - 1)` is exactly the
raw budget — `k * p + k * (p - 1) = k * (2 * p - 1) ≤ #s`. What enters the
additive chain ledger (`r1Run_cost`) is the claimed `k * p`; the slack is
paid at supply time and invisible to the machine (the `k * (p - 1)`
interpretation stays in the research draft). **No uniform search cost, no
`poly(np)` bound is claimed** — the EGZ peels remain existential. -/
theorem egz_supply_budget {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 2 ≤ p)
    (v : ι → Fin 1 → ZMod p) (k : ℕ) (s : Finset ι)
    (hs : k * (2 * p - 1) ≤ s.card) :
    ∃ st₀ : R1State ι, R1NoReuse st₀ ∧ st₀.used ⊆ s ∧ R1Cost st₀ = k * p ∧
      k * p + k * (p - 1) ≤ s.card ∧
      ∀ B ∈ st₀.blocks, B.card = p ∧ ∑ i ∈ B, v i = 0 := by
  obtain ⟨st, hNR, hsub, hcard, -, hblocks⟩ := r1Cost_boot_egz hp v k s hs
  refine ⟨st, hNR, hsub, hcard, ?_, hblocks⟩
  have hsplit : k * p + k * (p - 1) = k * (2 * p - 1) := by
    have hp1 : p + (p - 1) = 2 * p - 1 := by omega
    calc k * p + k * (p - 1) = k * (p + (p - 1)) := (Nat.mul_add k p (p - 1)).symm
      _ = k * (2 * p - 1) := by rw [hp1]
  omega

end QuantumAlgorithmResearch.FiniteFieldZeroSum

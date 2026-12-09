module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!

# Finite-field vector zero-sum search: problem model and first threshold bounds

Problem statement as recorded in the research draft of the source repository.
The problem statement asks for a uniform polynomial-time algorithm which, given `M` explicit
vectors `v i ∈ (ZMod p) ^ d`, outputs a nonempty index set `I` with
`∑ i ∈ I, v i = 0`; coefficients are restricted to `0/1`, so an arbitrary linear
dependence over the field is not a valid answer.

This module fixes the formal problem model and proves the threshold facts that
any uniform search algorithm must respect:

* `zeroSumFreeFamily_not_hasZeroSumSubsetOn`: the canonical extremal family of
  `d * (p - 1)` vectors (`p - 1` copies of each standard basis vector) has no
  nonempty zero-sum index set, so the existence threshold satisfies
  `D ((ZMod p) ^ d) ≥ 1 + d * (p - 1)`; this is the zero-sum-free side of the
  threshold recorded on the problem statement.
* `exists_not_hasZeroSumSubsetOn_of_lt_threshold`: the same extremal family
  certifies zero-sum-freeness at every input length `M ≤ d * (p - 1)`, by
  embedding `Fin M` into its index type and transporting sums along the
  embedding.
* `exists_zeroSumSubset_of_card_le`: any family of at least `#G` vectors in a
  finite abelian group `G` has a nonempty zero-sum index set (the classical
  Davenport bound `D(G) ≤ #G`), proved by pigeonhole on prefix sums. Specialised
  to `G = (ZMod p) ^ d` in `exists_zeroSumSubset_card_pow`, this gives existence
  at `M = p ^ d`; for `d = 1` it is tight (`p = 1 + 1 * (p - 1)`).
* `exists_zeroSumSubset_fin_one_of_egz`: existence at `2 * p - 1` for `d = 1`
  obtained directly from Mathlib's Erdős–Ginzburg–Ziv theorem
  `ZMod.erdos_ginzburg_ziv` in `Mathlib/Combinatorics/Additive/ErdosGinzburgZiv.lean`,
  demonstrating the external Lean scaffold for this problem.
* `exists_zeroSumSubset_two` / `exists_zeroSumSubset_two_iff`: the exact
  threshold `D ((ZMod 2) ^ d) = d + 1` on both sides. Above the dimension, `d + 1`
  vectors are linearly dependent, and over `ZMod 2` the support of a nontrivial
  dependence is itself a zero-sum index set because every nonzero scalar equals
  `1` (only the two-element carrier is used; no primality input is needed).
* `exists_zeroSumSubset_fin_one_iff`: the exact threshold `D ((ZMod p) ^ 1) = p`
  on both sides for every `p ≥ 2`, pairing the pigeonhole upper bound with the
  embedded extremal family below `p`.

* `sum_biUnion_of_pairwise_disjoint`, `zeroSum_of_opposite_sums` and
  `zeroSum_of_equal_sums`: combinatorial bridges for the problem statement's route R1
  ("coefficient elimination by a uniform recursion"). Two disjoint index sets
  with opposite vector sums, respectively `p` pairwise-disjoint index sets
  sharing one common sum (with `NeZero p`), have a nonempty zero-sum union. These
  are certified merge steps for the R1 recursion, *not* threshold or
  algorithmic results: they neither produce the required disjoint input sets
  nor any uniform input-length or running-time bound.

* `freshman_dream_X_sub_one`, `trunc_augmentation_pow_eq_zero` and
  `trunc_augmentation_ideal_pow_eq_bot`: the first algebra block of the Olson
  group-algebra route, at `d = 1`. In `Polynomial (ZMod p)` with `p` prime the
  freshman's dream gives `(X - 1) ^ p = X ^ p - 1` (Mathlib's `sub_pow_char`),
  so in the truncated ring `Polynomial (ZMod p) ⧸ span {X ^ p - 1}` the
  augmentation generator `X - 1` has `p`-th power `0` and the ideal it spans
  has `p`-th power `⊥` — the nilpotency shadow of the exact threshold
  `D (ZMod p) = p` on the display `F_p [C_p] ≅ F_p [X] / (X ^ p - 1)`. This is
  the display layer only: Olson's theorem itself (the combinatorial-algebra
  nonvanishing lemma on product groups) is not touched.

* `trunc_augmentation_ideal_pow_ne_bot`: the sharpness side of the same block:
  the augmentation ideal `I = span {mk (X - C 1)}` of `R` satisfies
  `I ^ (p - 1) ≠ ⊥`, so together with `trunc_augmentation_ideal_pow_eq_bot`
  the truncation nilpotency index of the display is exactly `p`, matching the
  exact threshold `D (ZMod p) = p`. The proof is a degree count in the
  polynomial ring: vanishing of the generator's `(p - 1)`-th power in the
  quotient would make the truncator `(X - C 1) ^ p` (freshman's dream) divide
  `(X - C 1) ^ (p - 1)`, which `Polynomial.Monic` degree lemmas refute
  (`p ≤ p - 1` would follow); no unit-group or field-structure input is used.

* `prod_two_nilpotent_eq_zero`, `trunc_prod_two_nilpotent_eq_zero`: a `d = 2`
  vanishing engine in an abstract commutative ring. If `x ^ p = 0` and
  `y ^ p = 0`, then every `e : Fin n → Fin 2`-directed product of
  `2 * (p - 1) + 1` factors, each `x` or `y`, is zero (fiber split of the
  product, pigeonhole on the two fiber sizes, power absorption). The corollary
  instantiates the engine on the `d = 1` display with `x = mk (X - C 1)` and
  any `p`-nilpotent `y`. This is the nilpotent-element shadow of the `d = 2`
  Olson length `1 + 2 * (p - 1)`; the passage from zero-sum-free sequences to
  such products (Olson's nonvanishing lemma) is not touched.

* `freshman_dream_Y_sub_one`, `pair_trunc_augmentation_pow_eq_zero` and
  `pair_trunc_prod_two_nilpotent_eq_zero` (with `pair_trunc_ideal`): the
  `d = 2` display layer of the Olson route, on
  `MvPolynomial (Fin 2) (ZMod p) ⧸ span {Y₀ ^ p - 1, Y₁ ^ p - 1}` with
  `Yⱼ = MvPolynomial.X j`. The freshman's dream holds for each display
  generator `(Yⱼ - 1) ^ p = Yⱼ ^ p - 1`, each generator image is
  `p`-nilpotent in the quotient, and every mixed product of
  `2 * (p - 1) + 1` factors drawn from the two generator images is zero (the
  two-direction instantiation of the engine, `x = mk (Y₀ - 1)`,
  `y = mk (Y₁ - 1)`). This states the vanishing of the two display
  generators at the Olson length `1 + 2 * (p - 1)` — the `d = 2` display
  shadow only: no bound on `D ((ZMod p) ^ 2)` is claimed, and Olson's
  nonvanishing lemma (the passage from zero-sum-free sequences to such
  products) is not touched.

* `exists_pairwise_disjoint_zeroSum_blocks`: an iterated EGZ supply lemma —
  `k * (2 * p - 1) ≤ #s` yields `k` pairwise-disjoint `p`-element blocks
  `t i ⊆ s`, each with `∑ f = 0`, by induction on `k` peeling one
  `ZMod.erdos_ginzburg_ziv` block off `s` at a time. A certified block-supply
  step for routes R1/R3, *not* a threshold or algorithmic result.

Residuals (not claimed here): the tight Olson upper threshold `D ((ZMod p) ^ d)
≤ 1 + d * (p - 1)` for `d ≥ 2` and `p ≥ 3` (the cases `p = 2` and `d = 1` are
matched exactly above) — the Olson block below formalizes the `d = 1` display
layer (freshman's dream, nilpotency of the augmentation ideal and its
sharpness: index exactly `p`), the abstract `d = 2` vanishing engine for pairs
of `p`-nilpotent elements, and its `d = 2` display layer on
`MvPolynomial (Fin 2) (ZMod p)` (generator nilpotency plus mixed-product
vanishing at length `1 + 2 * (p - 1)`), but not Olson's nonvanishing lemma on
product groups nor the full `d ≥ 2` filtration chain in ideal-power form
(`span {mk (Y₀ - 1), mk (Y₁ - 1)} ^ (2 * (p - 1) + 1) = ⊥`, which needs the
multinomial expansion of products of combinations and is not proved here) —
and every algorithmic question of the problem statement, in particular any uniformity in
`p`; the R1 bridges and the block-supply lemma are combinatorial/algebraic
steps only.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.FiniteFieldZeroSum

open Finset

variable {d p : ℕ}

/-- The exact search target of the problem statement: a nonempty index set `I`
(coefficients `0/1`) whose selected vectors sum to zero in `(ZMod p) ^ d`. -/
def HasZeroSumSubsetOn {ι : Type*} (v : ι → Fin d → ZMod p) : Prop :=
  ∃ I : Finset ι, I.Nonempty ∧ ∑ i ∈ I, v i = 0

/-! ### The extremal zero-sum-free family (lower bound side of the threshold) -/

/-- The canonical extremal family: for each coordinate `j` take `p - 1` copies
of the standard basis vector `e j`, indexed by `Fin d × Fin (p - 1)`. -/
def zeroSumFreeFamily (d p : ℕ) : Fin d × Fin (p - 1) → Fin d → ZMod p :=
  fun x j => if x.1 = j then 1 else 0

/-- Evaluation of the extremal family at a coordinate. -/
theorem zeroSumFreeFamily_apply (d p : ℕ) (x : Fin d × Fin (p - 1)) (j : Fin d) :
    zeroSumFreeFamily d p x j = if x.1 = j then (1 : ZMod p) else 0 := rfl

/-- The canonical extremal family of `d * (p - 1)` vectors admits no nonempty
zero-sum index set. Any input length that guarantees existence must therefore
exceed `d * (p - 1)`, the zero-sum-free side of the threshold `D ((ZMod p) ^ d)
= 1 + d * (p - 1)` recorded on the problem statement. -/
theorem zeroSumFreeFamily_not_hasZeroSumSubsetOn {d p : ℕ} (hp : 1 < p) :
    ¬ HasZeroSumSubsetOn (zeroSumFreeFamily d p) := by
  classical
  rintro ⟨I, hIne, hsum⟩
  -- Key counting: for every coordinate `j`, the selected block has cardinality
  -- divisible by `p`, yet at most `p - 1`.
  have hblock : ∀ j : Fin d, (I.filter (fun x => x.1 = j)).card = 0 := by
    intro j
    have hj : ((I.filter (fun x => x.1 = j)).card : ZMod p) = 0 := by
      simpa [zeroSumFreeFamily_apply] using congrFun hsum j
    have hdvd : p ∣ (I.filter (fun x => x.1 = j)).card :=
      (ZMod.natCast_eq_zero_iff _ p).mp hj
    have hle : (I.filter (fun x => x.1 = j)).card ≤ p - 1 := by
      have hinj : Set.InjOn (Prod.snd : Fin d × Fin (p - 1) → Fin (p - 1))
          (I.filter (fun x => x.1 = j) : Set (Fin d × Fin (p - 1))) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        exact Prod.ext (by rw [hx.2, hy.2]) hxy
      have h1 := Finset.card_le_card_of_injOn (β := Fin (p - 1)) Prod.snd
        (fun x _ => mem_univ _) hinj
      simpa using h1
    exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hIempty : I = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have hmem : y ∈ I.filter (fun x => x.1 = y.1) := Finset.mem_filter.mpr ⟨hy, rfl⟩
    have h0 := hblock y.1
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hmem
    simp at hmem
  exact hIne.ne_empty hIempty

/-- The canonical extremal family also rules out existence at every input length
strictly below the threshold: any family of `M ≤ d * (p - 1)` vectors embeds
into it (both index types are finite, so the cardinality bound yields an
embedding), and a nonempty zero-sum index set for the restricted family would
transport along the embedding to one for the full extremal family. -/
theorem exists_not_hasZeroSumSubsetOn_of_lt_threshold {d p : ℕ} (hp : 1 < p) {M : ℕ}
    (hM : M ≤ d * (p - 1)) : ∃ v : Fin M → Fin d → ZMod p, ¬ HasZeroSumSubsetOn v := by
  classical
  have hcard : Fintype.card (Fin M) ≤ Fintype.card (Fin d × Fin (p - 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact hM
  obtain ⟨e⟩ : Nonempty (Fin M ↪ (Fin d × Fin (p - 1))) :=
    Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => zeroSumFreeFamily d p (e i), fun hz => ?_⟩
  obtain ⟨I, hIne, hsum⟩ := hz
  refine zeroSumFreeFamily_not_hasZeroSumSubsetOn hp ⟨I.image e, hIne.image e, ?_⟩
  rw [Finset.sum_image e.injective.injOn]
  exact hsum

/-! ### The prefix-sum pigeonhole bound `D(G) ≤ #G` (upper bound side) -/

/-- Pigeonhole on prefix sums: among `M ≥ #G` vectors of a finite abelian group
`G`, some nonempty contiguous interval sums to zero. -/
theorem exists_zeroSumInterval {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ}
    (hcard : Fintype.card G ≤ M) (w : ℕ → G) :
    ∃ a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Finset.Ico a b, w i = 0 := by
  classical
  obtain ⟨a, b, hne, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (α := Fin (M + 1)) (fun k : Fin (M + 1) => ∑ i ∈ Finset.range (k : ℕ), w i)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le hcard)
  have main : ∀ x y : Fin (M + 1), (x : ℕ) < (y : ℕ) →
      ∑ i ∈ Finset.range (x : ℕ), w i = ∑ i ∈ Finset.range (y : ℕ), w i →
      ∃ a b : ℕ, a < b ∧ b ≤ M ∧ ∑ i ∈ Finset.Ico a b, w i = 0 := by
    intro x y hxy hcolxy
    have hyM : (y : ℕ) ≤ M := by
      have := y.isLt
      omega
    refine ⟨(x : ℕ), (y : ℕ), hxy, hyM, ?_⟩
    rw [Finset.sum_Ico_eq_sub w (Nat.le_of_lt hxy), sub_eq_zero]
    exact hcolxy.symm
  rcases Nat.lt_trichotomy (a : ℕ) (b : ℕ) with h | h | h
  · exact main a b h hcol
  · exact (hne (Fin.ext h)).elim
  · exact main b a h hcol.symm

/-- The classical Davenport bound `D(G) ≤ #G` in search form: any family of at
least `#G` vectors in a finite abelian group has a nonempty zero-sum index set. -/
theorem exists_zeroSumSubset_of_card_le {G : Type*} [AddCommGroup G] [Fintype G]
    {M : ℕ} (hcard : Fintype.card G ≤ M) (v : Fin M → G) :
    ∃ I : Finset (Fin M), I.Nonempty ∧ ∑ i ∈ I, v i = 0 := by
  classical
  have hGne : Nonempty G := ⟨0⟩
  have hcardpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr hGne
  have hMpos : 0 < M := by omega
  obtain ⟨a, b, hab, hbM, hsum⟩ := exists_zeroSumInterval hcard
    (fun i => if h : i < M then v ⟨i, h⟩ else 0)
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
  refine (Finset.sum_congr rfl fun i hi => ?_).trans hsum
  have hiM : i < M := hlt i hi
  simp only [hg, Nat.mod_eq_of_lt hiM, dite_eq_left hiM]

/-- Existence at input length `p ^ d` for every dimension: any `M ≥ p ^ d`
vectors in `(ZMod p) ^ d` have a nonempty zero-sum index set. For `d = 1` this
is the tight threshold `p = 1 + 1 * (p - 1)` of the problem statement. -/
theorem exists_zeroSumSubset_card_pow {d p : ℕ} (hp : 0 < p) {M : ℕ}
    (hM : p ^ d ≤ M) (v : Fin M → Fin d → ZMod p) : HasZeroSumSubsetOn v := by
  have hne : NeZero p := ⟨hp.ne'⟩
  have hcard : Fintype.card (Fin d → ZMod p) = p ^ d := by
    simp [Fintype.card_pi, ZMod.card]
  exact exists_zeroSumSubset_of_card_le (by omega) v

/-! ### A direct Erdős–Ginzburg–Ziv bridge (external Mathlib scaffold) -/

/-- Existence at input length `2 * p - 1` for dimension one, obtained directly
from Mathlib's `ZMod.erdos_ginzburg_ziv`: the selected index set has exactly
`p` elements. This exhibits the external Lean reference for the cyclic case;
the pigeonhole bound above is stronger, but EGZ applies to dimension one only. -/
theorem exists_zeroSumSubset_fin_one_of_egz {p : ℕ} (hp : 2 ≤ p) {M : ℕ}
    (hM : 2 * p - 1 ≤ M) (v : Fin M → Fin 1 → ZMod p) : HasZeroSumSubsetOn v := by
  classical
  obtain ⟨t, _, hcard, hsum⟩ := ZMod.erdos_ginzburg_ziv
    (s := (univ : Finset (Fin M))) (fun i => v i 0) (by simp; omega)
  refine ⟨t, Finset.card_pos.mp (by omega), ?_⟩
  funext j
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst hj0
  simpa [Finset.sum_apply] using hsum

/-! ### The `p = 2` exact threshold `D ((ZMod 2) ^ d) = d + 1` (both sides) -/

/-- Every nonzero scalar of `ZMod 2` equals `1`. Only the two-element carrier is
used; no primality input is needed. -/
theorem zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have hv := ZMod.val_lt x
  have h0 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
  have h1 : x.val = 1 := by omega
  rw [← ZMod.natCast_zmod_val x, h1]
  simp

/-- **Upper side of the `p = 2` threshold.** Any `M ≥ d + 1` vectors in
`(ZMod 2) ^ d` have a nonempty zero-sum index set. Since `M` exceeds the
dimension `d = finrank (ZMod 2) (Fin d → ZMod 2)`, the family is linearly
dependent; over `ZMod 2` the support of a nontrivial dependence is itself a
zero-sum index set, because every nonzero coefficient is `1`. Together with
`exists_not_hasZeroSumSubsetOn_of_lt_threshold` (at `p = 2`, `d + 1 =
1 + d * (2 - 1)`) this pins the exact threshold `D ((ZMod 2) ^ d) = d + 1`;
see `exists_zeroSumSubset_two_iff` for the paired statement. -/
theorem exists_zeroSumSubset_two {d M : ℕ} (hM : d + 1 ≤ M) (v : Fin M → Fin d → ZMod 2) :
    HasZeroSumSubsetOn v := by
  classical
  have hdep : ¬ LinearIndependent (R := ZMod 2) v := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at h1
    omega
  obtain ⟨c, hcsum, i₀, hcne⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨univ.filter (fun i => c i ≠ 0),
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcne⟩⟩, ?_⟩
  funext j
  have h0 := congrFun hcsum j
  simp only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
  simp only [Finset.sum_apply, Pi.zero_apply]
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
  by_cases hci : c i = 0
  · simp [hci]
  · simp [zmod_two_eq_one_of_ne_zero hci]

/-- **The exact `p = 2` threshold, both sides.** For every dimension `d` and
input length `M`: `d + 1 ≤ M` holds if and only if *every* family of `M` vectors
in `(ZMod 2) ^ d` has a nonempty zero-sum index set. The forward direction is
`exists_zeroSumSubset_two`; the reverse direction exhibits, for `M ≤ d =
d * (2 - 1)`, a zero-sum-free family via
`exists_not_hasZeroSumSubsetOn_of_lt_threshold`. This completes the pair
`D ((ZMod 2) ^ d) = d + 1 = 1 + d * (2 - 1)` recorded on the problem statement. -/
theorem exists_zeroSumSubset_two_iff {d M : ℕ} :
    d + 1 ≤ M ↔ ∀ v : Fin M → Fin d → ZMod 2, HasZeroSumSubsetOn v := by
  refine ⟨fun hM v => exists_zeroSumSubset_two hM v, fun hall => ?_⟩
  by_contra hlt
  obtain ⟨v, hv⟩ := exists_not_hasZeroSumSubsetOn_of_lt_threshold (d := d) (p := 2) (M := M)
    (by omega) (by omega)
  exact hv (hall v)

/-! ### The `d = 1` exact threshold `D (ZMod p) = p` (both sides) -/

/-- **The exact `d = 1` threshold, both sides, for every `p ≥ 2` (no primality
needed).** `p ≤ M` holds if and only if every family of `M` vectors in
`(ZMod p) ^ 1` has a nonempty zero-sum index set. The forward direction is
`exists_zeroSumSubset_card_pow` at `d = 1` (`p ^ 1 = p`, the pigeonhole bound
`D (G) ≤ #G`); the reverse direction exhibits, for `M < p`, a zero-sum-free
family of `M` vectors via `exists_not_hasZeroSumSubsetOn_of_lt_threshold`,
matching the problem statement threshold `p = 1 + 1 * (p - 1)`. -/
theorem exists_zeroSumSubset_fin_one_iff {p M : ℕ} (hp : 2 ≤ p) :
    p ≤ M ↔ ∀ v : Fin M → Fin 1 → ZMod p, HasZeroSumSubsetOn v := by
  refine ⟨fun hM v => exists_zeroSumSubset_card_pow (d := 1) (p := p) (M := M)
    (by omega) (by simpa using hM) v, fun hall => ?_⟩
  by_contra hlt
  obtain ⟨v, hv⟩ := exists_not_hasZeroSumSubsetOn_of_lt_threshold (d := 1) (p := p) (M := M)
    (by omega) (by omega)
  exact hv (hall v)

/-! ### R1 bridges: signed subsets and equal-sum tuples to zero-sum subsets

Combinatorial building blocks for the problem statement's route R1 ("coefficient
elimination by a uniform recursion"). They certify single merge steps of that
recursion and are deliberately *not* threshold statements: no uniform input
length or running-time bound is claimed here. -/

/-- **Disjoint-union transport for vector sums (R1).** The sum of a vector
family `v` over the union of a finite family of pairwise-disjoint index sets
splits into the sum of the subsums. This is the summation identity that lets
R1 combine equal or opposite signed-subset identities while keeping every
index used at most once. The proof delegates to Mathlib's `Finset.sum_biUnion`
(with the pairwise-disjointness hypothesis in its `Set.PairwiseDisjoint`
form). -/
theorem sum_biUnion_of_pairwise_disjoint {d p : ℕ} {κ ι : Type*} [DecidableEq ι]
    (v : ι → Fin d → ZMod p) (K : Finset κ) (A : κ → Finset ι)
    (hdisj : Set.PairwiseDisjoint (↑K : Set κ) A) :
    ∑ i ∈ K.biUnion A, v i = ∑ k ∈ K, ∑ i ∈ A k, v i :=
  Finset.sum_biUnion hdisj

/-- **R1 bridge: opposite sums to a zero-sum subset.** If two *disjoint* index
sets `A` and `B` carry opposite vector sums, `∑ i ∈ A, v i = -∑ i ∈ B, v i`,
then `A ∪ B` is a nonempty zero-sum index set: the signed identity becomes a
`0/1` identity on the union, with no index used twice. `A` nonempty suffices —
if `B = ∅` then `A` itself already sums to zero. No primality input is
needed; this is the direct passage from a signed subset identity to the problem statement's
`0/1` search target. -/
theorem zeroSum_of_opposite_sums {d p : ℕ} {ι : Type*} (v : ι → Fin d → ZMod p)
    {A B : Finset ι} (hA : A.Nonempty) (hdisj : Disjoint A B)
    (hsum : ∑ i ∈ A, v i = -∑ i ∈ B, v i) : HasZeroSumSubsetOn v := by
  classical
  refine ⟨A ∪ B, hA.mono Finset.subset_union_left, ?_⟩
  rw [Finset.sum_union hdisj, hsum]
  simp

/-- **R1 bridge: a pairwise-disjoint equal-sum `p`-tuple to a zero-sum
subset.** If `A : Fin p → Finset ι` is a pairwise-disjoint family of index
sets whose vector sums all equal one common `s`, with `NeZero p`, then the
union is a nonempty zero-sum index set whenever it is nonempty: the total sum
is `(p : ℕ) • s`, which vanishes pointwise because `(p : ZMod p) = 0`. At
`p = 2` this degenerates to "the union of two disjoint equal-sum index sets is
a zero-sum index set" (`-s = s` in `ZMod 2`), so the opposite-sum bridge and
the equal-sum bridge coincide there. A merge step only: it does not by itself
produce `p` disjoint equal-sum sets, nor any input-length or time bound. -/
theorem zeroSum_of_equal_sums {d p : ℕ} [NeZero p] {ι : Type*} [DecidableEq ι]
    (v : ι → Fin d → ZMod p) (A : Fin p → Finset ι)
    (hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin p)) : Set (Fin p)) A)
    {s : Fin d → ZMod p} (heq : ∀ k, ∑ i ∈ A k, v i = s)
    (hne : ((univ : Finset (Fin p)).biUnion A).Nonempty) : HasZeroSumSubsetOn v := by
  refine ⟨(univ : Finset (Fin p)).biUnion A, hne, ?_⟩
  have hsplit : ∑ i ∈ (univ : Finset (Fin p)).biUnion A, v i
      = ∑ k ∈ (univ : Finset (Fin p)), ∑ i ∈ A k, v i :=
    sum_biUnion_of_pairwise_disjoint v univ A hdisj
  have hcongr : ∑ k ∈ (univ : Finset (Fin p)), ∑ i ∈ A k, v i
      = ∑ k ∈ (univ : Finset (Fin p)), s :=
    Finset.sum_congr rfl fun k _ => heq k
  have hcard : ∑ k ∈ (univ : Finset (Fin p)), s = (p : ℕ) • s := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hsplit, hcongr, hcard, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
    zero_smul]

/-! ### The Olson route at `d = 1`: the truncated polynomial ring

First algebra block of the Olson group-algebra route (research draft, Round 3
draft section, records in Rounds 4–5): the `d = 1` display
`F_p [C_p] ≅ F_p [X] / (X ^ p - 1)` with its augmentation-type ideal
`(X - 1)`. Formalized here: the freshman's-dream identity for the display
generator, nilpotency of the generator and of the ideal it spans inside the
truncated quotient, and the sharpness of that nilpotency (index exactly `p`,
Round 5). This is the display layer only — the algebraic shadow of
the exact threshold `D (ZMod p) = p` at nilpotency index exactly `p`; **Olson's
theorem itself (the combinatorial-algebra nonvanishing lemma for zero-sum-free
sequences, and the filtration on product groups) is not touched.** -/

/-- The truncation ideal of the `d = 1` display: the principal ideal generated
by `X ^ p - 1` in `Polynomial (ZMod p)`. The quotient
`Polynomial (ZMod p) ⧸ truncIdeal p` is the coordinate ring of the display
`F_p [C_p] ≅ F_p [X] / (X ^ p - 1)` of the Olson group-algebra route. -/
noncomputable def truncIdeal (p : ℕ) : Ideal (Polynomial (ZMod p)) :=
  Ideal.span {Polynomial.X ^ p - Polynomial.C (1 : ZMod p)}

/-- **Freshman's dream for the `d = 1` display generator.** In
`Polynomial (ZMod p)` with `p` prime, `(X - 1) ^ p = X ^ p - 1`; under the
display `x ↦ X mod (X ^ p - 1)` this is the relation encoding `x ^ p = 1` for
the generator `x` of `C_p`. The proof is Mathlib's `sub_pow_char` followed by
`(C 1) ^ p = C (1 ^ p) = C 1` (`← map_pow`, `one_pow`); the
`CharP (Polynomial (ZMod p)) p` instance is found automatically from
`ZMod.charP` through `Polynomial.instCharP`. -/
theorem freshman_dream_X_sub_one {p : ℕ} [Fact (Nat.Prime p)] :
    (Polynomial.X - Polynomial.C (1 : ZMod p)) ^ p
      = Polynomial.X ^ p - Polynomial.C (1 : ZMod p) := by
  rw [sub_pow_char, ← map_pow, one_pow]

/-- **Nilpotency of the augmentation generator in the truncated ring.** In
`R = Polynomial (ZMod p) ⧸ truncIdeal p` the image of `X - 1` satisfies
`(X - 1) ^ p = 0`: by the freshman's dream the `p`-th power of the generator
*is* the truncator `X ^ p - 1`, which the quotient kills. Equivalently, the
image of `X - 1` is `IsNilpotent` with witness `p` (this statement verbatim).
This is the `d = 1` algebraic shadow of the exact threshold `D (ZMod p) = p`;
a statement about the display only, not Olson's theorem. -/
theorem trunc_augmentation_pow_eq_zero {p : ℕ} [Fact (Nat.Prime p)] :
    (Ideal.Quotient.mk (truncIdeal p)
        (Polynomial.X - Polynomial.C (1 : ZMod p))) ^ p = 0 := by
  rw [← map_pow, freshman_dream_X_sub_one]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- **The augmentation ideal of the truncated ring has `p`-th power `⊥`.** In
`R = Polynomial (ZMod p) ⧸ truncIdeal p`, the ideal spanned by the image of
`X - 1` satisfies `I ^ p = ⊥`: `Ideal.span_singleton_pow` reduces the power of
a principal ideal to the power of the generator, and the generator's power is
zero by `trunc_augmentation_pow_eq_zero`. This is the "truncation nilpotency
index `≤ p`" statement for the `d = 1` display — the first algebra layer of
the Olson route. The matching sharpness is the next theorem,
`trunc_augmentation_ideal_pow_ne_bot`; the whole `d ≥ 2` filtration is not
claimed here. -/
theorem trunc_augmentation_ideal_pow_eq_bot {p : ℕ} [Fact (Nat.Prime p)] :
    (Ideal.span {(Ideal.Quotient.mk (truncIdeal p)
        (Polynomial.X - Polynomial.C (1 : ZMod p)))} :
      Ideal (Polynomial (ZMod p) ⧸ truncIdeal p)) ^ p = ⊥ := by
  rw [Ideal.span_singleton_pow, trunc_augmentation_pow_eq_zero]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- **Sharpness of the truncation nilpotency: the index is exactly `p`.** In
`R = Polynomial (ZMod p) ⧸ truncIdeal p`, the augmentation ideal
`I = span {mk (X - C 1)}` satisfies `I ^ (p - 1) ≠ ⊥`: the `(p - 1)`-th power
of the generator is nonzero in the quotient. Paired with
`trunc_augmentation_ideal_pow_eq_bot` this pins the truncation nilpotency index
of the display at exactly `p`, the algebraic counterpart of the exact threshold
`D (ZMod p) = p` (`exists_zeroSumSubset_fin_one_iff`). The proof is a degree
count in the polynomial ring: vanishing of the generator's `(p - 1)`-th power
in the quotient would put the representative `(X - C 1) ^ (p - 1)` into
`span {X ^ p - C 1}`, i.e. would make the truncator `(X - C 1) ^ p` (by
`freshman_dream_X_sub_one`) divide `(X - C 1) ^ (p - 1)`; `Polynomial.Monic`
degree lemmas refute this (`p ≤ p - 1` would follow), with no unit-group or
field-structure input. -/
theorem trunc_augmentation_ideal_pow_ne_bot {p : ℕ} [Fact (Nat.Prime p)] :
    (Ideal.span {(Ideal.Quotient.mk (truncIdeal p)
        (Polynomial.X - Polynomial.C (1 : ZMod p)))} :
      Ideal (Polynomial (ZMod p) ⧸ truncIdeal p)) ^ (p - 1) ≠ ⊥ := by
  have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
  intro hbot
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem] at hbot
  have hdvd : (Polynomial.X ^ p - Polynomial.C (1 : ZMod p))
      ∣ (Polynomial.X - Polynomial.C (1 : ZMod p)) ^ (p - 1) :=
    Ideal.mem_span_singleton.mp hbot
  rw [← freshman_dream_X_sub_one] at hdvd
  have hdeg : ((Polynomial.X - Polynomial.C (1 : ZMod p)) ^ (p - 1)).natDegree
      = p - 1 := by
    rw [(Polynomial.monic_X_sub_C (1 : ZMod p)).natDegree_pow (p - 1),
      Polynomial.natDegree_X_sub_C, mul_one]
  have hne : (Polynomial.X - Polynomial.C (1 : ZMod p)) ^ (p - 1) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hltp : ((Polynomial.X - Polynomial.C (1 : ZMod p)) ^ (p - 1)).natDegree
      < ((Polynomial.X - Polynomial.C (1 : ZMod p)) ^ p).natDegree := by
    rw [(Polynomial.monic_X_sub_C (1 : ZMod p)).natDegree_pow (p - 1),
      (Polynomial.monic_X_sub_C (1 : ZMod p)).natDegree_pow p,
      Polynomial.natDegree_X_sub_C, mul_one]
    omega
  exact Polynomial.Monic.not_dvd_of_natDegree_lt
    ((Polynomial.monic_X_sub_C (1 : ZMod p)).pow p) hne hltp hdvd

/-! ### A `d = 2` vanishing engine in an abstract commutative ring

The second Olson block of this round (research draft, Round 5): the
nilpotent-element shadow of the `d = 2` Olson length `1 + 2 * (p - 1)`. In any
commutative ring, two elements whose `p`-th powers vanish already force every
mixed product of `2 * (p - 1) + 1` factors to vanish — fiber split, pigeonhole
on the two fiber sizes, power absorption. Instantiated on the `d = 1` display
this consumes the augmentation generator `mk (X - C 1)` as one of the two
nilpotent directions. This is a statement about nilpotent elements only: the
passage from zero-sum-free sequences in `(ZMod p) ^ 2` to such products is
Olson's combinatorial-algebra nonvanishing lemma and is not touched. -/

/-- **The `d = 2` vanishing engine (abstract commutative ring).** Let `x, y` be
elements of a commutative ring with `x ^ p = 0` and `y ^ p = 0`, and let
`e : Fin n → Fin 2` direct a product of `n` factors, the `i`-th being `x` when
`e i = 0` and `y` otherwise. If `2 * (p - 1) + 1 ≤ n` then the whole product is
zero. Proof: by commutativity the product equals `x ^ c₀ * y ^ c₁` where `c₀`,
`c₁` are the two fiber sizes of `e` and `c₀ + c₁ = n` (`Finset.prod_ite`
splits the product along the fibers, `Finset.prod_const` evaluates each fiber
product as a power, `Finset.card_filter_add_card_filter_not` counts); since
`2 * (p - 1) + 1 ≤ c₀ + c₁`, pigeonhole forces `p ≤ c₀` or `p ≤ c₁`; a factor
with exponent `p + k` vanishes (`pow_add` and the hypothesis), and zero
absorbs the product. -/
theorem prod_two_nilpotent_eq_zero {R : Type*} [CommRing R] {p n : ℕ}
    {x y : R} (hx : x ^ p = 0) (hy : y ^ p = 0) (e : Fin n → Fin 2)
    (hn : 2 * (p - 1) + 1 ≤ n) :
    ∏ i, (if e i = 0 then x else y) = 0 := by
  have hsplit : ∏ i, (if e i = 0 then x else y)
      = x ^ (Finset.univ.filter (fun i => e i = 0)).card
        * y ^ (Finset.univ.filter (fun i => ¬ (e i = 0))).card := by
    simp only [Finset.prod_ite, Finset.prod_const]
  have hcount : (Finset.univ.filter (fun i => e i = 0)).card
      + (Finset.univ.filter (fun i => ¬ (e i = 0))).card = n := by
    rw [Finset.card_filter_add_card_filter_not (fun i => e i = 0),
      Finset.card_univ, Fintype.card_fin]
  rcases Nat.lt_or_ge (Finset.univ.filter (fun i => e i = 0)).card p with hlt | hge
  · have hle : p ≤ (Finset.univ.filter (fun i => ¬ (e i = 0))).card := by omega
    obtain ⟨k, hk⟩ := Nat.le.dest hle
    rw [hsplit, ← hk, pow_add, hy, zero_mul, mul_zero]
  · have hle : p ≤ (Finset.univ.filter (fun i => e i = 0)).card := by omega
    obtain ⟨k, hk⟩ := Nat.le.dest hle
    rw [hsplit, ← hk, pow_add, hx, zero_mul, zero_mul]

/-- **The `d = 2` vanishing engine on the `d = 1` display.** In the truncated
ring `R = Polynomial (ZMod p) ⧸ truncIdeal p`, take `x` to be the augmentation
generator `mk (X - C 1)` — `p`-nilpotent by `trunc_augmentation_pow_eq_zero`,
nonvanishing below `p` by `trunc_augmentation_ideal_pow_ne_bot` — and let `y`
be any element of `R` with `y ^ p = 0`. Then every `e`-directed product of
`2 * (p - 1) + 1` factors, each `x` or `y`, is zero. Two commuting
`p`-nilpotent directions on the display already die at the `d = 2` Olson
length `1 + 2 * (p - 1)`; what is still missing for `D ((ZMod p) ^ 2)` is the
passage from zero-sum-free sequences to such products (Olson's nonvanishing
lemma). -/
theorem trunc_prod_two_nilpotent_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    {y : Polynomial (ZMod p) ⧸ truncIdeal p} (hy : y ^ p = 0)
    (e : Fin n → Fin 2) (hn : 2 * (p - 1) + 1 ≤ n) :
    ∏ i, (if e i = 0 then
        Ideal.Quotient.mk (truncIdeal p) (Polynomial.X - Polynomial.C (1 : ZMod p))
      else y) = 0 :=
  prod_two_nilpotent_eq_zero trunc_augmentation_pow_eq_zero hy e hn

/-! ### The `d = 2` display: two truncation generators over `MvPolynomial (Fin 2)`

The `d = 2` display layer of the Olson group-algebra route (research draft,
Round 6): the coordinate ring of the two-generator display
`F_p [C_p × C_p] ≅ F_p [Y₀, Y₁] / (Y₀ ^ p - 1, Y₁ ^ p - 1)`, realized as the
quotient of `MvPolynomial (Fin 2) (ZMod p)` by the ideal spanned by the two
truncators `Yⱼ ^ p - 1` (`Yⱼ = MvPolynomial.X j`, `j : Fin 2`). Formalized
here: the freshman's-dream identity for each display generator, the
`p`-nilpotency of each generator's image in the quotient, and the vanishing
of every mixed product of `2 * (p - 1) + 1` factors drawn from the two
generator images — the two-direction instantiation of
`prod_two_nilpotent_eq_zero`. This is the display layer only: it states that
the two truncation generators vanish at the Olson length `1 + 2 * (p - 1)`;
**no bound on `D ((ZMod p) ^ 2)` is claimed**, since the passage from
zero-sum-free sequences in `(ZMod p) ^ 2` to such products is Olson's
combinatorial-algebra nonvanishing lemma, which is not touched. The full
`d = 2` filtration chain in ideal-power form (every product of
`2 * (p - 1) + 1` *combinations* of the two generators vanishing) is not
claimed either. -/

/-- The truncation ideal of the `d = 2` display: the ideal spanned by the two
truncators `Yⱼ ^ p - 1` (`Yⱼ = MvPolynomial.X j`, `j : Fin 2`) in
`MvPolynomial (Fin 2) (ZMod p)`, presented as the span of the `Fin 2`-indexed
family (the range of a `Fin 2`-indexed family is exactly the two-element set
`{Y₀ ^ p - 1, Y₁ ^ p - 1}`). The quotient
`MvPolynomial (Fin 2) (ZMod p) ⧸ pair_trunc_ideal p` is the coordinate ring
of the display `F_p [C_p × C_p] ≅ F_p [Y₀, Y₁] / (Y₀ ^ p - 1, Y₁ ^ p - 1)` of
the Olson group-algebra route — the `d = 2` twin of `truncIdeal`. -/
noncomputable def pair_trunc_ideal (p : ℕ) : Ideal (MvPolynomial (Fin 2) (ZMod p)) :=
  Ideal.span (Set.range fun j : Fin 2 =>
    (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ p - 1)

/-- **Freshman's dream for the `d = 2` display generators.** In
`MvPolynomial (Fin 2) (ZMod p)` with `p` prime, `(Yⱼ - 1) ^ p = Yⱼ ^ p - 1`
for each `j : Fin 2` (`Yⱼ = MvPolynomial.X j`); under the display
`xⱼ ↦ Yⱼ mod (Y₀ ^ p - 1, Y₁ ^ p - 1)` this is the relation encoding
`xⱼ ^ p = 1` for the two standard generators of `C_p × C_p`. The proof is
Mathlib's `sub_pow_char` followed by `(C 1) ^ p = C (1 ^ p) = C 1` and
`C 1 = 1` (`← map_pow`, `one_pow`, `MvPolynomial.C_1`); the
`CharP (MvPolynomial (Fin 2) (ZMod p)) p` instance is found automatically
from `ZMod.charP` through the `MvPolynomial` instance of
`Mathlib/RingTheory/MvPolynomial/Basic.lean` — the multivariate twin of the
`d = 1` `freshman_dream_X_sub_one`. -/
theorem freshman_dream_Y_sub_one {p : ℕ} [Fact (Nat.Prime p)] (j : Fin 2) :
    (MvPolynomial.X j - MvPolynomial.C (1 : ZMod p)) ^ p
      = (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ p - 1 := by
  rw [sub_pow_char, ← map_pow, one_pow, MvPolynomial.C_1]

/-- **Nilpotency of the two display generators in the truncated ring.** In
`R₂ = MvPolynomial (Fin 2) (ZMod p) ⧸ pair_trunc_ideal p`, for each `j : Fin 2`
the image of `Yⱼ - 1` satisfies `(mk (Yⱼ - 1)) ^ p = 0`: by the freshman's
dream the `p`-th power of the generator *is* the truncator `Yⱼ ^ p - 1`, and
that truncator is one of the two spanning generators
(`Ideal.mem_span_range_self` on the `Fin 2`-indexed family of
`pair_trunc_ideal`), so the quotient kills it
(`Ideal.Quotient.eq_zero_iff_mem`). Equivalently, both truncation generators
are `IsNilpotent` with witness `p` (this statement verbatim). This is the
`d = 2` display layer only — no bound on `D ((ZMod p) ^ 2)` is claimed. -/
theorem pair_trunc_augmentation_pow_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (j : Fin 2) :
    (Ideal.Quotient.mk (pair_trunc_ideal p)
        (MvPolynomial.X j - MvPolynomial.C (1 : ZMod p))) ^ p = 0 := by
  rw [← map_pow, freshman_dream_Y_sub_one]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self (x := j))

/-- **The `d = 2` display layer: two truncation generators vanish at the
Olson length `1 + 2 * (p - 1)`.** In
`R₂ = MvPolynomial (Fin 2) (ZMod p) ⧸ pair_trunc_ideal p`, take `x` to be
the image of `Y₀ - 1` and `y` the image of `Y₁ - 1` (both `p`-nilpotent by
`pair_trunc_augmentation_pow_eq_zero`). Then every `e`-directed product of
`2 * (p - 1) + 1` factors, each `x` or `y`, is zero — a one-line
instantiation of the abstract `d = 2` vanishing engine
`prod_two_nilpotent_eq_zero` on the two display directions. What this states
is the vanishing of the two truncation generators at the Olson length
`1 + 2 * (p - 1)` and **not** a bound on `D ((ZMod p) ^ 2)`: the passage from
zero-sum-free sequences in `(ZMod p) ^ 2` to such mixed products is Olson's
combinatorial-algebra nonvanishing lemma, which is not formalized. -/
theorem pair_trunc_prod_two_nilpotent_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    (e : Fin n → Fin 2) (hn : 2 * (p - 1) + 1 ≤ n) :
    ∏ i, (if e i = 0 then
        Ideal.Quotient.mk (pair_trunc_ideal p)
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (1 : ZMod p))
      else
        Ideal.Quotient.mk (pair_trunc_ideal p)
          (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (1 : ZMod p))) = 0 :=
  prod_two_nilpotent_eq_zero (pair_trunc_augmentation_pow_eq_zero 0)
    (pair_trunc_augmentation_pow_eq_zero 1) e hn

/-! ### An iterated EGZ block-supply lemma

A certified supply step for the problem statement's routes R1/R3: peeling EGZ blocks off a
finite index set. An existence lemma about *blocks*; not a threshold statement
and not an algorithm — no running-time or uniformity claim is made. -/

/-- **Iterated EGZ supply.** Let `f : ι → ZMod p` with `p ≥ 2` and
`s : Finset ι` with `k * (2 * p - 1) ≤ #s`. Then there are `k` pairwise
disjoint index sets `t : Fin k → Finset ι`, each inside `s`, each of size
exactly `p`, and each with `∑ x ∈ t i, f x = 0`. Proof by induction on `k`
(generalizing `s`): `2 * p - 1 ≤ #s` lets `ZMod.erdos_ginzburg_ziv` peel one
`p`-element zero-sum block `t₀ ⊆ s` off `s`, and since `p ≤ 2 * p - 1` the
remainder `s \ t₀` still carries the remaining EGZ budget:
`k * (2 * p - 1) + p ≤ (k + 1) * (2 * p - 1) ≤ #s`. Each block is trivially an
equal-sum block (all sums are `0`), so this supplies certified blocks feeding
the R1 equal-sum merge and the R3 bucketing picture. It supplies blocks *in
principle* only: no uniform construction cost is claimed, and at `d = 1` each
single block is already a witness of the problem statement. -/
theorem exists_pairwise_disjoint_zeroSum_blocks {ι : Type*} [DecidableEq ι] {p : ℕ}
    (hp : 2 ≤ p) (f : ι → ZMod p) (k : ℕ) (s : Finset ι)
    (hs : k * (2 * p - 1) ≤ s.card) :
    ∃ t : Fin k → Finset ι,
      Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k)) t ∧
      (∀ i, (t i).card = p) ∧ (∀ i, ∑ x ∈ t i, f x = 0) ∧ (∀ i, t i ⊆ s) := by
  induction k generalizing s with
  | zero =>
    refine ⟨fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    intro a _ _ _ _
    exact a.elim0
  | succ k ih =>
    have hone : 1 * (2 * p - 1) ≤ (k + 1) * (2 * p - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsEGZ : 2 * p - 1 ≤ s.card := by simpa using hone.trans hs
    obtain ⟨t₀, ht₀s, ht₀card, ht₀sum⟩ := ZMod.erdos_ginzburg_ziv (s := s) f hsEGZ
    have hkey : k * (2 * p - 1) + p ≤ (k + 1) * (2 * p - 1) := by
      have hrw : (k + 1) * (2 * p - 1) = k * (2 * p - 1) + (2 * p - 1) := by ring
      rw [hrw]
      exact Nat.add_le_add_left (show p ≤ 2 * p - 1 by omega) _
    have htsub : ∀ a b c : ℕ, a + b ≤ c → a ≤ c - b := fun _ _ _ h => by omega
    have hs' : k * (2 * p - 1) ≤ (s \ t₀).card := by
      rw [Finset.card_sdiff_of_subset ht₀s, ht₀card]
      exact htsub _ _ _ (hkey.trans hs)
    obtain ⟨t', hdisj', hcard', hsum', hsub'⟩ := ih (s \ t₀) hs'
    refine ⟨Fin.snoc t' t₀, ?_, ?_, ?_, ?_⟩
    · intro a _ b _ hab
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
        · -- `Set.PairwiseDisjoint` presents the goal as a `Function.onFun`
          -- application; `Function.onFun_apply` beta-reduces it as a goal-term
          -- rewrite (a hand-written `show` target would re-elaborate the
          -- dependent `Fin.snoc` under an unknown expected type), after which
          -- `Fin.snoc_castSucc` sees the plain applications.
          rw [Function.onFun_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hdisj' (Finset.mem_coe.mpr (Finset.mem_univ a'))
            (Finset.mem_coe.mpr (Finset.mem_univ b'))
            (fun h => hab (congrArg Fin.castSucc h))
        · rw [Function.onFun_apply, Fin.snoc_castSucc, Fin.snoc_last]
          exact Finset.disjoint_of_subset_left (hsub' a') Finset.sdiff_disjoint
      · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
        · rw [Function.onFun_apply, Fin.snoc_last, Fin.snoc_castSucc]
          exact (Finset.disjoint_of_subset_left (hsub' b') Finset.sdiff_disjoint).symm
        · exact absurd rfl hab
    · intro a
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hcard' a'
      · rw [Fin.snoc_last]; exact ht₀card
    · intro a
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hsum' a'
      · rw [Fin.snoc_last]; exact ht₀sum
    · intro a
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact (hsub' a').trans Finset.sdiff_subset
      · rw [Fin.snoc_last]; exact ht₀s

end QuantumAlgorithmResearch.FiniteFieldZeroSum

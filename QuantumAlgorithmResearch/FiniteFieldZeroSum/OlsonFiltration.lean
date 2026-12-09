module

public import QuantumAlgorithmResearch.FiniteFieldZeroSum.Basic
public import QuantumAlgorithmResearch.FiniteFieldZeroSum.Olson
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Action.Pi
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.Ring
import Qatlib.Foundations.FiniteGroupAlg.CharP.MonoidAlgebra


/-!
# Olson's ideal-power filtration O2 and the threshold assembly

Round 8 of the Olson group-algebra route (research draft, Round 6 spec item 2
and the Round 7 carrier bookkeeping): the ideal-power filtration chain O2 on
the *direct* group-algebra carrier `AddMonoidAlgebra (ZMod p) (Fin d → ZMod p)`
— the carrier decided by the Round 6 spec item 3(a) and already used by O1 in
`Olson.lean` — together with the contrapositive assembly of O1 with the chain,
which closes **Olson's upper threshold `D ((ZMod p) ^ d) ≤ 1 + d * (p - 1)`
for every dimension `d` and every prime `p`** (the region `d ≥ 2, p ≥ 3` left
open by rounds 1–7), and, paired with the round-1 extremal family, pins the
exact threshold `D ((ZMod p) ^ d) = 1 + d * (p - 1)` for prime `p`.

The blocks, each a small theorem:

* `of'_zero`, `of'_pow`: the monomial identities `X ^ 0 = 1` and
  `X ^ g ^ n = X ^ (n • g)` (the power twin of Olson's `of'_mul_of'`).
* `charP_addMonoidAlgebra`: the characteristic lifts from `R` to `R [G]`,
  through the `rfl`-level `natCast` description `(n : R [G]) = single 0 (n : R)`
  and `single_eq_zero`.
* `of'_sub_one_pow_eq_zero`: **freshman's dream on the group algebra** —
  `(X ^ g - 1) ^ p = X ^ (p • g) - 1 = X ^ 0 - 1 = 0` whenever `p • g = 0` in
  characteristic `p` (`sub_pow_char` after the lifted `CharP`). Instantiated at
  the standard basis `g = Pi.single j 1` of `(ZMod p) ^ d`, whose `p`-multiple
  vanishes by `ZMod.natCast_self`, this is the group-algebra-side generator
  nilpotency of the Round 6 spec — the work the round-6 sketch predicted
  ("freshman plus `p • e_j = 0`"), now on the direct carrier.
* `prod_fin_nilpotent_eq_zero`: **the `d`-ary vanishing engine**, generalizing
  round 5's `prod_two_nilpotent_eq_zero` from two to `d` `p`-nilpotent
  directions: any product of `d * (p - 1) + 1` factors drawn from a family
  `x : Fin d → R` with `x j ^ p = 0` is zero. Proof by `Finset.prod_fiberwise'`
  (the product regroups as `∏ j, x j ^ (fiber size)`), the fiberwise count
  `∑ j, #(e ⁻¹' {j}) = n`, and pigeonhole: some fiber has size `≥ p`, and its
  factor is `x j ^ (p + k) = 0`.
* `span_pow_le_span_prod`: in any commutative ring, the `n`-th power of the
  ideal spanned by a family `x : Fin d → A` is contained in the span of the
  `n`-fold pointwise products of the family — by induction through
  `Ideal.mul_mono` and `Ideal.span_mul_span`, the successor step regrouping
  `(∏ Fin n) * x j` as the `Fin.snoc` product.
* `augmentationIdeal`, `augmentation_ideal_pow_eq_bot`: **the filtration chain
  O2**: `𝔪 = span {X ^ {e j} - 1 : j ∈ Fin d} ⊆ F_p [(ZMod p) ^ d]` satisfies
  `𝔪 ^ (d * (p - 1) + 1) = ⊥`. The chain lemma reduces the power to the span
  of products, and every product vanishes by the engine (each generator being
  `p`-nilpotent by the freshman identity above).
* `of'_nsmul_sub_one_mem_span_singleton`: the one-generator scaling lemma
  `X ^ (k • g) - 1 ∈ span {X ^ g - 1}` (induction on `k`: the successor splits
  `X ^ ((k+1) • g) - 1 = X ^ (k • g) * (X ^ g - 1) + (X ^ (k • g) - 1)`).
* `prod_sub_one_mem_span_range`: the multi-coordinate telescope
  `(∏ j, Y j) - 1 ∈ span {Y j - 1}` (induction on the finset of coordinates:
  `Y k * ∏ - 1 = Y k * (∏ - 1) + (Y k - 1)`).
* `of'_sub_one_mem_augmentationIdeal`: **the assembly membership block** —
  `X ^ g - 1 ∈ 𝔪` for *every* `g : (ZMod p) ^ d`: decompose
  `g = ∑ j, Pi.single j (g j)` (`pi_eq_sum_univ'`), rewrite `X ^ g` as the
  product `∏ j, X ^ (Pi.single j (g j))` (Olson's `prod_of'_eq_of'`), telescope
  into the span of the `Y j - 1`, and scale each `Y j - 1` into
  `span {X ^ {e j} - 1}` through the `ZMod` bridge
  `Pi.single j (g j) = ((g j).val : ℕ) • (Pi.single j 1)`
  (`Nat.cast_smul_eq_nsmul` + `ZMod.natCast_zmod_val`). No primality is used.
* `exists_zeroSumSubset_of_olson`: **the contrapositive assembly (Olson's
  theorem at prime `p`, all dimensions).** If `d * (p - 1) + 1 ≤ M`, every
  family `v : Fin M → Fin d → ZMod p` has a nonempty zero-sum index set.
  Otherwise O1 (`prod_of'_sub_single_ne_zero_univ` at `a i = 1`) makes
  `∏ i, (X ^ {v i} - 1) ≠ 0`; but each factor lies in `𝔪` by the membership
  block, so the product lies in `𝔪 ^ M ≤ 𝔪 ^ (d * (p - 1) + 1) = ⊥` — the
  contradiction. Note the hypothesis strength is exactly right: O1 needs
  `IsDomain (ZMod p)` (prime `p`), while membership needs nothing.
* `exists_zeroSumSubset_olson_iff`: the paired threshold statement: for prime
  `p`, `d * (p - 1) + 1 ≤ M` iff *every* `M`-family in `(ZMod p) ^ d` has a
  nonempty zero-sum index set. With round 1's extremal family this pins
  `D ((ZMod p) ^ d) = 1 + d * (p - 1)` for every `d` and prime `p` — the
  Olson route's target, closing the `d ≥ 2, p ≥ 3` corner of the problem statement
  (the boundary columns `p = 2` and `d = 1` were already matched pairs).

Status discipline: the carrier is the direct group algebra throughout (no
`MvPolynomial` transport; the round-6 display `R₂` stays a parallel coordinate
model); the statements are existence/threshold statements about the problem statement's
search target only — no algorithmic claim, no running-time or uniformity-in-`p`
claim, and no Olson-1969 page-level verification beyond the secondary source
(Smertnig, arXiv:0907.4913) already recorded in the research draft. Not
formalized: composite moduli, general finite abelian groups (only the
`(ZMod p) ^ d` family is covered), and every algorithmic question of the problem statement.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.FiniteFieldZeroSum

open Finset AddMonoidAlgebra

/-! ### Monomial identities: `X ^ 0 = 1` and powers -/

/-- **The `d`-ary vanishing engine (abstract commutative ring).** Generalizing
round 5's two-direction engine `prod_two_nilpotent_eq_zero`: if `x : Fin d → R`
is a family of `p`-nilpotent elements (`x j ^ p = 0`) and `e : Fin n → Fin d`
directs a product of `n ≥ d * (p - 1) + 1` factors, the `i`-th being
`x (e i)`, then the product is zero. Proof: `Finset.prod_fiberwise'` regroups
the product as `∏ j, x j ^ (#(e ⁻¹' {j}))`; the fiber sizes sum to `n`, so by
pigeonhole some fiber has size `≥ p`, and its factor `x j ^ (p + k)` vanishes
by `pow_add`; a zero factor kills the whole product. -/
theorem prod_fin_nilpotent_eq_zero {R : Type*} [CommRing R] {p d n : ℕ}
    (x : Fin d → R) (hx : ∀ j, x j ^ p = 0) (e : Fin n → Fin d)
    (hn : d * (p - 1) + 1 ≤ n) :
    ∏ i, x (e i) = 0 := by
  classical
  have hfib : ∏ i, x (e i)
      = ∏ j : Fin d, x j ^ ((univ.filter (fun i => e i = j) : Finset (Fin n))).card := by
    rw [← Finset.prod_fiberwise' (univ : Finset (Fin n)) e x]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_const _
  have hcount : ∑ j : Fin d, ((univ.filter (fun i => e i = j) : Finset (Fin n))).card = n := by
    have h2 := Finset.sum_fiberwise (univ : Finset (Fin n)) e (fun _ => (1 : ℕ))
    simpa using h2
  by_cases hb : ∃ j : Fin d, p ≤ ((univ.filter (fun i => e i = j) : Finset (Fin n))).card
  · obtain ⟨j, hj⟩ := hb
    have hz : x j ^ ((univ.filter (fun i => e i = j) : Finset (Fin n))).card = 0 := by
      obtain ⟨k, hk⟩ := Nat.le.dest hj
      rw [← hk, pow_add, hx j, zero_mul]
    rw [hfib, Finset.prod_eq_zero (mem_univ j) hz]
  · push Not at hb
    have hle : n ≤ d * (p - 1) := by
      calc n = ∑ j : Fin d, ((univ.filter (fun i => e i = j) : Finset (Fin n))).card :=
            hcount.symm
        _ ≤ ∑ j ∈ (univ : Finset (Fin d)), (p - 1) :=
            Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (hb j)
        _ = d * (p - 1) := by simp [Finset.sum_const]
    omega

/-! ### Ideal powers of a finitely spanned ideal -/

/-- **Ideal powers of a spanned family are spanned by the pointwise products.**
The `n`-th power of `span (range x)` is contained in the span of the `n`-fold
products `∏ i, x (e i)` (`e : Fin n → Fin d`). Induction on `n`: the base is
`span {1} = ⊤` (the empty product is `1`); the successor step multiplies by one
more generator through `Ideal.mul_mono` and `Ideal.span_mul_span`, regrouping
`(∏ Fin n, x ∘ e₁) * x j` as the `Fin.snoc e₁ j` product
(`Fin.prod_univ_castSucc` + `Fin.snoc_castSucc` + `Fin.snoc_last`). -/
theorem span_pow_le_span_prod {A : Type*} [CommRing A] {d : ℕ} (x : Fin d → A) :
    ∀ n : ℕ, (Ideal.span (Set.range x) : Ideal A) ^ n
      ≤ Ideal.span (Set.range fun e : Fin n → Fin d => ∏ i, x (e i)) := by
  intro n
  induction n with
  | zero =>
    have : Nonempty (Fin 0 → Fin d) := ⟨fun i => i.elim0⟩
    have h1 : (Set.range fun e : Fin 0 → Fin d => ∏ i, x (e i)) = {1} := by simp
    rw [pow_zero, Ideal.one_eq_top, h1, Ideal.span_singleton_one]
  | succ n ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih (le_refl _)).trans ?_
    rw [Ideal.span_mul_span]
    refine Submodule.span_mono ?_
    rintro m ⟨a, ha, b, hb, rfl⟩
    obtain ⟨e₁, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    have hsnoc : ∏ i : Fin (n + 1), x ((Fin.snoc e₁ j : Fin (n + 1) → Fin d) i)
        = (∏ i : Fin n, x (e₁ i)) * x j := by
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    exact Set.mem_range.mpr ⟨Fin.snoc e₁ j, hsnoc⟩

/-! ### The augmentation-type ideal and the filtration chain O2 -/

/-- The augmentation-type ideal of the direct group algebra
`F_p [(ZMod p) ^ d]`: the span of the standard-basis augmentation generators
`X ^ {e j} - 1` with `e j = Pi.single j 1` (`Set.range` over `Fin d`, matching
`pair_trunc_ideal`'s `Fin 2` presentation on the display side). -/
noncomputable def augmentationIdeal (d p : ℕ) :
    Ideal (AddMonoidAlgebra (ZMod p) (Fin d → ZMod p)) :=
  Ideal.span (Set.range fun j : Fin d =>
    (of' (ZMod p) (Fin d → ZMod p) (Pi.single (M := fun _ => ZMod p) j 1) - 1 :
      AddMonoidAlgebra (ZMod p) (Fin d → ZMod p)))

/-- **The ideal-power filtration chain O2.** In `F_p [(ZMod p) ^ d]`, the
augmentation-type ideal `𝔪 = span {X ^ {e j} - 1}` satisfies
`𝔪 ^ (d * (p - 1) + 1) = ⊥`: `span_pow_le_span_prod` reduces the power to the
span of the `(d * (p - 1) + 1)`-fold products of the generators, and each such
product is zero by the `d`-ary engine, every generator being `p`-nilpotent by
the freshman identity `of'_sub_one_pow_eq_zero` (the basis vector's `p`-multiple
vanishes through `Nat.cast_smul_eq_nsmul` + `ZMod.natCast_self`). This is the
Round 6 spec's O2, on the direct carrier — the ideal-power form that the
elementwise round-6 display statement deliberately did not claim. -/
theorem augmentation_ideal_pow_eq_bot {d p : ℕ} [Fact (Nat.Prime p)] :
    (augmentationIdeal d p) ^ (d * (p - 1) + 1) = ⊥ := by
  have : NeZero p := ⟨(Fact.out (p := Nat.Prime p)).ne_zero⟩
  set x : Fin d → AddMonoidAlgebra (ZMod p) (Fin d → ZMod p) := fun j =>
    of' (ZMod p) (Fin d → ZMod p) (Pi.single (M := fun _ => ZMod p) j 1) - 1 with hxdef
  have hx : ∀ j, x j ^ p = 0 := fun j =>
    Qatlib.Foundations.FiniteGroupAlg.CharP.of'_sub_one_pow_eq_zero _ (by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul])
  have hle := span_pow_le_span_prod (x := x) (d * (p - 1) + 1)
  have hunfold : augmentationIdeal d p = Ideal.span (Set.range x) := rfl
  rw [hunfold]
  refine le_antisymm (hle.trans ?_) bot_le
  have hbot : (Ideal.span (Set.range fun e : Fin (d * (p - 1) + 1) → Fin d =>
      ∏ i, x (e i)) : Ideal (AddMonoidAlgebra (ZMod p) (Fin d → ZMod p))) = ⊥ :=
    Ideal.span_eq_bot.mpr fun m hm => by
      obtain ⟨e, rfl⟩ := hm
      exact prod_fin_nilpotent_eq_zero x hx e (le_refl _)
  rw [hbot]

/-! ### The membership block: every `X ^ g - 1` lies in `𝔪` -/

/-- **The one-generator scaling lemma.** `X ^ (k • g) - 1 ∈ span {X ^ g - 1}`
for every natural `k`: induction on `k` through the successor split
`X ^ ((k+1) • g) - 1 = X ^ (k • g) * (X ^ g - 1) + (X ^ (k • g) - 1)`, the first
summand landing in the ideal by `Ideal.mul_mem_left` (ideals absorb
multiplication), the second by the induction hypothesis. -/
theorem of'_nsmul_sub_one_mem_span_singleton {R G : Type*} [CommRing R] [AddCommGroup G]
    (g₀ : G) (k : ℕ) :
    of' R G (k • g₀) - 1 ∈ Ideal.span {of' R G g₀ - 1} := by
  induction k with
  | zero => rw [zero_nsmul, Qatlib.Foundations.FiniteGroupAlg.CharP.of'_zero, sub_self]; exact Ideal.zero_mem _
  | succ k ih =>
    have hrw : of' R G ((k + 1) • g₀) - 1
        = of' R G (k • g₀) * (of' R G g₀ - 1) + (of' R G (k • g₀) - 1) := by
      rw [succ_nsmul, ← of'_mul_of']; ring
    rw [hrw]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) ih

/-- **The multi-coordinate telescope.** In any commutative ring, the product of
a finite family minus one lies in the span of the single-coordinate defects:
`(∏ j, Y j) - 1 ∈ span {Y j - 1}`. Induction on the coordinate finset through
`Y k * ∏ - 1 = Y k * (∏ - 1) + (Y k - 1)`; the scalar `Y k`-multiple is absorbed
by `Ideal.mul_mem_left`, the coordinate defect `Y k - 1` is a spanning
generator (`Ideal.mem_span_range_self`). -/
theorem prod_sub_one_mem_span_range {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : ι → A) :
    (∏ j : ι, Y j) - 1 ∈ Ideal.span (Set.range fun j => Y j - 1) := by
  classical
  have key : ∀ s : Finset ι,
      (∏ j ∈ s, Y j) - 1 ∈ Ideal.span (Set.range fun j => Y j - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, sub_self]; exact Ideal.zero_mem _
    | insert k s hk ih =>
      have hrw : Y k * ∏ j ∈ s, Y j - 1
          = Y k * ((∏ j ∈ s, Y j) - 1) + (Y k - 1) := by ring
      rw [Finset.prod_insert hk, hrw]
      exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mem_span_range_self (x := k))
  exact key univ

/-- **The assembly membership block.** Every group-algebra factor `X ^ g - 1`
lies in the augmentation-type ideal `𝔪`, for every `g : (ZMod p) ^ d` — no
primality is used, only `p ≠ 0` (in `ZMod 0 ≅ ℤ` a negative coordinate genuinely
escapes the natural-number scaling). Route: decompose `g` along the standard
basis (`pi_eq_sum_univ'`: `g = ∑ j, (g j) • Pi.single j 1`), rewrite `X ^ g` as
the monomial product `∏ j, X ^ (Pi.single j (g j))` (Olson's
`prod_of'_eq_of'`), telescope the product minus one into the span of the
coordinate factors (`prod_sub_one_mem_span_range`), and scale each coordinate
factor into `span {X ^ {e j} - 1}` (`of'_nsmul_sub_one_mem_span_singleton` at
`k = (g j).val`, through the `ZMod` bridge
`Pi.single j (g j) = ((g j).val : ℕ) • (Pi.single j 1)`), each such span
sitting inside `𝔪` because its generator is a spanning generator
(`Submodule.span_singleton_le_iff_mem` of `Ideal.mem_span_range_self`). -/
theorem of'_sub_one_mem_augmentationIdeal {d p : ℕ} [NeZero p] (g : Fin d → ZMod p) :
    of' (ZMod p) (Fin d → ZMod p) g - 1 ∈ augmentationIdeal d p := by
  have hsum : (∑ j : Fin d, Pi.single (M := fun _ => ZMod p) j (g j)) = g := by
    have h := pi_eq_sum_univ' g
    calc ∑ j : Fin d, Pi.single (M := fun _ => ZMod p) j (g j)
        = ∑ j : Fin d, (g j) • (Pi.single (M := fun _ => ZMod p) j (1 : ZMod p)) :=
            Finset.sum_congr rfl fun j _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      _ = g := h.symm
  have hprod : of' (ZMod p) (Fin d → ZMod p) g
      = ∏ j : Fin d, of' (ZMod p) (Fin d → ZMod p)
          (Pi.single (M := fun _ => ZMod p) j (g j)) := by
    rw [prod_of'_eq_of', hsum]
  rw [hprod]
  have hmemj : ∀ j : Fin d, (of' (ZMod p) (Fin d → ZMod p)
        (Pi.single (M := fun _ => ZMod p) j (g j)) - 1 :
        AddMonoidAlgebra (ZMod p) (Fin d → ZMod p)) ∈ augmentationIdeal d p := by
    intro j
    have hcoe : Pi.single (M := fun _ => ZMod p) j (g j)
        = ((g j).val : ℕ) • (Pi.single (M := fun _ => ZMod p) j (1 : ZMod p)) := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, ← Pi.single_smul,
        smul_eq_mul, mul_one]
    have hsmall : Ideal.span {(of' (ZMod p) (Fin d → ZMod p)
        (Pi.single (M := fun _ => ZMod p) j (1 : ZMod p)) - 1)} ≤ augmentationIdeal d p :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_span_range_self (x := j))
    rw [hcoe]
    exact hsmall (of'_nsmul_sub_one_mem_span_singleton _ _)
  refine (Submodule.span_le.mpr ?_) (prod_sub_one_mem_span_range _)
  rintro m ⟨j, hj⟩
  subst hj
  exact hmemj j

/-! ### Olson's upper threshold at prime `p`, every dimension -/

/-- **Olson's theorem for `(ZMod p) ^ d` (upper threshold, all dimensions,
prime `p`).** Every family of `M ≥ d * (p - 1) + 1` vectors in
`(ZMod p) ^ d` has a nonempty zero-sum index set — the contrapositive assembly
of O1 with the filtration chain O2: if `v` were zero-sum-free, O1
(`prod_of'_sub_single_ne_zero_univ` at `a i = 1`, over the integral domain
`ZMod p`) would make `∏ i, (X ^ {v i} - 1) ≠ 0`; but each factor lies in `𝔪`
(`of'_sub_one_mem_augmentationIdeal`), so the product lies in
`𝔪 ^ M ≤ 𝔪 ^ (d * (p - 1) + 1) = ⊥` (`Ideal.prod_mem_prod`,
`Ideal.pow_le_pow_right`, `augmentation_ideal_pow_eq_bot`) and is zero — the
contradiction. This closes the `d ≥ 2, p ≥ 3` region left open by rounds 1–7;
paired with the round-1 extremal family it pins
`D ((ZMod p) ^ d) = 1 + d * (p - 1)` for every `d` and prime `p`. -/
theorem exists_zeroSumSubset_of_olson {d p : ℕ} [Fact (Nat.Prime p)] {M : ℕ}
    (hM : d * (p - 1) + 1 ≤ M) (v : Fin M → Fin d → ZMod p) :
    HasZeroSumSubsetOn v := by
  have : NeZero p := ⟨(Fact.out (p := Nat.Prime p)).ne_zero⟩
  by_contra hzs
  have hzsf : ZeroSumFree v := fun J hJ hsum => hzs ⟨J, hJ, hsum⟩
  have hne : ∏ i, (of' (ZMod p) (Fin d → ZMod p) (v i)
      - AddMonoidAlgebra.single 0 (1 : ZMod p)) ≠ 0 :=
    prod_of'_sub_single_ne_zero_univ v (fun _ => 1) hzsf (fun _ => one_ne_zero)
  have hmem : ∀ i : Fin M, of' (ZMod p) (Fin d → ZMod p) (v i)
      - AddMonoidAlgebra.single 0 (1 : ZMod p) ∈ augmentationIdeal d p := by
    intro i
    rw [← one_def]
    exact of'_sub_one_mem_augmentationIdeal (v i)
  have hprodmem : (∏ i, (of' (ZMod p) (Fin d → ZMod p) (v i)
        - AddMonoidAlgebra.single 0 (1 : ZMod p)) :
      AddMonoidAlgebra (ZMod p) (Fin d → ZMod p))
      ∈ augmentationIdeal d p ^ M := by
    have h1 : (∏ i, (of' (ZMod p) (Fin d → ZMod p) (v i)
          - AddMonoidAlgebra.single 0 (1 : ZMod p)) :
        AddMonoidAlgebra (ZMod p) (Fin d → ZMod p))
        ∈ ∏ i : Fin M, augmentationIdeal d p :=
      Ideal.prod_mem_prod fun i _ => hmem i
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have hle : augmentationIdeal d p ^ M
      ≤ (⊥ : Ideal (AddMonoidAlgebra (ZMod p) (Fin d → ZMod p))) := by
    rw [← augmentation_ideal_pow_eq_bot]
    exact Ideal.pow_le_pow_right hM
  exact hne ((Submodule.mem_bot _).mp (hle hprodmem))

/-- **The Olson threshold for `(ZMod p) ^ d`, both sides, prime `p`.** For every
dimension `d` and input length `M`: `d * (p - 1) + 1 ≤ M` iff every family of
`M` vectors in `(ZMod p) ^ d` has a nonempty zero-sum index set. The forward
direction is `exists_zeroSumSubset_of_olson`; the reverse direction exhibits,
for `M ≤ d * (p - 1)`, a zero-sum-free family via the round-1 extremal family
(`exists_not_hasZeroSumSubsetOn_of_lt_threshold`, `1 < p` from primality).
Together with the boundary columns already matched (`p = 2` all `d`,
`d = 1` all `p ≥ 2`), this completes `D ((ZMod p) ^ d) = 1 + d * (p - 1)` for
every `d` and prime `p` — the Olson route's threshold target. -/
theorem exists_zeroSumSubset_olson_iff {d p : ℕ} [Fact (Nat.Prime p)] {M : ℕ} :
    d * (p - 1) + 1 ≤ M ↔ ∀ v : Fin M → Fin d → ZMod p, HasZeroSumSubsetOn v := by
  refine ⟨fun hM v => exists_zeroSumSubset_of_olson hM v, fun hall => ?_⟩
  by_contra hlt
  have hp : 1 < p := (Fact.out (p := Nat.Prime p)).one_lt
  obtain ⟨v, hv⟩ := exists_not_hasZeroSumSubsetOn_of_lt_threshold (d := d) (p := p) (M := M)
    hp (by omega)
  exact hv (hall v)

end QuantumAlgorithmResearch.FiniteFieldZeroSum

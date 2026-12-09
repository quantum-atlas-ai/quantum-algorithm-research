module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

/-!
# Olson's nonvanishing lemma: the constant coefficient of `∏ (X ^ g i − a i)`

Round 7 of the Olson group-algebra route (research draft, Round 6 spec,
statement confirmed against Smertnig's rendering of the van Emde Boas–
Kruyswijk/Olson Theorem A, arXiv:0907.4913v2 §1): the combinatorial-algebra
passage from a zero-sum-free sequence to a nonzero group-algebra product,
formalized here as **Lemma O1** on the direct group-algebra carrier
`AddMonoidAlgebra R G` (the carrier decision of the Round 6 spec, item 3(a):
no `MvPolynomial` transport).

Concretely, for `G` an additive commutative group and `R` a commutative ring,
write `X ^ g = AddMonoidAlgebra.of' R G g` for the basis monomial
(`Finsupp.single g 1`) and embed the scalar `a : R` as `single 0 a`
(`AddMonoidAlgebra.single 0 a`, the `X ^ 0`-single with value `a`),
so the Olson factor is `X ^ g i − a i`:

* `ZeroSumFree g`: the sequence predicate — no *nonempty* finset of indices
  sums to zero. Sequences are indexed families `g : ι → G`, so repeated
  elements occupy distinct indices and subset sums carry multiplicity
  automatically.
* `of'_mul_of'`, `prod_of'_eq_of'`: the monomial identities
  `X ^ a * X ^ b = X ^ (a + b)` and `∏ i ∈ J, X ^ (g i) = X ^ (∑ i ∈ J, g i)`
  (the subset-sum monomial; input for the future assembly, not needed for
  O1's coefficient argument itself).
* `of'_sub_single_mul_apply`: the coefficient recurrence — multiplying by one
  more factor `X ^ g₀ − a` translates the coefficient at `y` by `−g₀` and
  subtracts `a` times the un-translated coefficient:
  `((X ^ g₀ − a) * f) y = f (y − g₀) − a * f y`.
* `exists_subset_sum_of_ne_zero`: the support-inclusion lemma (spec item b):
  a nonzero coefficient of `∏ i ∈ J, (X ^ (g i) − a i)` sits only at a subset
  sum `∑ i ∈ J', g i` with `J' ⊆ J`. Induction on `J` through the recurrence
  above; no `a ≠ 0` and no domain hypothesis is used.
* `prod_of'_sub_single_coeff_zero`: **the `c₀`-coefficient lemma (spec item
  c)**: for a zero-sum-free `g`, the constant coefficient of the product is
  `(-1) ^ (J.card) * ∏ i ∈ J, a i`. The zero-sum-free hypothesis excludes
  every translated term `f (− g k)` of the recurrence, because a subset `J'`
  with `∑ i ∈ J', g i = − g k` would make `insert k J'` a nonempty zero-sum
  index set; only the all-scalar branch `J' = ∅` survives. The identity holds
  in every commutative ring — no domain hypothesis.
* `prod_of'_sub_single_ne_zero`: **the nonvanishing conclusion (spec item d,
  Lemma O1)**: over an integral domain, a product of factors `X ^ (g i) − a i`
  with every `a i ≠ 0` is nonzero, because its constant coefficient is the
  unit product `(-1) ^ (J.card) * ∏ i ∈ J, a i ≠ 0`. The `_univ` twins state
  both at `J = univ` over `Fin l`, the sequence form `S = (g₁, …, g_l)` of
  the Round 6 spec.

Status discipline: this module formalizes the nonvanishing lemma O1 only —
for *any* additive commutative group (finiteness is not used) and *any*
commutative integral domain. It does **not** formalize: the ideal-power
filtration chain O2 (`𝔪 ^ (d * (p - 1) + 1) = ⊥` on the augmentation-type
ideal, which needs the multinomial expansion of products of combinations),
the contrapositive assembly of O1 with the display vanishing into the Olson
threshold `D ((ZMod p) ^ d) ≤ 1 + d * (p - 1)` for `d ≥ 2`, `p ≥ 3`, or any
algorithmic statement of the problem statement.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.FiniteFieldZeroSum

open Finset AddMonoidAlgebra

variable {ι R G : Type*}

/-- The zero-sum-freeness predicate for an indexed family in an additive
commutative monoid: no nonempty finset of indices sums to zero. Sequences
are indexed families `g : ι → G`, so repeated elements occupy distinct
indices and subset sums automatically carry the correct multiplicity. -/
def ZeroSumFree [AddCommMonoid G] (g : ι → G) : Prop :=
  ∀ J : Finset ι, J.Nonempty → ∑ i ∈ J, g i ≠ 0

/-! ### Monomial identities -/

/-- The monomial product identity `X ^ a * X ^ b = X ^ (a + b)` in the group
algebra: after `of'_apply` both sides are `Finsupp.single`s and
`single_mul_single` closes (`single (a) 1 * single b 1 = single (a + b) 1`). -/
theorem of'_mul_of' [CommSemiring R] [AddCommMonoid G] (a b : G) :
    of' R G a * of' R G b = of' R G (a + b) := by
  simp [of'_apply]

/-- The monomial product identity over a finset: a product of basis monomials
is the monomial of the subset sum, `∏ i ∈ J, X ^ (g i) = X ^ (∑ i ∈ J, g i)`,
by induction on `J` through `of'_mul_of'`. This is the monomial half of the
subset expansion of the Olson product and the input of the future assembly
step (spec O2 contrapositive); the `c₀` argument below does not need it. -/
theorem prod_of'_eq_of' [CommSemiring R] [AddCommMonoid G] (g : ι → G) (J : Finset ι) :
    ∏ i ∈ J, of' R G (g i) = of' R G (∑ i ∈ J, g i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [one_def]
  | insert k J hk ih => rw [prod_insert hk, sum_insert hk, ih, of'_mul_of']

/-! ### The coefficient recurrence -/

/-- The coefficient recurrence of the Olson product: multiplying a group
algebra element `f` by one more factor `X ^ g₀ − a` (the scalar `a` embedded
as the `X ^ 0`-single) translates the coefficient at `y` by `− g₀` and
subtracts `a` times the un-translated coefficient. The two branches are
Mathlib's group-context `coeff_single_mul_apply`
(`(single g r * x).coeff h = r * x.coeff (g⁻¹ * h)`, additively
`r * f.coeff (-g₀ + y)`, then `neg_add_eq_sub`) and `coeff_single_zero_mul`
(`(single 0 r * x).coeff h = r * x.coeff h`); subtraction splits pointwise by `rfl`. -/
theorem of'_sub_single_mul_apply [CommRing R] [AddCommGroup G]
    (f : AddMonoidAlgebra R G) (g₀ : G) (r : R) (y : G) :
    ((of' R G g₀ - single 0 r) * f).coeff y = f.coeff (y - g₀) - r * f.coeff y := by
  classical
  rw [sub_mul]
  have hsplit : (of' R G g₀ * f - single 0 r * f).coeff y
      = (of' R G g₀ * f).coeff y - (single 0 r * f).coeff y := rfl
  rw [hsplit, of'_apply, coeff_single_mul_apply, coeff_single_zero_mul, one_mul,
    neg_add_eq_sub]

/-! ### The support-inclusion lemma (spec item b) -/

/-- **Support inclusion (spec item b).** Every nonzero coefficient of the
Olson product `∏ i ∈ J, (X ^ (g i) − a i)` sits at a subset sum: if the
coefficient at `x` is nonzero, some sub-finset `J' ⊆ J` has
`∑ i ∈ J', g i = x`. Induction on `J` (generalizing the point `x`) through
the coefficient recurrence: the translation branch produces a witness for
`insert k J'` via `add_sub_cancel`, the scalar branch one for `J'` itself.
No `a ≠ 0` and no domain hypothesis is used. -/
theorem exists_subset_sum_of_ne_zero [CommRing R] [AddCommGroup G]
    (g : ι → G) (a : ι → R) (J : Finset ι) {x : G}
    (hx : (∏ i ∈ J, (of' R G (g i) - single 0 (a i))).coeff x ≠ 0) :
    ∃ J' ⊆ J, ∑ i ∈ J', g i = x := by
  classical
  have key : ∀ (J : Finset ι) (y : G),
      (∏ i ∈ J, (of' R G (g i) - single 0 (a i))).coeff y ≠ 0 →
      ∃ J' ⊆ J, ∑ i ∈ J', g i = y := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro y hy
      rw [prod_empty, one_def, coeff_single, Finsupp.single_apply] at hy
      by_cases hy0 : y = 0
      · exact ⟨∅, empty_subset _, by rw [sum_empty, hy0]⟩
      · exact absurd (ite_eq_right (Ne.symm hy0)) hy
    | insert k J hk ih =>
      intro y hy
      rw [prod_insert hk, of'_sub_single_mul_apply] at hy
      by_cases h1 :
          (∏ i ∈ J, (of' R G (g i) - single 0 (a i))).coeff (y - g k) = 0
      · have h2 : (∏ i ∈ J, (of' R G (g i) - single 0 (a i))).coeff y ≠ 0 := by
          intro h0
          rw [h1, h0, mul_zero, sub_self] at hy
          exact hy rfl
        obtain ⟨J', hJ', hσ⟩ := ih y h2
        exact ⟨J', fun b hb => mem_insert.mpr (Or.inr (hJ' hb)), hσ⟩
      · obtain ⟨J', hJ', hσ⟩ := ih (y - g k) h1
        refine ⟨insert k J', insert_subset_insert k hJ', ?_⟩
        rw [sum_insert (fun h => hk (hJ' h)), hσ]
        exact add_sub_cancel _ _
  exact key J x hx

/-! ### The `c₀`-coefficient lemma (spec item c) and the nonvanishing lemma O1 -/

/-- **The `c₀`-coefficient lemma (spec item c).** For a zero-sum-free family
`g`, the constant coefficient of the Olson product
`∏ i ∈ J, (X ^ (g i) − a i)` is exactly `(-1) ^ (J.card) * ∏ i ∈ J, a i`.
Induction on `J` through the coefficient recurrence: the translated term at
`− g k` vanishes, because `exists_subset_sum_of_ne_zero` would otherwise
produce a subset `J' ⊆ J` with `∑ i ∈ J', g i = − g k`, and `insert k J'` is
a nonempty zero-sum index set, contradicting `ZeroSumFree`; the surviving
scalar branch contributes `a k` times the induction hypothesis and
`pow_succ` flips the sign. No domain hypothesis is used: the identity holds
in every commutative ring. -/
theorem prod_of'_sub_single_coeff_zero [CommRing R] [AddCommGroup G]
    (g : ι → G) (a : ι → R) (hg : ZeroSumFree g) (J : Finset ι) :
    (∏ i ∈ J, (of' R G (g i) - single 0 (a i))).coeff 0
      = (-1) ^ (J.card) * ∏ i ∈ J, a i := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [one_def]
  | insert k J hk ih =>
    rw [prod_insert hk, of'_sub_single_mul_apply, zero_sub, ih]
    have hzero : (∏ i ∈ J, (of' R G (g i) - single 0 (a i))).coeff (- g k) = 0 := by
      by_contra hne
      obtain ⟨J', hJ'le, hσ⟩ := exists_subset_sum_of_ne_zero g a J hne
      exact hg (insert k J') ⟨k, mem_insert_self _ _⟩
        (by rw [sum_insert (fun h => hk (hJ'le h)), hσ]; simp)
    rw [hzero, zero_sub, card_insert_of_notMem hk, prod_insert hk, pow_succ]
    ring

/-- **Olson's nonvanishing lemma (spec item d, Lemma O1).** Over an integral
domain, a product of factors `X ^ (g i) − a i` with every `a i ≠ 0` along a
zero-sum-free family `g` is nonzero in the group algebra
`R [G] = AddMonoidAlgebra R G`: its constant coefficient is
`(-1) ^ (J.card) * ∏ i ∈ J, a i`, a product of units (`pow_ne_zero` of `−1`,
`Finset.prod_ne_zero_iff` of the `a i`), hence nonzero. This is the formalized
Lemma O1 of the Round 6 spec, on the direct group-algebra carrier. -/
theorem prod_of'_sub_single_ne_zero [CommRing R] [IsDomain R] [AddCommGroup G]
    (g : ι → G) (a : ι → R) (hg : ZeroSumFree g) (ha : ∀ i, a i ≠ 0)
    (J : Finset ι) :
    ∏ i ∈ J, (of' R G (g i) - single 0 (a i)) ≠ 0 := by
  intro h0
  have hc0 := prod_of'_sub_single_coeff_zero g a hg J
  rw [h0] at hc0
  have hz : (0 : AddMonoidAlgebra R G).coeff (0 : G) = 0 := rfl
  rw [hz] at hc0
  exact absurd hc0.symm
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ => ha i))

/-- The `c₀`-coefficient lemma at `J = univ`, the sequence form of the Round 6
spec: for a zero-sum-free sequence `g : Fin l → G` of length `l`, the constant
coefficient of `∏ i, (X ^ (g i) − a i)` is `(-1) ^ l * ∏ i, a i`. -/
theorem prod_of'_sub_single_coeff_zero_univ {l : ℕ} [CommRing R] [AddCommGroup G]
    (g : Fin l → G) (a : Fin l → R) (hg : ZeroSumFree g) :
    (∏ i, (of' R G (g i) - single 0 (a i))).coeff 0
      = (-1) ^ l * ∏ i, a i := by
  have h := prod_of'_sub_single_coeff_zero g a hg (univ : Finset (Fin l))
  simpa using h

/-- **Olson's nonvanishing lemma at `J = univ`, the sequence form of Lemma O1
(Round 6 spec).** Over an integral domain, `∏ i, (X ^ (g i) − a i) ≠ 0` for
every zero-sum-free sequence `g : Fin l → G` and every coefficient choice
`a i ≠ 0`. -/
theorem prod_of'_sub_single_ne_zero_univ {l : ℕ} [CommRing R] [IsDomain R]
    [AddCommGroup G] (g : Fin l → G) (a : Fin l → R) (hg : ZeroSumFree g)
    (ha : ∀ i, a i ≠ 0) :
    ∏ i, (of' R G (g i) - single 0 (a i)) ≠ 0 :=
  prod_of'_sub_single_ne_zero g a hg ha univ

end QuantumAlgorithmResearch.FiniteFieldZeroSum

import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Phases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset

/-! Evaluation of the repeated-edge product and single-query integer decoding. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators

/-- Binary assignments for the two sides of a bipartite graph. -/
abbrev BipartiteBits (L R : Type*) := Bits L × Bits R

/-- The independent set chooses zero on the left and one on the right. -/
def independent {L R : Type*} (E : Finset (L × R)) (d : BipartiteBits L R) : Prop :=
  ∀ e ∈ E, d.1 e.1 ≠ 0 ∨ d.2 e.2 ≠ 1

instance {L R : Type*} (E : Finset (L × R)) (d : BipartiteBits L R) :
    Decidable (independent E d) := by
  unfold independent
  infer_instance

/-- The active edges have left endpoint outside the encoded independent set. -/
def activeEdges {L R : Type*} (E : Finset (L × R)) (d : BipartiteBits L R) : Finset (L × R) :=
  E.filter fun e => d.1 e.1 = 1

/-- Each edge uses `h` copies of the three-vertex phase with its endpoint ports identified. -/
def edgeCorrelationProduct {L R : Type*} (E : Finset (L × R))
    (h : ℕ) (d : BipartiteBits L R) : ℚ :=
  ∏ e ∈ E, path3Weight (d.1 e.1, d.2 e.2, d.1 e.1) ^ h

/-- The repeated-edge partition sum with the normalization for a zero observed prefix. -/
def reducedProbability {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (h : ℕ) : ℚ :=
  (∑ d : BipartiteBits L R, edgeCorrelationProduct E h d) /
    (2 : ℚ) ^ (Fintype.card L + Fintype.card R)

/-- Each surviving edge contributes one or one inverse radix. A forbidden edge kills the product. -/
theorem edgeCorrelationProduct_eq {L R : Type*} (E : Finset (L × R))
    (h : ℕ) (hh : 0 < h) (d : BipartiteBits L R) :
    edgeCorrelationProduct E h d =
      if independent E d then ((2 : ℚ) ^ h)⁻¹ ^ (activeEdges E d).card else 0 := by
  classical
  unfold edgeCorrelationProduct
  split_ifs with hd
  · unfold activeEdges
    rw [← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro e he
    rcases bit_zero_or_one (d.1 e.1) with hl | hl
    · have hr : d.2 e.2 = 0 := by
        rcases bit_zero_or_one (d.2 e.2) with hr | hr
        · exact hr
        · exact False.elim ((hd e he).elim (fun hn => hn hl) (fun hn => hn hr))
      simp [path3Weight, hl, hr]
    · simp [path3Weight, hl, inv_pow]
  · unfold independent at hd
    push Not at hd
    obtain ⟨e, he, hl, hr⟩ := hd
    exact Finset.prod_eq_zero he (by simp [path3Weight, hl, hr, Nat.ne_of_gt hh])

/-- The numerator read from a single exact query after clearing its known dyadic denominator. -/
noncomputable def scaledNumerator {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (M : ℕ) : ℕ := by
  classical
  exact ∑ d : BipartiteBits L R,
    if independent E d then M ^ (E.card - (activeEdges E d).card) else 0

/-- The dyadic denominator clears exactly and gives the weighted integer numerator. -/
theorem reducedProbability_scale {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (h : ℕ) (hh : 0 < h) :
    (2 : ℚ) ^ (Fintype.card L + Fintype.card R) * ((2 : ℚ) ^ h) ^ E.card *
      reducedProbability E h = (scaledNumerator E (2 ^ h) : ℚ) := by
  classical
  have htwo : (2 : ℚ) ≠ 0 := by norm_num
  have hn : (2 : ℚ) ^ (Fintype.card L + Fintype.card R) ≠ 0 := pow_ne_zero _ htwo
  unfold reducedProbability scaledNumerator
  rw [show (2 : ℚ) ^ (Fintype.card L + Fintype.card R) * ((2 : ℚ) ^ h) ^ E.card *
    ((∑ d, edgeCorrelationProduct E h d) / (2 : ℚ) ^ (Fintype.card L + Fintype.card R)) =
    ((2 : ℚ) ^ h) ^ E.card * (∑ d, edgeCorrelationProduct E h d) by
      field_simp]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [edgeCorrelationProduct_eq E h hh]
  by_cases hd : independent E d
  · simp only [hd, ite_true]
    have ht : (activeEdges E d).card ≤ E.card :=
      Finset.card_filter_le (s := E) (p := fun e => d.1 e.1 = 1)
    conv_lhs =>
      lhs
      rw [← Nat.sub_add_cancel ht, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero h htwo), one_pow, mul_one]
  · simp [hd]

/-- Encode consecutive digits starting with the least significant one. -/
def encodeRadix (M : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, c => c 0 + M * encodeRadix M n (fun i => c (i + 1))

/-- The executable decoder totals the specified number of digits by remainders and quotients. -/
def sumRadixDigits (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, z => z % M + sumRadixDigits M n (z / M)

/-- The radix encoder is the usual weighted power sum. -/
theorem encodeRadix_eq_sum (M n : ℕ) (c : ℕ → ℕ) :
    encodeRadix M n c = ∑ j ∈ Finset.range n, c j * M ^ j := by
  induction n generalizing c with
  | zero => simp [encodeRadix]
  | succ n ih =>
    rw [encodeRadix, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl

/-- When every coefficient lies below the base, quotient and remainder recover their sum. -/
theorem sumRadixDigits_encode (M n : ℕ) (hM : 0 < M) (c : ℕ → ℕ)
    (hc : ∀ i < n, c i < M) :
    sumRadixDigits M n (encodeRadix M n c) = ∑ i ∈ Finset.range n, c i := by
  induction n generalizing c with
  | zero => simp [sumRadixDigits]
  | succ n ih =>
    rw [encodeRadix, sumRadixDigits, Finset.sum_range_succ',
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0 (Nat.zero_lt_succ _)),
      Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (hc 0 (Nat.zero_lt_succ _)), zero_add,
      ih (fun i => c (i + 1)) (fun i hi => hc _ (Nat.succ_lt_succ hi)), add_comm]

/-- Finite collection of independent-set assignments. -/
noncomputable def independentAssignments {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) : Finset (BipartiteBits L R) := by
  classical
  exact Finset.univ.filter (independent E)

/-- Independent vertex subsets of the original bipartite graph. -/
noncomputable def independentVertexSets {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) : Finset (Finset (L ⊕ R)) := by
  classical
  exact Finset.univ.filter (fun S => ∀ e ∈ E, ¬ (Sum.inl e.1 ∈ S ∧ Sum.inr e.2 ∈ S))

/-- The complementary left and right encodings count exactly the independent vertex subsets. -/
theorem independentAssignments_card {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) :
    (independentAssignments E).card = (independentVertexSets E).card := by
  classical
  let toSet (d : BipartiteBits L R) : Finset (L ⊕ R) :=
    Finset.univ.filter (Sum.elim (fun i => d.1 i = 0) (fun j => d.2 j = 1))
  let fromSet (S : Finset (L ⊕ R)) : BipartiteBits L R :=
    (fun i => if Sum.inl i ∈ S then 0 else 1, fun j => if Sum.inr j ∈ S then 1 else 0)
  have hset (d : BipartiteBits L R) :
      toSet d ∈ independentVertexSets E ↔ d ∈ independentAssignments E := by
    simp [toSet, independentVertexSets, independentAssignments, independent]
    constructor
    · intro h i j he
      by_cases hl : d.1 i = 0
      · exact Or.inr (h i j he hl)
      · exact Or.inl hl
    · intro h i j he hl
      exact (h i j he).resolve_left (fun hn => hn hl)
  have hright (S : Finset (L ⊕ R)) : toSet (fromSet S) = S := by
    ext p
    cases p with
    | inl i => by_cases h : Sum.inl i ∈ S <;> simp [toSet, fromSet, h]
    | inr j => by_cases h : Sum.inr j ∈ S <;> simp [toSet, fromSet, h]
  have hleft (d : BipartiteBits L R) : fromSet (toSet d) = d := by
    apply Prod.ext
    · funext i
      rcases bit_zero_or_one (d.1 i) with h | h <;> simp [toSet, fromSet, h]
    · funext j
      rcases bit_zero_or_one (d.2 j) with h | h <;> simp [toSet, fromSet, h]
  exact Finset.card_bij' (fun d _ => toSet d) (fun S _ => fromSet S)
    (fun d hd => (hset d).mpr hd) (fun S hS => (hset (fromSet S)).mp (by
      simpa only [hright S] using hS))
    (fun d _ => hleft d) (fun S _ => hright S)

/-- The count at a given exponent groups independent sets by the number of inactive edges. -/
noncomputable def coefficient {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (j : ℕ) : ℕ :=
  ((independentAssignments E).filter (fun d => E.card - (activeEdges E d).card = j)).card

/-- The radix exceeds the cardinality of the entire assignment space. -/
theorem coefficient_lt_radix {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (j : ℕ) :
    coefficient E j < 2 ^ (Fintype.card L + Fintype.card R + 1) := by
  have hb : coefficient E j ≤ Fintype.card (BipartiteBits L R) :=
    Finset.card_le_univ _
  have hcard : Fintype.card (BipartiteBits L R) = 2 ^ (Fintype.card L + Fintype.card R) := by
    simp [BipartiteBits, Bits, pow_add]
  rw [hcard] at hb
  have hpos : 0 < (2 : ℕ) ^ (Fintype.card L + Fintype.card R) := by positivity
  rw [pow_succ]
  omega

/-- The scaled numerator has precisely the independent-set histogram as its radix digits. -/
theorem scaledNumerator_decode {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) :
    sumRadixDigits (2 ^ (Fintype.card L + Fintype.card R + 1)) (E.card + 1)
      (scaledNumerator E (2 ^ (Fintype.card L + Fintype.card R + 1))) =
        (independentAssignments E).card := by
  classical
  let M := 2 ^ (Fintype.card L + Fintype.card R + 1)
  let exponent (d : BipartiteBits L R) := E.card - (activeEdges E d).card
  have hr (d : BipartiteBits L R) : exponent d ∈ Finset.range (E.card + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..))
  have he : scaledNumerator E M = encodeRadix M (E.card + 1) (coefficient E) := by
    rw [encodeRadix_eq_sum]
    unfold scaledNumerator
    rw [← Finset.sum_filter]
    change (∑ d ∈ independentAssignments E, M ^ exponent d) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := exponent) (fun d _ => hr d)]
    apply Finset.sum_congr rfl
    intro j _
    unfold coefficient
    calc
      (∑ d ∈ (independentAssignments E).filter (fun d => exponent d = j), M ^ exponent d) =
          ∑ _d ∈ (independentAssignments E).filter (fun d => exponent d = j), M ^ j := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = _ := by simp [exponent, Nat.mul_comm]
  change sumRadixDigits M (E.card + 1) (scaledNumerator E M) = _
  rw [he, sumRadixDigits_encode M _ (by positivity) _ (fun i _ => coefficient_lt_radix E i)]
  have hc := Finset.sum_fiberwise_of_maps_to (g := exponent)
    (s := independentAssignments E) (fun d _ => hr d) (fun _ => (1 : ℕ))
  simpa [coefficient, exponent] using hc

/-- Decode the independent-set count from the exact rational zero-prefix probability. -/
def decodeHardQuery (vertices edges : ℕ) (probability : ℚ) : ℕ :=
  let h := vertices + 1
  let integer := ((2 : ℚ) ^ vertices * ((2 : ℚ) ^ h) ^ edges * probability).num.toNat
  sumRadixDigits (2 ^ h) (edges + 1) integer

/-- One exact partition-function query and integer arithmetic give the independent-set count. -/
theorem decodeHardQuery_correct {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) :
    decodeHardQuery (Fintype.card L + Fintype.card R) E.card
      (reducedProbability E (Fintype.card L + Fintype.card R + 1)) =
        (independentAssignments E).card := by
  dsimp only [decodeHardQuery]
  rw [reducedProbability_scale E _ (Nat.zero_lt_succ _), Rat.num_natCast, Int.toNat_natCast]
  exact scaledNumerator_decode E

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

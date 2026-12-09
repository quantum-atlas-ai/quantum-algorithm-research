import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreRaw
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
set_option backward.isDefEq.respectTransparency false
/-!
# Hamming contraction for the literal shared hard-core update

Frozen auxiliary contract `SW-HC-CONTRACTION`:

```
theorem hc_one_step_hamming_contraction
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (x y : Fin n → Bool) :
    (∑ v, ((1-p) * hcDistance (hcRawUpdate G v false x) (hcRawUpdate G v false y) +
      p * hcDistance (hcRawUpdate G v true x) (hcRawUpdate G v true y))) / (n : ℝ) ≤
    (1 - (1 - (Δ : ℝ)*p)/(n : ℝ)) * hcDistance x y
```

All configurations are arbitrary bit strings. Legality, a pre-proved freeness
bound, or a pre-proved contraction are not hypotheses. A change in the actual
neighborhood AND predicate is proved to have a disagreeing neighbor; double
counting then charges each original disagreement at most its vertex degree.
The exact one-update identity precedes the final inequality. A positive
`1 - Δ*p` is needed only when this inequality is used as a strict contraction.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open scoped BigOperators

variable {n : ℕ}

/-- Hamming distance is nonnegative on all bit strings. -/
theorem hcDistance_nonneg (x y : Fin n → Bool) : 0 ≤ hcDistance x y := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

/-- Hamming distance never exceeds the number of vertices. -/
theorem hcDistance_le_card (x y : Fin n → Bool) : hcDistance x y ≤ (n : ℝ) := by
  have h : hcDistance x y ≤ ∑ _i : Fin n, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> norm_num
  simpa using h

@[simp] theorem hcDistance_self (x : Fin n → Bool) : hcDistance x x = 0 := by
  simp [hcDistance]

/-- A genuinely distinct pair has at least unit Hamming distance. -/
theorem one_le_hcDistance_of_ne (x y : Fin n → Bool) (hxy : x ≠ y) :
    1 ≤ hcDistance x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : Fin n => if x j = y j then (0 : ℝ) else 1)
    (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  simpa only [hcDistance,if_neg hi] using h

/-- Replacing the same coordinate in both strings removes exactly the old
coordinate disagreement and adds exactly the new one. -/
theorem hcDistance_update (x y : Fin n → Bool) (v : Fin n) (a b : Bool) :
    hcDistance (Function.update x v a) (Function.update y v b) =
      hcDistance x y - (if x v = y v then 0 else 1) + (if a = b then 0 else 1) := by
  let f : Fin n → ℝ := fun i => if x i = y i then 0 else 1
  let g : Fin n → ℝ := fun i =>
    if Function.update x v a i = Function.update y v b i then 0 else 1
  have he : (∑ i ∈ Finset.univ.erase v, g i) = ∑ i ∈ Finset.univ.erase v, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
    simp only [f, g, Function.update_of_ne hiv]
  have hv : g v = if a = b then 0 else 1 := by simp [g]
  have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ v)
  change (∑ i, g i) = (∑ i, f i) - f v + (if a = b then 0 else 1)
  calc
    (∑ i, g i) = (∑ i ∈ Finset.univ.erase v, g i) + g v :=
      (Finset.sum_erase_add Finset.univ g (Finset.mem_univ v)).symm
    _ = (∑ i ∈ Finset.univ.erase v, f i) + (if a = b then 0 else 1) := by rw [he, hv]
    _ = (∑ i, f i) - f v + (if a = b then 0 else 1) := by linarith

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The actual neighborhood predicates agree whenever every neighbor agrees. -/
theorem hcFreeBit_eq_of_neighbor_agreement (v : Fin n) (x y : Fin n → Bool)
    (hxy : ∀ u, G.Adj v u → x u = y u) :
    hcFreeBit G v x = hcFreeBit G v y := by
  have hf : hcFree G v x ↔ hcFree G v y := by
    constructor
    · intro hx u hu
      rw [← hxy u hu]
      exact hx u hu
    · intro hy u hu
      rw [hxy u hu]
      exact hy u hu
  simp only [hcFreeBit, hf]

/-- A free/blocked disagreement is witnessed by an actual disagreeing neighbor. -/
theorem hcFreeBit_ne_exists_neighbor (v : Fin n) (x y : Fin n → Bool)
    (hfree : hcFreeBit G v x ≠ hcFreeBit G v y) :
    ∃ u, G.Adj v u ∧ x u ≠ y u := by
  by_contra h
  push Not at h
  exact hfree (hcFreeBit_eq_of_neighbor_agreement G v x y h)

/-- Pointwise charging of the free/blocked indicator to neighborhood
configuration disagreements. -/
theorem hcFreeBit_disagreement_le_neighbors (v : Fin n) (x y : Fin n → Bool) :
    (if hcFreeBit G v x = hcFreeBit G v y then (0 : ℝ) else 1) ≤
      ∑ u, if G.Adj v u then (if x u = y u then (0 : ℝ) else 1) else 0 := by
  by_cases hf : hcFreeBit G v x = hcFreeBit G v y
  · rw [if_pos hf]
    apply Finset.sum_nonneg
    intro u _
    split_ifs <;> norm_num
  · obtain ⟨u, hu, hxy⟩ := hcFreeBit_ne_exists_neighbor G v x y hf
    have h := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun w : Fin n => if G.Adj v w then (if x w = y w then (0 : ℝ) else 1) else 0)
      (fun w _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
    simpa only [if_neg hf, if_pos hu, if_neg hxy] using h

/-- Double counting uses graph symmetry: the influence of a disagreement at
`u` is counted exactly `degree u` times. -/
theorem hc_neighbor_disagreement_sum (x y : Fin n → Bool) :
    (∑ v, ∑ u, if G.Adj v u then (if x u = y u then (0 : ℝ) else 1) else 0) =
      ∑ u, (G.degree u : ℝ) * (if x u = y u then (0 : ℝ) else 1) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have hfilter : Finset.univ.filter (fun v => G.Adj v u) = G.neighborFinset u := by
    ext v
    simp [G.adj_comm]
  rw [← Finset.sum_filter, hfilter]
  simp [G.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- The full freeness-disagreement sum is controlled by the actual maximum
degree, with no freeness estimate supplied as an input. -/
theorem hc_free_disagreement_sum_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (x y : Fin n → Bool) :
    (∑ v, if hcFreeBit G v x = hcFreeBit G v y then (0 : ℝ) else 1) ≤
      (Δ : ℝ) * hcDistance x y := by
  calc
    _ ≤ ∑ v, ∑ u, if G.Adj v u then (if x u = y u then (0 : ℝ) else 1) else 0 :=
      Finset.sum_le_sum fun v _ => hcFreeBit_disagreement_le_neighbors G v x y
    _ = ∑ u, (G.degree u : ℝ) * (if x u = y u then (0 : ℝ) else 1) :=
      hc_neighbor_disagreement_sum G x y
    _ ≤ ∑ u, (Δ : ℝ) * (if x u = y u then (0 : ℝ) else 1) := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hdeg u
      · split_ifs <;> norm_num
    _ = (Δ : ℝ) * hcDistance x y := by rw [← Finset.mul_sum]; rfl

/-- Exact coin-averaged one-coordinate identity for the unchanged raw update. -/
theorem hc_coin_step_distance (p : ℝ) (v : Fin n) (x y : Fin n → Bool) :
    (1-p) * hcDistance (hcRawUpdate G v false x) (hcRawUpdate G v false y) +
      p * hcDistance (hcRawUpdate G v true x) (hcRawUpdate G v true y) =
    hcDistance x y - (if x v = y v then 0 else 1) +
      p * (if hcFreeBit G v x = hcFreeBit G v y then 0 else 1) := by
  simp only [hcRawUpdate, Bool.false_and, Bool.true_and, hcDistance_update, ↓reduceIte]
  ring

/-- Exact sum over the uniformly chosen vertex before division by `n`. -/
theorem hc_sum_coin_step_distance (p : ℝ) (x y : Fin n → Bool) :
    (∑ v, ((1-p) * hcDistance (hcRawUpdate G v false x) (hcRawUpdate G v false y) +
      p * hcDistance (hcRawUpdate G v true x) (hcRawUpdate G v true y))) =
    ((n : ℝ)-1) * hcDistance x y +
      p * (∑ v, if hcFreeBit G v x = hcFreeBit G v y then (0 : ℝ) else 1) := by
  simp_rw [hc_coin_step_distance]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ _v : Fin n, hcDistance x y) - hcDistance x y + _ = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The literal shared-Bernoulli hard-core update contracts Hamming distance
under `Δ*p < 1`; the displayed inequality itself holds throughout `p ∈ [0,1]`. -/
theorem hc_one_step_hamming_contraction
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : ℝ) (hp : 0 ≤ p) (_hp1 : p ≤ 1) (hn : 0 < n)
    (x y : Fin n → Bool) :
    (∑ v, ((1-p) * hcDistance (hcRawUpdate G v false x) (hcRawUpdate G v false y) +
      p * hcDistance (hcRawUpdate G v true x) (hcRawUpdate G v true y))) / (n : ℝ) ≤
    (1 - (1 - (Δ : ℝ)*p)/(n : ℝ)) * hcDistance x y := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [hc_sum_coin_step_distance]
  have hfree := hc_free_disagreement_sum_le G Δ hdeg x y
  calc
    (((n : ℝ)-1) * hcDistance x y +
      p * (∑ v, if hcFreeBit G v x = hcFreeBit G v y then (0 : ℝ) else 1)) / (n : ℝ)
      ≤ (((n : ℝ)-1) * hcDistance x y + p * ((Δ : ℝ) * hcDistance x y)) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfree hp)) hnR.le
    _ = (1 - (1 - (Δ : ℝ)*p)/(n : ℝ)) * hcDistance x y := by
      field_simp
      ring

end QuantumAlgorithmResearch.CouplingWarmStart

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.BoundedMatchingSearch
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Fin.Basic
set_option backward.isDefEq.respectTransparency false
/-!
# Finite window counts and charging for the actual local matcher

Path windows are padded at both ends. Every comparison edge is inserted k
times; an internal old edge is incident to at most k+1 windows. The finite
charging theorem sums the actual solver's exchange inequalities. It requires
structural window coverage, not an externally asserted integer ratio.
Constructing those windows for arbitrary pairs of graph matchings remains
an independent obligation; these lemmas are not that construction.
-/

set_option autoImplicit false
open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open SimpleGraphProjectorGeometry IndependentMatchingBridge GeneralGraphStateRounding
open BoundedMatchingSearch

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteWindowCharging

/-- A padded path window; j is a zero-based comparison-edge position. -/
def pathWindow (t k i : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun j => j ≤ i ∧ i < j + k)

/-- Starts range from 0 to t+k-2, inclusive, with empty windows allowed. -/
def pathStarts (t k : ℕ) : Finset ℕ := Finset.range (t + k - 1)

/-- All starts whose actual window contains comparison edge j. -/
def pathHits (t k j : ℕ) : Finset ℕ :=
  (pathStarts t k).filter (fun i => j ∈ pathWindow t k i)

theorem pathHits_eq (t k j : ℕ) (hj : j < t) :
    pathHits t k j = Finset.Ico j (j + k) := by
  ext i
  simp only [pathHits, pathStarts, pathWindow, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Ico]
  omega

/-- Each comparison edge is inserted exactly k times, for all lengths and
all k, including zero and components shorter than the window. -/
theorem pathHits_card (t k j : ℕ) (hj : j < t) : (pathHits t k j).card = k := by
  rw [pathHits_eq t k j hj]
  simp

/-- Each inserted window has at most k edges, including padded endpoints. -/
theorem pathWindow_card_le (t k i : ℕ) : (pathWindow t k i).card ≤ k := by
  have hs : pathWindow t k i ⊆ Finset.Ico (i + 1 - k) (i + 1) := by
    intro j hj
    simp only [pathWindow, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_Ico]
    omega
  have hc := Finset.card_le_card hs
  have hlen : (Finset.Ico (i + 1 - k) (i + 1)).card ≤ k := by
    simp only [Nat.card_Ico]
    omega
  exact hc.trans hlen

/-- Starts removing the old edge between comparison positions j and j+1. -/
def pathGapHits (t k j : ℕ) : Finset ℕ :=
  (pathStarts t k).filter (fun i => j ∈ pathWindow t k i ∨ j + 1 ∈ pathWindow t k i)

/-- All internal-gap removals lie in one interval of length k+1. This upper
bound also covers k=0 without introducing a nonempty-window assumption. -/
theorem pathGapHits_card_le (t k j : ℕ) : (pathGapHits t k j).card ≤ k + 1 := by
  have hs : pathGapHits t k j ⊆ Finset.Ico j (j + k + 1) := by
    intro i hi
    simp only [pathGapHits, pathWindow, Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_Ico]
    omega
  exact (Finset.card_le_card hs).trans_eq (by simp only [Nat.card_Ico]; omega)

/-- A genuine internal path gap reaches the k+1 bound when k is positive. -/
theorem pathGapHits_card (t k j : ℕ) (hj : j + 1 < t) (hk : 0 < k) :
    (pathGapHits t k j).card = k + 1 := by
  have heq : pathGapHits t k j = Finset.Ico j (j + k + 1) := by
    ext i
    simp only [pathGapHits, pathStarts, pathWindow, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ico]
    omega
  rw [heq]
  simp only [Nat.card_Ico]
  omega

section Cyclic
variable {t k : ℕ} [NeZero t]

/-- Actual cyclic window, with k distinct offsets when k≤t. -/
def cycleWindow (hk : k ≤ t) (i : Fin t) : Finset (Fin t) :=
  Finset.univ.image (fun r : Fin k => i + Fin.castLE hk r)

/-- Starts whose cyclic window contains position j. -/
def cycleHits (hk : k ≤ t) (j : Fin t) : Finset (Fin t) :=
  Finset.univ.filter (fun i => j ∈ cycleWindow hk i)

theorem cycleHits_eq (hk : k ≤ t) (j : Fin t) :
    cycleHits hk j = Finset.univ.image (fun r : Fin k => j - Fin.castLE hk r) := by
  ext i
  simp only [cycleHits, cycleWindow, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨r, h⟩
    exact ⟨r, (sub_eq_iff_eq_add).mpr h.symm⟩
  · rintro ⟨r, h⟩
    exact ⟨r, ((sub_eq_iff_eq_add).mp h).symm⟩

/-- Exactly k starts insert each cyclic comparison edge. -/
theorem cycleHits_card (hk : k ≤ t) (j : Fin t) : (cycleHits hk j).card = k := by
  rw [cycleHits_eq]
  have hi : Function.Injective (fun r : Fin k => j - Fin.castLE hk r) := by
    intro a b h
    apply Fin.ext
    have he : Fin.castLE hk a = Fin.castLE hk b := sub_right_inj.mp h
    exact congrArg (fun z : Fin t => z.val) he
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

omit [NeZero t] in
/-- The actual cyclic insertion has k edges. -/
theorem cycleWindow_card (hk : k ≤ t) (i : Fin t) : (cycleWindow hk i).card = k := by
  have hi : Function.Injective (fun r : Fin k => i + Fin.castLE hk r) := by
    intro a b h
    apply Fin.ext
    have he : Fin.castLE hk a = Fin.castLE hk b := add_left_cancel h
    exact congrArg (fun z : Fin t => z.val) he
  rw [cycleWindow, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- Removal starts for the old edge between j and its cyclic successor. -/
def cycleGapHits (hk : k ≤ t) (j : Fin t) : Finset (Fin t) :=
  cycleHits hk j ∪ cycleHits hk (j + 1)

/-- Adjacent cyclic comparison positions jointly charge at most k+1 starts,
including the wraparound gap and the full-window k=t case. -/
theorem cycleGapHits_card_le (hk : k ≤ t) (j : Fin t) :
    (cycleGapHits hk j).card ≤ k + 1 := by
  by_cases hlt : k < t
  · let hk1 : k + 1 ≤ t := hlt
    have hs : cycleGapHits hk j ⊆
        Finset.univ.image (fun r : Fin (k + 1) => (j + 1) - Fin.castLE hk1 r) := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · rw [cycleHits_eq] at hi
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
        apply Finset.mem_image.mpr
        refine ⟨r.succ, Finset.mem_univ _, ?_⟩
        have hc : Fin.castLE hk1 r.succ = Fin.castLE hk r + 1 := by
          apply Fin.ext
          change r.val + 1 = (r.val + (1 % t)) % t
          have hr := r.isLt
          rw [Nat.mod_eq_of_lt (show 1 < t by omega),
            Nat.mod_eq_of_lt (show r.val + 1 < t by omega)]
        rw [hc]
        abel
      · rw [cycleHits_eq] at hi
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
        apply Finset.mem_image.mpr
        refine ⟨r.castSucc, Finset.mem_univ _, ?_⟩
        rfl
    calc
      _ ≤ (Finset.univ.image (fun r : Fin (k + 1) => (j + 1) - Fin.castLE hk1 r)).card :=
        Finset.card_le_card hs
      _ ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_image_le
      _ = k + 1 := by simp
  · have hcard := Finset.card_le_univ (cycleGapHits hk j)
    simp only [Fintype.card_fin] at hcard
    omega

end Cyclic

section Charging
variable {m : ℕ} {I : Type*} [Fintype I]

/-- Multiplicity of a literal finite window family. -/
def multiplicity (C : I → Finset (Fin m)) (e : Fin m) : ℕ :=
  ∑ i, if e ∈ C i then 1 else 0

/-- The finite multiplicity is exactly the cardinality of its hit set. -/
theorem multiplicity_eq_card (C : I → Finset (Fin m)) (e : Fin m) :
    multiplicity C e = (Finset.univ.filter (fun i => e ∈ C i)).card := by
  unfold multiplicity
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Exact finite interchange of window scores and per-edge multiplicities. -/
theorem sum_scores (w : Fin m → ℕ) (C : I → Finset (Fin m)) :
    (∑ i, score w (C i)) = ∑ e, w e * multiplicity C e := by
  have hs (i : I) : score w (C i) = ∑ e : Fin m, if e ∈ C i then w e else 0 := by
    unfold score
    rw [← Finset.sum_filter]
    simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [multiplicity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : e ∈ C i <;> simp [he]

/-- Coverage lower bounds the sum of actual inserted scores. -/
theorem covered_score_le (w : Fin m → ℕ) (C : I → Finset (Fin m))
    (N : Finset (Fin m)) (k : ℕ) (hcover : ∀ e ∈ N, k ≤ multiplicity C e) :
    k * score w N ≤ ∑ i, score w (C i) := by
  calc
    _ = ∑ e ∈ N, w e * k := by simp [score, Finset.mul_sum, Nat.mul_comm]
    _ ≤ ∑ e ∈ N, w e * multiplicity C e :=
      Finset.sum_le_sum fun e he => Nat.mul_le_mul_left (w e) (hcover e he)
    _ ≤ ∑ e, w e * multiplicity C e := Finset.sum_le_sum_of_subset (Finset.subset_univ N)
    _ = _ := (sum_scores w C).symm

/-- Removal counts only charge old edges, so per-edge upper bounds control
all removed scores, including edges common to old and inserted matchings. -/
theorem removed_score_le {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (w : Fin m → ℕ) (M : Finset (Fin m)) (C : I → Finset (Fin m)) (r : ℕ)
    (hcount : ∀ e ∈ M, multiplicity (fun i => removed src dst M (C i)) e ≤ r) :
    (∑ i, score w (removed src dst M (C i))) ≤ r * score w M := by
  have hz (e : Fin m) (he : e ∉ M) :
      multiplicity (fun i => removed src dst M (C i)) e = 0 := by
    simp [multiplicity, removed, he]
  rw [sum_scores]
  have heq : (∑ e ∈ M, w e * multiplicity (fun i => removed src dst M (C i)) e) =
      ∑ e, w e * multiplicity (fun i => removed src dst M (C i)) e := by
    apply Finset.sum_subset (Finset.subset_univ M)
    intro e _ he
    simp [hz e he]
  rw [← heq]
  calc
    _ ≤ ∑ e ∈ M, w e * r :=
      Finset.sum_le_sum fun e he => Nat.mul_le_mul_left (w e) (hcount e he)
    _ = _ := by simp [score, Finset.mul_sum, Nat.mul_comm]

/-- Structural windows plus the proved actual local solver imply the
integer ratio consumed by ApproximateMatchingRounding. The ratio itself is
not a premise; arbitrary-graph cover construction is not asserted here. -/
theorem solve_ratio_of_cover {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (w : Fin m → ℕ) (k : ℕ) (N : Finset (Fin m)) (C : I → Finset (Fin m))
    (hvalid : ∀ i, IndependentEdges src dst (C i)) (hsize : ∀ i, (C i).card ≤ k)
    (hcover : ∀ e ∈ N, k ≤ multiplicity C e)
    (hremove : ∀ e ∈ solve src dst w k,
      multiplicity (fun i => removed src dst (solve src dst w k) (C i)) e ≤ k + 1) :
    k * score w N ≤ (k + 1) * score w (solve src dst w k) := by
  calc
    _ ≤ ∑ i, score w (C i) := covered_score_le w C N k hcover
    _ ≤ ∑ i, score w (removed src dst (solve src dst w k) (C i)) :=
      Finset.sum_le_sum fun i _ => solve_exchange_charge src dst w k (C i) (hvalid i) (hsize i)
    _ ≤ _ := removed_score_le src dst w _ C (k + 1) hremove

/-- The actual conservative integer solver, with a structural cover for
one comparison matching. This gives its precise natural ratio comparison. -/
theorem conservative_ratio_of_cover {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (upper : Fin m → ℚ) (omega : ℚ) (k : ℕ) (N : Finset (Fin m))
    (C : I → Finset (Fin m))
    (hvalid : ∀ i, IndependentEdges src dst (C i)) (hsize : ∀ i, (C i).card ≤ k)
    (hcover : ∀ e ∈ N, k ≤ multiplicity C e)
    (hremove : ∀ e ∈ (solveConservative src dst upper omega k).val,
      multiplicity (fun i => removed src dst (solveConservative src dst upper omega k).val (C i)) e ≤ k + 1) :
    k * (∑ e ∈ N, ConservativeMatchingRounding.conservativeGainWeight (upper e) omega) ≤
      (k + 1) * (∑ e ∈ (solveConservative src dst upper omega k).val,
        ConservativeMatchingRounding.conservativeGainWeight (upper e) omega) :=
  solve_ratio_of_cover src dst
    (fun e => ConservativeMatchingRounding.conservativeGainWeight (upper e) omega)
    k N C hvalid hsize hcover hremove

end Charging
/-- Passing between natural interval indices and the explicit finite family
preserves counts exactly. -/
theorem card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P i.val)).card = ((Finset.range n).filter P).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fin.sum_univ_eq_sum_range (fun a => if P a then (1 : ℕ) else 0) n

/-- The padded path family with the same finite type used by charging. -/
def indexedPathWindow (t k : ℕ) (i : Fin (t + k - 1)) : Finset (Fin t) :=
  Finset.univ.filter (fun j => j.val ≤ i.val ∧ i.val < j.val + k)

theorem indexedPathWindow_card_le (t k : ℕ) (i : Fin (t + k - 1)) :
    (indexedPathWindow t k i).card ≤ k := by
  exact (card_fin_filter t (fun j => j ≤ i.val ∧ i.val < j + k)).le.trans
    (pathWindow_card_le t k i.val)

/-- Each literal indexed path window family has insertion multiplicity k. -/
theorem indexedPath_multiplicity (t k : ℕ) (j : Fin t) :
    multiplicity (indexedPathWindow t k) j = k := by
  rw [multiplicity_eq_card]
  have h := card_fin_filter (t + k - 1) (fun i => j.val ≤ i ∧ i < j.val + k)
  have heq : (Finset.univ.filter (fun i : Fin (t + k - 1) =>
      j ∈ indexedPathWindow t k i)).card = (pathHits t k j.val).card := by
    simpa only [indexedPathWindow, pathHits, pathStarts, pathWindow, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_range, j.isLt] using h
  rw [heq, pathHits_card t k j.val j.isLt]

/-- Each literal cyclic window family has insertion multiplicity k. -/
theorem cycle_multiplicity {t k : ℕ} [NeZero t] (hk : k ≤ t) (j : Fin t) :
    multiplicity (cycleWindow hk) j = k := by
  rw [multiplicity_eq_card]
  exact cycleHits_card hk j

/-- For a component with at most k comparison edges, repeat the full
component k times instead of wrapping a longer cyclic window. -/
def fullWindows (t k : ℕ) (_i : Fin k) : Finset (Fin t) := Finset.univ

theorem fullWindows_card_le (t k : ℕ) (hsmall : t ≤ k) (i : Fin k) :
    (fullWindows t k i).card ≤ k := by
  simpa only [fullWindows, Finset.card_univ, Fintype.card_fin] using hsmall

theorem fullWindows_multiplicity (t k : ℕ) (j : Fin t) :
    multiplicity (fullWindows t k) j = k := by
  simp [multiplicity, fullWindows]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteWindowCharging

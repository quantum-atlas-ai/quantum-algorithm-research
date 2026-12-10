module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IntegerCycleSolver
import Mathlib.LinearAlgebra.Pi

/-!

# Fundamental cycles computed from rooted tree paths
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- A spanning tree as parent pointers in an oriented edge table. The depth
certificate is used to show that a fixed scan bound suffices. -/
structure RootedEdgeTree (V E : Type) (height : ℕ) where
  ground : V
  source : E → V
  target : E → V
  parent : V → V
  parentEdge : V → E
  forward : V → Bool
  depth : V → ℕ
  depth_le : ∀ v, depth v ≤ height
  depth_decreases : ∀ v, v ≠ ground → depth (parent v) < depth v
  oriented : ∀ v, v ≠ ground →
    (source (parentEdge v), target (parentEdge v)) =
      if forward v then (v, parent v) else (parent v, v)

namespace RootedEdgeTree

variable {V E : Type} {height : ℕ} (T : RootedEdgeTree V E height)

/-- Recover the signed contribution of each visited parent edge. The scan
checks for the root at every step and its bound never inspects a list length. -/
def pathPrefix [DecidableEq V] [DecidableEq E] : ℕ → V → E → ℤ
  | 0, _, _ => 0
  | k + 1, v, e =>
    if v = T.ground then 0 else
      (if T.parentEdge v = e then if T.forward v then 1 else -1 else 0) +
        pathPrefix k (T.parent v) e

def path [DecidableEq V] [DecidableEq E] (v : V) (e : E) : ℤ :=
  T.pathPrefix height v e

theorem pathPrefix_stable [DecidableEq V] [DecidableEq E]
    (k l : ℕ) (v : V) (hk : T.depth v ≤ k) (hl : T.depth v ≤ l) :
    T.pathPrefix k v = T.pathPrefix l v := by
  induction k generalizing l v with
  | zero =>
    have h : v = T.ground := by
      by_contra h
      have := T.depth_decreases v h
      omega
    subst v
    cases l <;> funext e <;> simp [pathPrefix]
  | succ k ih =>
    cases l with
    | zero =>
      have h : v = T.ground := by
        by_contra h
        have := T.depth_decreases v h
        omega
      subst v
      funext e
      simp [pathPrefix]
    | succ l =>
      by_cases h : v = T.ground
      · funext e
        simp [pathPrefix, h]
      · have hd := T.depth_decreases v h
        funext e
        simp only [pathPrefix, ite_eq_right h]
        rw [ih l (T.parent v) (by omega) (by omega)]

theorem path_unfold [DecidableEq V] [DecidableEq E] (v : V) (e : E)
    (h : v ≠ T.ground) :
    T.path v e = (if T.parentEdge v = e then if T.forward v then 1 else -1 else 0) +
      T.path (T.parent v) e := by
  have hd := T.depth_decreases v h
  have hv := T.depth_le v
  unfold path
  cases height with
  | zero => omega
  | succ k =>
    rw [pathPrefix, ite_eq_right h, T.pathPrefix_stable k (k + 1) (T.parent v) (by omega) (by omega)]

/-- In a fixed orientation, one unit of flow is a source injection and a drain
at the target. This divergence is defined from the actual endpoint table. -/
noncomputable def divergence [Fintype E] [DecidableEq V] : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f := ∑ e, f e • (Pi.single (T.source e) 1 - Pi.single (T.target e) 1)
  map_add' f g := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c f := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]

theorem divergence_single [Fintype E] [DecidableEq V] [DecidableEq E] (e : E) :
    T.divergence (Pi.single e 1) = Pi.single (T.source e) 1 - Pi.single (T.target e) 1 := by
  simp [divergence, Pi.single_apply, ite_smul]

theorem divergence_pathPrefix [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (v : V) (h : T.depth v ≤ k) :
    T.divergence (fun e => (T.pathPrefix k v e : ℝ)) = Pi.single v 1 - Pi.single T.ground 1 := by
  induction k generalizing v with
  | zero =>
    have hv : v = T.ground := by
      by_contra hv
      have := T.depth_decreases v hv
      omega
    subst v
    simp [pathPrefix, divergence]
  | succ k ih =>
    by_cases hv : v = T.ground
    · subst v
      simp [pathPrefix, divergence]
    · have hDepth := T.depth_decreases v hv
      have hEnd := T.oriented v hv
      have hPath := ih (T.parent v) (by omega)
      cases hf : T.forward v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEnd
        have hEq : (fun e => (T.pathPrefix (k + 1) v e : ℝ)) =
            -Pi.single (T.parentEdge v) 1 + fun e => (T.pathPrefix k (T.parent v) e : ℝ) := by
          funext e
          simp only [pathPrefix, ite_eq_right hv, hf, Bool.false_eq_true, ↓reduceIte, Int.cast_add,
            Pi.add_apply, Pi.neg_apply, Pi.single_apply]
          by_cases he : T.parentEdge v = e <;> simp [he, eq_comm (a := e) (b := T.parentEdge v)]
        rw [hEq, map_add, map_neg, divergence_single, hEnd.1, hEnd.2, hPath]
        abel
      · simp only [hf, ↓reduceIte, Prod.mk.injEq] at hEnd
        have hEq : (fun e => (T.pathPrefix (k + 1) v e : ℝ)) =
            Pi.single (T.parentEdge v) 1 + fun e => (T.pathPrefix k (T.parent v) e : ℝ) := by
          funext e
          simp only [pathPrefix, ite_eq_right hv, hf, ↓reduceIte, Int.cast_add, Pi.add_apply, Pi.single_apply]
          by_cases he : T.parentEdge v = e <;> simp [he, eq_comm (a := e) (b := T.parentEdge v)]
        rw [hEq, map_add, divergence_single, hEnd.1, hEnd.2, hPath]
        abel

theorem divergence_path [Fintype E] [DecidableEq V] [DecidableEq E] (v : V) :
    T.divergence (fun e => (T.path v e : ℝ)) = Pi.single v 1 - Pi.single T.ground 1 :=
  T.divergence_pathPrefix height v (T.depth_le v)

theorem pathPrefix_off_tree [DecidableEq V] [DecidableEq E] (k : ℕ) (v : V) (e : E)
    (h : ∀ u, u ≠ T.ground → T.parentEdge u ≠ e) : T.pathPrefix k v e = 0 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    by_cases hv : v = T.ground
    · simp [pathPrefix, hv]
    · simp [pathPrefix, hv, h v hv, ih]

/-- The accumulated signed coefficient fits within the actual path scan bound. -/
theorem pathPrefix_abs_le [DecidableEq V] [DecidableEq E] (k : ℕ) (v : V) (e : E) :
    (T.pathPrefix k v e).natAbs ≤ k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    by_cases hv : v = T.ground
    · simp [pathPrefix, hv]
    · rw [pathPrefix, ite_eq_right hv]
      apply (Int.natAbs_add_le _ _).trans
      have h : (if T.parentEdge v = e then if T.forward v then (1 : ℤ) else -1 else 0).natAbs ≤ 1 := by
        split
        · cases T.forward v <;> decide
        · decide
      exact (Nat.add_le_add h (ih (T.parent v))).trans_eq (Nat.add_comm _ _)

/-- The executable initial integer demand sends a scaled unit through the
same rooted paths that generate the cycle directions. -/
def initialTreeFlow [DecidableEq V] [DecidableEq E] (scale : ℕ) (s t : V) (e : E) : ℤ :=
  (scale : ℤ) * (T.path s e - T.path t e)

theorem initialTreeFlow_feasible [Fintype E] [DecidableEq V] [DecidableEq E]
    (scale : ℕ) (hScale : 0 < scale) (s t : V) :
    T.divergence (decodeFlow scale (T.initialTreeFlow scale s t)) = Pi.single s 1 - Pi.single t 1 := by
  have h : decodeFlow scale (T.initialTreeFlow scale s t) =
      (fun e => (T.path s e : ℝ)) - (fun e => (T.path t e : ℝ)) := by
    funext e
    simp only [decodeFlow, initialTreeFlow, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Pi.sub_apply]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [h, map_sub, T.divergence_path s, T.divergence_path t]
  abel

/-- Linear combination of root paths for a general signed demand.
The ground coordinate is implicit, so its value may be zero or negative. -/
def initialSignedTreeFlow [Fintype V] [DecidableEq V] [DecidableEq E]
    (demand : V → ℤ) (e : E) : ℤ :=
  ∑ v, demand v * T.path v e

/-- A signed demand routes to its grounded extension, even if every
coordinate vanishes. The divisor decodes the incoming demand words. -/
theorem initialSignedTreeFlow_feasible [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (demand : V → ℤ) (scale : ℕ) :
    T.divergence (decodeFlow scale (T.initialSignedTreeFlow demand)) =
      ∑ v : V, ((demand v : ℝ) / scale) • (Pi.single v 1 - Pi.single T.ground 1) := by
  have hFlow : decodeFlow scale (T.initialSignedTreeFlow demand) =
      ∑ v : V, ((demand v : ℝ) / scale) • fun e => (T.path v e : ℝ) := by
    funext e
    simp only [decodeFlow, initialSignedTreeFlow, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, sum_div, div_mul_eq_mul_div]
  rw [hFlow, map_sum]
  apply sum_congr rfl
  intro v _
  rw [map_smul, T.divergence_path]

/-- The computed oriented cycle takes the chord followed by the return route
through the root. Common prefixes of the paths cancel as signed integers. -/
def fundamentalCycle [DecidableEq V] [DecidableEq E] (c : E) (e : E) : ℤ :=
  (if c = e then 1 else 0) - (T.path (T.source c) e - T.path (T.target c) e)

theorem fundamentalCycle_circulation [Fintype E] [DecidableEq V] [DecidableEq E] (c : E) :
    T.divergence (fun e => (T.fundamentalCycle c e : ℝ)) = 0 := by
  have hCast : (fun e => (T.fundamentalCycle c e : ℝ)) =
      Pi.single c 1 - ((fun e => (T.path (T.source c) e : ℝ)) -
        (fun e => (T.path (T.target c) e : ℝ))) := by
    funext e
    simp only [fundamentalCycle, Int.cast_sub, Pi.sub_apply, Pi.single_apply]
    by_cases he : c = e <;> simp [he, eq_comm (a := e) (b := c)]
  rw [hCast, map_sub, map_sub, divergence_single, divergence_path, divergence_path]
  abel

theorem fundamentalCycle_tree [DecidableEq V] [DecidableEq E] (v : V)
    (hv : v ≠ T.ground) (e : E) : T.fundamentalCycle (T.parentEdge v) e = 0 := by
  have hEnd := T.oriented v hv
  have hPath := T.path_unfold v e hv
  cases hf : T.forward v
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEnd
    rw [fundamentalCycle, hEnd.1, hEnd.2, hPath]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  · simp only [hf, ↓reduceIte, Prod.mk.injEq] at hEnd
    rw [fundamentalCycle, hEnd.1, hEnd.2, hPath]
    simp only [hf, ↓reduceIte]
    split <;> omega

/-- Crude coefficient bound for any constructed tree, independent of which
input edges or spanning tree were selected. -/
theorem fundamentalCycle_abs_le [DecidableEq V] [DecidableEq E] (c e : E) :
    (T.fundamentalCycle c e).natAbs ≤ 2 * height + 1 := by
  unfold fundamentalCycle
  refine (Int.natAbs_sub_le _ _).trans ?_
  have hh := (Int.natAbs_sub_le (T.path (T.source c) e) (T.path (T.target c) e)).trans
    (Nat.add_le_add (T.pathPrefix_abs_le height (T.source c) e) (T.pathPrefix_abs_le height (T.target c) e))
  have h : (if c = e then (1 : ℤ) else 0).natAbs ≤ 1 := by split <;> decide
  omega

/-- Applying the parent routes linearly cancels the divergence terms of a
circulation. Consequently the chord coefficients are read from the input flow. -/
theorem fundamentalCycle_decompose [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {m : ℕ} (chord : Fin m ↪ E)
    (hPartition : ∀ e, e ∈ Set.range chord ↔ ∀ v, v ≠ T.ground → T.parentEdge v ≠ e)
    (z : E → ℝ) (hz : T.divergence z = 0) (e : E) :
    z e = ∑ i, z (chord i) * (T.fundamentalCycle (chord i) e : ℝ) := by
  classical
  let route (v : V) := (T.path v e : ℝ)
  have hZero : (∑ c, z c * (route (T.source c) - route (T.target c))) = 0 := by
    have hApply (v : V) : (∑ c, z c *
        (Pi.single (M := fun _ : V => ℝ) (T.source c) 1 v -
          Pi.single (M := fun _ : V => ℝ) (T.target c) 1 v)) = 0 := by
      simpa only [divergence, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply, Pi.zero_apply] using congrFun hz v
    calc
      _ = ∑ c, ∑ v, z c *
          (Pi.single (M := fun _ : V => ℝ) (T.source c) 1 v -
            Pi.single (M := fun _ : V => ℝ) (T.target c) 1 v) * route v := by
        apply sum_congr rfl
        intro c _
        simp_rw [mul_assoc]
        rw [← mul_sum]
        congr 1
        simp only [sub_mul, sum_sub_distrib, Pi.single_apply,
          ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      _ = ∑ v, (∑ c, z c *
          (Pi.single (M := fun _ : V => ℝ) (T.source c) 1 v -
            Pi.single (M := fun _ : V => ℝ) (T.target c) 1 v)) * route v := by
        rw [sum_comm]
        simp only [sum_mul]
      _ = 0 := by simp only [hApply, zero_mul, sum_const_zero]
  have hAll : (∑ c, z c * (T.fundamentalCycle c e : ℝ)) = z e := by
    have hEach (c : E) : (T.fundamentalCycle c e : ℝ) =
        (if c = e then 1 else 0) - (route (T.source c) - route (T.target c)) := by
      simp only [fundamentalCycle, Int.cast_sub, route]
      split <;> simp_all
    calc
      _ = (∑ c : E, z c * (if c = e then 1 else 0)) -
          (∑ c, z c * (route (T.source c) - route (T.target c))) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun c _ => by rw [hEach, mul_sub]
      _ = z e := by
        simp only [hZero, sub_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  let F (e' : E) := z e' * (T.fundamentalCycle e' e : ℝ)
  change z e = ∑ i, F (chord i)
  rw [← hAll, ← Finset.sum_map (f := F) (s := (univ : Finset (Fin m))) (e := chord)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  have hNot : c ∉ Set.range chord := by simpa only [Set.mem_range, Finset.mem_map, mem_univ, true_and] using hc
  have hTree := mt (hPartition c).mpr hNot
  push Not at hTree
  obtain ⟨v, hv, hcv⟩ := hTree
  rw [← hcv]
  simp [F, T.fundamentalCycle_tree v hv]

/-- With no chords, two flows of the same divergence coincide. Thus
routing alone solves a tree, without a sampling table or positivity
assumption on the demand energy. -/
theorem treeFlow_unique [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (covered : ∀ e, ∃ v, v ≠ T.ground ∧ T.parentEdge v = e)
    (f g : E → ℝ) (sameDemand : T.divergence f = T.divergence g) : f = g := by
  let empty : Fin 0 ↪ E := ⟨Fin.elim0, fun i => i.elim0⟩
  have partition (e : E) : e ∈ Set.range empty ↔ ∀ v, v ≠ T.ground → T.parentEdge v ≠ e := by
    constructor
    · rintro ⟨i, _⟩
      exact i.elim0
    · intro absent
      obtain ⟨v, hv, he⟩ := covered e
      exact (absent v hv he).elim
  have divergenceZero : T.divergence (f - g) = 0 := by rw [map_sub, sameDemand, sub_self]
  funext e
  apply sub_eq_zero.mp
  simpa only [Pi.sub_apply, Fin.sum_univ_zero] using
    T.fundamentalCycle_decompose empty partition (f - g) divergenceZero e

/-- Instantiate the solver's cycle structure using computed cycles of a genuine
spanning tree. Both divergence and the completeness proof are derived here. -/
noncomputable def integerCycles [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] {m : ℕ}
    (r : E → ℕ) (hPositive : ∀ e, 0 < r e) (chord : Fin m ↪ E)
    (hPartition : ∀ e, e ∈ Set.range chord ↔ ∀ v, v ≠ T.ground → T.parentEdge v ≠ e) :
    IntegerCycles E V m where
  resistance := r
  positive := hPositive
  chord := chord
  cycle := fun i => T.fundamentalCycle (chord i)
  chord_unit i := by
    have h := (hPartition (chord i)).mp ⟨i, rfl⟩
    simp [fundamentalCycle, path, T.pathPrefix_off_tree _ _ _ h]
  divergence := T.divergence
  circulation i := T.fundamentalCycle_circulation (chord i)
  decompose := T.fundamentalCycle_decompose chord hPartition

/-- Uniform fallback bound on the actual ticket count, based on tree depth
and the total integer resistance. Fast convergence needs a sharper tree. -/
theorem integerCycles_score_bound [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] {m : ℕ}
    (r : E → ℕ) (hPositive : ∀ e, 0 < r e) (chord : Fin m ↪ E)
    (hPartition : ∀ e, e ∈ Set.range chord ↔ ∀ v, v ≠ T.ground → T.parentEdge v ≠ e) :
    (T.integerCycles r hPositive chord hPartition).scores.sum ≤
      m * ((∑ e, r e) * (2 * height + 1) ^ 2 + 1) := by
  let G := T.integerCycles r hPositive chord hPartition
  rw [G.sum_scores]
  calc
    _ ≤ ∑ _ : Fin m, ((∑ e, r e) * (2 * height + 1) ^ 2 + 1) := by
      refine sum_le_sum fun i _ => Nat.add_le_add_right ((Nat.div_le_self _ _).trans ?_) 1
      unfold IntegerCycles.energyNat
      rw [sum_mul]
      exact sum_le_sum fun e _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (T.fundamentalCycle_abs_le (chord i) e) _)
    _ = _ := by simp

end RootedEdgeTree
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

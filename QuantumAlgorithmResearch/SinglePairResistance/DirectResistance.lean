module

public import QuantumAlgorithmResearch.SinglePairResistance.TreeTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The two complete trees give the current budget and resistance cap for every bit string.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- The resistance between the two named roots, computed from the grounded unit potential. -/
def resistance {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool) : ℝ :=
  voltage (unitPotential G x (false, root m) (true, root m))

/-- Pair a potential with the signed uniform layer flows on the two trees. -/
private def layerPair {m : ℕ} (f : Vertex m → ℝ) : ℝ :=
  (∑ e : TreeEdge m, layerMass (child e) *
    (f (false, Sum.inl e.1) - f (false, child e))) -
  ∑ e : TreeEdge m, layerMass (child e) *
    (f (true, Sum.inl e.1) - f (true, child e))

/-- The tree-only test potential is zero on both leaf layers. -/
private def layerGauge {m : ℕ} (v : Vertex m) : ℝ :=
  if v.1 then -(layerMass v.2 - 1 / ((m+1 : ℕ) : ℝ))
  else layerMass v.2 - 1 / ((m+1 : ℕ) : ℝ)

/-- The uniform tree test potential vanishes at each matching endpoint. -/
private theorem layerGauge_leaf {m d : ℕ} (hq : m+1 = 2 ^ d) (s : Bool) (i : Fin (m+1)) :
    layerGauge (s, Sum.inr i) = 0 := by
  cases s <;> simp [layerGauge, layerMass_leaf hq]

/-- Across each tree edge the gauge difference is the signed uniform flow. -/
private theorem layerGauge_edge {m : ℕ} (s : Bool) (e : TreeEdge m) :
    layerGauge (s, Sum.inl e.1) - layerGauge (s, child e) =
      if s then -layerMass (child e) else layerMass (child e) := by
  have h := layerMass_diff e
  cases s <;> simp [layerGauge] <;> linarith

/-- The tree gauge has the same voltage as two uniform trees with their leaves grounded. -/
private theorem layerGauge_voltage (m : ℕ) :
    voltage (@layerGauge m) = 2 - 2 / ((m+1 : ℕ) : ℝ) := by
  simp [voltage, layerGauge, layerMass_root]
  ring

/-- The quadratic cross term of the tree gauge and any potential is the uniform layer pairing. -/
private theorem energy_add_gauge {m d : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (hq : m+1 = 2 ^ d) (f : Vertex m → ℝ) :
    energy G x (f + layerGauge) =
      energy G x f + (2 - 2 / ((m+1 : ℕ) : ℝ)) + 2 * layerPair f := by
  have tree (s : Bool) :
      treeEnergy (fun v => f (s, v) + layerGauge (s, v)) =
        treeEnergy (fun v => f (s,v)) + (1 - 1 / ((m+1 : ℕ) : ℝ)) +
        2 * (∑ e : TreeEdge m, (if s then -layerMass (child e) else layerMass (child e)) *
          (f (s, Sum.inl e.1) - f (s, child e))) := by
    rw [← layerMass_energy hq]
    unfold treeEnergy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show f (s, Sum.inl e.1) + layerGauge (s, Sum.inl e.1) -
        (f (s, child e) + layerGauge (s, child e)) =
        (f (s, Sum.inl e.1) - f (s, child e)) +
          (layerGauge (s, Sum.inl e.1) - layerGauge (s, child e)) by ring, layerGauge_edge]
    split <;> ring
  simp only [energy, tree, layerPair, Pi.add_apply, layerGauge_leaf hq, add_zero,
    Bool.false_eq_true, ite_false, ite_true, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Only the two tree layers contribute to the energy of the gauge. -/
private theorem gauge_energy {m d : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (hq : m+1 = 2 ^ d) :
    energy G x layerGauge = 2 - 2 / ((m+1 : ℕ) : ℝ) := by
  simpa [energy, layerPair, treeEnergy, LeafGraph.energy] using
    energy_add_gauge G x hq (0 : Vertex m → ℝ)

/-- Kirchhoff's equation pairs the unit terminal flow with the two-tree gauge. -/
private theorem layerPair_solution {m d : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (hq : m+1 = 2 ^ d) (f : Vertex m → ℝ)
    (hf : ∀ v, laplacian G x f v = demand (false, root m) (true, root m) v) :
    layerPair f = 2 - 2 / ((m+1 : ℕ) : ℝ) := by
  have lapAdd (v : Vertex m) :
      laplacian G x (f + layerGauge) v = laplacian G x f v + laplacian G x layerGauge v := by
    simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := energy_add_gauge G x hq f
  rw [direct_energy_eq, direct_energy_eq G x f] at h
  simp only [Pi.add_apply, lapAdd, add_mul, mul_add, Finset.sum_add_distrib] at h
  rw [laplacian_reciprocity G x f layerGauge, ← direct_energy_eq G x layerGauge,
    gauge_energy G x hq] at h
  simp only [hf, sum_demand] at h
  change _ + voltage (@layerGauge m) + (voltage (@layerGauge m) + _) = _ at h
  rw [layerGauge_voltage] at h
  linarith

/-- Layer cut conservation and the uniform trial flow bound both the matching current
second moment and the root-to-root voltage of the actual Kirchhoff solution. -/
theorem direct_electrical_bounds {m d : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (hq : m+1 = 2 ^ d) (f : Vertex m → ℝ)
    (hf : ∀ v, laplacian G x f v = demand (false, root m) (true, root m) v) :
    (∑ i, (current x f i) ^ 2) ≤ 2 / ((m+1 : ℕ) : ℝ) ∧
    voltage f ≤ 2 - 1 / ((m+1 : ℕ) : ℝ) := by
  let α : ℝ := 1 / ((m+1 : ℕ) : ℝ)
  have hα : 0 < α := by dsimp [α]; positivity
  let diff := fun i : Fin (m+1) => f (leftLeaf i) - f (rightLeaf i)
  let matchEnergy := ∑ i, conductance (x i) * diff i ^ 2
  let treeL := treeEnergy (fun v => f (false, v))
  let treeR := treeEnergy (fun v => f (true, v))
  have energy_eq : treeL + treeR +
      (G.energy (fun i => f (false, Sum.inr i)) + G.energy (fun i => f (true, Sum.inr i))) +
      matchEnergy = voltage f := by
    change energy G x f = voltage f
    rw [direct_energy_eq]
    simp only [hf, sum_demand, voltage]
  have tree_bound (s : Bool) :
      2 * (∑ e : TreeEdge m, (if s then -layerMass (child e) else layerMass (child e)) *
        (f (s, Sum.inl e.1) - f (s, child e))) ≤
        treeEnergy (fun v => f (s,v)) + (1 - α) := by
    change _ ≤ _ + (1 - 1 / ((m+1 : ℕ) : ℝ))
    rw [← layerMass_energy hq, treeEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    split
    · nlinarith [sq_nonneg (f (s, Sum.inl e.1) - f (s, child e) + layerMass (child e))]
    · nlinarith [sq_nonneg (f (s, Sum.inl e.1) - f (s, child e) - layerMass (child e))]
  have both : 2 * layerPair f ≤ treeL + treeR + (2 - 2 * α) := by
    have hL := tree_bound false
    have hR := tree_bound true
    simp only [Bool.false_eq_true, ite_false, ite_true, neg_mul, Finset.sum_neg_distrib] at hL hR
    dsimp [layerPair, treeL, treeR]
    linarith
  have lower : 2 - 2 * α ≤ treeL + treeR := by
    have h := layerPair_solution G x hq f hf
    rw [show (2 : ℝ) / ((m+1 : ℕ) : ℝ) = 2 * α by dsimp [α]; ring] at h
    linarith
  have match_pair : 2 * (∑ i, α * diff i) ≤ matchEnergy + α := by
    have const : (∑ _ : Fin (m+1), α ^ 2) = α := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hq₀ : (((m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
      dsimp [α]
      field_simp
    calc
      _ ≤ matchEnergy + ∑ _ : Fin (m+1), α ^ 2 := by
        dsimp [matchEnergy]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hc : 1 ≤ conductance (x i) := by cases x i <;> norm_num [conductance]
        nlinarith [sq_nonneg (diff i - α), mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (diff i))]
      _ = _ := by rw [const]
  have readout : voltage f = layerPair f + ∑ i, α * diff i := by
    unfold voltage layerPair
    rw [uniform_tree_pair hq (fun v => f (false, v)),
      uniform_tree_pair hq (fun v => f (true, v))]
    simp only [diff, leftLeaf, rightLeaf, ← Finset.mul_sum, Finset.sum_sub_distrib]
    dsimp [α]
    ring
  have leafL := G.energy_nonneg (fun i => f (false, Sum.inr i))
  have leafR := G.energy_nonneg (fun i => f (true, Sum.inr i))
  have upper : voltage f ≤ 2 - α := by linarith
  have current_sq : (∑ i, (current x f i) ^ 2) ≤ 2 * matchEnergy := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    cases h : x i <;>
      simp only [current, conductance, h, diff, leftLeaf, rightLeaf, Bool.false_eq_true,
        ite_false, ite_true, one_mul] <;> nlinarith [sq_nonneg (diff i)]
  refine ⟨?_, upper⟩
  rw [show (2 : ℝ) / ((m+1 : ℕ) : ℝ) = 2 * α by dsimp [α]; ring]
  linarith

/-- A successful program needs linearly many whole-word queries at the main precision
on the direct graph with complete trees. All unit potentials and electrical bounds
are internal to the construction. -/
theorem direct_main_lower {m d w T : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (Work : Type*) [Fintype (BitVec w)] [Fintype Work]
    (P : Query.Program (Address m) (BitVec w × Work) T)
    (hq : m+1 = 2 ^ d) (hmin : 4 ≤ m+1)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2)) (resistance G x))
      (P.run (wordOracle G encode Work) x T)) :
    (4 * ((m+1 : ℕ) : ℝ) - 2) / 10368 ≤ (T : ℝ) := by
  let φ := fun x => unitPotential G x (false, root m) (true, root m)
  have solve (x) := (unitPotential_spec G x (false, root m) (true, root m)).2
  have bound (x) := direct_electrical_bounds G x hq (φ x) (solve x)
  refine query_lower_of_responses G encode Work P hmin φ solve (fun x i _ => ?_)
    (fun x => (bound x).1) (fun x => ?_) success
  · exact ⟨unitPotential G x (leftLeaf i) (rightLeaf i), (unitPotential_spec G x _ _).2⟩
  · have h : 0 < (1 : ℝ) / ((m+1 : ℕ) : ℝ) := by positivity
    exact (bound x).2.trans_lt (sub_lt_self _ h)

/-- A readout of every physical word determines the exact grounded resistance. -/
theorem resistance_of_same_scan {m : ℕ} (G : LeafGraph (m+1)) (x y : Fin (m+1) → Bool)
    (cap : ∀ u, (neighbors G u).length ≤ 12)
    (same : ∀ a ∈ @readAll m, answer G x a = answer G y a) :
    resistance G x = resistance G y := by
  have kernel (f : Vertex m → ℝ) (u : Vertex m) : laplacian G x f u = laplacian G y f u := by
    unfold laplacian
    exact Finset.sum_congr rfl fun v _ => by rw [readAll_determines_weights G x y cap same u v]
  let s : Vertex m := (false, root m)
  let t : Vertex m := (true, root m)
  have h := existsUnique_grounded G y t (demand s t) (demand_sum_zero s t)
  have hx := unitPotential_spec G x s t
  have hy := unitPotential_spec G y s t
  have he : unitPotential G x s t = unitPotential G y s t :=
    h.unique ⟨hx.1, fun v => (kernel _ v).symm.trans (hx.2 v)⟩ hy
  exact congrArg voltage he

/-- The full table yields the exact resistance by a query-free readout on this graph family. -/
theorem resistance_scan {m : ℕ} (G : LeafGraph (m+1))
    (cap : ∀ u, (neighbors G u).length ≤ 12) :
    ∃ decode : List (Reply (Vertex m)) → ℝ, ∀ x,
      decode ((@readAll m).map (answer G x)) = resistance G x := by
  classical
  let scan := fun x => (@readAll m).map (answer G x)
  refine ⟨fun words => if h : ∃ y, scan y = words then resistance G h.choose else 0, ?_⟩
  intro x
  have hx : ∃ y, scan y = scan x := ⟨x, rfl⟩
  change (if h : ∃ y, scan y = scan x then resistance G h.choose else 0) = resistance G x
  rw [dite_eq_left hx]
  apply resistance_of_same_scan G _ _ cap
  intro a ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
  have h := congrArg (fun l : List (Reply (Vertex m)) => l[j]?) hx.choose_spec
  simpa only [scan, List.getElem?_map, hj, Option.map_some, Option.some.injEq] using h
end QuantumAlgorithmResearch.SinglePairResistance.Direct

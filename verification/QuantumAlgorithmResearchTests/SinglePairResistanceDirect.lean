module

import QuantumAlgorithmResearch.SinglePairResistance.ExplicitExpander
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open QuantumAlgorithmResearch.SinglePairResistance
open QuantumAlgorithmResearch.SinglePairResistance.Direct

namespace QuantumAlgorithmResearchTests.SinglePairResistanceDirect

/-- The four-leaf instance uses the actual simple MGG topology on the two-by-two grid. -/
def leafGrid : LeafGraph 4 := mgg 2

/-- The four-leaf graph has fourteen vertices, and the complete scan uses 182 words. -/
theorem fourLeafScan :
    Fintype.card (Vertex 3) = 14 ∧ (@readAll 3).length = 182 := by
  norm_num [card_vertex, readAll_length]

/-- The two orientations of a concrete matching edge both return the high word upon a flip. -/
theorem concreteFlip :
    weight leafGrid (Query.flip (fun _ : Fin 4 => false) (2 : Fin 4))
        (false, Sum.inr 2) (true, Sum.inr 2) = 2 ∧
      weight leafGrid (Query.flip (fun _ : Fin 4 => false) (2 : Fin 4))
        (true, Sum.inr 2) (false, Sum.inr 2) = 2 := by
  rw [weight_symm _ _ (true, Sum.inr 2) (false, Sum.inr 2)]
  simp [weight_matching, Query.flip, conductance]

/-- Both roots in the four-leaf graph have two neighbors and weighted degree two. -/
theorem fourLeafRoots (x : Fin 4 → Bool) (s : Bool) :
    (neighbors leafGrid (s, root 3)).length = 2 ∧
      weightedDegree leafGrid x (s, root 3) = 2 :=
  ⟨root_ports leafGrid (by norm_num) s, root_weightedDegree leafGrid x (by norm_num) s⟩

/-- All physical ports fit in the twelve allocated slots in the explicit finite family. -/
theorem fourLeafPorts (u : Vertex 3) : (neighbors leafGrid u).length ≤ 12 :=
  (ports_bound leafGrid (mgg_degree 2) u).trans (by norm_num)

/-- Reading all words includes a port yielding every adjacent vertex and its encoded weight bit. -/
theorem scanContract {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (cap : ∀ u, (neighbors G u).length ≤ 12) (u v : Vertex m) (edge : adjacent G u v) :
    ∃ a ∈ @readAll m, a.1 = u ∧ answer G x a =
      Reply.edge v ((matchingBit u v).elim false x) :=
  readAll_edge G x u v (cap u) edge

/-- Literal graph-word action on any address and work coordinate. -/
theorem oracleContract {w : ℕ} (encode : Reply (Vertex 3) → BitVec w) (W : Type*)
    (x : Fin 4 → Bool)
    (ψ : Address 3 → BitVec w × W → ℝ) (a : Address 3) (b : BitVec w × W) :
    (wordOracle leafGrid encode W).act x ψ a b =
      ψ a (b.1 ^^^ encode (answer leafGrid x a), b.2) :=
  wordOracle_act leafGrid encode W x ψ a b

/-- A flip accessible at a single address has a unique controlling bit. -/
theorem uniqueChangingAddress {w : ℕ} (encode : Reply (Vertex 3) → BitVec w) (W : Type*)
    (x : Fin 4 → Bool)
    (ψ : Address 3 → BitVec w × W → ℝ) (a : Address 3) (i j : Fin 4)
    (hi : (wordOracle leafGrid encode W).act (Query.flip x i) ψ a ≠
      (wordOracle leafGrid encode W).act x ψ a)
    (hj : (wordOracle leafGrid encode W).act (Query.flip x j) ψ a ≠
      (wordOracle leafGrid encode W).act x ψ a) : i = j :=
  (wordOracle leafGrid encode W).unique_changing_flip x ψ a hi hj

/-- The actual Laplacian of the two-by-two MGG instance consumes the normalized Rayleigh
inequality with its degree bound already verified. -/
theorem matrixGapContract (x : Fin 4 → Bool) (f : Vertex 3 → ℝ)
    (leafGap : ∀ g : Fin 4 → ℝ, (∑ i, (g i - (∑ j, g j) / 4) ^ 2) ≤
      10 * leafGrid.energy g)
    (orth : ∑ v, weightedDegree leafGrid x v * f v = 0) :
    (1 / 1440 : ℝ) * (∑ v, weightedDegree leafGrid x v * f v ^ 2) ≤
      ∑ v, f v * laplacian leafGrid x f v :=
  direct_laplacian_gap leafGrid x f (mgg_degree 2) (by norm_num; exact leafGap) orth

/-- The query lower bound on the direct family, with the current obligations explicit. -/
theorem queryContract {m w T : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (W : Type*) [Fintype (BitVec w)] [Fintype W]
    (P : Query.Program (Address m) (BitVec w × W) T)
    (hq : 4 ≤ m+1) (R : (Fin (m+1) → Bool) → ℝ)
    (j : (Fin (m+1) → Bool) → Fin (m+1) → ℝ)
    (unitCut : ∀ x, ∑ i, j x i = 1)
    (cutEnergy : ∀ x, ∑ i, (j x i) ^ 2 ≤ 2 / ((m+1 : ℕ) : ℝ))
    (short : ∀ x, R x < 2)
    (spacing : ∀ x i, j x i ^ 2 / 4 ≤ |R x - R (Query.flip x i)|)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2)) (R x))
      (P.run (wordOracle G encode W) x T)) :
    (4 * ((m+1 : ℕ) : ℝ) - 2) / 10368 ≤ (T : ℝ) :=
  query_lower_of_currents G encode W P hq R j unitCut cutEnergy short spacing success

/-- The same graph instance supplies both Kirchhoff equations and derives its flip gap. -/
theorem responseContract {m w T : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (W : Type*) [Fintype (BitVec w)] [Fintype W]
    (P : Query.Program (Address m) (BitVec w × W) T) (hq : 4 ≤ m+1)
    (φ : (Fin (m+1) → Bool) → Vertex m → ℝ)
    (terminal : ∀ x u, laplacian G x (φ x) u = demand (false, root m) (true, root m) u)
    (edge : ∀ x i, x i = false → ∃ ψ : Vertex m → ℝ,
      ∀ u, laplacian G x ψ u = demand (leftLeaf i) (rightLeaf i) u)
    (cutEnergy : ∀ x, ∑ i, (current x (φ x) i) ^ 2 ≤ 2 / ((m+1 : ℕ) : ℝ))
    (short : ∀ x, voltage (φ x) < 2)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2)) (voltage (φ x)))
      (P.run (wordOracle G encode W) x T)) :
    (4 * ((m+1 : ℕ) : ℝ) - 2) / 10368 ≤ (T : ℝ) :=
  query_lower_of_responses G encode W P hq φ terminal edge cutEnergy short success


/-- Every unit response on the concrete graph has exactly one sink-grounded solution. -/
theorem groundedContract (x : Fin 4 → Bool) (s t : Vertex 3) :
    ∃! f : Vertex 3 → ℝ, f t = 0 ∧ ∀ v, laplacian leafGrid x f v = demand s t v :=
  existsUnique_grounded leafGrid x t _ (demand_sum_zero s t)

/-- The concrete root potential obeys the square-current and resistance budgets. -/
theorem electricalContract (x : Fin 4 → Bool) :
    (∑ i, (current x (unitPotential leafGrid x (false, root 3) (true, root 3)) i) ^ 2) ≤ 1 / 2 ∧
      resistance leafGrid x ≤ 7 / 4 := by
  have h := direct_electrical_bounds leafGrid x (d := 2) (by norm_num)
    (unitPotential leafGrid x (false, root 3) (true, root 3))
    (unitPotential_spec leafGrid x _ _).2
  norm_num [resistance] at h ⊢
  exact h

/-- The main precision query bound takes only a complete-tree size and actual success. -/
theorem mainContract {m d w T : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (W : Type*) [Fintype (BitVec w)] [Fintype W]
    (P : Query.Program (Address m) (BitVec w × W) T)
    (hq : m+1 = 2 ^ d) (hmin : 4 ≤ m+1)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2))
        (voltage (unitPotential G x (false, root m) (true, root m))))
      (P.run (wordOracle G encode W) x T)) :
    (4 * ((m+1 : ℕ) : ℝ) - 2) / 10368 ≤ (T : ℝ) :=
  direct_main_lower G encode W P hq hmin success

/-- The full table determines the exact root voltage in the concrete four-leaf family. -/
theorem readoutContract :
    ∃ decode : List (Reply (Vertex 3)) → ℝ, ∀ x : Fin 4 → Bool,
      decode ((@readAll 3).map (answer leafGrid x)) =
        voltage (unitPotential leafGrid x (false, root 3) (true, root 3)) :=
  resistance_scan leafGrid fourLeafPorts


/-- Every graph in the concrete complete-tree family has the uniform weighted Rayleigh gap. -/
theorem explicitGapContract {a : ℕ} (ha : 0 < a) (x : Fin (completeSize a + 1) → Bool)
    (f : Vertex (completeSize a) → ℝ)
    (orth : ∑ v, weightedDegree (completeMgg a) x v * f v = 0) :
    (1 / 1440 : ℝ) * (∑ v, weightedDegree (completeMgg a) x v * f v ^ 2) ≤
      ∑ v, f v * laplacian (completeMgg a) x f v :=
  completeMgg_gap ha x f orth

/-- The finite two-by-two MGG graph also satisfies the leaf inequality without a premise. -/
theorem smallLeafGapContract (f : Fin 4 → ℝ) :
    (∑ i, (f i - (∑ j, f j) / 4) ^ 2) ≤ 10 * leafGrid.energy f := by
  simpa only [leafGrid, show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num] using
    mgg_gap (k := 2) (by decide) f

/-- Main precision on the explicit expanders uses the literal vertex count and root readout. -/
theorem expanderQueryContract {a w T : ℕ} (ha : 0 < a)
    (encode : Reply (Vertex (completeSize a)) → BitVec w) (W : Type*)
    [Fintype (BitVec w)] [Fintype W]
    (P : Query.Program (Address (completeSize a)) (BitVec w × W) T)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (Fintype.card (Vertex (completeSize a)) : ℝ) ^ 2))
        (voltage (unitPotential (completeMgg a) x (false, root (completeSize a))
          (true, root (completeSize a)))))
      (P.run (wordOracle (completeMgg a) encode W) x T)) :
    (Fintype.card (Vertex (completeSize a)) : ℝ) / 10368 ≤ (T : ℝ) :=
  completeMgg_main_lower ha encode W P success

/-- The query-free readout consumes only the 13n returned physical words. -/
theorem expanderScanContract (a : ℕ) :
    (@readAll (completeSize a)).length = 13 * Fintype.card (Vertex (completeSize a)) ∧
      ∃ decode : List (Reply (Vertex (completeSize a))) → ℝ, ∀ x,
        decode ((@readAll (completeSize a)).map (answer (completeMgg a) x)) =
          voltage (unitPotential (completeMgg a) x (false, root (completeSize a))
            (true, root (completeSize a))) :=
  completeMgg_main_upper a

end QuantumAlgorithmResearchTests.SinglePairResistanceDirect

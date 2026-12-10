module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.HeavyChainLayout
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ThreeSolveReadout
import Mathlib.Data.Nat.Cast.Order.Field

/-!

# Cached solve inputs from an initialized heavy-chain layout
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

namespace HeavyChainLayout.SolverLayout

variable {n : ℕ}

/-- Install the actual root intervals into the initialized tree. -/
def rootBlocks (layout : SolverLayout n) (v : Fin n) : List (BlockAddress layout.height × ℤ) :=
  (cacheIntervalCycle layout.start layout.vertex[v]).1.blocks

/-- Install each generated chord exactly once in layout order. -/
def cycleBlocks (layout : SolverLayout n) :
    Vector (CachedBlockCycle layout.height) layout.cycles.size :=
  Vector.ofFn fun i => (cacheIntervalCycle layout.start layout.cycles[i]).1

/-- Apply the signed demand directly to the zero-initialized storage
from the layout. -/
def route (layout : SolverLayout n) (demand : Fin n → ℤ) :
    WeightedBlockTree layout.height × ℕ :=
  routeTerminalWords n demand layout.rootBlocks layout.start

/-- The generated cache has the path direction certified by its
intervals, and the actual signed load uses the same initialized tree. -/
theorem route_feasible (layout : SolverLayout n) {depth : ℕ}
    (tree : RootedEdgeTree (Fin n) (BlockLeaf layout.height) depth)
    (disjoint : ∀ v : Fin n, (layout.vertex[v]).Pairwise fun s t => ∀ i, s.hits i → ¬t.hits i)
    (directions : ∀ v a, intervalDirection layout.vertex[v] (leafOffset false a) = tree.path v a)
    (demand : Fin n → ℤ) (scale : ℕ) :
    tree.divergence (decodeFlow scale (cachedCellFlow (layout.route demand).1)) =
      ∑ v : Fin n, ((demand v : ℝ) / scale) • (Pi.single v 1 - Pi.single tree.ground 1) := by
  apply routeTerminalWords_feasible tree layout.start layout.consistent layout.zeroFlow demand layout.rootBlocks _ scale
  intro v a
  exact ((cacheIntervalCycle_spec layout.start layout.consistent layout.vertex[v] (disjoint v)).1 a).trans (directions v a)

/-- The installed ticket tree pays at most one rounding ticket per
actual chord plus the sum of fundamental-cycle resistance ratios. -/
theorem cycleSampler_stretch (layout : SolverLayout n) {H : ℕ}
    (G : IntegerCycles (BlockLeaf layout.height) (Fin n) layout.cycles.size)
    (chordR : Vector ℕ layout.cycles.size)
    (size : layout.cycles.size ≤ 2 ^ H)
    (disjoint : ∀ i : Fin layout.cycles.size, layout.cycles[i].Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j)
    (directions : ∀ i : Fin layout.cycles.size, ∀ a,
      intervalDirection layout.cycles[i] (leafOffset false a) = G.cycle i a)
    (resistances : ∀ a, (layout.start.cellAt a).1 = G.resistance a)
    (chordWeights : ∀ i : Fin layout.cycles.size, chordR[i] = G.resistance (G.chord i)) :
    ((installCycleSampler layout.cycleBlocks chordR H).1.total : ℝ) ≤
      (layout.cycles.size : ℝ) + ∑ i : Fin layout.cycles.size,
        ((G.energyNat i : ℝ) / G.resistance (G.chord i)) := by
  have cached (i : Fin layout.cycles.size) :
      layout.cycleBlocks[i] = (cacheIntervalCycle layout.start layout.cycles[i]).1 := by
    change (Vector.ofFn fun j : Fin layout.cycles.size =>
      (cacheIntervalCycle layout.start layout.cycles[j]).1)[i.val] = _
    rw [Vector.getElem_ofFn]
  have normEq : cycleTableMatches layout.start layout.cycleBlocks := by
    intro i
    simpa only [cached i] using
      (cacheIntervalCycle_spec layout.start layout.consistent layout.cycles[i] (disjoint i)).2.1
  have dirEq (i : Fin layout.cycles.size) :
      WeightedBlockTree.blockDirection layout.cycleBlocks[i].blocks = G.cycle i := by
    funext a
    simpa only [cached i] using
      ((cacheIntervalCycle_spec layout.start layout.consistent layout.cycles[i] (disjoint i)).1 a).trans
        (directions i a)
  rw [(installCycleSampler_law G layout.cycleBlocks chordR layout.start normEq resistances dirEq chordWeights size).2.1,
    G.sum_scores, Nat.cast_sum]
  calc
    _ ≤ ∑ i : Fin layout.cycles.size, (((G.energyNat i : ℝ) / G.resistance (G.chord i)) + 1) := by
      refine sum_le_sum fun i _ => ?_
      simp only [IntegerCycles.score, Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.cast_div_le (α := ℝ)) (le_refl (1 : ℝ))
    _ = _ := by simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_comm]

end HeavyChainLayout.SolverLayout
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

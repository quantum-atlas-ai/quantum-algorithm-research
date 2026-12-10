module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.RootedTreeCycles
import Mathlib.Tactic.FieldSimp

/-!

# Tree-induced voltages from the finite-ticket solver
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {height : ℕ}

namespace RootedEdgeTree

variable (T : RootedEdgeTree V E height)

/-- The oriented integer path voltage sums actual resistance-flow products. -/
def voltageNumerator (r : E → ℕ) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e, (r e : ℤ) * f e * T.path v e

/-- The same projection on a real flow is a weighted pairing with the
rooted path. -/
def treeVoltage (r f : E → ℝ) (v : V) : ℝ :=
  cycleResidual r f (fun e => (T.path v e : ℝ))

/-- The integer readout divided by the common scale is the exact
tree-induced voltage of the decoded integer flow. -/
theorem voltageNumerator_refines (r : E → ℕ) (f : E → ℤ) (scale : ℕ) (v : V) :
    ((T.voltageNumerator r f v : ℝ) / (scale : ℝ)) =
      T.treeVoltage (fun e => (r e : ℝ)) (decodeFlow scale f) v := by
  simp only [voltageNumerator, treeVoltage, cycleResidual, decodeFlow,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_div]
  exact sum_congr rfl fun e _ => by ring

/-- The path-flow difference controls the endpoint voltage of each literal
graph edge, including parallel occurrences. -/
def pathDifference (e i : E) : ℝ :=
  (T.path (T.source e) i : ℝ) - (T.path (T.target e) i : ℝ)

/-- Total tree stretch computed from the actual path directions and weights. -/
noncomputable def treeTotalStretch (r : E → ℝ) : ℝ :=
  ∑ e, flowEnergy r (T.pathDifference e) / r e

/-- The voltage energy uses conductance reciprocal to the given resistance. -/
noncomputable def inverseEdgeEnergy (r : E → ℝ) (x : V → ℝ) : ℝ :=
  ∑ e, (x (T.source e) - x (T.target e)) ^ 2 / r e

/-- The weighted projection sends a flow difference to the difference of
the two tree voltages. -/
theorem treeVoltage_sub (r f g : E → ℝ) :
    T.treeVoltage r (f - g) = T.treeVoltage r f - T.treeVoltage r g := by
  funext v
  exact cycleResidual_sub_left r f g _

/-- The endpoint drop on a computed tree path agrees with its weighted
flow pairing. -/
theorem treeVoltage_drop (r f : E → ℝ) (e : E) :
    T.treeVoltage r f (T.source e) - T.treeVoltage r f (T.target e) =
      cycleResidual r f (T.pathDifference e) := by
  simp only [treeVoltage, cycleResidual, pathDifference, mul_sub, sum_sub_distrib]

/-- Each endpoint drop of an orthogonal flow satisfies Ohm's law, using the
computed circulation formed by its edge and the two tree paths. -/
theorem optimalTreeVoltage_ohm (r opt : E → ℝ)
    (hOpt : ∀ z, T.divergence z = 0 → cycleResidual r opt z = 0) (e : E) :
    T.treeVoltage r opt (T.source e) - T.treeVoltage r opt (T.target e) = r e * opt e := by
  have h0 := hOpt _ (T.fundamentalCycle_circulation e)
  have hCast (i : E) : (T.fundamentalCycle e i : ℝ) =
      (if e = i then 1 else 0) - T.pathDifference e i := by
    simp only [fundamentalCycle, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, pathDifference]
  simp only [cycleResidual, hCast, mul_sub, sum_sub_distrib, mul_ite, mul_zero, mul_one,
    sum_ite_eq, mem_univ, ↓reduceIte] at h0
  rw [treeVoltage_drop]
  simp only [cycleResidual]
  linarith only [h0]

/-- The computed tree stretch converts a flow error into voltage energy.
This is the weighted tree-voltage rounding inequality. -/
theorem treeVoltage_energy_bound (r z : E → ℝ) (hR : ∀ e, 0 < r e) :
    T.inverseEdgeEnergy r (T.treeVoltage r z) ≤ flowEnergy r z * T.treeTotalStretch r := by
  simp only [inverseEdgeEnergy, treeVoltage_drop, treeTotalStretch, mul_sum]
  refine sum_le_sum fun e _ => ?_
  have hCS : cycleResidual r z (T.pathDifference e) ^ 2 ≤
      flowEnergy r z * flowEnergy r (T.pathDifference e) := by
    unfold flowEnergy cycleResidual
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (hR i).le (sq_nonneg _))
      (fun i _ => mul_nonneg (hR i).le (sq_nonneg _))
    intro i _
    exact le_of_eq (by ring)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hCS (hR e).le

/-- The next theorem uses the same integer cycle solver and ticket table as
its primal convergence proof, including the finite lattice error floor. -/
theorem solve_voltage_failure [Fintype V] {m d : ℕ} (r : E → ℕ) (hr : ∀ e, 0 < r e)
    (chord : Fin m ↪ E)
    (hPartition : ∀ e, e ∈ Set.range chord ↔ ∀ v, v ≠ T.ground → T.parentEdge v ≠ e)
    (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (init : E → ℤ) (opt : E → ℝ)
    (hFeasible : T.divergence (decodeFlow scale init) = T.divergence opt)
    (hOpt : ∀ z, T.divergence z = 0 → cycleResidual (fun e => (r e : ℝ)) opt z = 0)
    (ε : ℝ) (hε : 0 < ε) :
    let G := T.integerCycles r hr chord hPartition
    let realR (e : E) := (r e : ℝ)
    let rounded (seed : Fin d → Fin G.scores.sum) (v : V) :=
      (T.voltageNumerator r (G.solve init seed) v : ℝ) / (scale : ℝ)
    seedChance (fun seed => ε ≤ T.inverseEdgeEnergy realR (rounded seed - T.treeVoltage realR opt)) ≤
      T.treeTotalStretch realR *
        (G.contraction ^ d * G.gap scale opt init + G.rounding scale * (G.scores.sum : ℝ)) / ε := by
  let G := T.integerCycles r hr chord hPartition
  let realR (e : E) := (r e : ℝ)
  let limit := T.treeTotalStretch realR
  have hr' (e : E) : 0 < realR e := by
    change (0 : ℝ) < (r e : ℝ)
    exact_mod_cast hr e
  have hLim : 0 ≤ limit := by
    exact sum_nonneg fun e _ => div_nonneg (flowEnergy_nonneg _ _ (fun i => (hr' i).le)) (hr' e).le
  let error (seed : Fin d → Fin G.scores.sum) :=
    T.inverseEdgeEnergy realR (T.treeVoltage realR (decodeFlow scale (G.solve init seed)) -
      T.treeVoltage realR opt)
  have hNonneg (seed : Fin d → Fin G.scores.sum) : 0 ≤ error seed :=
    sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hr' e).le
  simp only [voltageNumerator_refines]
  change seedChance (fun seed => ε ≤ error seed) ≤ _
  refine (seedChance_ge error hNonneg ε hε).trans (div_le_div_of_nonneg_right ?_ hε.le)
  have hBound (seed : Fin d → Fin G.scores.sum) : error seed ≤ limit * G.gap scale opt (G.solve init seed) := by
    dsimp only [error]
    rw [← treeVoltage_sub, mul_comm]
    exact T.treeVoltage_energy_bound realR _ hr'
  calc
    _ ≤ seedMean (fun seed => limit * G.gap scale opt (G.solve init seed)) := seedMean_mono hBound
    _ ≤ _ := by
      rw [seedMean_mul]
      exact mul_le_mul_of_nonneg_left (G.mean_solve_gap hm scale hs init opt hFeasible hOpt d) hLim

end RootedEdgeTree
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConflictWindowProjection
set_option backward.isDefEq.respectTransparency false
/-!
# Unconditional quality ratio of the actual bounded-exchange matcher

The finite cover is assembled from the actual conflict components. Its cycles
and anchors are proof-side choices, not inputs to the executable solver. The
solver's k/(k+1) integer comparison now requires only a legal comparison matching.
This does not prove its machine bit costs or the complete graph-input quantum
algorithm; its bounded subset enumeration still depends exponentially on k.
-/

set_option autoImplicit false
open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open IndependentMatchingBridge GeneralGraphStateRounding BoundedMatchingSearch MatchingConflictGraph
open RegularizedConflictCycles FiniteWindowCharging ConflictWindowProjection

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveMatchingRatio

variable {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)

/-- Actual computed solver quality on every finite graph and every natural k,
including k=0 and empty edge sets. No cover or ratio certificate is supplied. -/
theorem solve_ratio (w : Fin m → ℕ) (k : ℕ) (N : Finset (Fin m))
    (hN : IndependentEdges src dst N) :
    k * score w N ≤ (k + 1) * score w (solve src dst w k) := by
  classical
  let M := solve src dst w k
  have hM : IndependentEdges src dst M := (solve_correct src dst w k).1
  let T := (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent
  letI : Fintype T := Fintype.ofFinite T
  have hc (c : T) := component_cover src dst hM hN k c
  choose r C hvalid hcover hremove using hc
  let I := (c : T) × Fin (r c)
  let F : I → Finset (Fin m) := fun i => C i.1 i.2
  apply solve_ratio_of_cover src dst w k N F
  · intro i
    exact (hvalid i.1 i.2).1
  · intro i
    exact (hvalid i.1 i.2).2
  · intro f hf
    change k ≤ ∑ i : I, if f ∈ C i.1 i.2 then 1 else 0
    rw [Fintype.sum_sigma]
    change k ≤ ∑ c : T, multiplicity (C c) f
    simp_rw [hcover _ (⟨f, hf⟩ : {f // f ∈ N})]
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
    simp
  · intro e he
    change multiplicity (fun i : I => removed src dst M (C i.1 i.2)) e ≤ k + 1
    calc
      _ = ∑ c : T, multiplicity (fun i => removed src dst M (C c i)) e := by
        unfold FiniteWindowCharging.multiplicity
        rw [Fintype.sum_sigma]
      _ ≤ ∑ c : T, if (Sum.inl (⟨e, he⟩ : {e // e ∈ M}), (0 : Fin 4)) ∈ c.supp then k + 1 else 0 :=
        Finset.sum_le_sum fun c _ => hremove c ⟨e, he⟩
      _ = k + 1 := by
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
        simp

/-- The same certificate-free integer comparison for the actual conservative solver. -/
theorem conservative_ratio (upper : Fin m → ℚ) (omega : ℚ) (k : ℕ)
    (j : GraphMatchingIndex src dst) :
    k * (∑ e ∈ j.val, ConservativeMatchingRounding.conservativeGainWeight (upper e) omega) ≤
      (k + 1) * (∑ e ∈ (solveConservative src dst upper omega k).val,
        ConservativeMatchingRounding.conservativeGainWeight (upper e) omega) :=
  solve_ratio src dst (fun e => ConservativeMatchingRounding.conservativeGainWeight (upper e) omega)
    k j.val j.property

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveMatchingRatio

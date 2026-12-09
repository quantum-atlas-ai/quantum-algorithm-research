import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandObstructionCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-!
# A universal random-map cut obstruction for the same local and tagged source

Only three input points and two distinct output symbols are selected. No grand
representation of a conditioned or unlabelled mixture is assumed or inferred.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandObstruction

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Classical

/-- The deterministic atom of an arbitrary source-alphabet map. -/
noncomputable def deterministicAtom {I : Type*} (f : I → I) : I → I → I → I → ℝ :=
  fun a b x y => if f x = a ∧ f y = b then 1 else 0

/-- Two selected output symbols become binary; every other output is a third symbol. -/
private noncomputable def coarseOutput {I : Type*} (a b v : I) : Point :=
  if v = a then 0 else if v = b then 1 else 2

private theorem coarseOutput_zero {I : Type*} (a b v : I) :
    coarseOutput a b v = 0 ↔ v = a := by
  by_cases ha : v = a <;> by_cases hb : v = b <;>
    norm_num [coarseOutput, ha, hb, Fin.ext_iff]

private theorem coarseOutput_one {I : Type*} (a b v : I) (hab : a ≠ b) :
    coarseOutput a b v = 1 ↔ v = b := by
  by_cases ha : v = a
  · subst v
    norm_num [coarseOutput, hab, Fin.ext_iff]
  · by_cases hb : v = b <;> norm_num [coarseOutput, ha, hb, Ne.symm hab, Fin.ext_iff]

/-- The old three-input witness applies to any deterministic map, even on an
infinite alphabet and with repeated selected inputs. -/
theorem cut_deterministic_nonneg {I : Type*} (f : I → I) (a b x y z : I)
    (hab : a ≠ b) : 0 ≤ cut (deterministicAtom f) a b x y z := by
  let g : Point → Point :=
    ![coarseOutput a b (f x), coarseOutput a b (f y), coarseOutput a b (f z)]
  have hg := binaryWitness_mapAtom_nonneg g
  simpa [binaryWitness, mapAtom, g, coarseOutput_zero, coarseOutput_one a b _ hab,
    cut, deterministicAtom] using hg

/-- A selected-output cut is nonnegative for every finite shared-random-map family. -/
theorem cut_nonneg_of_grand {I : Type*} (C : I → I → I → I → ℝ)
    (a b x y z : I) (hab : a ≠ b) (hC : HasGrand C) :
    0 ≤ cut C a b x y z := by
  obtain ⟨r, p, f, hp, _, hC⟩ := hC
  have hsum : 0 ≤ ∑ k : Fin r, p k * cut (deterministicAtom (f k)) a b x y z :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp k) (cut_deterministic_nonneg (f k) a b x y z hab)
  have pull (c : ℝ) (g : Fin r → ℝ) :
      (∑ k : Fin r, p k * (c * g k)) = c * ∑ k : Fin r, p k * g k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have heq : cut C a b x y z =
      ∑ k : Fin r, p k * cut (deterministicAtom (f k)) a b x y z := by
    simp only [cut, hC, deterministicAtom]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [pull]
  rw [heq]
  exact hsum

/-- Both selected-site source arrays violate the universal cut by exactly 3/8. -/
theorem gibbs_cut_value (site : Bool) :
    cut (GibbsEdge.coupling site)
      (GibbsEdge.atSite site 1) (GibbsEdge.atSite site 2)
      (GibbsEdge.atSite site 0) (GibbsEdge.atSite site 1) (GibbsEdge.atSite site 2) =
      -(3 / 8 : ℝ) := by
  cases site <;>
    dsimp [cut, GibbsEdge.coupling, GibbsEdge.atSite, GibbsEdge.swapSite,
      GibbsEdge.baseCoupling, GibbsEdge.freeCoupling, GibbsEdge.freeProbability] <;> norm_num

/-- The two literal five-state couplings admit no arbitrary finite shared random map. -/
theorem gibbs_not_grand (site : Bool) : ¬ HasGrand (GibbsEdge.coupling site) := by
  intro hg
  have hab : GibbsEdge.atSite site (1 : GibbsEdge.State) ≠ GibbsEdge.atSite site 2 := by
    cases site <;> decide
  have h := cut_nonneg_of_grand (GibbsEdge.coupling site)
    (GibbsEdge.atSite site 1) (GibbsEdge.atSite site 2)
    (GibbsEdge.atSite site 0) (GibbsEdge.atSite site 1) (GibbsEdge.atSite site 2) hab hg
  rw [gibbs_cut_value] at h
  norm_num at h

/-- The same literal tagged source violates the cut; outputs of the other label
are simply outside the two selected output symbols. -/
theorem tagged_cut_value :
    cut ContextualSource.taggedCoupling
      ((1 : GibbsEdge.State), false) (2, false)
      (0, false) (1, false) (2, false) = -(3 / 16 : ℝ) := by
  dsimp [cut, ContextualSource.taggedCoupling, GibbsEdge.coupling, GibbsEdge.atSite,
    GibbsEdge.baseCoupling, GibbsEdge.freeCoupling, GibbsEdge.freeProbability]
  norm_num

/-- Non-grandness is proved directly for the actual ten-state tagged coupling. -/
theorem tagged_not_grand : ¬ HasGrand ContextualSource.taggedCoupling := by
  intro hg
  have h := cut_nonneg_of_grand ContextualSource.taggedCoupling
    ((1 : GibbsEdge.State), false) (2, false) (0, false) (1, false) (2, false)
    (by decide) hg
  rw [tagged_cut_value] at h
  norm_num at h

/-- Complete frozen grand-obstruction endpoint, without importing research contracts. -/
theorem grand_endpoint :
    (∀ (I : Type) (C : I → I → I → I → ℝ) (a b x y z : I),
      a ≠ b → HasGrand C → 0 ≤ cut C a b x y z) ∧
    (∀ site : Bool, ¬ HasGrand (GibbsEdge.coupling site)) ∧
    ¬ HasGrand ContextualSource.taggedCoupling := by
  exact ⟨fun _ C a b x y z hab hC => cut_nonneg_of_grand C a b x y z hab hC,
    gibbs_not_grand, tagged_not_grand⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandObstruction

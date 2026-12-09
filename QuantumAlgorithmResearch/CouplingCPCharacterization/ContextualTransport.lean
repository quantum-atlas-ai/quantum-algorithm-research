import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSourceCore
set_option backward.isDefEq.respectTransparency false
/-! # Literal tagged source: existing-label measurement and coherent reset

This identity is on every complex matrix. The input off-label blocks vanish
because the ORIGINAL coupling has a common selected site; output-label
coherences are constant, not dephased or resampled from an assumed channel.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

set_option autoImplicit false
open scoped BigOperators

private theorem pi_pos (x : GibbsEdge.State) : 0 < GibbsEdge.stationary x := by
  unfold GibbsEdge.stationary
  split <;> norm_num

private theorem tagged_sqrt (x : Logical) :
    Real.sqrt (taggedStationary x) =
      Real.sqrt (GibbsEdge.stationary x.1) / Real.sqrt 2 := by
  exact Real.sqrt_div' _ (by norm_num)

/-- Tag normalization cancels from the actual four-root Definition-6 coefficient. -/
theorem tagged_stationary_ratio (x y a b : Logical) :
    (Real.sqrt (taggedStationary x) * Real.sqrt (taggedStationary y)) /
      (Real.sqrt (taggedStationary a) * Real.sqrt (taggedStationary b)) =
    (Real.sqrt (GibbsEdge.stationary x.1) * Real.sqrt (GibbsEdge.stationary y.1)) /
      (Real.sqrt (GibbsEdge.stationary a.1) * Real.sqrt (GibbsEdge.stationary b.1)) := by
  rw [tagged_sqrt, tagged_sqrt, tagged_sqrt, tagged_sqrt]
  have ha := ne_of_gt (Real.sqrt_pos.mpr (pi_pos a.1))
  have hb := ne_of_gt (Real.sqrt_pos.mpr (pi_pos b.1))
  have htwo := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  field_simp

private theorem tagged_coefficient (x y a b : Logical) :
    (((Real.sqrt (taggedStationary x) * Real.sqrt (taggedStationary y)) /
       (Real.sqrt (taggedStationary a) * Real.sqrt (taggedStationary b)) *
        taggedCoupling a b x y : ℝ) : ℂ) =
    if a.2 = b.2 then
      (((Real.sqrt (GibbsEdge.stationary x.1) * Real.sqrt (GibbsEdge.stationary y.1)) /
        (Real.sqrt (GibbsEdge.stationary a.1) * Real.sqrt (GibbsEdge.stationary b.1)) *
          GibbsEdge.coupling a.2 a.1 b.1 x.1 y.1 : ℝ) : ℂ) / 2
    else 0 := by
  rw [tagged_stationary_ratio]
  by_cases h : a.2 = b.2
  · simp only [taggedCoupling, if_pos h]
    push_cast
    ring
  · simp [taggedCoupling, h]

/-- Exact tagged lift: measure the EXISTING input label, apply its local source,
then prepare a PURE uniform output label (hence every label entry is 1/2). -/
theorem taggedWeightedLift_eq_blocks (A : Matrix Logical Logical ℂ) (x y : Logical) :
    taggedWeightedLift A x y =
      (GibbsEdge.weightedLift false (fun a b => A (a,false) (b,false)) x.1 y.1 +
       GibbsEdge.weightedLift true (fun a b => A (a,true) (b,true)) x.1 y.1) / 2 := by
  simp only [taggedWeightedLift, tagged_coefficient, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
    zero_mul, add_zero, zero_add]
  simp only [GibbsEdge.weightedLift, div_mul_eq_mul_div, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_div]
  ring

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

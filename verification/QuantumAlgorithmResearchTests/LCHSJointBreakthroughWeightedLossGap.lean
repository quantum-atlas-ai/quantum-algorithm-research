module

public import Mathlib.Data.Fin.VecNotation
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFWeightedLossGap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFWeightedLossGap

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The weighted flip form for an antiferromagnetic bond of strength
\(p\) and a site loss of strength \(r\) on its first spin. The four losses
are in Boolean order. For \(p\ge r\ge0\) the positive one-flip gaps are
oriented from the high-loss endpoint. The estimate holds even when
\(p-r\) tends to zero and for independent transverse coefficients. -/
theorem antiferromagnetic_bond_site_gap_form (p r v₀ v₁ a β : ℝ)
    (hr : 0 ≤ r) (hpr : r ≤ p) (hβ : 0 < β) (f : Fin 4 → ℝ) :
    let D : Fin 4 → ℝ := ![2 * p, 0, 2 * r, 2 * (p + r)]
    let gap : Fin 4 → Fin 4 → ℝ :=
      ![![0, 2 * p, 2 * (p - r), 0],
        ![0, 0, 0, 0],
        ![0, 0, 0, 0],
        ![0, 2 * (p + r), 2 * p, 0]]
    let field : Fin 4 → Fin 4 → ℝ :=
      ![![0, v₁, v₀, 0],
        ![0, 0, 0, 0],
        ![0, 0, 0, 0],
        ![0, v₀, v₁, 0]]
    (∑ s, ∑ t, gap s t * (2 * a * |field s t| * |f s| * |f t|)) -
        β * (∑ s, D s * f s ^ 2) ≤
      (2 * a ^ 2 / β) * (2 * (p + r) * (v₀ ^ 2 + v₁ ^ 2)) *
        (∑ s, f s ^ 2) := by
  intro D gap field
  have hp : 0 ≤ p := hr.trans hpr
  have ht : 0 ≤ 2 * (p + r) * (v₀ ^ 2 + v₁ ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hp hr))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply weighted_loss_gap_form_le gap field D f a β _ hβ
  · intro s t
    fin_cases s <;> fin_cases t <;> norm_num [gap] <;> linarith
  · intro s
    fin_cases s <;> norm_num [Fin.sum_univ_four, gap, D] <;> linarith
  · intro t
    fin_cases t <;> norm_num [Fin.sum_univ_four, gap, field] <;>
      nlinarith only [ht, mul_nonneg hr (sq_nonneg v₀), mul_nonneg hr (sq_nonneg v₁)]

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetChoiDomination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetChoiDominationRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder

private noncomputable def depolarizingFour : Operator 4 →ₗ[ℂ] Operator 4 :=
  (1 / 4 : ℂ) • (Matrix.traceLinearMap (Fin 4) ℂ ℂ).smulRight (1 : Operator 4)

/-- The actual four-level completely depolarizing map contains exactly
up to one sixteenth of the identity branch in complete positive order. -/
theorem depolarizing_four_identity_overlap (γ : ℝ) :
    CompletelyPositive (depolarizingFour - (γ : ℂ) • conjBranch (1 : Operator 4)) ↔
      γ ≤ 1 / 16 := by
  apply quarter_choi_projection_dominates_iff depolarizingFour (1 : Operator 4) (fun _ => True)
  · apply Matrix.ext
    rintro ⟨a, i⟩ ⟨b, j⟩
    change ((1 / 4 : ℂ) • (Matrix.trace (matrixUnit a b) • (1 : Operator 4))) i j = _
    by_cases hab : a = b <;> by_cases hij : i = j <;>
      simp_all [matrixUnit, Matrix.smul_apply, smul_eq_mul]
  · simp
  · norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.one_apply]

end Qatlib.Tests.NormalizedTargetChoiDominationRegression

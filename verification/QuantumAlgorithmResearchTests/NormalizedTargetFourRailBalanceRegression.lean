module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetFourRailBalance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetFourRailBalanceRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder

private noncomputable def rootHalf : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)

private noncomputable def selectorPhase : ℂ := rootHalf * (1 + Complex.I)

private noncomputable def measuredA : ℂ := (1 + selectorPhase) / 2

private noncomputable def measuredB : ℂ := (1 - selectorPhase) / 2

private theorem root_half_nonzero : rootHalf ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

private theorem selector_phase_star :
    star selectorPhase = rootHalf * (1 - Complex.I) := by
  have hr : star rootHalf = rootHalf := by simp [rootHalf]
  have hi : star Complex.I = -Complex.I := by simp
  simp [selectorPhase, star_mul, star_add, hr, hi, sub_eq_add_neg, mul_comm]

private theorem selector_diagonal_gain :
    measuredA * star measuredA - measuredB * star measuredB ≠ 0 := by
  have h : measuredA * star measuredA - measuredB * star measuredB = rootHalf := by
    simp only [measuredA, measuredB, star_div₀, star_add, star_sub, star_one, star_ofNat,
      selector_phase_star]
    rw [selectorPhase]
    ring
  rw [h]
  exact root_half_nonzero

private theorem selector_cross_gain :
    measuredA * star measuredB - measuredB * star measuredA ≠ 0 := by
  have h : measuredA * star measuredB - measuredB * star measuredA = rootHalf * Complex.I := by
    simp only [measuredA, measuredB, star_div₀, star_add, star_sub, star_one, star_ofNat,
      selector_phase_star]
    rw [selectorPhase]
    ring
  rw [h]
  exact mul_ne_zero root_half_nonzero Complex.I_ne_zero

/-- A deterministic flip attached to the two mask labels cannot
implement equal complete flags of the actual paid phase family.
The CP/TNI target estimate still controls its actual success on a
joint input, including a separate comparison input of zero target mass. -/
theorem paid_four_rail_deterministic_flip_obstruction_and_precision
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (w : Bool → Fin 4 → Fin 4 → ℝ)
    (hw : ∀ f p r, 0 ≤ w f p r)
    (hw1 : (∑ p : Fin 4, ∑ r : Fin 4, (w false p r + w true p r)) = 1)
    (hdet : ∀ p r, w false p r = 0 ∨ w true p r = 0)
    (ht : ∀ W, Matrix.trace (∑ s : Bool, fourRailPaidFlag G pi measuredA measuredB w s W) =
      Matrix.trace W)
    (target : Operator 8) (r : ℕ)
    (X Y : Matrix (Fin r × Fin 8) (Fin r × Fin 8) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let I := fourRailPaidInstrument G pi measuredA measuredB w hw ht
    let A := ChannelAmplification (I.branch true) r X
    let B := ChannelAmplification (conjBranch target) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    (I.branch false ≠ I.branch true) ∧
    (Matrix.traceNorm (ChannelAmplification (I.branch true) r Y - B) ≤ ε →
      p ≤ 1 ∧ |p - q| ≤ η / 2 + ε ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
      (η / 2 + ε < q → q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
          (η / 2 + ε) / max p q)) := by
  intro I A B p q
  constructor
  · intro he
    have hEq (W : Operator 8) :
        fourRailRawReturn G pi measuredA measuredB (fun f p r => (w f p r : ℂ)) false W =
          fourRailRawReturn G pi measuredA measuredB (fun f p r => (w f p r : ℂ)) true W := by
      rw [← four_rail_paid_flag_raw, ← four_rail_paid_flag_raw]
      exact congrArg (fun S : Operator 8 →ₗ[ℂ] Operator 8 => S W) he
    have hbal := four_rail_raw_equal_flags_force_balance G hG pi measuredA measuredB
      selector_diagonal_gain selector_cross_gain (fun f p r => (w f p r : ℂ)) hEq
    have hz (p r : Fin 4) : w false p r = 0 ∧ w true p r = 0 := by
      have h : w false p r = w true p r := Complex.ofReal_injective (hbal p r)
      rcases hdet p r with h0 | h1
      · exact ⟨h0, h.symm.trans h0⟩
      · exact ⟨h.trans h1, h1⟩
    have h0 : ∀ p r, w false p r = 0 := fun p r => (hz p r).1
    have h1 : ∀ p r, w true p r = 0 := fun p r => (hz p r).2
    have hbad : (0 : ℝ) = 1 := by
      simpa only [h0, h1, add_zero, Finset.sum_const_zero] using hw1
    exact zero_ne_one hbad
  · intro himpl
    have htrace : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
    simpa only [htrX, Complex.one_re] using
      normalized_target_precision (I.branch true) (conjBranch target) (I.cp true) (I.tni true)
        (completelyPositive_conjBranch target) X Y hX hY htrace η ε hprep himpl

end Qatlib.Tests.NormalizedTargetFourRailBalanceRegression

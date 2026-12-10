module

public import QuantumAlgorithmResearch.NsdeWiener.LayeredWeakMean

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumer for a clipped signed Wiener payoff
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerLayeredWeakMeanRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- The clipping radius and squared coupling budget give the stated
mean bias and normalize all signed high layers by the same certified
second moment. -/
theorem clipped_wiener_high_layer_budget
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (p z y : I → ℝ) (good : Finset I) (M eps : ℝ)
    (hM : 0 < M) (hEps : 0 < eps) (hSmall : eps ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hpMass : ∑ i, p i = 1)
    (hGood : ∀ i ∈ good, |y i - z i| ≤ eps / 8)
    (hBad : (∑ i, if i ∈ good then 0 else p i) ≤ (eps / (32 * M)) ^ 2)
    (hMoment : (∑ i, p i * z i ^ 2) ≤ M ^ 2)
    (scale prob energy : J → ℝ) (hScale : ∀ j, 0 ≤ scale j)
    (hEnergy : ∀ j, 0 ≤ energy j) (hLayer : ∀ j, scale j ^ 2 * prob j ≤ 2 * energy j)
    (hShare : (∑ j, energy j) ≤
      (∑ i, p i * weakPayoffClip (8 * M ^ 2 / eps) (y i) ^ 2) / (4 * M ^ 2)) :
    |(∑ i, p i * weakPayoffClip (8 * M ^ 2 / eps) (y i)) - (∑ i, p i * z i)|
        ≤ 17 * eps / 64 ∧
      (∑ j, scale j * Real.sqrt (prob j)) ≤
        Real.sqrt (Fintype.card J : ℝ) * Real.sqrt 2 := by
  let cap : ℝ := 8 * M ^ 2 / eps
  have hCap : 0 < cap := by dsimp [cap]; positivity
  have hRaw := clipped_weak_payoff_transfer p z y good cap (eps / 8)
    ((eps / (32 * M)) ^ 2) (M ^ 2) hp hpMass hCap (by positivity) hGood hBad hMoment
  have hTail : M ^ 2 / cap = eps / 8 := by
    dsimp [cap]
    field_simp [hM.ne', hEps.ne']
  have hBadBias : 2 * cap * (eps / (32 * M)) ^ 2 = eps / 64 := by
    dsimp [cap]
    field_simp [hM.ne', hEps.ne']; ring
  have hBadMoment : cap ^ 2 * (eps / (32 * M)) ^ 2 = M ^ 2 / 16 := by
    dsimp [cap]
    field_simp [hM.ne', hEps.ne']; ring
  have hEpsSq : eps ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hEps.le hSmall 2
  have hClipped : (∑ i, p i * weakPayoffClip cap (y i) ^ 2) ≤ 4 * M ^ 2 := by
    have h := hRaw.2
    rw [hBadMoment] at h
    nlinarith only [h, hEpsSq, sq_nonneg M]
  have hNormalized : (∑ j, energy j) ≤ 1 := by
    refine hShare.trans ((div_le_one (by positivity : 0 < 4 * M ^ 2)).2 ?_)
    exact hClipped
  constructor
  · refine hRaw.1.trans ?_
    rw [hTail, hBadBias]
    linarith
  · have h := shared_layer_square_root_budget scale prob energy 1
      hScale hEnergy hLayer hNormalized
    simpa only [mul_one] using h

/-- For an antithetic terminal pair and a deterministic downstream defect, the
conditional bias bound applies to the actual signed mixed payoff (x y). -/
theorem antithetic_mixed_payoff_weak_bias (h : ℝ) :
    |((1 + h) * (2 + h + h ^ 2) + (1 - h) * (2 - h + h ^ 2)) / 2 - 2| ≤
      2 * h ^ 2 + h ^ 4 / 2 := by
  let d (j : Fin 2) : ℝ := if j = 0 then h else -h
  have hZero : d 0 = h := ite_eq_left rfl
  have hOne : d 1 = -h := ite_eq_right (by decide : (1 : Fin 2) ≠ 0)
  have hFirst : (∑ j : Fin 2, (1 / 2 : ℝ) * d j) = 0 := by
    simp only [Fin.sum_univ_two, hZero, hOne]
    ring
  have hSecond : (∑ j : Fin 2, (1 / 2 : ℝ) * (d j + h ^ 2)) = h ^ 2 := by
    simp only [Fin.sum_univ_two, hZero, hOne]
    ring
  have hTaylor (j : Fin 2) :
      |(1 + d j) * (2 + (d j + h ^ 2)) - 2 - (2 * d j + (d j + h ^ 2))| ≤
        1 / 2 * (d j ^ 2 + (d j + h ^ 2) ^ 2) := by
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (d j + (d j + h ^ 2))]
    · nlinarith only [sq_nonneg (d j - (d j + h ^ 2))]
  have hBound := centered_terminal_weak_bias_le
    (fun (_ : Fin 1) (_ : Fin 2) => 1 / 2)
    (fun _ j => (1 + d j) * (2 + (d j + h ^ 2)))
    (fun _ j => d j) (fun _ j => d j + h ^ 2)
    (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => h ^ 2) (1 / 2)
    (fun _ _ => by norm_num) (fun _ => hFirst) (fun _ => hSecond)
    (fun _ j => by simpa only [one_mul] using hTaylor j)
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, hZero, hOne, one_mul,
    abs_of_nonneg (sq_nonneg h)] at hBound
  calc
    _ = |1 / 2 * ((1 + h) * (2 + (h + h ^ 2)) - 2) +
        1 / 2 * ((1 + -h) * (2 + (-h + h ^ 2)) - 2)| := by
      congr 1
      ring
    _ ≤ h ^ 2 + (1 / 2 * (1 / 2 * (h ^ 2 + (h + h ^ 2) ^ 2)) +
        1 / 2 * (1 / 2 * ((-h) ^ 2 + (-h + h ^ 2) ^ 2))) := hBound
    _ = _ := by ring

/-- A two-angle walk readout with one rejected path charges its original
mass. The outcomes here are the complete, unconditioned Hadamard probabilities. -/
theorem guarded_second_walk_mode_bias :
    |(2 : ℝ) * (179 / 400 - 221 / 400) - (-23 / 50)| ≤ 1 / 4 := by
  let p (i : Fin 2) : ℝ := if i = 0 then 3 / 4 else 1 / 4
  let a (i : Fin 2) : ℝ := if i = 0 then 3 / 5 else 0
  let s (i : Fin 2) : ℝ := if i = 0 then 4 / 5 else 1
  let mode (i : Fin 2) : ℝ := a i ^ 2 - s i ^ 2
  let good : Finset (Fin 2) := {0}
  have hZeroGood : (0 : Fin 2) ∈ good := by decide
  have hOneBad : (1 : Fin 2) ∉ good := by decide
  have hZero : p 0 = 3 / 4 := ite_eq_left rfl
  have hOne : p 1 = 1 / 4 := ite_eq_right (by decide : (1 : Fin 2) ≠ 0)
  have hModeZero : mode 0 = -7 / 25 := by
    norm_num [mode, a, s]
  have hModeOne : mode 1 = -1 := by
    have hOneNe : (1 : Fin 2) ≠ 0 := by decide
    simp only [mode, a, s, ite_eq_right hOneNe]
    norm_num
  have hNonneg (i : Fin 2) : 0 ≤ p i := by
    fin_cases i <;> norm_num [p]
  have hMass : (∑ i, p i) = 1 := by
    norm_num [Fin.sum_univ_two, hZero, hOne]
  have hMode (i : Fin 2) : |mode i| ≤ 1 := by
    fin_cases i <;> norm_num [mode, a, s]
  have hPlus :
      (∑ i, p i * ((1 + (if i ∈ good then mode i / 2 else 0)) / 2)) = 179 / 400 := by
    norm_num [Fin.sum_univ_two, hZero, hOne, hModeZero, hZeroGood, hOneBad]
  have hMinus :
      (∑ i, p i * ((1 - (if i ∈ good then mode i / 2 else 0)) / 2)) = 221 / 400 := by
    norm_num [Fin.sum_univ_two, hZero, hOne, hModeZero, hZeroGood, hOneBad]
  have hOriginal : (∑ i, p i * mode i) = -23 / 50 := by
    norm_num [Fin.sum_univ_two, hZero, hOne, hModeZero, hModeOne]
  have hMiss : (∑ i, if i ∈ good then 0 else p i) = 1 / 4 := by
    norm_num [Fin.sum_univ_two, hOne, hZeroGood, hOneBad]
  have h := guarded_hadamard_weak_payoff_error_le p p mode mode good 2 0 1
    (by norm_num) le_rfl hNonneg hMass hMode (fun _ _ => by simp)
  rw [hPlus, hMinus, hOriginal, hMiss] at h
  simpa only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, one_mul, zero_add, add_zero]
    using h

end QuantumAlgorithmResearchTests.NsdeWienerLayeredWeakMeanRegression

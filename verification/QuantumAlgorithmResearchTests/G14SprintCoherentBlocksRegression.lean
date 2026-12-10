module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintCoherentBlocks

import Mathlib.Tactic.NormNum

/-! # Strict consumer of physical attenuation on a coherent two-block state -/

public section

namespace QuantumAlgorithmResearchTests.G14SprintCoherentBlocksRegression

open QuantumAlgorithmResearch.LCHSNormalizedPreparation

/-- A coherent vector sees the inverse on both weighted blocks and has
condition number `exp t` at nonnegative time for rates one and two. -/
theorem two_rate_identity_blocks (t : ℝ) (ht : 0 ≤ t) (x : WithLp 2 (ℂ × ℂ)) :
    let K := coherentPair
      ((Real.exp (-t) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
      ((Real.exp (-(2 * t)) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    let J := coherentPair
      ((Real.exp t : ℂ) • ContinuousLinearMap.id ℂ ℂ)
      ((Real.exp (2 * t) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    J (K x) = x ∧ ‖K‖ * ‖J‖ = Real.exp t := by
  let I := ContinuousLinearEquiv.refl ℂ ℂ
  constructor
  · simpa [I] using attenuated_coherentPair_inverse I I 1 2 t x
  · simpa [I, show (2 : ℝ) - 1 = 1 by norm_num] using
      attenuated_coherentPair_condition I I (a := 1) (b := 2)
        (by norm_num) ht rfl rfl

end QuantumAlgorithmResearchTests.G14SprintCoherentBlocksRegression

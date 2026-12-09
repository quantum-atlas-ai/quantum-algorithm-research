import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClock
/-! # The no-wrap restriction of the actual finite clock

The full opposite-sign unitary product is not the rectangular G6 product.
The last column must be excluded before using that identity. This module
makes the exclusion an explicit embedding, not an unstated support claim.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix

/-- Append one zero boundary coordinate. -/
def poissonCounterEmbed (N : ℕ) : Matrix (Fin (N+2)) (Fin (N+1)) ℂ :=
  fun i j => if i=j.castSucc then 1 else 0

/-- The real unitary clock agrees with the original shift on no-wrap inputs. -/
theorem poissonClock_embed (N : ℕ) (s : ℝ) :
    poissonClock N s * poissonCounterEmbed N=poissonForwardShift N s := by
  ext i j
  simp only [Matrix.mul_apply, poissonCounterEmbed]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact poissonClock_restrict N s i j

/-- Opposite signs have the small G6 defect only after the actual no-wrap embedding. -/
theorem poissonClock_safe_cross (N : ℕ) (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) :
    (poissonClock N (-rho)*poissonCounterEmbed N).conjTranspose *
      (poissonClock N rho*poissonCounterEmbed N) =
      (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) -
        (2*(rho:ℂ)^2) • emptyCounterProjector N := by
  rw [poissonClock_embed, poissonClock_embed]
  exact poissonForwardShift_cross N rho h0 h1

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

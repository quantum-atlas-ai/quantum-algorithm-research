import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianSmallBall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianProjection
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open ActualGaussianSmallBall ActualGaussianProjection GaussianPairModel
open CommonGaussianBitCoupling StarBoundsAndGramRounding ActualFairBitCoupling
open MeasureTheory ProbabilityTheory

-- These are executable rational table outputs from three blocks of the same
-- complete tape. The zero-midpoint case really takes the fallback branch.
private def fixtureFactor : Matrix (Fin 1) (Fin 1) ℚ := 1
private def fixtureTape : Reg 3 := fun _ => false

example : rationalProjection 2 2 0 (by decide +kernel) 1 fixtureFactor fixtureTape 0 0 = -1 := by
  decide +kernel
example : projectionNormSq 2 2 0 (by decide +kernel) 1 fixtureFactor fixtureTape 0 = 3 := by
  decide +kernel
example : fallbackNeeded 2 2 0 (by decide +kernel) 1 fixtureFactor fixtureTape 1 = false := by
  decide +kernel
example : fallbackNeeded 2 1 0 (by decide +kernel) 1 fixtureFactor fixtureTape 1 = true := by
  decide +kernel

-- Empty vertex sets and empty blocks remain total; no retry or division by
-- a computed projection norm occurs in this rational fallback computation.
example : fallbackNeeded 2 1 0 (by decide +kernel) 0
    (0 : Matrix (Fin 0) (Fin 0) ℚ) (fun _ => false) 1 = false := by decide +kernel
example : fallbackNeeded 2 1 0 (by decide +kernel) 0 fixtureFactor (fun _ => false) 1 = true := by
  decide +kernel

example : gamma.real {y | ‖y‖ ≤ (0 : ℝ)} = 0 := by
  have h := gamma_closedBall_real_le 0 (by norm_num)
  have hnonneg := measureReal_nonneg (μ := gamma) (s := {y | ‖y‖ ≤ (0 : ℝ)})
  exact le_antisymm (by simpa only [zero_pow (by decide : 3 ≠ 0)] using h) hnonneg

-- Unit directions are physical even when the actual finite projection is
-- zero and the separate fallback flag is true.
example : ∑ a : Fin 3,
    (projectedBloch 2 1 0 (by decide +kernel) 1 fixtureFactor fixtureTape 0 a) ^ 2 = 1 :=
  projectedBloch_unit 2 1 0 (by decide +kernel) 1 fixtureFactor fixtureTape 0

-- A supplied error bound is not among the hypotheses of the common
-- coupling. The projection law is transported through its actual marginal.
example (T δ : ℚ) (hT : 2 ≤ T) (n N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ)
    (g : Fin n → EuclideanSpace ℝ (Fin n)) (hg : ∀ v, ‖g v‖ = 1)
    (rho : ℝ) (hrho : 0 ≤ rho) :
    ∃ μ : Measure (SampleSpace n b), IsProbabilityMeasure μ ∧
      MeasurePreserving gaussianMatrix μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving fullSeed μ (fairBitMeasure (3 * n * b)) ∧
      MeasurableSet (projectionGood T N K b hN g rho) ∧
      μ.real (projectionGood T N K b hN g rho)ᶜ ≤
        (3 * n : ℝ) * (1 / (T : ℝ) ^ 2 +
          (T : ℝ) * UniformGaussianBins.uniformWidth T N + 2 * (T : ℝ) * (δ : ℝ) +
          (N : ℝ) / 2 ^ b) + (n : ℝ) * rho ^ 3 :=
  exists_projectionGood_coupling T δ hT n N K b hN hK hδ g hg rho hrho

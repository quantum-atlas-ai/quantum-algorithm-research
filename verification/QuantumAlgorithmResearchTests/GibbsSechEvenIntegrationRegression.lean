import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenIntegration
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenConstant

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix

example (β t : ℝ) : sechTimeDensity β (-t) = sechTimeDensity β t :=
  sechTimeDensity_neg β t

example (β : ℝ) (f : ℝ → ℝ)
    (hf : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * f t)) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * f (-t)) :=
  sechTime_reflected_integrable β f hf

example (β : ℝ) (f : ℝ → ℝ) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * f (-t)) =
      ∫ t : ℝ, (2 * sechTimeDensity β t) * f t :=
  integral_sechTime_reflection β f

example (β : ℝ) (f : ℝ → ℝ)
    (hf : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * f t)) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * ((f t + f (-t)) / 2)) =
      ∫ t : ℝ, (2 * sechTimeDensity β t) * f t :=
  integral_sechTime_evenAverage β f hf

example {D : ℕ} {P : Type*} [Fintype P] {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (X : Operator D) :
    physicalDllDampedEnergy H hH β A X = ∫ t : ℝ, (2 * sechTimeDensity β t) *
      ((physicalDllTimePlainEnergy H hH β t A X +
        physicalDllTimePlainEnergy H hH β (-t) A X) / 2) :=
  physicalDllDampedEnergy_eq_sechEvenAverage hβ H hH A X

-- The literal interface has no sign premise on a or b, and no assumed scalar moment.
example {D : ℕ} {P : Type*} [Fintype P] {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (a b : ℝ)
    (htime : ∀ t : ℝ, ∀ X : Operator D,
      (physicalDllTimePlainEnergy H hH β t A X +
        physicalDllTimePlainEnergy H hH β (-t) A X) / 2 ≤
        (a + b * t ^ 2) * physicalDllPlainEnergy H hH β A X)
    (X : Operator D) :
    physicalDllDampedEnergy H hH β A X ≤
      (a + b * (β ^ 2 / 16)) * physicalDllPlainEnergy H hH β A X :=
  physicalDllDampedEnergy_le_of_evenTimeQuadratic hβ H hH A a b htime X

example (β K L : ℝ) : 1 ≤ sechEvenComparisonConstant β K L :=
  sechEvenComparisonConstant_one_le β K L

example (β K L : ℝ) : 0 < sechEvenComparisonConstant β K L :=
  sechEvenComparisonConstant_pos β K L

example (β K L : ℝ) (hL : 0 ≤ L) :
    sechEvenComparisonConstant β K L =
      1 + (β ^ 2 / 4) * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2 :=
  sechEvenComparisonConstant_eq β K L hL

example (β K : ℝ) : sechEvenComparisonConstant β K 0 = 1 := by simp

example (K L : ℝ) : sechEvenComparisonConstant 0 K L = 1 := by simp

example (β K L : ℝ) :
    sechEvenComparisonConstant (-β) K L = sechEvenComparisonConstant β K L :=
  sechEvenComparisonConstant_neg_beta β K L

example (β K : ℝ) {L L' : ℝ} (hLL : L ≤ L') :
    sechEvenComparisonConstant β K L ≤ sechEvenComparisonConstant β K L' :=
  sechEvenComparisonConstant_mono β K hLL

example (β K L : ℝ) :
    sechEvenComparisonConstant β K L ≤ sechOptimizedComparisonConstant β K L :=
  sechEvenComparisonConstant_le_optimized β K L

example (β K L : ℝ) (hs : 0 < sechComparisonScale β K L) :
    sechEvenComparisonConstant β K L < sechOptimizedComparisonConstant β K L :=
  sechEvenComparisonConstant_lt_optimized β K L hs

example (β K L : ℝ) (hL : 0 ≤ L) :
    sechEvenComparisonConstant β K L ≤ sechIncidentComparisonConstant β K L :=
  sechEvenComparisonConstant_le_legacy β K L hL

#print axioms integral_sechTime_reflection
#print axioms integral_sechTime_evenAverage
#print axioms physicalDllDampedEnergy_eq_sechEvenAverage
#print axioms physicalDllDampedEnergy_le_of_evenTimeQuadratic
#print axioms sechEvenComparisonConstant_eq
#print axioms sechEvenComparisonConstant_le_optimized

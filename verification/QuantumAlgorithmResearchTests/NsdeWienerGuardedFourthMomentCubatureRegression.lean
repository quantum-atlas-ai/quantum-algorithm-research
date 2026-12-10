module

public import QuantumAlgorithmResearch.NsdeWiener.GuardedFourthMomentCubature

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Fourth physical moment and sixth budget of a guarded Wiener rule
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerGuardedFourthMomentCubatureRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- The physical ordinate has zero coefficient on the residual
abscissa, one on its residual constant, and the fifteen Gaussian
coefficients on the endpoint and guarded residuals. -/
def guardedOrdinateCoefficients (z : Fin 15 → ℝ) : Fin 17 → ℝ :=
  Fin.cases 0 (Fin.cases 1 z)

/-- The coefficient pairing recovers the physical ordinate increment. -/
theorem guardedOrdinate_coefficients_eq (z : Fin 15 → ℝ) (r : Fin 17 → ℝ) :
    (∑ i, guardedOrdinateCoefficients z i * r i) =
      r 1 + ∑ j, z j * r j.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  change (0 : ℝ) * r 0 + (1 * r 1 + ∑ j, z j * r j.succ.succ) = _
  simp only [zero_mul, one_mul, zero_add]

private theorem quartic_readout_expand (a r : Fin 17 → ℝ) :
    r 0 ^ 2 * (∑ i, a i * r i) ^ 2 =
      ∑ ij : Fin 17 × Fin 17, (a ij.1 * a ij.2) * (r 0 ^ 2 * r ij.1 * r ij.2) := by
  rw [pow_two (∑ i, a i * r i), Fintype.sum_mul_sum, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => by ring))

private def guardedFeatures (r : Fin 17 → ℝ) :
    Option (Fin 17 × Fin 17) → ℝ
  | none => (∑ i, r i ^ 2) ^ 3
  | some ij => r 0 ^ 2 * r ij.1 * r ij.2

/-- Compress the actual quartic mixed-readout rows of a seventeen
parameter rule. The same positive weights preserve its sixth radial
moment bound and the physical mixed fourth moment for every choice
of the fifteen Gaussian labels. -/
theorem guarded_sparse_physical_quartic
    {I : Type} [Fintype I] (r : I → Fin 17 → ℝ) (prob : I → ℝ) (budget : ℝ)
    (hProb : ∀ i, 0 ≤ prob i) (hMass : ∑ i, prob i = 1)
    (hBudget : (∑ i, prob i * (∑ k, r i k ^ 2) ^ 3) ≤ budget) :
    ∃ (J : Type) (_ : Fintype J) (atom : J → I) (weight : J → ℝ),
      Fintype.card J ≤ Fintype.card (Option (Fin 17 × Fin 17)) + 1 ∧
        (∀ j, 0 < weight j) ∧ (∑ j, weight j) = 1 ∧
        (∑ j, weight j * (∑ k, r (atom j) k ^ 2) ^ 3) ≤ budget ∧
        ∀ z : Fin 15 → ℝ,
          (∑ j, weight j * ((r (atom j) 0) ^ 2 *
            (r (atom j) 1 + ∑ k, z k * r (atom j) k.succ.succ) ^ 2)) =
          ∑ i, prob i * ((r i 0) ^ 2 * (r i 1 + ∑ k, z k * r i k.succ.succ) ^ 2) := by
  obtain ⟨J, hJ, atom, weight, hCard, hPos, hSum, hMatch⟩ :=
    sparse_guarded_feature_rule (fun i => guardedFeatures (r i)) prob hProb hMass
  have hSixth :
      (∑ j, weight j * (∑ k, r (atom j) k ^ 2) ^ 3) =
        ∑ i, prob i * (∑ k, r i k ^ 2) ^ 3 := by
    simpa only [guardedFeatures] using hMatch none
  refine ⟨J, hJ, atom, weight, hCard, hPos, hSum, hSixth.trans_le hBudget, ?_⟩
  intro z
  simp_rw [← guardedOrdinate_coefficients_eq z, quartic_readout_expand]
  exact guarded_feature_test_eq prob weight
    (fun i ij => guardedFeatures (r i) (some ij))
    (fun j ij => guardedFeatures (r (atom j)) (some ij))
    (fun ij => guardedOrdinateCoefficients z ij.1 * guardedOrdinateCoefficients z ij.2)
    (fun ij => hMatch (some ij))

end QuantumAlgorithmResearchTests.NsdeWienerGuardedFourthMomentCubatureRegression

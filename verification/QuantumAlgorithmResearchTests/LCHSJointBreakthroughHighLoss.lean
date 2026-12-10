module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalHighLoss
public import Qatlib.Concepts.BlockEncoding.Postselection

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.CommutLCHS26.MainResults.PerturbationDyson
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalHighLoss
open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The same actual exponential sends a supported high-loss component and
a small surviving component to a vector with the displayed comparison
error and survival guarantee. The low-component error carries its input
amplitude. -/
theorem actual_two_component_survival {I : Type} [Fintype I] [DecidableEq I]
    (A B P : Matrix I I ℂ) (n : ℕ) (T «λ» x q : ℝ) (hx : 0 ≤ x)
    (hterm : ∀ j < n, ‖(term Aᵀ Bᵀ j T)ᵀ * P‖ ≤
      Real.exp (-«λ» * T) * (x ^ j / (j.factorial : ℝ)))
    (hrem : ‖(remainder Aᵀ Bᵀ n T)ᵀ * P‖ ≤ q ^ n)
    (h v ψ : QState I) (r σ ν a : ℝ) (hr : |r| ≤ 1) (hσ : 0 ≤ σ)
    (hψ : ψ = (r : ℂ) • h + (σ : ℂ) • v)
    (hproj : P *ᵥ h = h) (hunit : ‖stateVector h‖ = 1)
    (hlow : ν ≤ ‖stateVector (NormedSpace.exp (T • A) *ᵥ v)‖)
    (hdelta : ‖stateVector ((NormedSpace.exp (T • (A + B)) -
      NormedSpace.exp (T • A)) *ᵥ v)‖ ≤ a) :
    let K : Matrix I I ℂ := NormedSpace.exp (T • (A + B))
    let D : Matrix I I ℂ := NormedSpace.exp (T • A)
    let e := Real.exp (-«λ» * T + x) + q ^ n
    ‖stateVector (K *ᵥ ψ) - (σ : ℂ) • stateVector (D *ᵥ v)‖ ≤ e + σ * a ∧
    σ * (ν - a) - e ≤ ‖stateVector (K *ᵥ ψ)‖ := by
  dsimp only
  let K : Matrix I I ℂ := NormedSpace.exp (T • (A + B))
  let D : Matrix I I ℂ := NormedSpace.exp (T • A)
  let e := Real.exp (-«λ» * T + x) + q ^ n
  change ‖stateVector (K *ᵥ ψ) - (σ : ℂ) • stateVector (D *ᵥ v)‖ ≤ e + σ * a ∧
    σ * (ν - a) - e ≤ ‖stateVector (K *ᵥ ψ)‖
  have hhigh : ‖stateVector (K *ᵥ h)‖ ≤ e := by
    have hbound := stateVector_mulVec_norm_le (K * P) h
    rw [← Matrix.mulVec_mulVec, hproj, hunit, mul_one] at hbound
    exact hbound.trans (projected_exponential_le_of_rightDyson A B P n T «λ» x q hx hterm hrem)
  have hdiff : stateVector (K *ᵥ ψ) - (σ : ℂ) • stateVector (D *ᵥ v) =
      (r : ℂ) • stateVector (K *ᵥ h) + (σ : ℂ) • stateVector ((K - D) *ᵥ v) := by
    rw [hψ]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, stateVector,
      WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_sub, smul_sub]
    abel
  have hσnorm : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ]
  have hrbound : ‖(r : ℂ) • stateVector (K *ᵥ h)‖ ≤ e := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hs : |r| * ‖stateVector (K *ᵥ h)‖ ≤ ‖stateVector (K *ᵥ h)‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (norm_nonneg (stateVector (K *ᵥ h)))
    exact hs.trans hhigh
  have hsmall : ‖(σ : ℂ) • stateVector ((K - D) *ᵥ v)‖ ≤ σ * a := by
    rw [norm_smul, hσnorm]
    exact mul_le_mul_of_nonneg_left hdelta hσ
  have herr : ‖stateVector (K *ᵥ ψ) - (σ : ℂ) • stateVector (D *ᵥ v)‖ ≤ e + σ * a := by
    rw [hdiff]
    exact (norm_add_le _ _).trans (add_le_add hrbound hsmall)
  refine ⟨herr, ?_⟩
  have hrev := norm_sub_norm_le ((σ : ℂ) • stateVector (D *ᵥ v)) (stateVector (K *ᵥ ψ))
  rw [norm_sub_rev, norm_smul, hσnorm] at hrev
  have hbound := hrev.trans herr
  have hlow' := mul_le_mul_of_nonneg_left hlow hσ
  linarith [mul_sub σ ν a]

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

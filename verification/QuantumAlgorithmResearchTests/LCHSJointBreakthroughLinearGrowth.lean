module

public import QuantumAlgorithmResearch.Concepts.GraphDecomposition.FiniteShellSums
public import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The square root of the dimension of an (n)-qubit local register. -/
private theorem sqrt_qubit_card (n : ℕ) :
    Real.sqrt (Fintype.card (Fin (2 ^ n)) : ℝ) = (Real.sqrt 2) ^ n := by
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ (2 : ℝ), Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n),
        ih, pow_succ (Real.sqrt 2)]

/-- Local matrix shells on varying qubit registers can all be tensored with
identity and relabeled into the ambient matrix space. Normalized Frobenius
decay survives in the summed operator norm when its rate beats the square
root of the local dimension growth. -/
theorem actual_linear_growth_shell_sum
    {I : Type} [Fintype I] [DecidableEq I]
    (J : ℕ → Type) [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Nonempty (J j)]
    (s : Finset ℕ) (k : ℕ → ℕ) (k₀ b : ℕ) (hk : ∀ j ∈ s, k j ≤ k₀ + b * j)
    (B : ∀ j, Matrix (Fin (2 ^ k j)) (Fin (2 ^ k j)) ℂ)
    (e : ∀ j, (Fin (2 ^ k j) × J j) ≃ I)
    (A q : ℝ) (hA : 0 ≤ A) (hq : 0 ≤ q) (hdecay : (Real.sqrt 2) ^ b * q < 1)
    (hB : ∀ j ∈ s, spectralFrobenius (B j) /
      Real.sqrt (Fintype.card (Fin (2 ^ k j)) : ℝ) ≤ A * q ^ j) :
    ‖∑ j ∈ s, relabelGate (e j) (TensorGate (B j) (1 : Matrix (J j) (J j) ℂ))‖ ≤
      (A * (Real.sqrt 2) ^ k₀) * (1 - (Real.sqrt 2) ^ b * q)⁻¹ := by
  have hr : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hr₁ : 1 ≤ Real.sqrt (2 : ℝ) := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2))
  apply geometric_shell_norm_sum_le s
    (fun j => relabelGate (e j) (TensorGate (B j) (1 : Matrix (J j) (J j) ℂ)))
    (A * (Real.sqrt 2) ^ k₀) ((Real.sqrt 2) ^ b * q)
    (mul_nonneg hA (pow_nonneg hr.le _)) (mul_nonneg (pow_nonneg hr.le _) hq) hdecay
  intro j hj
  have hnormalized := hB j hj
  rw [sqrt_qubit_card] at hnormalized
  have hlocal : spectralFrobenius (B j) ≤ A * q ^ j * (Real.sqrt 2) ^ k j :=
    (div_le_iff₀ (pow_pos hr _)).mp hnormalized
  have hdim : (Real.sqrt 2) ^ k j ≤ (Real.sqrt 2) ^ k₀ * ((Real.sqrt 2) ^ b) ^ j := by
    calc
      _ ≤ (Real.sqrt 2) ^ (k₀ + b * j) := pow_le_pow_right₀ hr₁ (hk j hj)
      _ = _ := by rw [pow_add, pow_mul]
  rw [l2_norm_relabelGate, l2_norm_tensorGate, l2_norm_one_eq, mul_one]
  calc
    _ ≤ spectralFrobenius (B j) := spectral_operator_norm_le_frobenius _
    _ ≤ A * q ^ j * (Real.sqrt 2) ^ k j := hlocal
    _ ≤ A * q ^ j * ((Real.sqrt 2) ^ k₀ * ((Real.sqrt 2) ^ b) ^ j) :=
      mul_le_mul_of_nonneg_left hdim (mul_nonneg hA (pow_nonneg hq _))
    _ = _ := by rw [mul_pow]; ring

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

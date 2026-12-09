import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitWindow
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Frequency
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! # Amplification success under the actual bounded fair-bit sampler

The executable rational ceiling/logarithm chooses a power-of-two window.
The fair-bit program realizes its half-zero, half-uniform law, so the
amplification guarantee applies to the actual sampled circuit.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical BigOperators

private theorem sampled_mixture (M : ℕ) (hM : 0 < M) (f : Fin M → ℝ) :
    (∑ j : Fin M, staticLchsIterationWeight M j * f j) =
      (∑ j : Fin M, f j) / (2 * (M : ℝ)) + f ⟨0, hM⟩ / 2 := by
  simp only [staticLchsIterationWeight, add_mul, Finset.sum_add_distrib]
  have hd : (∑ j : Fin M, (if j.val = 0 then (1 / 2 : ℝ) else 0) * f j) =
      f ⟨0, hM⟩ / 2 := by
    have he (j : Fin M) : j.val = 0 ↔ j = ⟨0, hM⟩ := by
      constructor
      · intro hj; exact Fin.ext hj
      · intro hj; simp [hj]
    simp only [he, ite_mul, zero_mul]
    simp [div_eq_mul_inv, mul_comm]
  rw [hd, ← Finset.mul_sum]
  ring

/-- G29: the computed dyadic window and actual paid fair bits give constant success. -/
theorem rational_sampled_amplification_success
    (J : Type) [Fintype J] [DecidableEq J] (A : Matrix J J ℂ)
    (x₀ : J) (S : Finset J) (R : ℚ)
    (hA : A ∈ Matrix.unitaryGroup J ℂ) (hR : 1 ≤ R)
    (hp : 1 / (16 * (R : ℝ) ^ 4) ≤ Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState A x₀) S) :
    let s := rationalAmplificationBits R
    let M := 2 ^ s
    0 < M ∧ (M : ℝ) ≤ 8 * (R : ℝ) ^ 2 + 2 ∧
    (1 / 8 : ℝ) ≤ ∑ bits : Reg (s + 1),
      (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
        Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S)
          (preparedAACircuit A x₀ (rationalWindowRound s bits).val) (Qatlib.Foundations.PureStateMath.Ket x₀)) S := by
  let s := rationalAmplificationBits R
  let M : ℕ := 2 ^ s
  let X := Nat.ceil (4 * R ^ 2)
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hRreal : 0 < (R : ℝ) := by exact_mod_cast hRpos
  have hceil : 4 * R ^ 2 ≤ (X : ℚ) := Nat.le_ceil _
  have hX : 1 < X := by
    have hh : (1 : ℚ) < (X : ℚ) := by nlinarith [sq_nonneg (R - 1)]
    exact_mod_cast hh
  have hs : 0 < s := Nat.clog_pos (by norm_num) hX
  have hpred : 2 ^ s.pred < X := Nat.pow_pred_clog_lt_self (by norm_num) hX
  have hMstep : M = 2 ^ s.pred * 2 := by
    calc
      M = 2 ^ (s.pred + 1) := by dsimp [M]; congr 1; omega
      _ = 2 ^ s.pred * 2 := by rw [pow_succ]
  have hMX : M < 2 * X := by
    rw [hMstep]
    nlinarith
  have hceilUpper : (X : ℚ) < 4 * R ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMq : (M : ℚ) ≤ 8 * R ^ 2 + 2 := by
    have hh : (M : ℚ) < 2 * (X : ℚ) := by exact_mod_cast hMX
    linarith
  have hMbound : (M : ℝ) ≤ 8 * (R : ℝ) ^ 2 + 2 := by exact_mod_cast hMq
  have hM : 0 < M := by dsimp [M]; positivity
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hwindowQ : 4 * R ^ 2 ≤ (M : ℚ) := by
    have hh := rational_precision_bits_bound (4 * R ^ 2)
    simpa only [M, s, rationalAmplificationBits, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hwindow : 4 * (R : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hwindowQ
  let a := Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState A x₀) S
  let f := fun j : Fin M =>
    Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (preparedAACircuit A x₀ j.val) (Qatlib.Foundations.PureStateMath.Ket x₀)) S
  have ha0 : 0 ≤ a := measureProb_nonneg _ _
  have hroot : 1 / (4 * (R : ℝ) ^ 2) ≤ Real.sqrt a := by
    have he : (1 / (4 * (R : ℝ) ^ 2)) ^ 2 = 1 / (16 * (R : ℝ) ^ 4) := by
      field_simp <;> ring
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg a)).mp
    rw [he, Real.sq_sqrt ha0]
    exact hp
  have hf0 : 0 ≤ ∑ j, f j := Finset.sum_nonneg (fun j _ => measureProb_nonneg _ _)
  have hfzero : f ⟨0, hM⟩ = a := by
    simp [f, a, preparedAACircuit, RepeatCircuit, preparedAAState]
  refine ⟨by simpa only [M, s, Nat.cast_pow, Nat.cast_ofNat] using hMR,
    by simpa only [M, s, Nat.cast_pow, Nat.cast_ofNat] using hMbound, ?_⟩
  change (1 / 8 : ℝ) ≤ ∑ bits : Reg (s + 1),
    (fairBitsCosted (s + 1) (bits, s + 1)).toReal * f (rationalWindowRound s bits)
  rw [(rational_window_actual_joint_law_and_expectation s).2 f,
    sampled_mixture M hM f, hfzero]
  by_cases ha : 1 / 2 ≤ a
  · have hnonneg : 0 ≤ (∑ j, f j) / (2 * (M : ℝ)) := div_nonneg hf0 (by positivity)
    linarith
  · have ha1 : a < 1 / 2 := lt_of_not_ge ha
    have hratio : 0 < 1 / (4 * (R : ℝ) ^ 2) := by positivity
    have haPos : 0 < a := Real.sqrt_pos.mp (lt_of_lt_of_le hratio hroot)
    let θ := Real.arcsin (Real.sqrt a)
    have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr haPos)
    have hroot1 : Real.sqrt a < 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0 (show a < 1 by linarith)
    have hθ1 : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hroot1
    have hsin : Real.sin θ = Real.sqrt a :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hroot1.le
    have hprob : a = (Real.sin θ) ^ 2 := by rw [hsin, Real.sq_sqrt ha0]
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
    have hcosHalf : 1 / 2 ≤ Real.cos θ := by
      have ht := Real.sin_sq_add_cos_sq θ
      rw [← hprob] at ht
      nlinarith
    have hsin2 : Real.sqrt a ≤ Real.sin (2 * θ) := by
      rw [Real.sin_two_mul, hsin]
      nlinarith [Real.sqrt_nonneg a]
    have hprod : (1 : ℝ) = (4 * (R : ℝ) ^ 2) * (1 / (4 * (R : ℝ) ^ 2)) := by
      field_simp
    have hmature : 1 ≤ (M : ℝ) * Real.sin (2 * θ) := by
      rw [hprod]
      exact mul_le_mul hwindow (hroot.trans hsin2) (by positivity) hMR.le
    have hu := prepared_aa_uniform_success_lower A x₀ S θ M hA hM hθ0 hθ1 hprob hmature
    change (1 / 4 : ℝ) ≤ (∑ j, f j) / (M : ℝ) at hu
    have he : (∑ j, f j) / (2 * (M : ℝ)) = ((∑ j, f j) / (M : ℝ)) / 2 := by ring
    rw [he]
    linarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling

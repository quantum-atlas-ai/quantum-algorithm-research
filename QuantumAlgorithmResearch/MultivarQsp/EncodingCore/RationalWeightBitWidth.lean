/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw.RationalWeightPreparation
import Mathlib.Data.Nat.Size
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

namespace QuantumAlgorithmResearch.MultivarQsp.EncodingCore
set_option autoImplicit false

/-- The rational square-root bracket has consecutive dyadic endpoints with denominator two to
the precision and a bounded numerator. -/
theorem rational_sqrt_bracket_actual_dyadic (q : ℚ) (k : ℕ) :
    ∃ m : ℕ, m < 2 ^ k ∧
      (rationalSqrtBracket q k).1 = (m : ℚ) / (2 : ℚ) ^ k ∧
      (rationalSqrtBracket q k).2.1 = ((m + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k := by
  induction k with
  | zero => exact ⟨0, by norm_num, by simp [rationalSqrtBracket], by simp [rationalSqrtBracket]⟩
  | succ k ih =>
    obtain ⟨m, hm, hl, hu⟩ := ih
    have htwo : (2 : ℚ) ^ k ≠ 0 := by positivity
    dsimp only [rationalSqrtBracket]
    split_ifs
    · refine ⟨2 * m + 1, ?_, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · rw [hl, hu, pow_succ]
        push_cast
        field_simp
        ring
      · rw [hu, pow_succ]
        push_cast
        field_simp
        ring
    · refine ⟨2 * m, ?_, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · rw [hl, pow_succ]
        push_cast
        field_simp
      · rw [hl, hu, pow_succ]
        push_cast
        field_simp
        ring

/-- The rational payoff uses bounded dyadic bracket data and admits common-denominator
numerators with the stated magnitude and bit-width bounds. -/
theorem rational_payoff_actual_dyadic_data (q : ℚ) (k : ℕ) :
    ∃ m n : ℕ,
      m < 2 ^ k ∧ n < 2 ^ k ∧
      (rationalSqrtBracket q k).1 = (m : ℚ) / (2 : ℚ) ^ k ∧
      (rationalSqrtBracket q k).2.1 = ((m + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k ∧
      (rationalSqrtBracket (1 - q) k).1 = (n : ℚ) / (2 : ℚ) ^ k ∧
      (rationalSqrtBracket (1 - q) k).2.1 = ((n + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k ∧
      let D : ℕ := (2 ^ k + n) ^ 2 + m ^ 2
      let C : ℕ := (2 ^ k + n) ^ 2 - m ^ 2
      let S : ℕ := 2 * m * (2 ^ k + n)
      0 < D ∧ D ≤ 5 * 4 ^ k ∧ C ≤ D ∧ S ≤ D ∧
      rationalPayoffCS q k = ((C : ℚ) / D, (S : ℚ) / D) ∧
      Nat.size m ≤ k ∧ Nat.size n ≤ k ∧
      Nat.size D ≤ 2 * k + 3 ∧ Nat.size C ≤ 2 * k + 3 ∧ Nat.size S ≤ 2 * k + 3 := by
  obtain ⟨m, hm, hl, hu⟩ := rational_sqrt_bracket_actual_dyadic q k
  obtain ⟨n, hn, hl', hu'⟩ := rational_sqrt_bracket_actual_dyadic (1 - q) k
  refine ⟨m, n, hm, hn, hl, hu, hl', hu', ?_⟩
  let B : ℕ := 2 ^ k
  let r : ℕ := B + n
  let D : ℕ := r ^ 2 + m ^ 2
  let C : ℕ := r ^ 2 - m ^ 2
  let S : ℕ := 2 * m * r
  change 0 < D ∧ D ≤ 5 * 4 ^ k ∧ C ≤ D ∧ S ≤ D ∧
    rationalPayoffCS q k = ((C : ℚ) / D, (S : ℚ) / D) ∧
    Nat.size m ≤ k ∧ Nat.size n ≤ k ∧
    Nat.size D ≤ 2 * k + 3 ∧ Nat.size C ≤ 2 * k + 3 ∧ Nat.size S ≤ 2 * k + 3
  have hB : 0 < B := by dsimp [B]; positivity
  have hr : 0 < r := by dsimp [r]; omega
  have hmB : m ≤ B := hm.le
  have hnB : n ≤ B := hn.le
  have hrB : r ≤ 2 * B := by dsimp [r]; omega
  have hmsq : m ^ 2 ≤ B ^ 2 := by gcongr
  have hrsq : r ^ 2 ≤ (2 * B) ^ 2 := by gcongr
  have hmr : m ^ 2 ≤ r ^ 2 := by
    gcongr
    dsimp [r]
    omega
  have hpow : B ^ 2 = 4 ^ k := by
    dsimp [B]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have hD : 0 < D := by dsimp [D]; positivity
  have hDupper : D ≤ 5 * 4 ^ k := by
    calc
      D = r ^ 2 + m ^ 2 := rfl
      _ ≤ (2 * B) ^ 2 + B ^ 2 := add_le_add hrsq hmsq
      _ = 5 * B ^ 2 := by ring
      _ = 5 * 4 ^ k := by rw [hpow]
  have hC : C ≤ D := by
    exact (Nat.sub_le (r ^ 2) (m ^ 2)).trans (Nat.le_add_right _ _)
  have hS : S ≤ D := by
    simpa only [S, D, add_comm] using two_mul_le_add_sq m r
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrposq : 0 < (r : ℚ) := by exact_mod_cast hr
  have hden : (r : ℚ) ^ 2 + (m : ℚ) ^ 2 ≠ 0 := by positivity
  have ht : rationalPayoffParameter q k = (m : ℚ) / r := by
    rw [rationalPayoffParameter, hl, hl']
    dsimp [r, B]
    push_cast
    field_simp
  have hCcast : (C : ℚ) = (r : ℚ) ^ 2 - (m : ℚ) ^ 2 := by
    dsimp [C]
    rw [Nat.cast_sub hmr]
    push_cast
    rfl
  have hrepr : rationalPayoffCS q k = ((C : ℚ) / D, (S : ℚ) / D) := by
    apply Prod.ext
    · change (1 - rationalPayoffParameter q k ^ 2) /
        (1 + rationalPayoffParameter q k ^ 2) = (C : ℚ) / D
      rw [ht, hCcast]
      dsimp [D]
      push_cast
      field_simp
    · change 2 * rationalPayoffParameter q k /
        (1 + rationalPayoffParameter q k ^ 2) = (S : ℚ) / D
      rw [ht]
      dsimp [S, D]
      push_cast
      field_simp
  have hpowerbound : 5 * 4 ^ k < 2 ^ (2 * k + 3) := by
    rw [pow_add, pow_mul]
    norm_num
    have hp : 0 < 4 ^ k := by positivity
    omega
  have hbits : Nat.size D ≤ 2 * k + 3 :=
    Nat.size_le.mpr (hDupper.trans_lt hpowerbound)
  exact ⟨hD, hDupper, hC, hS, hrepr, Nat.size_le.mpr hm, Nat.size_le.mpr hn,
    hbits, (Nat.size_le_size hC).trans hbits, (Nat.size_le_size hS).trans hbits⟩

/-- Every pair in `rationalWeightData` admits a positive common denominator and numerators
satisfying the stated magnitude and bit-width bounds. -/
theorem rational_weight_data_actual_bit_width {n : ℕ} (w : Option (Fin n) → ℚ)
    (k : ℕ) (cs : ℚ × ℚ) (hcs : cs ∈ rationalWeightData w k) :
    ∃ C S D : ℕ, 0 < D ∧ D ≤ 5 * 4 ^ k ∧ C ≤ D ∧ S ≤ D ∧
      cs = ((C : ℚ) / D, (S : ℚ) / D) ∧
      Nat.size D ≤ 2 * k + 3 ∧ Nat.size C ≤ 2 * k + 3 ∧ Nat.size S ≤ 2 * k + 3 := by
  simp only [rationalWeightData, List.mem_ofFn] at hcs
  obtain ⟨j, rfl⟩ := hcs
  obtain ⟨m, p, _, _, _, _, _, _, h⟩ :=
    rational_payoff_actual_dyadic_data (rationalWeightRatio w j) k
  dsimp only at h
  exact ⟨(2 ^ k + p) ^ 2 - m ^ 2, 2 * m * (2 ^ k + p), (2 ^ k + p) ^ 2 + m ^ 2,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.MultivarQsp.EncodingCore

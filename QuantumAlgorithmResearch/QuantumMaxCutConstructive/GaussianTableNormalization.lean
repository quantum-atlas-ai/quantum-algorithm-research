import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGaussianDensity
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
/-!
# Normalizing the actual rational Gaussian table

The CDF input mass is the normalized value of the very same rational table
used by the decoder. A finite half-L1 estimate controls normalization using
the true mass only; the approximate mass need merely be positive.
-/

set_option autoImplicit false

open scoped BigOperators

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableNormalization

open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling RationalGaussianDensity

theorem inputMass_ofWeights {N : ℕ} (w : Fin N → ℚ)
    (hw : ∀ j, 0 ≤ w j) (htotal : 0 < ∑ j, w j) (j : Fin N) :
    Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights w hw htotal) j = w j / ∑ i, w i := by
  have hs : Finset.univ.filter (fun i : Fin N => i.val < j.val + 1) =
      insert j (Finset.univ.filter (fun i : Fin N => i.val < j.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases he : i.val = j.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | h) <;> omega
  have hj : j ∉ Finset.univ.filter (fun i : Fin N => i.val < j.val) := by simp
  simp only [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights,
    Nat.min_eq_left (Nat.le_of_lt j.isLt),
    Nat.min_eq_left (Nat.succ_le_of_lt j.isLt)]
  rw [hs, Finset.sum_insert hj]
  ring

theorem tableCDF_inputMass (T : ℚ) (N K : ℕ) (hN : 0 < N) (j : Fin N) :
    Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (tableCDF T N K hN) j = tableWeight T N K j / ∑ i, tableWeight T N K i :=
  inputMass_ofWeights _ _ _ j

theorem tableCDF_inputMass_cast (T : ℚ) (N K : ℕ) (hN : 0 < N) (j : Fin N) :
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (tableCDF T N K hN) j : ℝ) =
      (tableWeight T N K j : ℝ) / ∑ i : Fin N, (tableWeight T N K i : ℝ) := by
  rw [tableCDF_inputMass]
  push_cast
  rfl

/-- Normalization costs at most twice the unnormalized L1 error divided by
the true total mass. In half-L1 convention the factor two cancels. -/
theorem normalized_halfL1_le {J : Type*} [Fintype J]
    (a b : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hA : 0 < ∑ j, a j) (hB : 0 < ∑ j, b j) :
    (1 / 2 : ℝ) * ∑ j, |a j / (∑ i, a i) - b j / (∑ i, b i)| ≤
      (∑ j, |a j - b j|) / (∑ j, a j) := by
  let A := ∑ j, a j
  let B := ∑ j, b j
  let E := ∑ j, |a j - b j|
  have hAB : |B - A| ≤ E := by
    dsimp [A, B, E]
    rw [← Finset.sum_sub_distrib]
    simpa only [abs_sub_comm] using
      (Finset.abs_sum_le_sum_abs (fun j => b j - a j) Finset.univ)
  have hpoint (j : J) :
      |a j / A - b j / B| ≤ |a j - b j| / A + (b j / B) * (|B - A| / A) := by
    have heq : a j / A - b j / B =
        (a j - b j) / A + (b j / B) * ((B - A) / A) := by
      have hA0 : A ≠ 0 := hA.ne'
      have hB0 : B ≠ 0 := hB.ne'
      field_simp [hA0, hB0]
      ring
    rw [heq]
    calc
      _ ≤ |(a j - b j) / A| + |(b j / B) * ((B - A) / A)| := abs_add_le _ _
      _ = _ := by
        rw [abs_div, abs_of_pos hA, abs_mul,
          abs_of_nonneg (div_nonneg (hb j) hB.le), abs_div, abs_of_pos hA]
  have hsum : (∑ j, |a j / A - b j / B|) ≤ E / A + |B - A| / A := by
    calc
      _ ≤ ∑ j, (|a j - b j| / A + (b j / B) * (|B - A| / A)) :=
        Finset.sum_le_sum (fun j _ => hpoint j)
      _ = E / A + |B - A| / A := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
          ← Finset.sum_div]
        change E / A + (B / B) * (|B - A| / A) = _
        rw [div_self hB.ne', one_mul]
  have hd := div_le_div_of_nonneg_right hAB hA.le
  change (1 / 2 : ℝ) * ∑ j, |a j / A - b j / B| ≤ E / A
  linarith

theorem halfL1_triangle {J : Type*} [Fintype J] (a b c : J → ℝ) :
    (1 / 2 : ℝ) * ∑ j, |a j - c j| ≤
      (1 / 2 : ℝ) * ∑ j, |a j - b j| +
        (1 / 2 : ℝ) * ∑ j, |b j - c j| := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => abs_sub_le (a j) (b j) (c j))
  rw [Finset.sum_add_distrib] at h
  linarith

theorem dyadic_halfL1_bound {N : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) :
    (1 / 2 : ℝ) * ∑ j : Fin N,
      |(Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass C j : ℝ) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)| ≤ (N : ℝ) / (2 : ℝ) ^ b := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.categorical_total_variation_bound C b)
  push_cast at h
  simpa only [abs_sub_comm, div_eq_mul_inv, one_mul, mul_comm] using h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableNormalization

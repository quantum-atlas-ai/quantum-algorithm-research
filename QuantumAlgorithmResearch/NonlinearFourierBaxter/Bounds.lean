import QuantumAlgorithmResearch.NonlinearFourierBaxter.Coefficients
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped BigOperators
open Finset

namespace L19

noncomputable section

def oddTerm (M : ℝ) (k : ℕ) : ℝ := M ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

theorem hasSum_oddTerm {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    HasSum (oddTerm M) (Real.artanh M) := by
  have hp : 0 < 1 - M := by linarith
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one (x := M)
    (by simpa [abs_of_nonneg hM0])).mul_left (1 / 2)
  rw [Real.artanh_eq_half_log (by constructor <;> linarith),
    Real.log_div (by positivity : 1 + M ≠ 0) hp.ne']
  convert h using 1
  funext k
  simp only [oddTerm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

def inverseWord (r : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' k, (-1 : ℂ) ^ k * degreeCoeff r k n

private theorem degreeCoeff_total_le (w : Weight) (r : ℤ → ℂ)
    (hr : Summable (inputMass w r)) (M : ℝ) (hM : (∑' n, inputMass w r n) ≤ M) (k : ℕ) :
    (∑' n, ‖degreeCoeff r k n‖ * w.value n) ≤ oddTerm M k := by
  have h := (degreeCoeff_total w r hr k).2
  simp only [outputMass, restrict_of_true trivial] at h
  exact h.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (tsum_nonneg (inputMass_nonneg w r)) hM _) (by positivity))

theorem inverseWord_mass_bound (w : Weight) (r : ℤ → ℂ) (hr : Summable (inputMass w r))
    (M : ℝ) (hM : (∑' n, inputMass w r n) ≤ M) (hM1 : M < 1) (P : ℤ → Prop) :
    Summable (outputMass w (inverseWord r) P) ∧
      (∑' n, outputMass w (inverseWord r) P n) ≤
        ∑' k, ∑' n, outputMass w (degreeCoeff r k) P n := by
  have hM0 := (tsum_nonneg (inputMass_nonneg w r)).trans hM
  let f : ℕ × ℤ → ℝ := fun a => ‖degreeCoeff r a.1 a.2‖ * w.value a.2
  have hf0 (a : ℕ × ℤ) : 0 ≤ f a := mul_nonneg (norm_nonneg _) (w.nonneg _)
  have hfrow (k : ℕ) : Summable fun n => f (k,n) := by
    exact (degreeCoeff_total w r hr k).1.congr fun n => by
      simp only [f, outputMass, restrict_of_true trivial]
  have hf : Summable f :=
    (summable_prod_of_nonneg hf0).2 ⟨hfrow, (hasSum_oddTerm hM0 hM1).summable.of_nonneg_of_le
      (fun k => tsum_nonneg fun n => hf0 (k,n)) (degreeCoeff_total_le w r hr M hM)⟩
  have hc (n : ℤ) : Summable fun k => ‖(-1 : ℂ) ^ k * degreeCoeff r k n‖ := by
    have hs := ((Equiv.prodComm ℤ ℕ).summable_iff.mpr hf).prod_factor n
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (w.one_le _)
  let g : ℕ × ℤ → ℝ := fun a => restrict (P a.2) (f a)
  have hg0 (a : ℕ × ℤ) : 0 ≤ g a := restrict_nonneg (hf0 a)
  have hg : Summable g := summable_restrict hf hf0 (fun a => P a.2)
  let e := Equiv.prodComm ℤ ℕ
  have he := e.summable_iff.mpr hg
  have hp (n : ℤ) : outputMass w (inverseWord r) P n ≤ ∑' k, g (k, n) := by
    by_cases hn : P n
    · simp only [outputMass, restrict_of_true hn, g, f, inverseWord]
      calc
        _ ≤ (∑' k, ‖(-1 : ℂ) ^ k * degreeCoeff r k n‖) * w.value n :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hc n)) (w.nonneg _)
        _ = _ := by simp [norm_pow, tsum_mul_right]
    · simp [outputMass, hn, g]
  have hb (n : ℤ) : 0 ≤ outputMass w (inverseWord r) P n :=
    restrict_nonneg (mul_nonneg (norm_nonneg _) (w.nonneg _))
  have hs := he.prod.of_nonneg_of_le hb hp
  refine ⟨hs, (hs.tsum_le_tsum hp he.prod).trans_eq ?_⟩
  change (∑' n : ℤ, ∑' k : ℕ, (g ∘ e) (n, k)) = ∑' k : ℕ, ∑' n : ℤ, g (k, n)
  rw [← he.tsum_prod, show (∑' a, (g ∘ e) a) = ∑' a, g a from e.tsum_eq g, hg.tsum_prod]

theorem inverseWord_artanh (w : Weight) (r : ℤ → ℂ) (hr : Summable (inputMass w r))
    (M : ℝ) (hM : (∑' n, inputMass w r n) ≤ M) (hM1 : M < 1) :
    (∑' n, ‖inverseWord r n‖ * w.value n) ≤ Real.artanh M := by
  have hM0 := (tsum_nonneg (inputMass_nonneg w r)).trans hM
  have hs := hasSum_oddTerm hM0 hM1
  have hcoef (k : ℕ) : (∑' n, outputMass w (degreeCoeff r k) (fun _ => True) n) ≤ oddTerm M k := by
    simpa only [outputMass, restrict_of_true trivial] using degreeCoeff_total_le w r hr M hM k
  have hg (k : ℕ) : 0 ≤ ∑' n, outputMass w (degreeCoeff r k) (fun _ => True) n :=
    tsum_nonneg fun _ => restrict_nonneg (mul_nonneg (norm_nonneg _) (w.nonneg _))
  have hle := (hs.summable.of_nonneg_of_le hg hcoef).tsum_le_tsum hcoef hs.summable
  rw [hs.tsum_eq] at hle
  simpa only [outputMass, restrict_of_true trivial] using
    (inverseWord_mass_bound w r hr M hM hM1 (fun _ => True)).2.trans hle

theorem oddTerm_remainder {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) (K : ℕ) :
    (∑' h, oddTerm M (h + (K + 1))) ≤
      M ^ (2 * K + 3) / (((2 * K + 3 : ℕ) : ℝ) * (1 - M ^ 2)) := by
  have hq : M ^ 2 < 1 := by nlinarith
  let c : ℝ := M ^ (2 * K + 3) / ((2 * K + 3 : ℕ) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hs := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ M ^ 2) hq).mul_left c
  have hb (h : ℕ) : oddTerm M (h + (K + 1)) ≤ c * (M ^ 2) ^ h := by
    have hexp : 2 * (h + (K + 1)) + 1 = 2 * K + 3 + 2 * h := by omega
    rw [oddTerm, hexp, pow_add, pow_mul M 2 h]
    have hden : ((2 * K + 3 : ℕ) : ℝ) ≤ ((2 * K + 3 + 2 * h : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * K + 3 ≤ 2 * K + 3 + 2 * h by omega)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hf := hs.summable.of_nonneg_of_le (fun h => by unfold oddTerm; positivity) hb
  have hle := hf.tsum_le_tsum hb hs.summable
  rw [hs.tsum_eq] at hle
  simpa [c, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hle

/-- Budget for the admissible-word inverse, with strict output and input cutoffs. -/
theorem inverseWord_tail_budget (w : Weight) (r : ℤ → ℂ)
    (hr : Summable (inputMass w r)) (M : ℝ)
    (hM : (∑' n, inputMass w r n) ≤ M) (hM1 : M < 1) (K : ℕ) (N : ℝ) :
    (∑' n, outputMass w (inverseWord r) (fun n => N < ((|n| : ℤ) : ℝ)) n) ≤
      (∑ k ∈ range (K + 1), M ^ (2 * k) * inputTail w r (N / ((2 * k + 1 : ℕ) : ℝ))) +
        M ^ (2 * K + 3) / (((2 * K + 3 : ℕ) : ℝ) * (1 - M ^ 2)) := by
  let P : ℤ → Prop := fun n => N < ((|n| : ℤ) : ℝ)
  let f : ℕ → ℝ := fun k => ∑' n, outputMass w (degreeCoeff r k) P n
  have hm : 0 ≤ ∑' n, inputMass w r n := tsum_nonneg (inputMass_nonneg w r)
  have hM0 := hm.trans hM
  have hf0 (k : ℕ) : 0 ≤ f k :=
    tsum_nonneg fun _ => restrict_nonneg (mul_nonneg (norm_nonneg _) (w.nonneg _))
  have hb (k : ℕ) : f k ≤ oddTerm M k := by
    have ht := (degreeCoeff_total w r hr k).1
    refine (Summable.tsum_le_tsum (fun n => ?_) (degreeCoeff_tail w r hr k N).1 ht).trans ?_
    · rw [outputMass, outputMass, restrict_of_true trivial]
      exact restrict_le (mul_nonneg (norm_nonneg _) (w.nonneg _))
    · simpa only [outputMass, restrict_of_true trivial] using degreeCoeff_total_le w r hr M hM k
  have hs := (hasSum_oddTerm hM0 hM1).summable.of_nonneg_of_le hf0 hb
  refine (inverseWord_mass_bound w r hr M hM hM1 P).2.trans ?_
  change (∑' k, f k) ≤ _
  rw [← hs.sum_add_tsum_nat_add (K + 1)]
  apply add_le_add
  · apply sum_le_sum
    intro k _
    refine (degreeCoeff_tail w r hr k N).2.trans ?_
    apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hM _)
    exact tsum_nonneg fun n => restrict_nonneg (inputMass_nonneg w r n)
  · have hsAdd : Function.Injective (fun h : ℕ => h + (K + 1)) :=
      fun _ _ h => Nat.add_right_cancel h
    have hh := (hasSum_oddTerm hM0 hM1).summable.comp_injective hsAdd
    have hf := hh.of_nonneg_of_le (fun h => hf0 (h + (K + 1))) fun h => hb (h + (K + 1))
    exact (hf.tsum_le_tsum (fun h => hb (h + (K + 1))) hh).trans
      (oddTerm_remainder hM0 hM1 K)

end

end L19

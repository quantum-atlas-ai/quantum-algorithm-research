import QuantumAlgorithmResearch.NonlinearFourierBaxter.Bounds
import QuantumAlgorithmResearch.NonlinearFourierBaxter.Paths

open scoped BigOperators
open Finset

namespace L19

noncomputable section

def monomial (m : ℤ) (c : ℂ) (n : ℤ) : ℂ := if n = m then c else 0

private theorem degreeCoeff_zero (r : ℤ → ℂ) (n : ℤ) : degreeCoeff r 0 n = r n := by
  classical
  have hsingle (j : Fin (2 * 0 + 1)) : j = 0 := by
    apply Fin.ext
    simp only [Fin.val_zero]
    have hj := j.isLt
    omega
  have hg (t : Word 0) : GoodAt t 0 := by
    intro j hj
    exact (hj (hsingle j)).elim
  have hscore (t : Word 0) : score t = t 0 := by simp [score, signed]
  have hamp (t : Word 0) : amplitude r t = r (t 0) := by simp [amplitude]
  let t₀ : Word 0 := fun _ => n
  rw [degreeCoeff, tsum_eq_single t₀]
  · simp [pathTerm, hg, hscore, hamp, t₀]
  · intro t ht
    have hn : t 0 ≠ n := by
      intro he
      apply ht
      funext j
      simpa only [hsingle j, t₀] using he
    simp [pathTerm, hg, hscore, hn]

private theorem degreeCoeff_monomial_succ (m : ℤ) (c : ℂ) (k : ℕ) (n : ℤ) :
    degreeCoeff (monomial m c) (k + 1) n = 0 := by
  classical
  unfold degreeCoeff
  suffices hzero : ∀ t : Word (k + 1), pathTerm (monomial m c) (k + 1) n t = 0 by
    simp [hzero]
  intro t
  by_cases he : ∀ i, t i = m
  · have hng : ¬ GoodAt t 0 := by
      intro hg
      have hp := (goodAt_zero_iff_paths t).mp hg 2 (by omega) (by omega)
      have hs : signedPrefix t 2 = 0 := by
        simp [signedPrefix, Finset.sum_range_succ, signed, atNat, he]
      norm_num [hs] at hp
    simp [pathTerm, hng]
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hzero : amplitude (monomial m c) t = 0 := by
      unfold amplitude
      apply Finset.prod_eq_zero (mem_univ i)
      simp [monomial, hi]
    simp [pathTerm, hzero]

theorem inverseWord_monomial (m : ℤ) (c : ℂ) (n : ℤ) :
    inverseWord (monomial m c) n = monomial m c n := by
  unfold inverseWord
  rw [tsum_eq_single 0]
  · simp [degreeCoeff_zero]
  · intro k hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ k => simp [degreeCoeff_monomial_succ]

private theorem tsum_monomial_mass (m : ℤ) (c : ℂ) (P : ℤ → Prop) :
    (∑' n, outputMass Weight.unweighted (monomial m c) P n) = restrict (P m) ‖c‖ := by
  classical
  rw [tsum_eq_single m]
  · simp [outputMass, monomial, Weight.unweighted]
  · intro n hn
    by_cases h : P n <;> simp [outputMass, monomial, hn, h]

/-- F34's single-layer witness separates the original printed product from the corrected sum. -/
theorem f34_single_layer :
    let r := monomial 5 (1 / 2)
    let T := ∑' n, outputMass Weight.unweighted (inverseWord r) (fun n => 1 < ((|n| : ℤ) : ℝ)) n
    let R := inputTail Weight.unweighted r 1
    let B := (1 / 2 : ℝ) ^ 3 / (3 * (1 - (1 / 2 : ℝ) ^ 2))
    T = 1 / 2 ∧ R * B = 1 / 36 ∧ R * B < T ∧ T ≤ R + B ∧ R + B = 5 / 9 := by
  dsimp only
  have he : inverseWord (monomial 5 (1 / 2)) = monomial 5 (1 / 2) :=
    funext (inverseWord_monomial 5 (1 / 2))
  rw [he]
  have hT := tsum_monomial_mass 5 (1 / 2) (fun n => 1 < ((|n| : ℤ) : ℝ))
  have hR : inputTail Weight.unweighted (monomial 5 (1 / 2)) 1 =
      (∑' n, outputMass Weight.unweighted (monomial 5 (1 / 2))
        (fun n => 1 < ((|n| : ℤ) : ℝ)) n) := rfl
  rw [hR, hT]
  have hC : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by simp
  rw [hC, restrict_of_true (by norm_num : (1 : ℝ) < ((|(5 : ℤ)| : ℤ) : ℝ))]
  norm_num

end

end L19

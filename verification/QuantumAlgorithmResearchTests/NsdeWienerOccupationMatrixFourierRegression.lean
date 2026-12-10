module

public import QuantumAlgorithmResearch.NsdeWiener.OccupationMatrixFourier

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The even bridge modes at a two-channel occupation frequency
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerOccupationMatrixFourierRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Above radius `4 * π² * k²`, one actual spectral frequency gives
a determinant modulus factor at least two for every one of the first
`k` even Dirichlet modes. The factors are inverse fourth powers of
the scalar Gaussian characteristic moduli. -/
theorem occupation_even_bridge_determinant_growth
    (a b c : ℝ) (k : ℕ)
    (hRadius : 16 * Real.pi ^ 4 * (k : ℝ) ^ 4 ≤ a ^ 2 + b ^ 2 + c ^ 2) :
    let f := occupationFrequencyPair a b c
    ∃ freq : ℝ, (freq = f.1 ∨ freq = f.2) ∧ (freq - a) * (freq - c) = (b / 2) ^ 2 ∧
      (2 : ℝ) ^ k ≤ ∏ i : Fin k, (1 + freq ^ 2 / (4 * Real.pi ^ 4 * ((i.val : ℝ) + 1) ^ 4)) := by
  let f := occupationFrequencyPair a b c
  have heig : a ^ 2 + b ^ 2 + c ^ 2 ≤ 4 * max (f.1 ^ 2) (f.2 ^ 2) :=
    occupation_frequency_max_eigen_sq a b c
  have hchar : (f.1 - a) * (f.1 - c) = (b / 2) ^ 2 ∧
      (f.2 - a) * (f.2 - c) = (b / 2) ^ 2 :=
    occupation_frequency_characteristic a b c
  have hchoice : ∃ freq : ℝ, (freq = f.1 ∨ freq = f.2) ∧
      (freq - a) * (freq - c) = (b / 2) ^ 2 ∧ max (f.1 ^ 2) (f.2 ^ 2) = freq ^ 2 := by
    rcases le_total (f.1 ^ 2) (f.2 ^ 2) with h | h
    · exact ⟨f.2, Or.inr rfl, hchar.2, max_eq_right h⟩
    · exact ⟨f.1, Or.inl rfl, hchar.1, max_eq_left h⟩
  obtain ⟨freq, hs, hr, hmax⟩ := hchoice
  have hlarge : 4 * Real.pi ^ 4 * (k : ℝ) ^ 4 ≤ freq ^ 2 := by
    have h := hRadius.trans heig
    rw [hmax] at h
    nlinarith only [h]
  have hfactor (i : Fin k) :
      (2 : ℝ) ≤ 1 + freq ^ 2 / (4 * Real.pi ^ 4 * ((i.val : ℝ) + 1) ^ 4) := by
    have hi : (i.val : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hpow :
        ((i.val : ℝ) + 1) ^ 4 ≤ (k : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hi 4
    have hdenom : 0 < 4 * Real.pi ^ 4 * ((i.val : ℝ) + 1) ^ 4 := by positivity
    have hscale : 0 ≤ (4 : ℝ) * Real.pi ^ 4 := by positivity
    have hle : 4 * Real.pi ^ 4 * ((i.val : ℝ) + 1) ^ 4 ≤ freq ^ 2 :=
      (mul_le_mul_of_nonneg_left hpow hscale).trans hlarge
    have hdiv : 1 ≤ freq ^ 2 / (4 * Real.pi ^ 4 * ((i.val : ℝ) + 1) ^ 4) :=
      (le_div_iff₀ hdenom).2 (by simpa only [one_mul] using hle)
    calc
      _ = (1 : ℝ) + 1 := by norm_num
      _ ≤ _ := add_le_add le_rfl hdiv
  refine ⟨freq, hs, hr, ?_⟩
  calc
    (2 : ℝ) ^ k = ∏ _i : Fin k, (2 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hfactor i)

end QuantumAlgorithmResearchTests.NsdeWienerOccupationMatrixFourierRegression

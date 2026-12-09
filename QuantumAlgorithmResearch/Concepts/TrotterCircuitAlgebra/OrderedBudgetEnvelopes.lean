module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.OrderedTensorBudget
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.SourceIntegralRecursion
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! General matrix/word/finite-sum endpoints extracted from a mixed research
file with complete original hypotheses, constants and signed/empty cases. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterBudgetConstantsResearch

open Matrix
open TrotterIntegralResearch TrotterPauliResearch TrotterOrderedBlockResearch


open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem comm_norm_le (X B : Matrix I I ℂ) :
    ‖pfComm X B‖ ≤ 2 * ‖X‖ * ‖B‖ := by
  calc
    _ ≤ ‖X * B‖ + ‖B * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖B‖ + ‖B‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem adPower_norm_le (X B : Matrix I I ℂ) (n : ℕ) :
    ‖pfAdPower X B n‖ ≤ (2 * ‖X‖)^n * ‖B‖ := by
  induction n with
  | zero => simp [pfAdPower_zero]
  | succ n ih =>
    rw [pfAdPower_succ]
    exact (comm_norm_le X _).trans (by
      calc
        _ ≤ 2 * ‖X‖ * ((2 * ‖X‖)^n * ‖B‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ]; ring)

theorem mass_nonneg (xs : List (Matrix I I ℂ)) : 0 ≤ suzukiMass xs := by
  unfold suzukiMass
  exact List.sum_nonneg (by
    intro x hx
    obtain ⟨X, _, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg X)

/-- Every degree up to four retains its factorial in the norm envelope. -/
theorem orderedAdBudget_mass_le (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (hp : p ≤ 4)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ C, ‖L C‖ ≤ K * ‖C‖) :
    pfOrderedAdBudget xs B p L ≤
      K * (2 * suzukiMass xs)^p / (p.factorial : ℝ) * ‖B‖ := by
  induction xs generalizing p L K with
  | nil =>
    cases p with
    | zero => simpa [orderedAdBudget_nil, suzukiMass] using! hL B
    | succ p => simp [orderedAdBudget_nil, suzukiMass]
  | cons X xs ih =>
    rw [pfOrderedAdBudget_cons]
    calc
      _ ≤ ∑ j : Fin (p+1), (j.val.factorial : ℝ)⁻¹ *
          ((K * (2 * ‖X‖)^j.val) * (2 * suzukiMass xs)^(p-j.val) /
            ((p-j.val).factorial : ℝ) * ‖B‖) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply ih (p-j.val) (by omega) (L.comp (pfAdPowerLinear X j.val))
          (K * (2 * ‖X‖)^j.val) (by positivity)
        intro C
        change ‖L (pfAdPower X C j.val)‖ ≤ _
        exact (hL _).trans (by
          calc
            _ ≤ K * ((2 * ‖X‖)^j.val * ‖C‖) :=
              mul_le_mul_of_nonneg_left (adPower_norm_le X C j.val) hK
            _ = _ := by ring)
      _ = _ := by
        simp only [suzukiMass, List.map_cons, List.sum_cons]
        interval_cases p <;>
          norm_num [Fin.sum_univ_succ, Nat.factorial] <;> ring

theorem orderedAdBudget_four_mass_le (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) :
    pfOrderedAdBudget xs B 4 LinearMap.id ≤
      (2/3 : ℝ) * suzukiMass xs^4 * ‖B‖ := by
  have h := orderedAdBudget_mass_le xs B 4 (by omega) LinearMap.id 1
    (by norm_num) (by intro C; simp)
  norm_num [Nat.factorial] at h
  convert h using 1
  ring

/-- The additional fifth factorial comes from the actual prefix scan. -/
theorem orderedPrefixBudget_four_mass_le (xs : List (Matrix I I ℂ)) :
    orderedPrefixBudget xs 4 ≤ (2/15 : ℝ) * suzukiMass xs^5 := by
  induction xs using List.reverseRecOn with
  | nil => simp [orderedPrefixBudget, suzukiMass]
  | append_singleton xs X ih =>
    rw [orderedPrefixBudget_snoc]
    have h := orderedAdBudget_four_mass_le xs X
    have hm := mass_nonneg xs
    have hx := norm_nonneg X
    have he : suzukiMass (xs ++ [X]) = suzukiMass xs + ‖X‖ := by
      simp [suzukiMass]
    rw [he]
    calc
      _ ≤ (2/15 : ℝ) * suzukiMass xs^5 + (2/3 : ℝ) * suzukiMass xs^4 * ‖X‖ :=
        add_le_add ih h
      _ ≤ _ := by
        nlinarith [mul_nonneg (pow_nonneg hm 3) (sq_nonneg ‖X‖),
          mul_nonneg (sq_nonneg (suzukiMass xs)) (pow_nonneg hx 3),
          mul_nonneg hm (pow_nonneg hx 4), pow_nonneg hx 5]

end TrotterBudgetConstantsResearch

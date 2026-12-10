import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitWindowModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! Exact joint law and observable averages of the actual fair-bit window.
The bit ledger is retained by the decoder, including the one-bit zero-width case.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped Classical BigOperators ENNReal

private theorem rational_window_round_sum (s : ℕ) (f : Fin (2 ^ s) → ℝ) :
    (∑ bits : Reg (s + 1), f (rationalWindowRound s bits)) =
      (∑ j : Fin (2 ^ s), f j) +
        ((2 ^ s : ℕ) : ℝ) * f ⟨0, Nat.pow_pos (by decide)⟩ := by
  rw [← Equiv.sum_comp (regSuccEquiv s).symm]
  simp only [rationalWindowRound, Equiv.apply_symm_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_add_distrib]
  have he : (∑ bits : Reg s, f (bitVecEquiv s bits)) = ∑ j : Fin (2 ^ s), f j :=
    Equiv.sum_comp (bitVecEquiv s) f
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, card_reg, nsmul_eq_mul]

private theorem rational_window_bit_mass (s : ℕ) (bits : Reg (s + 1)) :
    (fairBitsCosted (s + 1) (bits, s + 1)).toReal =
      1 / (2 * ((2 ^ s : ℕ) : ℝ)) := by
  rw [fair_bit_program_joint_distribution, if_pos rfl,
    PMF.uniformOfFintype'_apply, card_reg, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.pow_succ, Nat.cast_mul]
  simp only [Nat.cast_ofNat]
  simp only [one_div, mul_comm]

private theorem rational_window_actual_average (s : ℕ) (f : Fin (2 ^ s) → ℝ) :
    (∑ bits : Reg (s + 1),
      (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
        f (rationalWindowRound s bits)) =
      ∑ j : Fin (2 ^ s), staticLchsIterationWeight (2 ^ s) j * f j := by
  let z : Fin (2 ^ s) := ⟨0, Nat.pow_pos (by decide)⟩
  have hM : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
  have hz (j : Fin (2 ^ s)) : j.val = 0 ↔ j = z := by
    constructor
    · intro h
      exact Fin.ext h
    · intro h
      rw [h]
  have hd :
      (∑ j : Fin (2 ^ s), (if j.val = 0 then (1 / 2 : ℝ) else 0) * f j) =
        (1 / 2 : ℝ) * f z := by
    simp only [hz, ite_mul, zero_mul]
    simp
  simp_rw [rational_window_bit_mass]
  rw [← Finset.mul_sum, rational_window_round_sum]
  simp only [staticLchsIterationWeight, add_mul, Finset.sum_add_distrib]
  rw [hd, ← Finset.mul_sum]
  change
    1 / (2 * ((2 ^ s : ℕ) : ℝ)) *
        ((∑ j : Fin (2 ^ s), f j) + ((2 ^ s : ℕ) : ℝ) * f z) =
      1 / (2 * ((2 ^ s : ℕ) : ℝ)) * (∑ j : Fin (2 ^ s), f j) +
        (1 / 2 : ℝ) * f z
  field_simp [ne_of_gt hM]

private theorem rational_window_law_fiber (s : ℕ) (j : Fin (2 ^ s)) (n : ℕ) :
    rationalWindowLaw s (j, n) =
      ∑ bits : Reg (s + 1),
        if j = rationalWindowRound s bits then fairBitsCosted (s + 1) (bits, n)
        else 0 := by
  rw [rationalWindowLaw, PMF.map_apply, tsum_prod_type']
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  apply tsum_congr
  intro bits
  rw [tsum_eq_single n (fun k hk => by simp [Prod.mk.injEq, Ne.symm hk])]
  by_cases hj : j = rationalWindowRound s bits <;> simp [Prod.mk.injEq, hj]

private theorem rational_window_actual_joint_law (s : ℕ) (j : Fin (2 ^ s)) (n : ℕ) :
    rationalWindowLaw s (j, n) =
      if n = s + 1 then ENNReal.ofReal (staticLchsIterationWeight (2 ^ s) j)
      else 0 := by
  by_cases hn : n = s + 1
  · subst n
    rw [if_pos rfl]
    apply (ENNReal.toReal_eq_toReal_iff'
      ((rationalWindowLaw s).apply_ne_top (j, s + 1)) ENNReal.ofReal_ne_top).mp
    have hweight : 0 ≤ staticLchsIterationWeight (2 ^ s) j :=
      (static_lchs_iteration_weight_distribution (2 ^ s) (Nat.pow_pos (by decide))).1 j
    have hfinite : ∀ bits ∈ (Finset.univ : Finset (Reg (s + 1))),
        (if j = rationalWindowRound s bits then
          fairBitsCosted (s + 1) (bits, s + 1) else 0) ≠ ⊤ := by
      intro bits _
      split_ifs
      · exact (fairBitsCosted (s + 1)).apply_ne_top _
      · simp
    rw [rational_window_law_fiber, ENNReal.toReal_sum hfinite,
      ENNReal.toReal_ofReal hweight]
    calc
      (∑ bits : Reg (s + 1),
          (if j = rationalWindowRound s bits then
            fairBitsCosted (s + 1) (bits, s + 1) else 0).toReal) =
          ∑ bits : Reg (s + 1),
            (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
              (if j = rationalWindowRound s bits then (1 : ℝ) else 0) := by
                apply Finset.sum_congr rfl
                intro bits _
                split_ifs <;> simp
      _ = staticLchsIterationWeight (2 ^ s) j := by
        simpa using rational_window_actual_average s (fun i => if j = i then 1 else 0)
  · rw [if_neg hn, rational_window_law_fiber]
    simp only [fair_bit_program_joint_distribution, if_neg hn, ite_self,
      Finset.sum_const_zero]

/-- G25: the bit-by-bit source pays exactly `s + 1` bits and realizes the
half-zero, half-uniform window. Its finite average preserves every real observable. -/
theorem rational_window_actual_joint_law_and_expectation (s : ℕ) :
    (∀ (j : Fin (2 ^ s)) (n : ℕ),
      rationalWindowLaw s (j, n) =
        if n = s + 1 then
          ENNReal.ofReal (staticLchsIterationWeight (2 ^ s) j)
        else 0) ∧
    (∀ f : Fin (2 ^ s) → ℝ,
      (∑ bits : Reg (s + 1),
        (fairBitsCosted (s + 1) (bits, s + 1)).toReal *
          f (rationalWindowRound s bits)) =
        (∑ j : Fin (2 ^ s), staticLchsIterationWeight (2 ^ s) j * f j)) :=
  ⟨rational_window_actual_joint_law s, rational_window_actual_average s⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

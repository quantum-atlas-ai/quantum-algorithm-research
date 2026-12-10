module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFResonantRelative

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator Kronecker
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFResonantRelative

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

private theorem resonant_exp_diagonal_complex {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ]

/-- At the physical frequency shift, the order-one Strang word with an
integer defect count in its loss spectrum is exactly invariant. -/
theorem actual_order_one_word_resonant_shift {I : Type*} [Fintype I] [DecidableEq I]
    (loss : I → ℕ) (V : Matrix I I ℂ) (T ω k : ℝ) (n : ℕ) (hT : T ≠ 0) (hn : n ≠ 0) :
    let A := NormedSpace.exp ((((-(T * ω / (2 * (n : ℝ))) : ℝ) : ℂ) * Complex.I) • V)
    let B (u : ℝ) := NormedSpace.exp (Matrix.diagonal fun i =>
      (((-(2 * T * u / (n : ℝ)) * (loss i : ℝ) : ℝ) : ℂ) * Complex.I))
    (A * B (k + Real.pi * (n : ℝ) / T) * A) ^ n = (A * B k * A) ^ n := by
  intro A B
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hangle :
      2 * T * (k + Real.pi * (n : ℝ) / T) / (n : ℝ) =
        2 * T * k / (n : ℝ) + 2 * Real.pi := by
    field_simp [hT, hnr]
  have hB : B (k + Real.pi * (n : ℝ) / T) = B k := by
    dsimp only [B]
    rw [hangle]
    simp only [resonant_exp_diagonal_complex]
    exact integer_loss_diagonal_full_turn loss _
  rw [hB]

/-- For two active dimers the resonant mixture amplifies the local gain
multiplicatively. The consumer uses the actual shifted and unshifted
matrix exponentials, including the exact inverse of the latter. -/
theorem actual_two_dimer_resonant_mixture_lower (d v δ g : ℝ) (n : ℕ)
    (hδ : 0 ≤ δ) (hg : 0 ≤ g) :
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal (fun i => if i = 0 then 0 else 1)
    let X : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1
    let G := (-(d : ℂ)) • P - ((v : ℂ) * Complex.I) • X
    let Gs := G - (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) • P
    let K := NormedSpace.exp G
    let Ks := NormedSpace.exp Gs
    let Ki := NormedSpace.exp (-G)
    1 + g ≤ ‖Ks * Ki‖ →
      δ * ((1 + g) ^ 2 - 1) ≤
        ‖(((1 - δ) • (K ⊗ₖ K) + δ • (Ks ⊗ₖ Ks)) - K ⊗ₖ K) * (Ki ⊗ₖ Ki)‖ := by
  intro P X G Gs K Ks Ki hlocal
  have hInv : K * Ki = 1 := by
    change NormedSpace.exp G * NormedSpace.exp (-G) = 1
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl G).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hgain : 0 ≤ 1 + g := by linarith
  simpa only [pow_two] using
    right_relative_kronecker_mixture_lower K Ks Ki K Ks Ki δ (1 + g) (1 + g)
      hδ hgain hgain hInv hInv hlocal hlocal

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

module

public import Qatlib.Concepts.BlockEncoding.Postselection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!

# Relative comparison for the computational-basis columns
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalRelativeColumn

/-- The product of one-site hyperbolic kernels for the commuting spin flips. -/
noncomputable def spinFlipKernel {V : Type} [Fintype V] (u : ℝ) (z y : V → Bool) : ℝ :=
  ∏ j : V, if y j = z j then Real.cosh u else Real.sinh u

/-- The positive comparison kernel after removing the identity term.
At nonnegative time it bounds the nonconstant ordered spin-flip terms. -/
noncomputable def spinFlipEnvelope {V : Type} [Fintype V]
    (u : ℝ) (z y : V → Bool) : ℝ :=
  spinFlipKernel u z y - if y = z then 1 else 0

private theorem spinFlipKernel_sum_sq {V : Type} [Fintype V] [DecidableEq V]
    (u : ℝ) (z : V → Bool) :
    (∑ y : V → Bool, spinFlipKernel u z y ^ 2) = Real.cosh (2 * u) ^ Fintype.card V := by
  let w (j : V) (a : Bool) := if a = z j then Real.cosh u else Real.sinh u
  have hwire (j : V) : (∑ a : Bool, w j a ^ 2) = Real.cosh (2 * u) := by
    rw [two_mul, Real.cosh_add]
    cases hz : z j <;> simp [w, hz, pow_two, add_comm]
  calc
    _ = ∑ y : V → Bool, ∏ j : V, w j (y j) ^ 2 := by
      simp only [spinFlipKernel, w, Finset.prod_pow]
    _ = ∏ j : V, ∑ a : Bool, w j a ^ 2 :=
      (Fintype.prod_sum (fun j a => w j a ^ 2)).symm
    _ = _ := by simp only [hwire, Finset.prod_const, Finset.card_univ]

/-- The squared Euclidean mass of the spin-flip envelope is independent
of the selected starting column and has an exact hyperbolic formula. -/
theorem spinFlipEnvelope_sum_sq {V : Type} [Fintype V] [DecidableEq V]
    (u : ℝ) (z : V → Bool) :
    (∑ y : V → Bool, spinFlipEnvelope u z y ^ 2) =
      Real.cosh (2 * u) ^ Fintype.card V - 2 * Real.cosh u ^ Fintype.card V + 1 := by
  classical
  have hcross :
      (∑ y : V → Bool, 2 * spinFlipKernel u z y * (if y = z then (1 : ℝ) else 0)) =
        2 * Real.cosh u ^ Fintype.card V := by
    simp [mul_ite, spinFlipKernel]
  have hidentity : (∑ y : V → Bool, (if y = z then (1 : ℝ) else 0) ^ 2) = 1 := by
    simp [ite_pow]
  simp only [spinFlipEnvelope, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [spinFlipKernel_sum_sq, hcross, hidentity]

/-- The spin-flip envelope has squared mass at most the volume-dependent
Gaussian expression. It is quadratic in the time parameter near zero. -/
theorem spinFlipEnvelope_sum_sq_le {V : Type} [Fintype V] [DecidableEq V]
    (u : ℝ) (z : V → Bool) :
    (∑ y : V → Bool, spinFlipEnvelope u z y ^ 2) ≤
      Real.exp (2 * (Fintype.card V : ℝ) * u ^ 2) - 1 := by
  rw [spinFlipEnvelope_sum_sq]
  have hc : 1 ≤ Real.cosh u ^ Fintype.card V := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (Real.one_le_cosh u) (Fintype.card V)
  have he : Real.cosh (2 * u) ^ Fintype.card V ≤ Real.exp (2 * (Fintype.card V : ℝ) * u ^ 2) := by
    calc
      _ ≤ Real.exp ((2 * u) ^ 2 / 2) ^ Fintype.card V :=
        pow_le_pow_left₀ (by positivity) (Real.cosh_le_exp_half_sq (2 * u)) (Fintype.card V)
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

/-- A pointwise spin-flip majorant gives a Euclidean column error
proportional to the diagonal attenuation, regardless of its size. -/
theorem relative_column_norm_le {V : Type} [Fintype V] [DecidableEq V]
    (K : Matrix (V → Bool) (V → Bool) ℂ) (u d : ℝ) (hd : 0 ≤ d) (z : V → Bool)
    (hentry : ∀ y, ‖K y z - (if y = z then (d : ℂ) else 0)‖ ≤
      d * spinFlipEnvelope u z y) :
    ‖stateVector (K *ᵥ Ket z) - (d : ℂ) • stateVector (Ket z)‖ ≤
      d * Real.sqrt (Real.exp (2 * (Fintype.card V : ℝ) * u ^ 2) - 1) := by
  classical
  let η := Real.exp (2 * (Fintype.card V : ℝ) * u ^ 2) - 1
  have hη : 0 ≤ η := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (Real.sqrt_nonneg _))).mp
  change ‖stateVector (K *ᵥ Ket z) - (d : ℂ) • stateVector (Ket z)‖ ^ 2 ≤
    (d * Real.sqrt η) ^ 2
  rw [mul_pow, Real.sq_sqrt hη]
  calc
    _ = ∑ y : V → Bool, ‖K y z - (if y = z then (d : ℂ) else 0)‖ ^ 2 := by
      unfold stateVector
      rw [← WithLp.toLp_smul, ← WithLp.toLp_sub, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro y _
      change ‖(K *ᵥ Ket z) y - (d : ℂ) * Ket z y‖ ^ 2 = _
      have hy : (K *ᵥ Ket z) y = K y z := applyGate_eq_mulVec_ket K z y
      simp [hy, Ket, mul_ite]
    _ ≤ ∑ y : V → Bool, (d * spinFlipEnvelope u z y) ^ 2 :=
      Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hentry y) 2
    _ = d ^ 2 * ∑ y : V → Bool, spinFlipEnvelope u z y ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ d ^ 2 * η :=
      mul_le_mul_of_nonneg_left (spinFlipEnvelope_sum_sq_le u z) (sq_nonneg _)

/-- A relative transport of an output-side source modification bounds
the normalized application and survival without an inverse survival loss. -/
theorem normalized_postsource_of_relative_transport {I : Type} [Fintype I] [DecidableEq I]
    (A K W : Matrix I I ℂ) (δ : ℝ) (hδ : δ < 1) (hA : ‖A‖ ≤ δ)
    (htransport : A * K = K * (W - 1)) (ψ : QState I)
    (hψ : stateVector (K *ᵥ ψ) ≠ 0) :
    let x := stateVector (K *ᵥ ψ)
    let y := stateVector (K *ᵥ (W *ᵥ ψ))
    (1 - δ) * ‖x‖ ≤ ‖y‖ ∧
    ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤ 2 * δ := by
  dsimp only
  let x := stateVector (K *ᵥ ψ)
  let y := stateVector (K *ᵥ (W *ᵥ ψ))
  change (1 - δ) * ‖x‖ ≤ ‖y‖ ∧
    ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤ 2 * δ
  have heq : K *ᵥ (W *ᵥ ψ) - K *ᵥ ψ = A *ᵥ (K *ᵥ ψ) := by
    simp only [Matrix.mulVec_mulVec, htransport, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mulVec]
  have hvec : y - x = stateVector (A *ᵥ (K *ᵥ ψ)) := by
    simpa only [x, y, stateVector, WithLp.toLp_sub] using congrArg (WithLp.toLp 2) heq
  have hclose : ‖y - x‖ ≤ δ * ‖x‖ := by
    rw [hvec]
    exact (stateVector_mulVec_norm_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hψ
  have hn := (normalize_error_of_gap hclose (mul_lt_of_lt_one_left hp hδ)).2
  have hc : 2 * (δ * ‖x‖) / ‖x‖ = 2 * δ := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ hp.ne']
  constructor
  · have ht := (norm_sub_norm_le x y).trans (by simpa only [norm_sub_rev] using hclose)
    linarith [sub_mul (1 : ℝ) δ ‖x‖]
  · simpa only [hc] using hn

end QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalRelativeColumn

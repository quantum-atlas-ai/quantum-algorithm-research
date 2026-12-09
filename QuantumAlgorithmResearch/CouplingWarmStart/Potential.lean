import QuantumAlgorithmResearch.CouplingWarmStart.Consumers
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option backward.isDefEq.respectTransparency false
/-!
# Actual coupling powers from a one-step potential

Frozen supporting contract SW-POTENTIAL: a nonnegative finite pair potential
majorizes the off-diagonal indicator and contracts under the actual matrix C.
The survival bound is proved by finite-sum induction on C^m; it is not a
mixing-profile field. Graph consumers must discharge the one-step inequality
from their literal shared updates rather than merely supply the desired tail.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators
set_option autoImplicit false

variable {N : ℕ}

noncomputable def expectedPairPotential (C : CouplingMatrix N)
    (V : PairState N → ℝ) (m : ℕ) (q : PairState N) : ℝ :=
  ∑ z, (C^m) z q * V z

theorem expectedPairPotential_le (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (V : PairState N → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (hstep : ∀ q, ∑ z, C z q * V z ≤ α * V q)
    (m : ℕ) (q : PairState N) :
    expectedPairPotential C V m q ≤ α^m * V q := by
  induction m generalizing q with
  | zero => simp [expectedPairPotential, Matrix.one_apply, ite_mul]
  | succ m ih =>
    have he : expectedPairPotential C V (m+1) q =
        ∑ k, C k q * expectedPairPotential C V m k := by
      simp only [expectedPairPotential, pow_succ, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [he]
    calc
      _ ≤ ∑ k, C k q * (α^m * V k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k)
          (Matrix.nonneg_of_mem_colStochastic hC)
      _ = α^m * (∑ k, C k q * V k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ α^m * (α * V q) := mul_le_mul_of_nonneg_left (hstep q) (pow_nonneg hα _)
      _ = α^(m+1) * V q := by ring

/-- A discrete Lyapunov estimate is transported to the real non-coalescence
mass of the given coupling kernel, not to a surrogate Markov process. -/
theorem survival_le_potential_power (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (V : PairState N → ℝ) (hV : ∀ q, 0 ≤ V q)
    (hVoff : ∀ i j, i ≠ j → 1 ≤ V (i,j))
    (α : ℝ) (hα : 0 ≤ α)
    (hstep : ∀ q, ∑ z, C z q * V z ≤ α * V q)
    (m : ℕ) (i j : Fin N) : survival C m i j ≤ α^m * V (i,j) := by
  apply le_trans _ (expectedPairPotential_le C hC V α hα hstep m (i,j))
  unfold survival expectedPairPotential
  apply Finset.sum_le_sum
  intro z _
  have hz : 0 ≤ (C^m) z (i,j) :=
    Matrix.nonneg_of_mem_colStochastic (coupling_pow_column_stochastic C hC m)
  split_ifs with hne
  · simpa only [mul_one, Prod.mk.eta] using
      mul_le_mul_of_nonneg_left (hVoff z.1 z.2 hne) hz
  · exact mul_nonneg hz (hV z)

theorem survival_le_uniform_potential_power (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (V : PairState N → ℝ) (hV : ∀ q, 0 ≤ V q)
    (hVoff : ∀ i j, i ≠ j → 1 ≤ V (i,j))
    (B α : ℝ) (hB : ∀ q, V q ≤ B) (hα : 0 ≤ α)
    (hstep : ∀ q, ∑ z, C z q * V z ≤ α * V q)
    (m : ℕ) (i j : Fin N) : survival C m i j ≤ B * α^m := by
  calc
    _ ≤ α^m * V (i,j) := survival_le_potential_power C hC V hV hVoff α hα hstep m i j
    _ ≤ α^m * B := mul_le_mul_of_nonneg_left (hB (i,j)) (pow_nonneg hα _)
    _ = B * α^m := mul_comm _ _

/-- Conversion to an exponential does not hide a mixing theorem. -/
theorem survival_le_uniform_potential_exp (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (V : PairState N → ℝ) (hV : ∀ q, 0 ≤ V q)
    (hVoff : ∀ i j, i ≠ j → 1 ≤ V (i,j))
    (B κ : ℝ) (hBnonneg : 0 ≤ B) (hB : ∀ q, V q ≤ B)
    (hκ : 0 ≤ 1-κ)
    (hstep : ∀ q, ∑ z, C z q * V z ≤ (1-κ) * V q)
    (m : ℕ) (i j : Fin N) : survival C m i j ≤ B * Real.exp (-κ * (m : ℝ)) := by
  have hbase : 1-κ ≤ Real.exp (-κ) := by
    have h := Real.add_one_le_exp (-κ)
    linarith
  have hp : (1-κ)^m ≤ (Real.exp (-κ))^m := pow_le_pow_left₀ hκ hbase m
  have he : (Real.exp (-κ))^m = Real.exp (-κ * (m : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ B * (1-κ)^m :=
      survival_le_uniform_potential_power C hC V hV hVoff B (1-κ) hB hκ hstep m i j
    _ ≤ B * (Real.exp (-κ))^m := mul_le_mul_of_nonneg_left hp hBnonneg
    _ = _ := by rw [he]

/-- The one-step potential of a real shared-map coupling is the seed average
of the same two updated trajectories. This is a pushforward identity. -/
theorem grandKernel_potential_sum {R : Type*} [Fintype R]
    (w : R → ℝ) (F : R → Fin N → Fin N)
    (V : PairState N → ℝ) (i j : Fin N) :
    (∑ z, grandKernel w F z (i,j) * V z) =
      ∑ k, w k * V (F k i, F k j) := by
  simp only [grandKernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [ite_mul]

end QuantumAlgorithmResearch.CouplingWarmStart

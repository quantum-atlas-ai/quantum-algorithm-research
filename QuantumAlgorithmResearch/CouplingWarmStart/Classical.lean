import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Mathlib.LinearAlgebra.Matrix.Stochastic
/-!
# Classical preparation is a paid sequence of stochastic updates

The implemented law below is formed by real stochastic matrices. Its error is
proved by contraction and telescoping, rather than provided as a field of a
warm-state certificate. Combined with `Paid`, this charges both stages.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators
set_option autoImplicit false

variable {N : ℕ}

/-- Each update acts on the distribution actually produced so far. -/
noncomputable def classicalRun (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => p
  | r + 1 => S r *ᵥ classicalRun S p r

@[simp] theorem classicalRun_zero (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) : classicalRun S p 0 = p := rfl

@[simp] theorem classicalRun_succ (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (r : ℕ) :
    classicalRun S p (r+1) = S r *ᵥ classicalRun S p r := rfl

theorem classicalTV_triangle (p q z : Fin N → ℝ) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV p z ≤ Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV p q + Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV q z := by
  have h : (∑ i, |p i-z i|) ≤ (∑ i, |p i-q i|) + ∑ i, |q i-z i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub_le (p i) (q i) (z i)
  unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV
  linarith

/-- Stochastic updates contract total variation on arbitrary signed vectors. -/
theorem classicalTV_mulVec_le (P : Matrix (Fin N) (Fin N) ℝ)
    (hP : P ∈ Matrix.colStochastic ℝ (Fin N)) (p q : Fin N → ℝ) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (P *ᵥ p) (P *ᵥ q) ≤ Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV p q := by
  have hrow (i : Fin N) : |(P *ᵥ p) i - (P *ᵥ q) i| ≤
      ∑ j, P i j * |p j-q j| := by
    have he : (P *ᵥ p) i - (P *ᵥ q) i = ∑ j, P i j * (p j-q j) := by
      simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [he]
    calc
      _ ≤ ∑ j, |P i j * (p j-q j)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hP)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hrow i)
  have hcollapse : (∑ i, ∑ j, P i j * |p j-q j|) = ∑ j, |p j-q j| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, Matrix.sum_col_of_mem_colStochastic hP, one_mul]
  rw [hcollapse] at hsum
  unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV
  linarith

/-- A uniform one-step column error controls every probability mixture. -/
theorem classicalTV_kernel_error (P S : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (η : ℝ)
    (hcolumn : ∀ j, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S i j) (fun i => P i j) ≤ η) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (S *ᵥ p) (P *ᵥ p) ≤ η := by
  have hrow (i : Fin N) : |(S *ᵥ p) i - (P *ᵥ p) i| ≤
      ∑ j, |S i j-P i j| * p j := by
    have he : (S *ᵥ p) i - (P *ᵥ p) i = ∑ j, (S i j-P i j)*p j := by
      simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [he]
    calc
      _ ≤ ∑ j, |(S i j-P i j)*p j| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul, abs_of_nonneg (hp _)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hrow i)
  have hc : (∑ i, ∑ j, |S i j-P i j| * p j) ≤ 2*η := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, |S i j-P i j|)*p j := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ j, (2*η)*p j := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (hp j)
        have h := hcolumn j
        unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV at h
        linarith
      _ = 2*η := by rw [← Finset.mul_sum, hpSum, mul_one]
  unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV
  linarith

theorem classicalRun_probability (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (r : ℕ) : (∀ i, 0 ≤ classicalRun S p r i) ∧ ∑ i, classicalRun S p r i = 1 := by
  induction r with
  | zero => exact ⟨hp, hpSum⟩
  | succ r ih =>
    constructor
    · exact Matrix.nonneg_mulVec_of_mem_colStochastic (hS r) ih.1
    · rw [classicalRun_succ, Matrix.sum_mulVec_of_mem_colStochastic (hS r), ih.2]

/-- All actual classical errors are paid before quantum loading. -/
theorem classicalRun_error (P : Matrix (Fin N) (Fin N) ℝ)
    (hP : P ∈ Matrix.colStochastic ℝ (Fin N))
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (η : ℝ) (r : ℕ)
    (hstep : ∀ j < r, ∀ x, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i x) (fun i => P i x) ≤ η) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (classicalRun S p r) (P^r *ᵥ p) ≤ (r : ℝ)*η := by
  induction r with
  | zero => simp [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV]
  | succ r ih =>
    have hi := ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self r)))
    have hp' := classicalRun_probability S hS p hp hpSum r
    have he := classicalTV_kernel_error P (S r) (classicalRun S p r) hp'.1 hp'.2 η
      (hstep r (Nat.lt_succ_self r))
    have hc := classicalTV_mulVec_le P hP (classicalRun S p r) (P^r *ᵥ p)
    have ht := classicalTV_triangle (S r *ᵥ classicalRun S p r)
      (P *ᵥ classicalRun S p r) (P *ᵥ (P^r *ᵥ p))
    rw [classicalRun_succ, pow_succ', ← Matrix.mulVec_mulVec]
    push_cast
    nlinarith

end QuantumAlgorithmResearch.CouplingWarmStart

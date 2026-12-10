module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.DeviceXor
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.SingularWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

A three-bit selector implements prepare, select and unprepare on the
original signed Margulis device. The spare labels have zero preparation
amplitude and remain legal states of the selector.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ProjectedLCU

open scoped BigOperators ComplexConjugate
open Real

noncomputable section

/-- The five active branches are transport, the real and imaginary source
    phases, and the cancelling positive and negative source pair. -/
def weight (x y : ℝ) (j : ℕ) : ℝ :=
  match j with
  | 0 => 1/4
  | 1 => |x|/4
  | 2 => |y|/4
  | 3 | 4 => (3-|x|-|y|)/8
  | _ => 0

theorem weight_nonneg (x y : ℝ) (hs : |x|+|y| ≤ 3) (j : Fin 8) :
    0 ≤ weight x y j.val := by
  have he : 0 ≤ 3-|x|-|y| := by linarith
  fin_cases j <;> simp only [weight] <;> positivity

theorem weight_total (x y : ℝ) :
    (∑ j : Fin 8, weight x y j.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (weight x y)]
  norm_num [Finset.sum_range_succ, weight]
  ring

/-- Positive square-root amplitudes in the actual padded selector. -/
def prepState (x y : ℝ) (j : Fin 8) : ℂ := (√(weight x y j.val) : ℝ)

theorem prepState_real (x y : ℝ) (j : Fin 8) :
    conj (prepState x y j) = prepState x y j :=
  Complex.conj_ofReal _

theorem prepState_zero (x y : ℝ) : prepState x y 0 = (1/2 : ℂ) := by
  change (↑(√(weight x y 0)) : ℂ) = 1/2
  have h : √(weight x y 0) = 1/2 := by
    rw [show weight x y 0 = (1/2 : ℝ)^2 by norm_num [weight], sqrt_sq (by norm_num)]
  rw [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

theorem prepState_sq (x y : ℝ) (hs : |x|+|y| ≤ 3) (j : Fin 8) :
    prepState x y j * prepState x y j = (weight x y j.val : ℂ) := by
  unfold prepState
  rw [← Complex.ofReal_mul, ← pow_two, sq_sqrt (weight_nonneg x y hs j)]

/-- A reflection vector with exactly the right relationship to the zero label. -/
def mirror (x y : ℝ) (j : Fin 8) : ℂ := coordinate 0 j - prepState x y j

/-- Selector inner product, conjugate-linear in the left slot. -/
def overlap (u v : Fin 8 → ℂ) : ℂ := ∑ i, conj (u i) * v i

theorem mirror_zero (x y : ℝ) : mirror x y 0 = (1/2 : ℂ) := by
  simp only [mirror, coordinate, ite_true, prepState_zero]
  ring

theorem mirror_overlap (x y : ℝ) (hs : |x|+|y| ≤ 3) :
    overlap (mirror x y) (mirror x y) = 1 := by
  have hm (j : Fin 8) : conj (mirror x y j) * mirror x y j = (weight x y j.val : ℂ) := by
    by_cases h : j = 0
    · subst j
      rw [mirror_zero]
      norm_num [weight, map_ofNat]
    · rw [mirror, coordinate, ite_eq_right h, zero_sub, map_neg, neg_mul_neg,
        prepState_real, prepState_sq x y hs]
  unfold overlap
  simp only [hm, ← Complex.ofReal_sum, weight_total, Complex.ofReal_one]

/-- The actual Householder operation on the selector register. -/
def prepare (x y : ℝ) (f : Fin 8 → ℂ) (j : Fin 8) : ℂ :=
  f j - 2 * overlap (mirror x y) f * mirror x y j

theorem prepare_involution (x y : ℝ) (hs : |x|+|y| ≤ 3) :
    Function.Involutive (prepare x y) := by
  intro f
  have h : overlap (mirror x y) (prepare x y f) = -overlap (mirror x y) f := by
    calc
      _ = overlap (mirror x y) f -
          2*overlap (mirror x y) f * overlap (mirror x y) (mirror x y) := by
        simp only [prepare, overlap, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [mirror_overlap x y hs]; ring
  funext j
  simp only [prepare, h]
  ring

/-- Selector preparation begins on the actual zero label. -/
theorem prepare_zero (x y : ℝ) : prepare x y (coordinate 0) = prepState x y := by
  have ho : overlap (mirror x y) (coordinate 0) = (1/2 : ℂ) := by
    simp [overlap, coordinate, mul_ite, mirror_zero, map_ofNat]
  funext j
  rw [prepare, ho, mirror]
  ring

/-- Reading the zero selector after unpreparation applies the normalized
    projection onto the prepared selector state. -/
theorem prepare_read_zero (x y : ℝ) (f : Fin 8 → ℂ) :
    prepare x y f 0 = overlap (prepState x y) f := by
  have h : overlap (mirror x y) f = f 0 - overlap (prepState x y) f := by
    simp only [overlap, mirror, map_sub, sub_mul, Finset.sum_sub_distrib]
    simp [coordinate, apply_ite (starRingEnd ℂ), ite_mul]
  rw [prepare, h, mirror_zero]
  ring

/-- The sign convention chooses the phase of each real coefficient. -/
def realSign (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1

theorem realSign_abs (x : ℝ) :
    (|x| : ℝ) • realSign x = (x : ℂ) := by
  by_cases hx : 0 ≤ x
  · simp [realSign, hx, abs_of_nonneg hx, Complex.real_smul]
  · simp [realSign, hx, abs_of_neg (lt_of_not_ge hx), Complex.real_smul]

/-- Control the original permutation on the active transport label. The
    other labels use only public phases on the unchanged seed. -/
def select {S : Type*} (perm : Equiv.Perm S) (x y : ℝ)
    (f : Fin 8 → S → ℂ) (j : Fin 8) (s : S) : ℂ :=
  match j.val with
  | 0 => f j (perm s)
  | 1 => -realSign x * f j s
  | 2 => -realSign y * Complex.I * f j s
  | 4 => -f j s
  | _ => f j s

/-- Prepare, select, unprepare and read the zero branch, all on the same seed. -/
def compressed {S : Type*} (perm : Equiv.Perm S) (x y : ℝ)
    (f : S → ℂ) (s : S) : ℂ :=
  prepare x y (fun j =>
    select perm x y (fun i a => prepare x y (coordinate 0) i * f a) j s) 0

theorem compressed_signal {S : Type*} (perm : Equiv.Perm S) (x y : ℝ)
    (hs : |x|+|y| ≤ 3) (f : S → ℂ) (s : S) :
    compressed perm x y f s = signalBlock x y (f (perm s)) (f s) := by
  rw [compressed, prepare_read_zero, prepare_zero]
  unfold overlap
  have h (j : Fin 8) :
      conj (prepState x y j) *
        select perm x y (fun i a => prepState x y i * f a) j s =
      (weight x y j.val : ℂ) * select perm x y (fun _ a => f a) j s := by
    rw [prepState_real]
    have hw := prepState_sq x y hs j
    fin_cases j <;> simp only [select] at * <;>
      rw [← hw] <;> ring
  rw [Finset.sum_congr rfl fun j _ => h j]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero]
  norm_num [select, weight, signalBlock]
  have hx := realSign_abs x
  have hy := realSign_abs y
  rw [Complex.real_smul] at hx hy
  linear_combination -(f s / 4)*hx - (Complex.I*f s/4)*hy

/-- The projection of the very same signed seed permutation has the exact
    normalized population residual as its entire signal block. -/
theorem margulis_compressed_residual {n L : ℕ} (x y : ℝ) (hs : |x|+|y| ≤ 3)
    (defect : MGGVertex n → MGGSlot × Fin L → Bool) (α : ℂ)
    (f : MGGVertex n → ℂ) (s : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    compressed (transport (fun a => lazySlot n a.1) defect) x y (embedding α f) s =
      residual α ((x : ℂ)+(y : ℂ)*Complex.I) (fun a => lazySlot n a.1) defect f s/4 := by
  rw [compressed_signal _ _ _ hs, signalBlock_residual]

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ProjectedLCU

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Finite contraction estimates, Bell preweights, and classical clock probabilities for layered histories.
-/

public section

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.Contractive

/-- Finite Schur bound in squared Euclidean norm for a real transition matrix. -/
theorem schurContraction {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (v : J → ℝ)
    (hrow : ∀ i, ∑ j, |C i j| ≤ 1) (hcol : ∀ j, ∑ i, |C i j| ≤ 1) :
    (∑ i, (∑ j, C i j * v j) ^ 2) ≤ ∑ j, (v j) ^ 2 := by
  have hpoint (i : I) : (∑ j, C i j * v j) ^ 2 ≤ ∑ j, |C i j| * (v j) ^ 2 := by
    let u (j : J) := √|C i j|
    have hsq (j : J) : u j ^ 2 = |C i j| := Real.sq_sqrt (abs_nonneg _)
    have hm : |∑ j, C i j * v j| ≤ ∑ j, u j * (u j * |v j|) := by
      calc
        _ ≤ ∑ j, |C i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [abs_mul, ← hsq, pow_two]; ring
    calc
      _ = |∑ j, C i j * v j| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, u j * (u j * |v j|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ ≤ (∑ j, u j ^ 2) * ∑ j, (u j * |v j|) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ j, |C i j|) * ∑ j, |C i j| * (v j) ^ 2 := by
        simp only [hsq, mul_pow, sq_abs]
      _ ≤ 1 * ∑ j, |C i j| * (v j) ^ 2 :=
        mul_le_mul_of_nonneg_right (hrow i) (by positivity)
      _ = _ := one_mul _
  calc
    _ ≤ ∑ i, ∑ j, |C i j| * (v j) ^ 2 := Finset.sum_le_sum fun i _ => hpoint i
    _ = ∑ j, (∑ i, |C i j|) * (v j) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      simpa using mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg (v j))

/-- The same Schur bound holds for complex phases, using entrywise absolute values. -/
theorem schurContractionComplex {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℂ) (v : J → ℂ)
    (hrow : ∀ i, ∑ j, ‖C i j‖ ≤ 1) (hcol : ∀ j, ∑ i, ‖C i j‖ ≤ 1) :
    (∑ i, ‖∑ j, C i j * v j‖ ^ 2) ≤ ∑ j, ‖v j‖ ^ 2 := by
  have h := schurContraction (fun i j => ‖C i j‖) (fun j => ‖v j‖)
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using hrow)
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using hcol)
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans h
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [Complex.norm_mul] using norm_sum_le Finset.univ (fun j => C i j * v j)

/-- The number of links between independently executed segments of a prefix. -/
@[expose] def links (r j : ℕ) : ℕ := (j - 1) / r

/-- The exact Bell power cancels the preweight regardless of the propagated amplitude. -/
theorem bellPreweight {d ρ : ℝ} (hd : 0 < d) (r j : ℕ) (z : ℝ) :
    (ρ ^ j * d ^ links r j) * (d ^ links r j)⁻¹ * z = ρ ^ j * z := by
  rw [mul_inv_cancel_right₀ (pow_ne_zero _ hd.ne') _]

/-- Both classical proposal masses and quantum squared preweights use the same geometric budget. -/
theorem compensatedEnvelope {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (r j : ℕ) (hpay : b * ρ ^ r ≤ 1) :
    b ^ links r j * (ρ ^ j) ^ 2 ≤ ρ ^ j := by
  have hl : links r j * r ≤ j :=
    (Nat.div_mul_le_self (j - 1) r).trans (Nat.sub_le _ _)
  have hi : b ^ links r j * ρ ^ j ≤ 1 := calc
    _ ≤ b ^ links r j * ρ ^ (links r j * r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hρ₁ hl) (pow_nonneg hb _)
    _ = (b * ρ ^ r) ^ links r j := by rw [mul_pow, ← pow_mul, Nat.mul_comm r]
    _ ≤ 1 := by simpa using pow_le_pow_left₀ (mul_nonneg hb (pow_nonneg hρ _)) hpay _
  calc
    _ = (b ^ links r j * ρ ^ j) * ρ ^ j := by rw [pow_two, mul_assoc]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hi (pow_nonneg hρ j)

/-- Normalization and the initial unit branch guarantee a single-trial probability of at least (1-ρ). -/
theorem contractiveSuccess {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (r T : ℕ) (hT : 0 < T) (hpay : b * ρ ^ r ≤ 1)
    (g : ℕ → ℝ) (g0 : g 0 = 1) (hg : ∀ j, 0 ≤ g j) :
    1 - ρ ≤ (∑ j ∈ Finset.range T, (ρ ^ j) ^ 2 * g j) /
      (∑ j ∈ Finset.range T, b ^ links r j * (ρ ^ j) ^ 2) := by
  have hnum : 1 ≤ ∑ j ∈ Finset.range T, (ρ ^ j) ^ 2 * g j := by
    simpa [g0] using Finset.single_le_sum
      (f := fun j : ℕ => (ρ ^ j) ^ 2 * g j)
      (fun j _ => mul_nonneg (sq_nonneg _) (hg j)) (Finset.mem_range.mpr hT)
  have hden : 0 < ∑ j ∈ Finset.range T, b ^ links r j * (ρ ^ j) ^ 2 := by
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨0, Finset.mem_range.mpr hT, ?_⟩
    simp [links]
  have hbound : (∑ j ∈ Finset.range T, b ^ links r j * (ρ ^ j) ^ 2) ≤
      ∑ j ∈ Finset.range T, ρ ^ j :=
    Finset.sum_le_sum fun j _ => compensatedEnvelope hb hρ hρ₁.le r j hpay
  have hgeom : (1 - ρ) * (∑ j ∈ Finset.range T, ρ ^ j) = 1 - ρ ^ T := by
    rw [geom_sum_eq hρ₁.ne]
    field_simp [sub_ne_zero.mpr hρ₁.ne]
    ring
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (1 - ρ) * ∑ j ∈ Finset.range T, ρ ^ j :=
      mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hρ₁.le)
    _ ≤ 1 := by rw [hgeom]; exact sub_le_self _ (pow_nonneg hρ _)
    _ ≤ _ := hnum

/-- Successful speculative joins preserve each target clock mass exactly. -/
theorem classicalProposalMass {d ρ Z : ℝ} (hd : 0 < d) (r j : ℕ) :
    (d ^ links r j * (ρ ^ j) ^ 2 / Z) * (d ^ links r j)⁻¹ =
      (ρ ^ j) ^ 2 / Z := by
  simp only [div_eq_mul_inv]
  calc
    _ = (d ^ links r j * (d ^ links r j)⁻¹) * ((ρ ^ j) ^ 2 * Z⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]

/-- After all accepted tail mass is assigned, head fallback has the original mass at each index. -/
theorem classicalFallbackMass (head tail w : ℝ) (hh : 0 < head) (ht : 0 ≤ tail) :
    (1 - tail / (head + tail)) * (w / head) = w / (head + tail) := by
  have hp : 0 < head + tail := add_pos_of_pos_of_nonneg hh ht
  field_simp [hh.ne', hp.ne']
  ring

/-- A shifted contractive tail has at most its pure clock attenuation times the full mass. -/
theorem shiftedTail (ρ : ℝ) (M H : ℕ)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (hmono : Antitone g) :
    (∑ j ∈ Finset.range H, (ρ ^ (M + j)) ^ 2 * g (M + j)) ≤
      (ρ ^ M) ^ 2 * ∑ j ∈ Finset.range (M + H), (ρ ^ j) ^ 2 * g j := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range H, (ρ ^ M) ^ 2 * ((ρ ^ j) ^ 2 * g j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [pow_add, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hmono (Nat.le_add_left j M)) (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.le_add_left H M))
      (fun i _ _ => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hg i)))

end QuantumAlgorithmResearch.QlsParallelDepth.Contractive

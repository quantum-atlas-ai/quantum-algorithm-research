module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Finite current witnesses and precision constants for the resistance hard families.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators
open scoped Classical

namespace QuantumAlgorithmResearch.SinglePairResistance

/-- Acceptable classical outputs at relative precision `ε`. -/
def Acceptable (ε R y : ℝ) : Prop := |y - R| ≤ ε * R

/-- Two values are separated when they share no acceptable output. -/
def Separated (ε R₀ R₁ : ℝ) : Prop :=
  ∀ y : ℝ, Acceptable ε R₀ y → ¬ Acceptable ε R₁ y

/-- The sum of two relative radii must cover the distance between their centers. -/
theorem separated_of_gap {ε R₀ R₁ : ℝ}
    (gap : ε * (R₀ + R₁) < |R₀ - R₁|) : Separated ε R₀ R₁ := by
  intro y hy₀ hy₁
  unfold Acceptable at hy₀ hy₁
  have triangle := abs_add_le (R₀ - y) (y - R₁)
  rw [show R₀ - y + (y - R₁) = R₀ - R₁ by ring, abs_sub_comm R₀ y] at triangle
  nlinarith

/-- Changing a single conductance changes the voltage readout by the rank-one formula.
Here `low` is the Laplacian on the zero-sum space and `dir` is the edge incidence vector.
The reciprocity hypothesis is the symmetry of the inverse on the two source vectors. -/
theorem rankOne_drop {V : Type*} [AddCommGroup V] [Module ℝ V]
    (low : V ≃ₗ[ℝ] V) (edge read : V →ₗ[ℝ] ℝ) (dir src highPotential : V)
    (β : ℝ) (hβ : 0 < β)
    (hr : 0 ≤ edge (low.symm dir))
    (reciprocity : read (low.symm dir) = edge (low.symm src))
    (solveHigh : low highPotential + (β * edge highPotential) • dir = src) :
    let r := edge (low.symm dir)
    let d := edge (low.symm src)
    edge highPotential = d / (1 + β * r) ∧
      read (low.symm src) - read highPotential = β * d ^ 2 / (1 + β * r) := by
  dsimp
  have hden : 0 < 1 + β * edge (low.symm dir) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ.le hr)
  have moved : low.symm src =
      highPotential + (β * edge highPotential) • low.symm dir := by
    rw [← solveHigh, map_add, map_smul, LinearEquiv.symm_apply_apply]
  have voltage : edge highPotential =
      edge (low.symm src) / (1 + β * edge (low.symm dir)) := by
    apply (eq_div_iff hden.ne').2
    have h := congrArg edge moved
    simp only [map_add, map_smul, smul_eq_mul] at h
    nlinarith
  refine ⟨voltage, ?_⟩
  have h := congrArg read moved
  simp only [map_add, map_smul, smul_eq_mul] at h
  rw [reciprocity, voltage] at h
  rw [h]
  ring

/-- The same flip has a quadratic lower bound in the current measured at either endpoint. -/
theorem drop_ge_both_currents {β r d : ℝ} (hβ : 0 < β) (hr : 0 ≤ r)
    (hr' : β * r ≤ 1) :
    (β * d) ^ 2 / (4 * β) ≤ β * d ^ 2 / (1 + β * r) ∧
    (2 * β * (d / (1 + β * r))) ^ 2 / (4 * β) ≤
      β * d ^ 2 / (1 + β * r) := by
  have hbr := mul_nonneg hβ.le hr
  have hden : 0 < 1 + β * r := add_pos_of_pos_of_nonneg zero_lt_one hbr
  have hb : 0 ≤ β * d ^ 2 := by positivity
  constructor
  · calc
      (β * d) ^ 2 / (4 * β) = β * d ^ 2 / 4 := by field_simp [hβ.ne']
      _ ≤ β * d ^ 2 / (1 + β * r) := by
        exact div_le_div_of_nonneg_left hb hden (by linarith)
  · calc
      (2 * β * (d / (1 + β * r))) ^ 2 / (4 * β) =
          β * d ^ 2 / (1 + β * r) ^ 2 := by field_simp [hβ.ne', hden.ne']; ring
      _ ≤ β * d ^ 2 / (1 + β * r) := by
        apply div_le_div_of_nonneg_left hb hden
        calc
          1 + β * r ≤ (1 + β * r) * (1 + β * r) := by
            simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbr : 1 ≤ 1 + β * r) hden.le)
          _ = (1 + β * r) ^ 2 := by ring

/-- A signed unit cut flow with bounded squared energy has many large positive entries. -/
theorem largeCurrent_card {q : ℕ} (hq : 0 < q) (j : Fin q → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (total : ∑ i, j i = 1) (energy : ∑ i, j i ^ 2 ≤ 2 / (q : ℝ)) :
    (q : ℝ) * (1 - α) ^ 2 / 2 ≤
      ((Finset.univ.filter fun i => α / (q : ℝ) ≤ j i).card : ℝ) := by
  classical
  let good := Finset.univ.filter fun i => α / (q : ℝ) ≤ j i
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have small : ∑ i ∈ Finset.univ \ good, j i ≤ α := calc
    ∑ i ∈ Finset.univ \ good, j i ≤ ∑ _i ∈ Finset.univ \ good, α / (q : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : ¬ α / (q : ℝ) ≤ j i := by
        simpa [good] using (Finset.mem_sdiff.mp hi).2
      exact (lt_of_not_ge h).le
    _ ≤ ∑ _i : Fin q, α / (q : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => div_nonneg hα₀ hq'.le)
    _ = α := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hq'.ne']
  have split : (∑ i ∈ Finset.univ \ good, j i) + ∑ i ∈ good, j i = ∑ i, j i :=
    Finset.sum_sdiff (Finset.subset_univ good)
  rw [total] at split
  have lower : 1 - α ≤ ∑ i ∈ good, j i := by linarith
  have subEnergy : ∑ i ∈ good, j i ^ 2 ≤ 2 / (q : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
      (fun _ _ _ => sq_nonneg _)).trans energy
  have h := (pow_le_pow_left₀ (sub_nonneg.mpr hα₁) lower 2).trans
    (sq_sum_le_card_mul_sum_sq (s := good) (f := j))
  have bound := h.trans (mul_le_mul_of_nonneg_left subEnergy (by positivity))
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  change (q : ℝ) * (1 - α) ^ 2 ≤ (good.card : ℝ) * 2
  have scaled := mul_le_mul_of_nonneg_right bound hq'.le
  rw [mul_assoc (good.card : ℝ) (2 / (q : ℝ)) (q : ℝ),
    div_mul_cancel₀ _ hq'.ne'] at scaled
  rw [mul_comm (q : ℝ)]
  exact scaled

/-- The direct family has at least `q/72` separated bit flips at the main precision of the problem statement. -/
theorem directWitness_card {q : ℕ} (hq : 4 ≤ q) (j : Fin q → ℝ)
    (R : ℝ) (flipped : Fin q → ℝ)
    (total : ∑ i, j i = 1) (energy : ∑ i, j i ^ 2 ≤ 2 / (q : ℝ))
    (hR : R < 2) (hflipped : ∀ i, flipped i < 2)
    (hgap : ∀ i, j i ^ 2 / 4 ≤ |R - flipped i|) :
    (q : ℝ) / 72 ≤
      ((Finset.univ.filter fun i =>
        Separated (1 / (2 * (4 * (q : ℝ) - 2) ^ 2)) R (flipped i)).card : ℝ) := by
  classical
  have hqpos : 0 < q := lt_of_lt_of_le (by decide : 0 < 4) hq
  have qpos : (0 : ℝ) < q := by exact_mod_cast hqpos
  have qfour : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have count := largeCurrent_card hqpos j
    (α := 5/6) (by norm_num) (by norm_num) total energy
  have included : (Finset.univ.filter fun i => (5/6 : ℝ) / (q : ℝ) ≤ j i) ⊆
      (Finset.univ.filter fun i =>
        Separated (1 / (2 * (4 * (q : ℝ) - 2) ^ 2)) R (flipped i)) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, separated_of_gap ?_⟩
    have denom : 0 < 2 * (4 * (q : ℝ) - 2) ^ 2 := by
      have : 0 < 4 * (q : ℝ) - 2 := by linarith
      positivity
    have geom : ((7/2 : ℝ) * q) ^ 2 ≤ (4 * (q : ℝ) - 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (5/6 : ℝ) / (q : ℝ)) hi' 2
    calc
      1 / (2 * (4 * (q : ℝ) - 2) ^ 2) * (R + flipped i) <
          1 / (2 * (4 * (q : ℝ) - 2) ^ 2) * 4 := by
        exact mul_lt_mul_of_pos_left (by linarith [hflipped i]) (by positivity)
      _ = 2 / (4 * (q : ℝ) - 2) ^ 2 := by
        field_simp [show 4 * (q : ℝ) - 2 ≠ 0 by linarith]
        norm_num
      _ ≤ 2 / (((7/2 : ℝ) * q) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) geom
      _ < (((5/6 : ℝ) / (q : ℝ)) ^ 2) / 4 := by
        field_simp [qpos.ne']
        nlinarith [sq_pos_of_pos qpos]
      _ ≤ |R - flipped i| := (div_le_div_of_nonneg_right hsq (by norm_num)).trans (hgap i)
  have hcards : (↑(Finset.univ.filter fun i => (5/6 : ℝ) / (q : ℝ) ≤ j i).card : ℝ) ≤
      ↑(Finset.univ.filter fun i =>
        Separated (1 / (2 * (4 * (q : ℝ) - 2) ^ 2)) R (flipped i)).card := by
    exact_mod_cast Finset.card_le_card included
  norm_num at count
  linarith

/-- The padded family has at least `q/32` separated bit flips throughout its precision band. -/
theorem paddedWitness_card {q : ℕ} (hq : 0 < q) (j : Fin q → ℝ)
    (R ε : ℝ) (flipped : Fin q → ℝ)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1 / (16 * (q : ℝ) ^ 2))
    (total : ∑ i, j i = 1) (energy : ∑ i, j i ^ 2 ≤ 2 / (q : ℝ))
    (hR : R ≤ 2) (hflipped : ∀ i, flipped i ≤ 2)
    (hgap : ∀ i, j i ^ 2 / 2 ≤ |R - flipped i|) :
    (q : ℝ) / 32 ≤
      ((Finset.univ.filter fun i => Separated ε R (flipped i)).card : ℝ) := by
  classical
  have qpos : (0 : ℝ) < q := by exact_mod_cast hq
  have count := largeCurrent_card hq j (α := 3/4) (by norm_num) (by norm_num) total energy
  have included : (Finset.univ.filter fun i => (3/4 : ℝ) / (q : ℝ) ≤ j i) ⊆
      (Finset.univ.filter fun i => Separated ε R (flipped i)) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, separated_of_gap ?_⟩
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4 : ℝ) / (q : ℝ)) hi' 2
    calc
      ε * (R + flipped i) ≤ ε * 4 := mul_le_mul_of_nonneg_left (by linarith [hflipped i]) he₀
      _ ≤ (1 / (16 * (q : ℝ) ^ 2)) * 4 := mul_le_mul_of_nonneg_right he₁ (by norm_num)
      _ < ((((3/4 : ℝ) / (q : ℝ)) ^ 2) / 2) := by
        field_simp [qpos.ne']
        nlinarith [sq_pos_of_pos qpos]
      _ ≤ |R - flipped i| := (div_le_div_of_nonneg_right hsq (by norm_num)).trans (hgap i)
  have hcards : (↑(Finset.univ.filter fun i => (3/4 : ℝ) / (q : ℝ) ≤ j i).card : ℝ) ≤
      ↑(Finset.univ.filter fun i => Separated ε R (flipped i)).card := by
    exact_mod_cast Finset.card_le_card included
  norm_num at count
  linarith

/-- A single rank-one solve gives the squared-current resistance gap in either flip direction. -/
theorem current_gap_of_rankOne_solve {V : Type*} [AddCommGroup V] [Module ℝ V]
    (low : V ≃ₗ[ℝ] V) (edge read : V →ₗ[ℝ] ℝ) (dir src high : V) (β : ℝ)
    (hβ : 0 < β) (hr : 0 ≤ edge (low.symm dir)) (hr' : β * edge (low.symm dir) ≤ 1)
    (reciprocity : read (low.symm dir) = edge (low.symm src))
    (solve : low high + (β * edge high) • dir = src) :
    (β * edge (low.symm src)) ^ 2 / (4 * β) ≤ |read (low.symm src) - read high| ∧
      (2 * β * edge high) ^ 2 / (4 * β) ≤ |read high - read (low.symm src)| := by
  obtain ⟨voltage, drop⟩ := rankOne_drop low edge read dir src high β hβ hr reciprocity solve
  obtain ⟨lowCurrent, highCurrent⟩ :=
    drop_ge_both_currents (d := edge (low.symm src)) hβ hr hr'
  rw [← drop] at lowCurrent highCurrent
  rw [← voltage] at highCurrent
  rw [abs_sub_comm (read high) (read (low.symm src))]
  exact ⟨lowCurrent.trans (le_abs_self _), highCurrent.trans (le_abs_self _)⟩

/-- For each flipped edge, use the solution from the input side to compute its current. -/
theorem current_gaps_of_solves {V : Type*} [AddCommGroup V] [Module ℝ V]
    {q : ℕ} (low : Fin q → V ≃ₗ[ℝ] V) (edge : Fin q → V →ₗ[ℝ] ℝ)
    (read : V →ₗ[ℝ] ℝ) (dir high : Fin q → V) (src : V) (currentHigh : Fin q → Bool)
    (β R : ℝ) (flip : Fin q → ℝ) (hβ : 0 < β)
    (hr : ∀ i, 0 ≤ edge i ((low i).symm (dir i)))
    (hr' : ∀ i, β * edge i ((low i).symm (dir i)) ≤ 1)
    (reciprocity : ∀ i, read ((low i).symm (dir i)) = edge i ((low i).symm src))
    (solve : ∀ i, low i (high i) + (β * edge i (high i)) • dir i = src)
    (readouts : ∀ i, if currentHigh i then (read (high i), read ((low i).symm src)) = (R, flip i)
      else (read ((low i).symm src), read (high i)) = (R, flip i)) :
    ∀ i, (if currentHigh i then 2 * β * edge i (high i)
          else β * edge i ((low i).symm src)) ^ 2 / (4 * β) ≤ |R - flip i| := by
  intro i
  have bounds := current_gap_of_rankOne_solve (low i) (edge i) read (dir i) src (high i)
    β hβ (hr i) (hr' i) (reciprocity i) (solve i)
  have outputs := readouts i
  cases hi : currentHigh i
  · simp [hi] at outputs ⊢
    rw [← outputs.1, ← outputs.2]
    exact bounds.1
  · simp [hi] at outputs ⊢
    rw [← outputs.1, ← outputs.2]
    exact bounds.2

/-- The padded witness count follows from the low and high solves for the same single flips. -/
theorem paddedWitness_card_of_solves {V : Type*} [AddCommGroup V] [Module ℝ V]
    {q : ℕ} (hq : 0 < q) (low : Fin q → V ≃ₗ[ℝ] V)
    (edge : Fin q → V →ₗ[ℝ] ℝ) (read : V →ₗ[ℝ] ℝ)
    (dir high : Fin q → V) (src : V) (currentHigh : Fin q → Bool)
    (R ε : ℝ) (flip : Fin q → ℝ)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1 / (16 * (q : ℝ) ^ 2))
    (hR : R ≤ 2) (hflip : ∀ i, flip i ≤ 2)
    (hr : ∀ i, 0 ≤ edge i ((low i).symm (dir i)))
    (hr' : ∀ i, edge i ((low i).symm (dir i)) ≤ 2)
    (reciprocity : ∀ i, read ((low i).symm (dir i)) = edge i ((low i).symm src))
    (solve : ∀ i, low i (high i) + ((1 / 2 : ℝ) * edge i (high i)) • dir i = src)
    (readouts : ∀ i, if currentHigh i then (read (high i), read ((low i).symm src)) = (R, flip i)
      else (read ((low i).symm src), read (high i)) = (R, flip i))
    (flow : ∑ i, (if currentHigh i then edge i (high i)
                  else (1 / 2 : ℝ) * edge i ((low i).symm src)) = 1)
    (energy : ∑ i, (if currentHigh i then edge i (high i)
                  else (1 / 2 : ℝ) * edge i ((low i).symm src)) ^ 2 ≤ 2 / (q : ℝ)) :
    (q : ℝ) / 32 ≤
      ((Finset.univ.filter fun i => Separated ε R (flip i)).card : ℝ) := by
  refine paddedWitness_card hq _ R ε flip he₀ he₁ flow energy hR hflip ?_
  have gap := current_gaps_of_solves low edge read dir high src currentHigh (1 / 2) R flip
    (by norm_num) hr (fun i => by linarith [hr' i]) reciprocity solve readouts
  intro i
  norm_num at gap
  simpa using gap i

end QuantumAlgorithmResearch.SinglePairResistance

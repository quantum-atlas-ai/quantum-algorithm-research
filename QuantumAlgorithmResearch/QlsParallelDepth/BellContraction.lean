module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt

/-!

Finite-coordinate contraction of one or more normalized Bell bridges.
-/

@[expose] public section

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Entry of a maximally entangled vector with a prescribed diagonal amplitude. -/
def bellEntry (a : ℂ) (x y : I) : ℂ := if y = x then a else 0

/-- A Bell ket and bra joining the output of U to the input of V. -/
noncomputable def bellClose (a : ℂ) (V U : Matrix I I ℂ) : Matrix I I ℂ :=
  fun y x => ∑ i : I, ∑ j : I, ∑ k : I,
    star (bellEntry a i j) * bellEntry a j k * V y k * U i x

/-- Direct contraction preserves the ordered product and multiplies it by |a|². -/
theorem bellClose_eq_smul (a : ℂ) (V U : Matrix I I ℂ) :
    bellClose a V U = (star a * a) • (V * U) := by
  apply Matrix.ext
  intro y x
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  change (∑ i : I, ∑ j : I, ∑ k : I,
      star (bellEntry a i j) * bellEntry a j k * V y k * U i x) = _
  apply Finset.sum_congr rfl
  intro i _
  have hinner (j : I) :
      (∑ k : I, star (bellEntry a i j) * bellEntry a j k * V y k * U i x) =
      star (bellEntry a i j) * a * V y j * U i x := by
    calc
      _ = ∑ k : I, if k = j then star (bellEntry a i j) * a * V y j * U i x else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k = j
        · subst k
          simp [bellEntry]
        · simp [bellEntry, h]
      _ = _ := by simp
  simp_rw [hinner]
  calc
    _ = ∑ j : I, if j = i then star a * a * V y i * U i x else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [bellEntry]
      · simp [bellEntry, h]
    _ = _ := by simp [mul_assoc]

/-- The unit Bell vector has diagonal amplitude one over the square root of the dimension. -/
noncomputable def normalizedBellAmp (I : Type) [Fintype I] : ℂ :=
  ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ)⁻¹

/-- A normalized bridge contributes one inverse dimension at the amplitude level. -/
theorem normalized_bellClose (V U : Matrix I I ℂ) :
    bellClose (normalizedBellAmp I) V U =
      ((Fintype.card I : ℂ)⁻¹) • (V * U) := by
  rw [bellClose_eq_smul]
  congr 1
  simp only [normalizedBellAmp, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- Two physically contracted bridges preserve the noncommutative three-segment order. -/
theorem three_segments (W V U : Matrix I I ℂ) :
    bellClose (normalizedBellAmp I) W (bellClose (normalizedBellAmp I) V U) =
      ((Fintype.card I : ℂ)⁻¹) ^ 2 • (W * (V * U)) := by
  rw [normalized_bellClose, normalized_bellClose, Matrix.mul_smul, smul_smul, pow_two]

end QuantumAlgorithmResearch.QlsParallelDepth

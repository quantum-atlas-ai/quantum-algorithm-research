module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Preparation-oracle pairs and the arithmetic cutoff estimate for G14 -/

@[expose] public section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The real plane rotation, interpreted as a complex preparation matrix. -/
def planeRotation (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

/-- A point on the real unit circle defines a legal preparation completion. -/
theorem planeRotation_unitary {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    planeRotation c s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.conj_ofReal] <;>
    ring_nf <;> first | exact hc | simpa only [add_comm] using hc

/-- Cosine of the preparation rotation for the reciprocal condition ratio. -/
noncomputable def g14Cos (χ : ℝ) : ℝ := χ / Real.sqrt (1 + χ ^ 2)

/-- Sine of the preparation rotation for the reciprocal condition ratio. -/
noncomputable def g14Sin (χ : ℝ) : ℝ := 1 / Real.sqrt (1 + χ ^ 2)

/-- The two nearby unitary completions have opposite signed rotations. -/
noncomputable def g14Completion (χ : ℝ) (side : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  planeRotation (g14Cos χ) (if side then g14Sin χ else -g14Sin χ)

/-- Both preparations are unitary on the entire register, including the unused column. -/
theorem g14Completion_unitary (χ : ℝ) (side : Bool) :
    g14Completion χ side ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold g14Completion
  apply planeRotation_unitary
  have hp : 0 < 1 + χ ^ 2 := by positivity
  have h : g14Cos χ ^ 2 + g14Sin χ ^ 2 = 1 := by
    rw [g14Cos, g14Sin, div_pow, div_pow, Real.sq_sqrt hp.le, one_pow, ← add_div,
      add_comm (χ ^ 2) 1, div_self hp.ne']
  cases side <;> simpa using h

/-- The same bound controls forward calls and calls to the literal adjoints. -/
theorem g14Completion_distance {χ : ℝ} (hχ : 0 < χ) :
    ‖g14Completion χ true - g14Completion χ false‖ ≤ 2 / χ ∧
      ‖(g14Completion χ true)ᴴ - (g14Completion χ false)ᴴ‖ ≤ 2 / χ := by
  have hD : g14Completion χ true - g14Completion χ false =
      ((2 * g14Sin χ : ℝ) : ℂ) • planeRotation 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g14Completion, planeRotation, Matrix.smul_apply, Complex.ofReal_mul] <;> ring
  have hU : planeRotation 0 1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    planeRotation_unitary (by norm_num)
  have hSin : 0 ≤ g14Sin χ := by unfold g14Sin; positivity
  have hRadius : χ ≤ Real.sqrt (1 + χ ^ 2) := by
    apply (Real.le_sqrt hχ.le (by positivity)).2
    linarith
  have hF : ‖g14Completion χ true - g14Completion χ false‖ ≤ 2 / χ := by
    rw [hD, norm_smul, CStarRing.norm_of_mem_unitary hU, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) hSin), g14Sin, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hχ hRadius
  refine ⟨hF, ?_⟩
  rw [← Matrix.conjTranspose_sub, ← Matrix.star_eq_conjTranspose, norm_star]
  exact hF

/-- The reference filter has singular gains one and `χ` on its two axes. -/
def relativeFilter (χ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), (χ : ℂ)]

/-- Preparing from source zero and applying the reference filter yields
equal magnitudes on both axes with opposite relative signs on the second. -/
theorem g14Completion_filtered (χ : ℝ) :
    (relativeFilter χ * g14Completion χ true) *ᵥ ![1, 0] =
        ![(g14Cos χ : ℂ), (g14Cos χ : ℂ)] ∧
      (relativeFilter χ * g14Completion χ false) *ᵥ ![1, 0] =
        ![(g14Cos χ : ℂ), -(g14Cos χ : ℂ)] := by
  have hg : (χ : ℂ) * (g14Sin χ : ℂ) = (g14Cos χ : ℂ) := by
    norm_cast
    unfold g14Sin g14Cos
    ring
  constructor <;> funext i <;> fin_cases i <;>
    simp [relativeFilter, g14Completion, planeRotation, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, hg]

/-- For the two actual preparation completions, the two filtered rays are
orthogonal, with no small-angle approximation. -/
theorem g14Completion_filtered_orthogonal (χ : ℝ) :
    (star ((relativeFilter χ * g14Completion χ true) *ᵥ ![1, 0])) ⬝ᵥ
        ((relativeFilter χ * g14Completion χ false) *ᵥ ![1, 0]) = 0 := by
  rw [(g14Completion_filtered χ).1, (g14Completion_filtered χ).2]
  simp [dotProduct, Fin.sum_univ_two]

/-- Convert prefix distinguishability and a Markov tail to an expected-query bound.
The integral cap is a floor and may be zero. For integer query counts, the
cutoff tail uses `cap + 1`, including at cap zero. -/
theorem g14OracleLower {χ gap queries : ℝ} (hχ : 0 < χ) (hgap : 0 < gap)
    (hprefix : ∀ cap : ℕ, gap ≤ 2 / χ * (cap : ℝ) + 2 * queries / ((cap : ℝ) + 1)) :
    gap ^ 2 * χ / 16 ≤ queries := by
  let x := gap * χ / 4
  let cap := ⌊x⌋₊
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hcap : (cap : ℝ) ≤ x := Nat.floor_le hx
  have hnext : x < (cap : ℝ) + 1 := Nat.lt_floor_add_one x
  have hden : 0 < (cap : ℝ) + 1 := by positivity
  have hfirst : 2 / χ * (cap : ℝ) ≤ gap / 2 := by
    calc
      _ ≤ 2 / χ * x := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = _ := by dsimp [x]; field_simp; norm_num
  have htail : gap / 2 ≤ 2 * queries / ((cap : ℝ) + 1) :=
    by linarith [hprefix cap, hfirst]
  have hbudget := (le_div_iff₀ hden).1 htail
  have hfloor := mul_le_mul_of_nonneg_left hnext.le (show 0 ≤ gap / 2 by positivity)
  dsimp [x] at hfloor
  nlinarith only [hbudget, hfloor]

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

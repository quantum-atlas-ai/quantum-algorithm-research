module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatCone

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatCone

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

private theorem heat_pairing_le (u v ζ : ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ((star u) * (ζ * Complex.I * (c : ℂ)) * v).re ≤
      ‖u‖ * ‖ζ‖ * c * ‖v‖ :=
  (Complex.re_le_norm _).trans_eq (by
    simp only [norm_mul, Complex.star_def, Complex.norm_conj, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg hc]
    ring)

/-- The two-level form at one heat-conjugation time in the left
logarithmic derivative. The off-diagonal entries are
\(\zeta i x d e^{bd}\) and \(-\zeta i x d e^{-bd}\), coming from
the flip commutator at gap \(d\). The diagonal Hermitian drift is
\(-\operatorname{Re}(\zeta)d\) on the excited level. -/
theorem two_level_heat_tangent_form_le (ζ : ℂ) (x d b : ℝ)
    (hζ : 0 < ζ.re) (hx : 0 ≤ x) (hd : 0 ≤ d) (f : Fin 2 → ℂ) :
    ((star (f 0)) * (ζ * Complex.I * ((x * d * Real.exp (b * d) : ℝ) : ℂ)) * f 1 +
      (star (f 1)) * ((-ζ) * Complex.I * ((x * d * Real.exp (-(b * d)) : ℝ) : ℂ)) * f 0).re -
      ζ.re * (d * ‖f 1‖ ^ 2) ≤
      (2 * d * (Real.exp |b * d|) ^ 2) * (ζ.re + ζ.im ^ 2 / ζ.re) * x ^ 2 *
        (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) := by
  let cap := Real.exp |b * d|
  let gap (i j : Fin 2) : ℝ := if i = 1 ∧ j = 0 then d else 0
  let D (i : Fin 2) : ℝ := if i = 1 then d else 0
  have hgap (i j : Fin 2) : 0 ≤ gap i j := by
    unfold gap
    split
    · exact hd
    · exact le_rfl
  have hout (i : Fin 2) : (∑ j, gap i j) ≤ 2 * D i := by
    fin_cases i
    · norm_num [gap, D, Fin.sum_univ_two]
    · norm_num [gap, D, Fin.sum_univ_two]
      linarith
  have hin (j : Fin 2) : (∑ i, gap i j * cap ^ 2) ≤ d * cap ^ 2 := by
    fin_cases j
    · norm_num [gap, Fin.sum_univ_two]
    · norm_num [gap, Fin.sum_univ_two]
      exact mul_nonneg hd (sq_nonneg _)
  have hform :=
    heat_parameter_form_le gap (fun _ _ => cap) D (fun i => ‖f i‖)
      ζ x (d * cap ^ 2) 0 hζ le_rfl hgap hout hin
  have hcap : 0 ≤ cap := (Real.exp_pos _).le
  have hform' :
      d * (2 * (‖ζ‖ * x) * cap * ‖f 1‖ * ‖f 0‖) - ζ.re * (d * ‖f 1‖ ^ 2) ≤
        (2 * (d * cap ^ 2)) * (ζ.re + ζ.im ^ 2 / ζ.re) * x ^ 2 *
          (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) := by
    simpa [Fin.sum_univ_two, gap, D, abs_of_nonneg hcap,
      abs_of_nonneg (norm_nonneg (f 0)), abs_of_nonneg (norm_nonneg (f 1))] using hform
  have hweight (t : ℝ) (ht : t ≤ |b * d|) : x * d * Real.exp t ≤ x * d * cap :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (mul_nonneg hx hd)
  have hplus :=
    (heat_pairing_le (f 0) (f 1) ζ (x * d * Real.exp (b * d))
      (mul_nonneg (mul_nonneg hx hd) (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hweight _ (le_abs_self _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))
  have hminus :=
    (heat_pairing_le (f 1) (f 0) (-ζ) (x * d * Real.exp (-(b * d)))
      (mul_nonneg (mul_nonneg hx hd) (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hweight _ (neg_le_abs _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))
  rw [norm_neg] at hminus
  rw [Complex.add_re]
  calc
    _ ≤ (‖f 0‖ * ‖ζ‖ * (x * d * cap) * ‖f 1‖ +
          ‖f 1‖ * ‖ζ‖ * (x * d * cap) * ‖f 0‖) - ζ.re * (d * ‖f 1‖ ^ 2) :=
      sub_le_sub_right (add_le_add hplus hminus) _
    _ = d * (2 * (‖ζ‖ * x) * cap * ‖f 1‖ * ‖f 0‖) - ζ.re * (d * ‖f 1‖ ^ 2) := by
      ring
    _ ≤ _ := hform'.trans_eq (by simp only [cap]; ring)

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

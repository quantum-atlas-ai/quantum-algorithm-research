module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

@[expose] public section

/-!
# Scalar lower bound for the two-site ZZ zero-node witness

The separate full-source calculation identifies q, d and the quotient below
with the physical relative form deficit. This module checks the scalar
lower bound; it does not formalize that Bohr-Gram matrix identification.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def singleNodeZZq (β : ℝ) : ℝ := Real.exp (-(β^2))*Real.cosh β
noncomputable def singleNodeZZd (β : ℝ) : ℝ := Real.exp (-2*β^2)

/-- A uniform strictly quadratic deficit on the physical tenth window
(and in fact whenever β² ≤ 1/8). The quotient is (G-Q)/G for the XI input
in the two-site ZZ calculation. -/
theorem singleNodeZZ_scalar_relative_deficit_ge (β : ℝ) (hβ : β^2 ≤ 1/8) :
    β^2/3 ≤ (singleNodeZZq β-singleNodeZZd β)/(1+2*singleNodeZZq β-singleNodeZZd β) := by
  let s := β^2
  have hs : 0 ≤ s := sq_nonneg _
  have hcap : s ≤ (1/8 : ℝ) := hβ
  let q := singleNodeZZq β
  let d := singleNodeZZd β
  have hqlo : Real.exp (-s) ≤ q := by
    change Real.exp (-s) ≤ Real.exp (-s)*Real.cosh β
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh β) (Real.exp_pos (-s)).le
  have hqu : q ≤ 1 := by
    calc
      _ ≤ Real.exp (-s)*Real.exp (s/2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq β) (Real.exp_pos _).le
      _ = Real.exp (-s/2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hqpos : 0 < q := (Real.exp_pos _).trans_le hqlo
  have hdpos : 0 < d := Real.exp_pos _
  have hdu : d ≤ 1 := Real.exp_le_one_iff.mpr (by change -2*s ≤ 0; linarith)
  have hdlo : 1-2*s ≤ d := by
    change 1-2*s ≤ Real.exp (-2*s)
    linarith [Real.add_one_le_exp (-2*s)]
  have hden : 0 < 1+2*q-d := by linarith
  have hdenup : 1+2*q-d ≤ 2+2*s := by linarith
  have hexp : Real.exp (-s) = d*Real.exp s := by
    change Real.exp (-s) = Real.exp (-2*s)*Real.exp s
    rw [← Real.exp_add]; congr 1; ring
  have hprod := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hdpos.le
  have hnum : (1-2*s)*s ≤ q-d := by
    rw [hexp] at hqlo
    nlinarith [mul_le_mul_of_nonneg_right hdlo hs]
  change s/3 ≤ (q-d)/(1+2*q-d)
  apply (le_div_iff₀ hden).mpr
  have hdenmul := mul_le_mul_of_nonneg_left hdenup (show 0 ≤ s/3 by positivity)
  nlinarith [mul_nonneg hs (show 0 ≤ 1-8*s by linarith)]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

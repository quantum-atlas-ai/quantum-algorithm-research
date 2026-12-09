import QuantumAlgorithmResearch.DenseHistory.WeightedReadout
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators
/-! Actual block-diagonal clock readout, including arbitrary off-diagonal clock
coherences. These algebraic identities do not construct a history state, provide
a quadrature rule, or assert an algorithmic resource improvement. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

variable {C I : Type*} [Fintype C] [DecidableEq C]
  [Fintype I] [DecidableEq I]

/-- A block-diagonal observable reads only the same-clock blocks of an arbitrary
matrix. The register order is the data basis followed by the clock, `I × C`. -/
theorem clock_readout_trace {C I : Type*} [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I] (O : C → Matrix I I ℂ)
    (ρ : Matrix (I × C) (I × C) ℂ) :
    Matrix.trace (Matrix.blockDiagonal O * ρ) =
      ∑ j, Matrix.trace (O j * (ρ.submatrix (fun a => (a,j)) (fun b => (b,j)))) := by
  have hd (i : I) (j : C) :
      (Matrix.blockDiagonal O * ρ) (i,j) (i,j) =
        (O j * (ρ.submatrix (fun a => (a,j)) (fun b => (b,j)))) i i := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply, Matrix.submatrix_apply, ite_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hd]
  exact Finset.sum_comm

/-- Real observable readout on the actual clock-and-data matrix. -/
noncomputable def clockReadout (O : C → Matrix I I ℂ)
    (ρ : Matrix (I × C) (I × C) ℂ) : ℝ :=
  (Matrix.trace (Matrix.blockDiagonal O * ρ)).re

/-- Taking the real part preserves the finite block-readout identity. -/
theorem clock_readout_eq_sum (O : C → Matrix I I ℂ)
    (ρ : Matrix (I × C) (I × C) ℂ) :
    clockReadout O ρ =
      ∑ j, (Matrix.trace (O j * (ρ.submatrix (fun a => (a,j)) (fun b => (b,j))))).re := by
  unfold clockReadout
  rw [clock_readout_trace, Complex.re_sum]

/-- Explicit same-clock expectation identities connect an actual matrix readout
to the finite weighted estimator. No normalization is implicitly supplied. -/
theorem clock_readout_eq_weighted (O : C → Matrix I I ℂ)
    (ρ : Matrix (I × C) (I × C) ℂ) (w f : C → ℝ)
    (hblocks : ∀ j,
      (Matrix.trace (O j * (ρ.submatrix (fun a => (a,j)) (fun b => (b,j))))).re = w j * f j) :
    clockReadout O ρ = weightedReadout w f := by
  rw [clock_readout_eq_sum]
  exact Finset.sum_congr rfl (fun j _ => hblocks j)

/-- Local expectation error controls the actual block-diagonal readout even when
either clock matrix contains off-diagonal coherences. -/
theorem clock_readout_error (O : C → Matrix I I ℂ)
    (ρ σ : Matrix (I × C) (I × C) ℂ) (w f g e : C → ℝ)
    (hρ : ∀ j,
      (Matrix.trace (O j * (ρ.submatrix (fun a => (a,j)) (fun b => (b,j))))).re = w j * f j)
    (hσ : ∀ j,
      (Matrix.trace (O j * (σ.submatrix (fun a => (a,j)) (fun b => (b,j))))).re = w j * g j)
    (hw : ∀ j, 0 ≤ w j) (hfg : ∀ j, |f j - g j| ≤ e j) :
    |clockReadout O ρ - clockReadout O σ| ≤ weightedReadout w e := by
  rw [clock_readout_eq_weighted O ρ w f hρ,
    clock_readout_eq_weighted O σ w g hσ]
  exact weighted_readout_error w f g e hw hfg

/-- An integral-unit budget for the actual clock readout. Quadrature and final
estimation accuracy are supplied obligations; local error is derived from the
same-clock blocks and multiplied by the physical duration. -/
theorem clock_integral_readout_error_budget (O : C → Matrix I I ℂ)
    (ρ σ : Matrix (I × C) (I × C) ℂ) (w f g e : C → ℝ)
    (T J estimate εq εa : ℝ)
    (hρ : ∀ j,
      (Matrix.trace (O j * (ρ.submatrix (fun a => (a,j)) (fun b => (b,j))))).re = w j * f j)
    (hσ : ∀ j,
      (Matrix.trace (O j * (σ.submatrix (fun a => (a,j)) (fun b => (b,j))))).re = w j * g j)
    (hw : ∀ j, 0 ≤ w j) (hT : 0 ≤ T)
    (hfg : ∀ j, |f j - g j| ≤ e j)
    (hq : |J - T * clockReadout O ρ| ≤ εq)
    (ha : |estimate - clockReadout O σ| ≤ εa) :
    |J - T * estimate| ≤ εq + T * (weightedReadout w e + εa) := by
  rw [clock_readout_eq_weighted O ρ w f hρ] at hq
  rw [clock_readout_eq_weighted O σ w g hσ] at ha
  exact integral_readout_error_budget w f g e T J estimate εq εa hw hT hfg hq ha

end QuantumAlgorithmResearch.DenseHistory

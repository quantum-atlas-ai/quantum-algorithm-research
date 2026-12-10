module

public import QuantumAlgorithmResearch.Concepts.DissipativeDynamics.DarkLyapunovMetric
public import QuantumAlgorithmResearch.Concepts.DissipativeDynamics.CayleyDissipation
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The exact cubic residual for a separated two-frequency loss -/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkLyapunovMetric

open Matrix QuantumAlgorithmResearch.LCHSNormalizedPreparation
open scoped ComplexOrder

/-- The two separated imaginary frequencies. -/
abbrev weakK : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, Complex.I]

/-- The full centered loss. -/
abbrev weakZ (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, e; e, e]

/-- The diagonal comparison loss. -/
abbrev weakD (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, e]

/-- The linear metric correction. -/
abbrev weakX (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -2 * Complex.I * e; 2 * Complex.I * e, 0]

/-- The quadratic metric correction. -/
abbrev weakY (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -2 * e ^ 2; -2 * e ^ 2, 0]

/-- The sum of the identity and both corrections. -/
abbrev weakP (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := 1 + weakX e + weakY e

private theorem weakK_skew : weakKᴴ = -weakK := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weakK, Matrix.conjTranspose_apply, Complex.conj_I]

private theorem weakZ_hermitian (ε : ℝ) : (weakZ ε)ᴴ = weakZ ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weakZ, Matrix.conjTranspose_apply]

private theorem weakX_commutator (e : ℂ) :
    weakX e * weakK - weakK * weakX e =
      (weakZ e - weakD e) + (weakZ e - weakD e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weakX, weakK, weakZ, weakD] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem weakY_commutator (e : ℂ) :
    weakY e * weakK - weakK * weakY e = weakZ e * weakX e + weakX e * weakZ e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weakY, weakK, weakZ, weakX] <;> ring

/-- For the actual centered two-frequency generator the corrected energy has
an exactly cubic remainder, even though the original off-diagonal loss is linear. -/
theorem weak_loss_centered_energy_cubic (ε : ℝ) :
    (weakK - weakZ ε)ᴴ * weakP ε + weakP ε * (weakK - weakZ ε) =
      !![4 * (ε : ℂ) ^ 3, 2 * (ε : ℂ) ^ 3;
        2 * (ε : ℂ) ^ 3, 4 * (ε : ℂ) ^ 3 - 2 * (ε : ℂ)] := by
  rw [show weakP ε = 1 + weakX ε + weakY ε from rfl,
    twice_corrected_energy_identity weakK (weakZ ε) (weakD ε) (weakX ε) (weakY ε)
      weakK_skew (weakZ_hermitian ε) (weakX_commutator ε) (weakY_commutator ε)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weakZ, weakD, weakY] <;> ring

/-- A positive corrected metric and the residual loss comparison certify
the actual centered spectrum of this two-frequency family. -/
theorem weak_loss_centered_spectrum (ε c : ℝ)
    (hp : (weakP ε).PosDef)
    (hresidual : (weakD ε + (1 / 2 : ℂ) •
      (weakZ ε * weakY ε + weakY ε * weakZ ε) - (c : ℂ) • weakP ε).PosSemidef) :
    ∀ z ∈ spectrum ℂ (weakK - weakZ ε), z.re ≤ -c :=
  corrected_metric_spectrum_re_le weakK (weakZ ε) (weakD ε) (weakX ε) (weakY ε)
    weakK_skew (weakZ_hermitian ε) (weakX_commutator ε) (weakY_commutator ε) hp c hresidual

/-- Extra loss on the second coordinate. -/
abbrev addedLoss : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1 / 4]

private theorem addedLoss_hermitian : addedLossᴴ = addedLoss := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [addedLoss, Matrix.conjTranspose_apply]

/-- Adding a quarter of loss on the second coordinate leaves the exact
linear and quadratic metric corrections in the off-diagonal residual. -/
theorem weak_added_loss_energy (ε : ℝ) :
    let A := weakK - weakZ ε
    let P := weakP ε
    ((A - addedLoss)ᴴ * P + P * (A - addedLoss)) - (Aᴴ * P + P * A) =
      !![0, (Complex.I * (ε : ℂ) + (ε : ℂ) ^ 2) / 2;
        (-Complex.I * (ε : ℂ) + (ε : ℂ) ^ 2) / 2, -1 / 2] := by
  dsimp only
  have h := structured_added_loss_energy (weakK - weakZ ε) (weakP ε) 0 addedLoss
    (by simp) addedLoss_hermitian
  simp only [add_zero, mul_zero, zero_mul, sub_zero] at h
  rw [h, show weakP ε - 1 = weakX ε + weakY ε by
    change (1 + weakX ε + weakY ε) - 1 = _
    abel]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [addedLoss, weakX, weakY] <;> ring

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkLyapunovMetric

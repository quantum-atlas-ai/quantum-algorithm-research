module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.EvenTimeKmsAlgebra

@[expose] public section

/-!
# The two-sided even-time deviation in the same KMS norm

The exact identity controls both signs of the deviation. The lower estimate
uses nonnegativity of a squared KMS difference; no small-time premise occurs.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- The same exact cancellation also bounds the negative even-time deviation. -/
theorem kmsNorm_commutator_even_lower {ρ : Operator D} (hρ : ρ.PosDef)
    (Q W Y : Operator D) (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) :
    kmsNorm ρ (Q * Y - Y * Q) ^ 2 -
        ((‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2) *
          kmsNorm ρ (W * Y * Wᴴ - Wᴴ * Y * W) ^ 2 ≤
      (kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 := by
  let Z := W * Y * Wᴴ - Wᴴ * Y * W
  have hid := kmsNorm_commutator_even_identity ρ Q W Y hW hWr hQW
  have hy := sq_nonneg (kmsNorm ρ (Q * Z - Z * Q))
  rw [kmsNorm_sq_sub_even] at hy
  have hl : kmsNorm ρ (Q * Z) ^ 2 ≤ ‖sharp ρ Q‖ ^ 2 * kmsNorm ρ Z ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀
      (show 0 ≤ kmsNorm ρ (Q * Z) from Real.sqrt_nonneg _)
      (kmsNorm_mul_left_le_sharp hρ Q Z) 2
  have hr : kmsNorm ρ (Z * Q) ^ 2 ≤ ‖flat ρ Q‖ ^ 2 * kmsNorm ρ Z ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀
      (show 0 ≤ kmsNorm ρ (Z * Q) from Real.sqrt_nonneg _)
      (kmsNorm_mul_right_le_flat hρ Q Z) 2
  change _ - _ = -(kmsInner ρ (Q * Z) (Z * Q)).re at hid
  change _ - _ * kmsNorm ρ Z ^ 2 ≤ _
  nlinarith only [hid, hy, hl, hr]

/-- Absolute even-time deviation, before physical group and incidence bounds. -/
theorem kmsNorm_commutator_even_abs_sub_le {ρ : Operator D} (hρ : ρ.PosDef)
    (Q W Y : Operator D) (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) :
    |(kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 -
      kmsNorm ρ (Q * Y - Y * Q) ^ 2| ≤
        ((‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2) *
          kmsNorm ρ (W * Y * Wᴴ - Wᴴ * Y * W) ^ 2 := by
  have hl := kmsNorm_commutator_even_lower hρ Q W Y hW hWr hQW
  have hu := kmsNorm_commutator_even_le hρ Q W Y hW hWr hQW
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian

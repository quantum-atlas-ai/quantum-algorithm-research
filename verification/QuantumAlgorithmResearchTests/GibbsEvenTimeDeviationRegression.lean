import QuantumAlgorithmResearch.GibbsParentHamiltonian.EvenTimeKmsDeviation

/-! Both signs of the same-weight even-time error and its zero-displacement boundary. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : ℕ}

example {ρ : Operator D} (hρ : ρ.PosDef) (Q W Y : Operator D)
    (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) :
    kmsNorm ρ (Q * Y - Y * Q) ^ 2 -
        ((‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2) *
          kmsNorm ρ (W * Y * Wᴴ - Wᴴ * Y * W) ^ 2 ≤
      (kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 :=
  kmsNorm_commutator_even_lower hρ Q W Y hW hWr hQW

example {ρ : Operator D} (hρ : ρ.PosDef) (Q W Y : Operator D)
    (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) :
    |(kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 -
      kmsNorm ρ (Q * Y - Y * Q) ^ 2| ≤
        ((‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2) *
          kmsNorm ρ (W * Y * Wᴴ - Wᴴ * Y * W) ^ 2 :=
  kmsNorm_commutator_even_abs_sub_le hρ Q W Y hW hWr hQW

example {ρ : Operator D} (hρ : ρ.PosDef) (Q W Y : Operator D)
    (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) (hZ : W * Y * Wᴴ - Wᴴ * Y * W = 0) :
    (kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 =
      kmsNorm ρ (Q * Y - Y * Q) ^ 2 := by
  have h := kmsNorm_commutator_even_abs_sub_le hρ Q W Y hW hWr hQW
  have hzero : kmsNorm ρ (0 : Operator D) = 0 := by simp [kmsNorm, kmsInner]
  rw [hZ, hzero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsNorm_commutator_even_lower
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsNorm_commutator_even_abs_sub_le

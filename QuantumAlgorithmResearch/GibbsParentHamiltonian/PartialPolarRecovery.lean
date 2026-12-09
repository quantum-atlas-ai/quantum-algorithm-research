module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PartialPolarScalars
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Quantitative recovery of a gapped partial polar factor

The zero singular sector is retained. All estimates use the same actual
Gibbs weighted Hilbert--Schmidt norm; no density-condition-number bound is
introduced.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Exact Gram matrix of a unitary times a real diagonal matrix. -/
theorem partialPolar_gram_diagonal (U : Operator D) (d : Fin D → ℝ)
    (hU : Uᴴ * U = 1) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)))ᴴ *
        (U * Matrix.diagonal (fun i => (d i : ℂ))) =
      Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
  have hd : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  rw [Matrix.conjTranspose_mul, hd]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  push_cast
  ring

/-- Two product rules, isolating the only scalar-functional-calculus input.
The right side uses commutators of Q and its adjoint. -/
theorem partialPolar_recovery_of_inverse_commutator {ρ : Operator D}
    (hρ : ρ.PosDef) (Q T Y : Operator D) {K : ℝ} (hK : 0 ≤ K)
    (hT : kmsNorm ρ (T * Y - Y * T) ≤
      K * kmsNorm ρ ((Qᴴ * Q) * Y - Y * (Qᴴ * Q))) :
    kmsNorm ρ ((Q * T) * Y - Y * (Q * T)) ≤
      ‖sharp ρ Q‖ * (K * (‖sharp ρ Qᴴ‖ * kmsNorm ρ (Q * Y - Y * Q) +
        ‖flat ρ Q‖ * kmsNorm ρ (Qᴴ * Y - Y * Qᴴ))) +
        ‖flat ρ T‖ * kmsNorm ρ (Q * Y - Y * Q) := by
  have hW : kmsNorm ρ ((Qᴴ * Q) * Y - Y * (Qᴴ * Q)) ≤
      ‖sharp ρ Qᴴ‖ * kmsNorm ρ (Q * Y - Y * Q) +
      ‖flat ρ Q‖ * kmsNorm ρ (Qᴴ * Y - Y * Qᴴ) :=
    kmsNorm_product_commutator_le hρ Qᴴ Q Y
  have hT' : kmsNorm ρ (T * Y - Y * T) ≤ K *
      (‖sharp ρ Qᴴ‖ * kmsNorm ρ (Q * Y - Y * Q) +
      ‖flat ρ Q‖ * kmsNorm ρ (Qᴴ * Y - Y * Qᴴ)) :=
    le_trans hT (mul_le_mul_of_nonneg_left hW hK)
  calc
    _ ≤ ‖sharp ρ Q‖ * kmsNorm ρ (T * Y - Y * T) +
        ‖flat ρ T‖ * kmsNorm ρ (Q * Y - Y * Q) :=
      kmsNorm_product_commutator_le hρ Q T Y
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hT' (norm_nonneg (sharp ρ Q))) le_rfl



/-- A unitary and its nonnegative, uniformly gapped diagonal singular
values recover the exact supported phase in the Gibbs norm. -/
theorem partialPolar_gibbs_recovery (lam d : Fin D → ℝ) (β m : ℝ)
    (hm : 0 < m) (hd : ∀ i, d i = 0 ∨ m ≤ d i)
    (U Q T V Y : Operator D) (hU : Uᴴ * U = 1)
    (hQ : Q = U * Matrix.diagonal (fun i => (d i : ℂ)))
    (hT : T = Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)))
    (hV : V = U * Matrix.diagonal (fun i => if d i = 0 then (0 : ℂ) else 1)) :
    kmsNorm (gibbsDiag lam β) (V * Y - Y * V) ≤
      ‖sharp (gibbsDiag lam β) Q‖ *
        (m⁻¹ ^ 3 * (‖sharp (gibbsDiag lam β) Qᴴ‖ *
          kmsNorm (gibbsDiag lam β) (Q * Y - Y * Q) +
          ‖flat (gibbsDiag lam β) Q‖ *
          kmsNorm (gibbsDiag lam β) (Qᴴ * Y - Y * Qᴴ))) +
        ‖flat (gibbsDiag lam β) T‖ *
          kmsNorm (gibbsDiag lam β) (Q * Y - Y * Q) := by
  have hgram : Qᴴ * Q = Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
    rw [hQ]
    exact partialPolar_gram_diagonal U d hU
  have hrec : Q * T = V := by
    rw [hQ, hT, hV]
    exact partialPolar_support_identity U d
  have hinv : kmsNorm (gibbsDiag lam β) (T * Y - Y * T) ≤
      m⁻¹ ^ 3 * kmsNorm (gibbsDiag lam β) ((Qᴴ * Q) * Y - Y * (Qᴴ * Q)) := by
    rw [hT, hgram]
    exact partialPolar_gibbs_inverse_commutator lam d β m hm hd Y
  have h := partialPolar_recovery_of_inverse_commutator (Qatlib.Concepts.GibbsSource.SourceForms.gibbsDiag_posDef lam β)
    Q T Y (by positivity : 0 ≤ m⁻¹ ^ 3) hinv
  rw [hrec] at h
  exact h

#print axioms partialPolar_gibbs_recovery

end QuantumAlgorithmResearch.GibbsParentHamiltonian

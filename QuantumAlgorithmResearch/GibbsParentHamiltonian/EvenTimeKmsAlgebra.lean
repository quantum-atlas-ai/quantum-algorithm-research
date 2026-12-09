module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedMultipliers
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm

@[expose] public section

/-!
# Exact even-time algebra in the original KMS inner product

The half-step matrix is unitary and commutes with the actual Gibbs quarter
root. The proposal reverses that half-step. These finite matrix identities
retain the original KMS weight; they need no common eigenbasis or new state.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem hsInner_unitary_mul_even (U X Y : Operator D) (hU : Uᴴ * U = 1) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (U * X) (U * Y) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := by
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Matrix.trace (Xᴴ * (Uᴴ * U) * Y) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one]

theorem hsInner_mul_unitary_even (U X Y : Operator D) (hU : Uᴴ * U = 1) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X * U) (Y * U) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Matrix.trace (Uᴴ * (Xᴴ * Y) * U) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Xᴴ * Y) * (U * Uᴴ)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.mul_one]

theorem commute_star_fourthRoot_even (ρ U : Operator D)
    (hUr : Commute U (fourthRoot ρ)) : Commute Uᴴ (fourthRoot ρ) := by
  have h := congrArg (fun A : Operator D => Aᴴ) hUr.eq
  change Uᴴ * fourthRoot ρ = fourthRoot ρ * Uᴴ
  simpa only [Matrix.conjTranspose_mul, Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian ρ] using h.symm

theorem kmsInner_unitary_mul_even (ρ U X Y : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ)) :
    kmsInner ρ (U * X) (U * Y) = kmsInner ρ X Y := by
  have hmove (A : Operator D) :
      thermalSandwich ρ (U * A) = U * thermalSandwich ρ A := by
    unfold thermalSandwich
    calc
      _ = (fourthRoot ρ * U) * A * fourthRoot ρ := by simp only [Matrix.mul_assoc]
      _ = (U * fourthRoot ρ) * A * fourthRoot ρ := by rw [← hUr.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [← hsInner_thermalSandwich, hmove, hmove, hsInner_unitary_mul_even U _ _ hU,
    hsInner_thermalSandwich]

theorem kmsInner_mul_unitary_even (ρ U X Y : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ)) :
    kmsInner ρ (X * U) (Y * U) = kmsInner ρ X Y := by
  have hmove (A : Operator D) :
      thermalSandwich ρ (A * U) = thermalSandwich ρ A * U := by
    unfold thermalSandwich
    calc
      _ = fourthRoot ρ * A * (U * fourthRoot ρ) := by simp only [Matrix.mul_assoc]
      _ = fourthRoot ρ * A * (fourthRoot ρ * U) := by rw [hUr.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [← hsInner_thermalSandwich, hmove, hmove, hsInner_mul_unitary_even U _ _ hU,
    hsInner_thermalSandwich]

theorem kmsInner_unitary_twoSided_even (ρ U X Y : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ)) :
    kmsInner ρ (U * X * U) (U * Y * U) = kmsInner ρ X Y := by
  rw [kmsInner_mul_unitary_even ρ U _ _ hU hUr,
    kmsInner_unitary_mul_even ρ U _ _ hU hUr]

theorem kmsNorm_unitary_mul_even (ρ U X : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ)) :
    kmsNorm ρ (U * X) = kmsNorm ρ X := by
  unfold kmsNorm
  rw [kmsInner_unitary_mul_even ρ U X X hU hUr]

theorem kmsNorm_mul_unitary_even (ρ U X : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ)) :
    kmsNorm ρ (X * U) = kmsNorm ρ X := by
  unfold kmsNorm
  rw [kmsInner_mul_unitary_even ρ U X X hU hUr]

theorem kmsNorm_unitary_twoSided_even (ρ U X : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ)) :
    kmsNorm ρ (U * X * U) = kmsNorm ρ X := by
  unfold kmsNorm
  rw [kmsInner_unitary_twoSided_even ρ U X X hU hUr]

theorem kmsInner_sub_left_even (ρ A B C : Operator D) :
    kmsInner ρ (A - B) C = kmsInner ρ A C - kmsInner ρ B C := by
  simp only [kmsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem kmsInner_sub_right_even (ρ A B C : Operator D) :
    kmsInner ρ A (B - C) = kmsInner ρ A B - kmsInner ρ A C := by
  simp only [kmsInner, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem kmsNorm_sq_sub_even (ρ A B : Operator D) :
    kmsNorm ρ (A - B) ^ 2 = kmsNorm ρ A ^ 2 + kmsNorm ρ B ^ 2 -
      2 * (kmsInner ρ A B).re := by
  have hsq (X : Operator D) : kmsNorm ρ X ^ 2 = (kmsInner ρ X X).re :=
    Real.sq_sqrt (kmsInner_re_self_nonneg ρ X)
  have hsym : (kmsInner ρ B A).re = (kmsInner ρ A B).re := by
    rw [kmsInner_conjSym ρ B A]
    rfl
  rw [hsq, hsq, hsq, kmsInner_sub_left_even,
    kmsInner_sub_right_even, kmsInner_sub_right_even]
  simp only [Complex.sub_re, hsym]
  ring

theorem unitary_square_even (U : Operator D) (hU : Uᴴ * U = 1) :
    (U * U)ᴴ * (U * U) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Uᴴ * (Uᴴ * U) * U := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one, hU]

theorem commute_square_fourthRoot_even (ρ U : Operator D)
    (hUr : Commute U (fourthRoot ρ)) : Commute (U * U) (fourthRoot ρ) := by
  change (U * U) * fourthRoot ρ = fourthRoot ρ * (U * U)
  calc
    _ = U * (U * fourthRoot ρ) := Matrix.mul_assoc _ _ _
    _ = U * (fourthRoot ρ * U) := by rw [hUr.eq]
    _ = (U * fourthRoot ρ) * U := (Matrix.mul_assoc _ _ _).symm
    _ = (fourthRoot ρ * U) * U := by rw [hUr.eq]
    _ = _ := Matrix.mul_assoc _ _ _

theorem reverse_unitary_star_even (Q U : Operator D) (hU : Uᴴ * U = 1)
    (hQU : Q * U = Uᴴ * Q) : Q * Uᴴ = U * Q := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  calc
    _ = (U * Uᴴ) * Q * Uᴴ := by rw [hUU, Matrix.one_mul]
    _ = U * (Uᴴ * Q) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Q * U) * Uᴴ := by rw [← hQU]
    _ = (U * Q) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.mul_one]

theorem reverse_unitary_square_even (Q U : Operator D)
    (hQU : Q * U = Uᴴ * Q) : Q * (U * U) = (U * U)ᴴ * Q := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (Q * U) * U := (Matrix.mul_assoc _ _ _).symm
    _ = (Uᴴ * Q) * U := by rw [hQU]
    _ = Uᴴ * (Q * U) := Matrix.mul_assoc _ _ _
    _ = Uᴴ * (Uᴴ * Q) := by rw [hQU]
    _ = _ := (Matrix.mul_assoc _ _ _).symm

theorem kmsNorm_commutator_reversed_unitary_even (ρ Q U Y : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ))
    (hQU : Q * U = Uᴴ * Q) :
    kmsNorm ρ (Q * U * Y - Y * (Q * U)) =
      kmsNorm ρ (Uᴴ * (Q * Y) * Uᴴ - Y * Q) := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUs : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hUU
  have heq : (Q * U * Y - Y * (Q * U)) * Uᴴ =
      Uᴴ * (Q * Y) * Uᴴ - Y * Q := by
    calc
      _ = (Q * U) * Y * Uᴴ - (Y * Q) * (U * Uᴴ) := by noncomm_ring
      _ = (Uᴴ * Q) * Y * Uᴴ - (Y * Q) * 1 := by rw [hQU, hUU]
      _ = _ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h := kmsNorm_mul_unitary_even ρ Uᴴ
    (Q * U * Y - Y * (Q * U)) hUs (commute_star_fourthRoot_even ρ U hUr)
  rw [heq] at h
  exact h.symm

private theorem unitary_twoSided_cancel_even (U B : Operator D) (hU : Uᴴ * U = 1) :
    Uᴴ * (U * B * U) * Uᴴ = B := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  calc
    _ = (Uᴴ * U) * B * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hU, hUU, Matrix.one_mul, Matrix.mul_one]

/-- Both half-time cross terms transport to their sum time in the same KMS weight. -/
theorem kmsInner_halfTime_cross_even (ρ U A B : Operator D)
    (hU : Uᴴ * U = 1) (hUr : Commute U (fourthRoot ρ)) :
    kmsInner ρ (Uᴴ * A * Uᴴ) (U * B * U) =
      kmsInner ρ ((Uᴴ * Uᴴ) * A * (Uᴴ * Uᴴ)) B := by
  have hUs : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using (mul_eq_one_comm.mp hU)
  have h := kmsInner_unitary_twoSided_even ρ Uᴴ (Uᴴ * A * Uᴴ) (U * B * U)
    hUs (commute_star_fourthRoot_even ρ U hUr)
  rw [unitary_twoSided_cancel_even U B hU] at h
  simpa only [Matrix.mul_assoc] using h.symm

/-- Exact even-time cancellation for arbitrary complex inputs and the original KMS norm. -/
theorem kmsNorm_commutator_even_identity (ρ Q W Y : Operator D)
    (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) :
    (kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 -
      kmsNorm ρ (Q * Y - Y * Q) ^ 2 =
        -(kmsInner ρ (Q * (W * Y * Wᴴ - Wᴴ * Y * W))
          ((W * Y * Wᴴ - Wᴴ * Y * W) * Q)).re := by
  have hWs : (Wᴴ)ᴴ * Wᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using (mul_eq_one_comm.mp hW)
  have hWsr := commute_star_fourthRoot_even ρ W hWr
  have hQWs : Q * Wᴴ = (Wᴴ)ᴴ * Q := by
    simpa only [Matrix.conjTranspose_conjTranspose] using reverse_unitary_star_even Q W hW hQW
  have hp := kmsNorm_commutator_reversed_unitary_even ρ Q (W * W) Y
    (unitary_square_even W hW) (commute_square_fourthRoot_even ρ W hWr)
    (reverse_unitary_square_even Q W hQW)
  have hm := kmsNorm_commutator_reversed_unitary_even ρ Q (Wᴴ * Wᴴ) Y
    (unitary_square_even Wᴴ hWs) (commute_square_fourthRoot_even ρ Wᴴ hWsr)
    (reverse_unitary_square_even Q Wᴴ hQWs)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hp hm
  have hleft : Q * (W * Y * Wᴴ - Wᴴ * Y * W) =
      Wᴴ * (Q * Y) * Wᴴ - W * (Q * Y) * W := by
    rw [Matrix.mul_sub]
    congr 1
    · calc
        _ = (Q * W) * Y * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQW]; simp only [Matrix.mul_assoc]
    · calc
        _ = (Q * Wᴴ) * Y * W := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQWs]; simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hright : (W * Y * Wᴴ - Wᴴ * Y * W) * Q =
      W * (Y * Q) * W - Wᴴ * (Y * Q) * Wᴴ := by
    rw [Matrix.sub_mul]
    congr 1
    · calc
        _ = W * Y * (Wᴴ * Q) := Matrix.mul_assoc _ _ _
        _ = _ := by rw [← hQW]; simp only [Matrix.mul_assoc]
    · calc
        _ = Wᴴ * Y * (W * Q) := Matrix.mul_assoc _ _ _
        _ = _ := by rw [← reverse_unitary_star_even Q W hW hQW]
                    simp only [Matrix.mul_assoc]
  have hcross := kmsInner_halfTime_cross_even ρ W (Q * Y) (Y * Q) hW hWr
  have hcross' := kmsInner_halfTime_cross_even ρ Wᴴ (Q * Y) (Y * Q) hWs hWsr
  simp only [Matrix.conjTranspose_conjTranspose] at hcross'
  have hsame := kmsInner_unitary_twoSided_even ρ W (Q * Y) (Y * Q) hW hWr
  have hsame' := kmsInner_unitary_twoSided_even ρ Wᴴ (Q * Y) (Y * Q) hWs hWsr
  have hnormp : kmsNorm ρ ((Wᴴ * Wᴴ) * (Q * Y) * (Wᴴ * Wᴴ)) =
      kmsNorm ρ (Q * Y) :=
    kmsNorm_unitary_twoSided_even ρ (Wᴴ * Wᴴ) (Q * Y)
      (unitary_square_even Wᴴ hWs) (commute_square_fourthRoot_even ρ Wᴴ hWsr)
  have hnormm : kmsNorm ρ ((W * W) * (Q * Y) * (W * W)) =
      kmsNorm ρ (Q * Y) :=
    kmsNorm_unitary_twoSided_even ρ (W * W) (Q * Y)
      (unitary_square_even W hW) (commute_square_fourthRoot_even ρ W hWr)
  rw [hp, hm, kmsNorm_sq_sub_even, kmsNorm_sq_sub_even, kmsNorm_sq_sub_even,
    hnormp, hnormm, hleft, hright, kmsInner_sub_left_even,
    kmsInner_sub_right_even, kmsInner_sub_right_even, hcross, hcross', hsame, hsame']
  simp only [Complex.sub_re]
  ring

/-- The even correction costs one squared multiplier, with no first-order time term. -/
theorem kmsNorm_commutator_even_le {ρ : Operator D} (hρ : ρ.PosDef)
    (Q W Y : Operator D) (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) :
    (kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 ≤
      kmsNorm ρ (Q * Y - Y * Q) ^ 2 +
        ((‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2) *
          kmsNorm ρ (W * Y * Wᴴ - Wᴴ * Y * W) ^ 2 := by
  let Z := W * Y * Wᴴ - Wᴴ * Y * W
  have hid := kmsNorm_commutator_even_identity ρ Q W Y hW hWr hQW
  have hy := Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_re_ge_neg_half (thermalSandwich ρ (Q * Z))
    (thermalSandwich ρ (Z * Q))
  simp only [hsInner_thermalSandwich] at hy
  have hsq (X : Operator D) : kmsNorm ρ X ^ 2 = (kmsInner ρ X X).re :=
    Real.sq_sqrt (kmsInner_re_self_nonneg ρ X)
  rw [← hsq, ← hsq] at hy
  have hl : kmsNorm ρ (Q * Z) ^ 2 ≤ ‖sharp ρ Q‖ ^ 2 * kmsNorm ρ Z ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀
      (show 0 ≤ kmsNorm ρ (Q * Z) from Real.sqrt_nonneg _)
      (kmsNorm_mul_left_le_sharp hρ Q Z) 2
  have hr : kmsNorm ρ (Z * Q) ^ 2 ≤ ‖flat ρ Q‖ ^ 2 * kmsNorm ρ Z ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀
      (show 0 ≤ kmsNorm ρ (Z * Q) from Real.sqrt_nonneg _)
      (kmsNorm_mul_right_le_flat hρ Q Z) 2
  change _ - _ = -(kmsInner ρ (Q * Z) (Z * Q)).re at hid
  change _ ≤ _ + _ * kmsNorm ρ Z ^ 2
  nlinarith only [hid, hy, hl, hr]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

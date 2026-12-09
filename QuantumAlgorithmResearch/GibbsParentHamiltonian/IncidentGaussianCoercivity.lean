module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentGaussianRecovery
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianRecoveryScalars
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCommutatorLipschitz
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Quantitative recovery of the bare gradient from the actual Gaussian proposal

The proof uses the exact inverse-square recovery and a scalar divided
difference on the incident spectrum. Only functions of the incident
Hamiltonian are passed through the same-Gibbs functional-calculus bound.
The filtered proposal itself is not assumed to commute with H.

The resulting dimension-free constant is deliberately conservative. It
does not replace the sharper analytic resolvent constant in the research
draft, and it does not by itself prove a full parent comparison.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

variable {D : ℕ}

theorem hermFunctionalCalculus_real_exp_square
    (T : Operator D) (hT : T.IsHermitian) (s : ℝ) :
    hermFunctionalCalculus T hT (fun x => (Real.exp (s * x ^ 2) : ℂ)) =
      NormedSpace.exp ((s : ℂ) • (T * T)) :=
  (matrixExp_real_smul_square_hermSpectral T hT s).symm

theorem commute_incidentSquare_real_exp_hamiltonian
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (hcomm : Commute H (P * H * P)) (s : ℝ) :
    Commute (NormedSpace.exp ((s : ℂ) •
      (incidentHamiltonian H P * incidentHamiltonian H P))) H := by
  rw [← hermFunctionalCalculus_real_exp_square _
    (incidentHamiltonian_isHermitian H P hH hP)]
  exact (commute_hermFunctionalCalculus_of_commute _
    (incidentHamiltonian_isHermitian H P hH hP) H
    (incidentHamiltonian_commute_hamiltonian H P hcomm).symm _).symm

/-- A factor commuting with H has no modular multiplier cost beyond its own norm. -/
theorem sharp_hermGibbs_eq_of_commute
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D)
    (hcomm : Commute A H) : sharp (hermGibbs H hH β) A = A := by
  have hc := commute_fourthRoot_hermGibbs_of_commute H hH β A hcomm
  unfold sharp
  rw [← hc.eq, Matrix.mul_assoc, fourthRoot_mul_inv (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β),
    Matrix.mul_one]

theorem flat_hermGibbs_eq_of_commute
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D)
    (hcomm : Commute A H) : flat (hermGibbs H hH β) A = A := by
  have hc := commute_fourthRoot_hermGibbs_of_commute H hH β A hcomm
  unfold flat
  rw [Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc,
    fourthRoot_inv_mul (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β), Matrix.one_mul]

theorem sharp_hermGibbs_mul (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A B : Operator D) :
    sharp (hermGibbs H hH β) (A * B) =
      sharp (hermGibbs H hH β) A * sharp (hermGibbs H hH β) B := by
  unfold sharp
  symm
  calc
    _ = fourthRoot (hermGibbs H hH β) * A *
        ((fourthRoot (hermGibbs H hH β))⁻¹ * fourthRoot (hermGibbs H hH β)) * B *
        (fourthRoot (hermGibbs H hH β))⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [fourthRoot_inv_mul (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β), Matrix.mul_one]
      simp only [Matrix.mul_assoc]

/-- The damping factor is a contraction in the genuine induced operator norm. -/
theorem opNorm_incidentGaussian_le_one [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (β : ℝ) :
    ‖NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
      (incidentHamiltonian H P * incidentHamiltonian H P))‖ ≤ 1 := by
  let T := incidentHamiltonian H P
  have hT : T.IsHermitian := incidentHamiltonian_isHermitian H P hH hP
  rw [matrixExp_real_smul_square_hermSpectral T hT, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates,
    opNorm_unitary_conj _ _ (hermUnitary_star_mul T hT), Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg β]) (sq_nonneg _))
    _ = 1 := Real.exp_zero

/-- The inverse-square factor pays only the incident norm, never the extensive norm of H. -/
theorem opNorm_incidentGaussian_recovery_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (β K : ℝ) (hK : ‖incidentHamiltonian H P‖ ≤ K) :
    ‖NormedSpace.exp ((((β ^ 2) / 2 : ℝ) : ℂ) •
      (incidentHamiltonian H P * incidentHamiltonian H P))‖ ≤
      Real.exp (β ^ 2 * K ^ 2 / 2) := by
  have hKn : 0 ≤ K := (norm_nonneg _).trans hK
  have hs : ‖incidentHamiltonian H P * incidentHamiltonian H P‖ ≤ K ^ 2 := by
    calc
      _ ≤ ‖incidentHamiltonian H P‖ * ‖incidentHamiltonian H P‖ := norm_mul_le _ _
      _ ≤ K * K := mul_le_mul hK hK (norm_nonneg _) hKn
      _ = K ^ 2 := (pow_two _).symm
  have he := opNorm_hermitian_matrixExp_le
    (incidentHamiltonian H P * incidentHamiltonian H P)
    (incidentSquare_isHermitian H P hH hP) (β ^ 2 / 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)] at he
  apply he.trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ β ^ 2 / 2)
  nlinarith

/-- The filtered proposal retains the local quarter-Gibbs multiplier bound. -/
theorem norm_sharp_physicalFilteredProposal_le_incident [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) :
    ‖sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β P)‖ ≤
      Real.exp (|β| * K / 2) := by
  rw [physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm,
    sharp_hermGibbs_mul, sharp_hermGibbs_eq_of_commute H hH β _
      (commute_incidentSquare_real_exp_hamiltonian H hH P hP hcomm _)]
  calc
    _ ≤ ‖sharp (hermGibbs H hH β) P‖ *
        ‖NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
          (incidentHamiltonian H P * incidentHamiltonian H P))‖ := norm_mul_le _ _
    _ ≤ ‖sharp (hermGibbs H hH β) P‖ * 1 :=
      mul_le_mul_of_nonneg_left (opNorm_incidentGaussian_le_one H hH P hP β)
        (norm_nonneg _)
    _ ≤ Real.exp (|β| * K / 2) := by
      rw [mul_one]
      apply (norm_sharp_hermGibbs_le_incidentExp H hH β P hP hPP hcomm).trans
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (abs_nonneg _))
        (by norm_num)

/-- The inverse factor's commutator is controlled by the actual proposal square. -/
theorem kmsNorm_incidentGaussian_recovery_commutator_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (Y : Operator D) :
    let F := NormedSpace.exp ((((β ^ 2) / 2 : ℝ) : ℂ) •
      (incidentHamiltonian H P * incidentHamiltonian H P))
    let Q := physicalFilteredProposal H hH β P
    kmsNorm (hermGibbs H hH β) (F * Y - Y * F) ≤
      (1 / (2 * Real.exp (-(β ^ 2) * K ^ 2 / 2) ^ 3)) *
        kmsNorm (hermGibbs H hH β) (Q * Q * Y - Y * (Q * Q)) := by
  dsimp only
  let T := incidentHamiltonian H P
  have hT : T.IsHermitian := incidentHamiltonian_isHermitian H P hH hP
  have hbound (i : Fin D) : |hT.eigenvalues i| ≤ K :=
    (herm_eigenvalue_abs_le_opNorm T hT i).trans hK
  have hfg : ∀ i j,
      ‖(Real.exp ((β ^ 2 / 2) * hT.eigenvalues i ^ 2) : ℂ) -
          (Real.exp ((β ^ 2 / 2) * hT.eigenvalues j ^ 2) : ℂ)‖ ≤
        (1 / (2 * Real.exp (-(β ^ 2) * K ^ 2 / 2) ^ 3)) *
          ‖(Real.exp (-(β ^ 2) * hT.eigenvalues i ^ 2) : ℂ) -
            (Real.exp (-(β ^ 2) * hT.eigenvalues j ^ 2) : ℂ)‖ := by
    intro i j
    have hs (x : ℝ) : β ^ 2 * x ^ 2 / 2 = (β ^ 2 / 2) * x ^ 2 := by ring
    simpa only [hs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      incidentGaussian_inverse_square_scalar_bound β K
        (hT.eigenvalues i) (hT.eigenvalues j) (hbound i) (hbound j)
  have h := kmsNorm_hermGibbs_functionalCalculus_commutator_le H hH β T hT
    (incidentHamiltonian_commute_hamiltonian H P hcomm)
    (fun x => (Real.exp ((β ^ 2 / 2) * x ^ 2) : ℂ))
    (fun x => (Real.exp (-(β ^ 2) * x ^ 2) : ℂ))
    (1 / (2 * Real.exp (-(β ^ 2) * K ^ 2 / 2) ^ 3)) (by positivity) hfg Y
  rw [hermFunctionalCalculus_real_exp_square, hermFunctionalCalculus_real_exp_square] at h
  rw [physicalFilteredProposal_involution_square H hH β P hP hPP hcomm]
  exact h

/-- A conservative, explicit coefficient for inverse-square gradient recovery. -/
def incidentGaussianRecoveryConstant (β K : ℝ) : ℝ :=
  Real.exp (|β| * K + 3 * β ^ 2 * K ^ 2 / 2) + Real.exp (β ^ 2 * K ^ 2 / 2)

private theorem incidentGaussianRecoveryConstant_eq (β K : ℝ) :
    2 * Real.exp (|β| * K / 2) ^ 2 *
        (1 / (2 * Real.exp (-(β ^ 2) * K ^ 2 / 2) ^ 3)) +
      Real.exp (β ^ 2 * K ^ 2 / 2) = incidentGaussianRecoveryConstant β K := by
  have hn : Real.exp (-(β ^ 2) * K ^ 2 / 2) =
      (Real.exp (β ^ 2 * K ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hm : Real.exp (|β| * K / 2) ^ 2 = Real.exp (|β| * K) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hr : Real.exp (β ^ 2 * K ^ 2 / 2) ^ 3 =
      Real.exp (3 * β ^ 2 * K ^ 2 / 2) := by
    rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hc : 2 * Real.exp (|β| * K / 2) ^ 2 *
      (1 / (2 * Real.exp (-(β ^ 2) * K ^ 2 / 2) ^ 3)) =
        Real.exp (|β| * K / 2) ^ 2 * Real.exp (β ^ 2 * K ^ 2 / 2) ^ 3 := by
    rw [hn]
    field_simp
  rw [hc, hm, hr, ← Real.exp_add]
  rfl

/-- Complete same-Gibbs recovery; no commutation of the filtered proposal with H is assumed. -/
theorem kmsNorm_commutator_le_physicalFilteredProposal [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β) (P * Y - Y * P) ≤
      incidentGaussianRecoveryConstant β K * kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P) := by
  let ρ := hermGibbs H hH β
  let Q := physicalFilteredProposal H hH β P
  let F := NormedSpace.exp ((((β ^ 2) / 2 : ℝ) : ℂ) •
    (incidentHamiltonian H P * incidentHamiltonian H P))
  let M := Real.exp (|β| * K / 2)
  let L := 1 / (2 * Real.exp (-(β ^ 2) * K ^ 2 / 2) ^ 3)
  let R := Real.exp (β ^ 2 * K ^ 2 / 2)
  let C := kmsNorm ρ (Q * Y - Y * Q)
  have hρ : ρ.PosDef := Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hQ : ‖sharp ρ Q‖ ≤ M :=
    norm_sharp_physicalFilteredProposal_le_incident H hH β P hP hPP hcomm K hK
  have hQright : ‖flat ρ Q‖ ≤ M := by
    rw [norm_flat_eq_norm_sharp_of_isHermitian ρ Q
      (physicalFilteredProposal_involution_isHermitian H hH β P hP hPP hcomm)]
    exact hQ
  have hF : ‖flat ρ F‖ ≤ R := by
    rw [flat_hermGibbs_eq_of_commute H hH β F
      (commute_incidentSquare_real_exp_hamiltonian H hH P hP hcomm _)]
    exact opNorm_incidentGaussian_recovery_le H hH P hP β K hK
  have hsq : kmsNorm ρ (Q * Q * Y - Y * (Q * Q)) ≤ 2 * M * C := by
    calc
      _ ≤ ‖sharp ρ Q‖ * C + ‖flat ρ Q‖ * C :=
        kmsNorm_product_commutator_le hρ Q Q Y
      _ ≤ M * C + M * C := add_le_add
        (mul_le_mul_of_nonneg_right hQ hC) (mul_le_mul_of_nonneg_right hQright hC)
      _ = _ := by ring
  have hf : kmsNorm ρ (F * Y - Y * F) ≤ L * (2 * M * C) :=
    (kmsNorm_incidentGaussian_recovery_commutator_le H hH β P hP hPP hcomm K hK Y).trans
      (mul_le_mul_of_nonneg_left hsq hL)
  have hrec : Q * F = P := physicalFilteredProposal_involution_recover H hH β P hP hPP hcomm
  calc
    _ = kmsNorm ρ (Q * F * Y - Y * (Q * F)) := by rw [hrec]
    _ ≤ ‖sharp ρ Q‖ * kmsNorm ρ (F * Y - Y * F) + ‖flat ρ F‖ * C :=
      kmsNorm_product_commutator_le hρ Q F Y
    _ ≤ M * kmsNorm ρ (F * Y - Y * F) + R * C := add_le_add
      (mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hF hC)
    _ ≤ M * (L * (2 * M * C)) + R * C :=
      add_le_add
        (show M * kmsNorm ρ (F * Y - Y * F) ≤ M * (L * (2 * M * C)) from
          mul_le_mul_of_nonneg_left hf hM)
        (le_refl (R * C))
    _ = (2 * M ^ 2 * L + R) * C := by ring
    _ = _ := by rw [incidentGaussianRecoveryConstant_eq]

/-- Original physical single-site Pauli proposals supply the involution data. -/
theorem kmsNorm_localPauli_commutator_le_physicalFilteredProposal
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (p : Fin n × Fin 3)
    (hcomm : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (K : ℝ) (hK : ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤
      incidentGaussianRecoveryConstant β K * kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :=
  kmsNorm_commutator_le_physicalFilteredProposal H hH β _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p) hcomm K hK Y

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

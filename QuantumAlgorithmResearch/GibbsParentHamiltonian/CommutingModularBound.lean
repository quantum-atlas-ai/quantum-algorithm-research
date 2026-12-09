module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ImaginaryTimeMultipliers
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# A local imaginary-time multiplier for commuting incident Hamiltonians

For a Hermitian involution P, the incident Hamiltonian is (H - P H P)/2.
When H commutes with P H P, all unaffected terms cancel from the actual
quarter-Gibbs multiplier. The resulting constant depends on the norm of
that incident Hamiltonian, not on the extensive norm of the full H.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- The part of H that changes sign under conjugation by an involutory proposal. -/
noncomputable def incidentHamiltonian (H P : Operator D) : Operator D :=
  (1 / 2 : ℂ) • (H - P * H * P)

theorem incidentHamiltonian_isHermitian (H P : Operator D)
    (hH : H.IsHermitian) (hP : P.IsHermitian) :
    (incidentHamiltonian H P).IsHermitian := by
  change (incidentHamiltonian H P)ᴴ = incidentHamiltonian H P
  simp only [incidentHamiltonian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hP.eq, hH.eq, Matrix.mul_assoc]
  norm_num

/-- A Hermitian involution has induced Euclidean operator norm one. -/
theorem opNorm_eq_one_of_hermitian_involution [NeZero D]
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1) : ‖P‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP.eq, hPP, norm_one] at h
  nlinarith [norm_nonneg P]

/-- Real Pauli coefficients contribute their absolute value to incident strength. -/
theorem opNorm_real_smul_hermitian_involution [NeZero D]
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1) (J : ℝ) :
    ‖(J : ℂ) • P‖ = |J| := by
  rw [norm_smul, opNorm_eq_one_of_hermitian_involution P hP hPP, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

theorem opNorm_eq_one_of_unitary [NeZero D]
    (U : Operator D) (hU : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU, norm_one] at h
  nlinarith [norm_nonneg U]

theorem opNorm_unitary_conj_le [NeZero D]
    (U A : Operator D) (hU : Uᴴ * U = 1) : ‖U * A * Uᴴ‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖U * A‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖A‖) * ‖Uᴴ‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, opNorm_eq_one_of_unitary U hU,
      one_mul, mul_one]

theorem opNorm_unitary_conj [NeZero D]
    (U A : Operator D) (hU : Uᴴ * U = 1) : ‖U * A * Uᴴ‖ = ‖A‖ := by
  apply le_antisymm (opNorm_unitary_conj_le U A hU)
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hi := opNorm_unitary_conj_le Uᴴ (U * A * Uᴴ)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hUU)
  have heq : Uᴴ * (U * A * Uᴴ) * U = A := by
    calc
      _ = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  simpa only [Matrix.conjTranspose_conjTranspose, heq] using hi

/-- The spectral coordinates do not replace the actual L2 operator norm. -/
theorem herm_eigenvalue_abs_le_opNorm [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (i : Fin D) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  have heq : ‖Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))‖ = ‖H‖ := by
    conv_rhs => rw [hermSpectral_representation H hH]
    rw [opNorm_unitary_conj _ _ (hermUnitary_star_mul H hH)]
  have hi := norm_le_pi_norm (fun j : Fin D => (hH.eigenvalues j : ℂ)) i
  rw [← Matrix.l2_opNorm_diagonal, heq] at hi
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hi

/-- The actual exponential of a Hermitian matrix, in the induced L2 norm. -/
theorem opNorm_hermitian_matrixExp_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp ((s : ℂ) • H)‖ ≤ Real.exp (|s| * ‖H‖) := by
  rw [matrixExp_real_smul_hermSpectral H hH s,
    opNorm_unitary_conj _ _ (hermUnitary_star_mul H hH), Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  calc
    s * hH.eigenvalues i ≤ |s * hH.eigenvalues i| := le_abs_self _
    _ = |s| * |hH.eigenvalues i| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (herm_eigenvalue_abs_le_opNorm H hH i)
      (abs_nonneg _)

/-- Exact cancellation of the nonincident part, before taking any norm. -/
theorem sharp_hermGibbs_eq_incidentExp
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    sharp (hermGibbs H hH β) P =
      P * NormedSpace.exp (((β / 2 : ℝ) : ℂ) • incidentHamiltonian H P) := by
  have hu : IsUnit P := ⟨⟨P, P, hPP, hPP⟩, rfl⟩
  have hinv : P⁻¹ = P := Matrix.inv_eq_left_inv hPP
  have he : NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • (P * H * P)) =
      P * NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) * P := by
    have hc := Matrix.exp_conj P (((-β / 4 : ℝ) : ℂ) • H) hu
    simpa only [hinv, Matrix.mul_smul, Matrix.smul_mul] using hc
  have hshift : NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) * P =
      P * NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • (P * H * P)) := by
    rw [he]
    simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hc : Commute (((-β / 4 : ℝ) : ℂ) • (P * H * P))
      (((β / 4 : ℝ) : ℂ) • H) := by
    change (((-β / 4 : ℝ) : ℂ) • (P * H * P)) *
      (((β / 4 : ℝ) : ℂ) • H) =
      (((β / 4 : ℝ) : ℂ) • H) * (((-β / 4 : ℝ) : ℂ) • (P * H * P))
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hcomm.eq]
    congr 1
    ring
  have hsum : (((-β / 4 : ℝ) : ℂ) • (P * H * P)) +
      (((β / 4 : ℝ) : ℂ) • H) =
      (((β / 2 : ℝ) : ℂ) • incidentHamiltonian H P) := by
    ext i j
    simp only [incidentHamiltonian, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [sharp_hermGibbs_eq_matrixExp_conj, hshift, Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ hc, hsum]

/-- The quantitative multiplier depends only on the incident Hamiltonian norm. -/
theorem norm_sharp_hermGibbs_le_incidentExp [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    ‖sharp (hermGibbs H hH β) P‖ ≤
      Real.exp (|β| * ‖incidentHamiltonian H P‖ / 2) := by
  rw [sharp_hermGibbs_eq_incidentExp H hH β P hPP hcomm]
  calc
    _ ≤ ‖P‖ * ‖NormedSpace.exp (((β / 2 : ℝ) : ℂ) • incidentHamiltonian H P)‖ :=
      norm_mul_le _ _
    _ = ‖NormedSpace.exp (((β / 2 : ℝ) : ℂ) • incidentHamiltonian H P)‖ := by
      rw [opNorm_eq_one_of_hermitian_involution P hP hPP, one_mul]
    _ ≤ Real.exp (|β / 2| * ‖incidentHamiltonian H P‖) :=
      opNorm_hermitian_matrixExp_le (incidentHamiltonian H P)
        (incidentHamiltonian_isHermitian H P hH hP) (β / 2)
    _ = _ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-- A bound on local incident strength gives a dimension-free weighted commutator. -/
theorem kmsNorm_hermGibbs_commutator_le_incident_bound [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β) (P * Y - Y * P) ≤
      2 * Real.exp (|β| * K / 2) * kmsNorm (hermGibbs H hH β) Y := by
  have hm := norm_sharp_hermGibbs_le_incidentExp H hH β P hP hPP hcomm
  have hexp : Real.exp (|β| * ‖incidentHamiltonian H P‖ / 2) ≤
      Real.exp (|β| * K / 2) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (abs_nonneg _))
      (by norm_num)
  have hc := kmsNorm_commutator_le_sharp_of_isHermitian
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) P Y hP
  calc
    _ ≤ 2 * ‖sharp (hermGibbs H hH β) P‖ * kmsNorm (hermGibbs H hH β) Y := hc
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm.trans hexp) (by norm_num)) (Real.sqrt_nonneg _)

/-- The original local Pauli matrices supply the Hermitian involution automatically. -/
theorem kmsNorm_localPauli_commutator_le_incident_bound (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (p : Fin n × Fin 3)
    (hcomm : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (K : ℝ) (hK : ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤
      2 * Real.exp (|β| * K / 2) * kmsNorm (hermGibbs H hH β) Y :=
  kmsNorm_hermGibbs_commutator_le_incident_bound H hH β _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p) hcomm K hK Y

end QuantumAlgorithmResearch.GibbsParentHamiltonian

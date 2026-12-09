import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianModeIsolation

/-! Literal actual-Gaussian consumers, full-space residuals, complex modes,
nonzero normalization error, and a repeated-spectrum rejection. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearchTests

noncomputable section

private def complexHamiltonian : Operator 2 := !![0, Complex.I; -Complex.I, 0]
private def complexSeed : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(3/5:ℂ), 4*Complex.I/5]
private def separatedDensity : Operator 2 := Matrix.diagonal ![(3/4:ℂ), (1/4:ℂ)]
private def complexTrial : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![Complex.I, (1/64:ℂ)]
private def repeatedDensity : Operator 2 := Matrix.diagonal ![(1/2:ℂ), (1/2:ℂ)]

theorem ggmi_complex_hamiltonian_hermitian : complexHamiltonian.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexHamiltonian, Matrix.conjTranspose_apply, Complex.star_def]

theorem ggmi_complex_seed_unit : ‖complexSeed‖=1 := by
  have hs : ‖complexSeed‖^2=1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    norm_num [complexSeed, Fin.sum_univ_two, norm_div, norm_mul]
  nlinarith [norm_nonneg complexSeed]

/-- Complex off-diagonal Hamiltonians and genuinely complex input modes are retained. -/
theorem ggmi_actual_complex_density (β : ℝ) :
    (physicalFilteredProposal complexHamiltonian ggmi_complex_hamiltonian_hermitian β
      (Matrix.vecMulVec complexSeed (star complexSeed))).PosSemidef ∧
    Matrix.trace (physicalFilteredProposal complexHamiltonian
      ggmi_complex_hamiltonian_hermitian β
      (Matrix.vecMulVec complexSeed (star complexSeed)))=1 :=
  physicalFilteredProposal_rankOne_density complexHamiltonian
    ggmi_complex_hamiltonian_hermitian β complexSeed ggmi_complex_seed_unit

/-- At the tracial endpoint the original complex rank-one proposal is fixed. -/
theorem ggmi_tracial_complex_row :
    physicalFilteredProposal complexHamiltonian ggmi_complex_hamiltonian_hermitian 0
      (Matrix.vecMulVec complexSeed (star complexSeed)) =
      Matrix.vecMulVec complexSeed (star complexSeed) :=
  physicalFilteredProposal_zero _ _ _

/-- Arbitrary trace data are preserved by the actual filter. -/
theorem ggmi_literal_trace {D : ℕ}
    (H A : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    Matrix.trace (physicalFilteredProposal H hH β A)=Matrix.trace A :=
  trace_physicalFilteredProposal H hH β A

/-- The physical site projector supplies all density hypotheses internally. -/
theorem ggmi_actual_site_density {D : ℕ}
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (j : Fin D) :
    (physicalFilteredProposal H hH β (matUnit j j (1:ℂ))).PosSemidef ∧
      Matrix.trace (physicalFilteredProposal H hH β (matUnit j j (1:ℂ)))=1 :=
  physicalFilteredProposal_site_density H hH β j

theorem ggmi_separated_density :
    separatedDensity.PosSemidef ∧ Matrix.trace separatedDensity=1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  · norm_num [separatedDensity, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- A trial with a nontrivial complex phase also has a nonzero perpendicular component. -/
theorem ggmi_complex_trial_norm :
    ‖complexTrial‖^2=(4097:ℝ)/4096 := by
  rw [PiLp.norm_sq_eq_of_L2]
  norm_num [complexTrial, Fin.sum_univ_two]

theorem ggmi_complex_trial_residual :
    separatedDensity.toEuclideanLin complexTrial-(3/4:ℂ) • complexTrial =
      WithLp.toLp 2 ![(0:ℂ), -1/128] := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [separatedDensity, complexTrial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem ggmi_complex_trial_residual_norm :
    ‖separatedDensity.toEuclideanLin complexTrial-(3/4:ℂ) • complexTrial‖=1/128 := by
  rw [ggmi_complex_trial_residual]
  have hs : ‖(WithLp.toLp 2 ![(0:ℂ), -1/128] :
      EuclideanSpace ℂ (Fin 2))‖^2=1/(128:ℝ)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    norm_num [Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(0:ℂ), -1/128] :
    EuclideanSpace ℂ (Fin 2))]

/-- The full-vector bound consumes an actual nonzero residual and norm error. -/
theorem ggmi_nonzero_residual_consumer :
    let hM := ggmi_separated_density.1.isHermitian
    ∃ (i : Fin 2) (u : EuclideanSpace ℂ (Fin 2)),
      (3:ℝ)/5<hM.eigenvalues i ∧
      (∀ j, j≠i → hM.eigenvalues j<(2:ℝ)/5) ∧
      ‖u‖=1 ∧ separatedDensity.toEuclideanLin u=(hM.eigenvalues i : ℂ) • u ∧
      ‖u-complexTrial‖≤(257:ℝ)/4096 := by
  dsimp only
  have hv : (1:ℝ)/2<‖complexTrial‖ := by
    nlinarith [ggmi_complex_trial_norm, norm_nonneg complexTrial]
  have hr : ‖separatedDensity.toEuclideanLin complexTrial-(3/4:ℂ) • complexTrial‖≤
      (1:ℝ)/128 := ggmi_complex_trial_residual_norm.le
  obtain ⟨i,u,hi,ho,hu,he,hd⟩ := gaussianMode_principal_eigenvector
    separatedDensity ggmi_separated_density.1.isHermitian
    ggmi_separated_density.1 ggmi_separated_density.2 complexTrial
    (ell := 3/4) (r := 1/128) (by norm_num) hv (by norm_num)
    (by
      convert hr using 1
      norm_num)
  refine ⟨i,u,hi,ho,hu,he,?_⟩
  rw [ggmi_complex_trial_norm] at hd
  norm_num at hd ⊢
  exact hd

/-- Repeated spectrum is an actual positive trace-one matrix. -/
theorem ggmi_repeated_density :
    repeatedDensity.PosSemidef ∧ Matrix.trace repeatedDensity=1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  · norm_num [repeatedDensity, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- The repeated spectrum cannot meet the residual threshold at a candidate of three quarters. -/
theorem ggmi_repeated_residual_rejected :
    ¬‖repeatedDensity.toEuclideanLin (EuclideanSpace.single (0:Fin 2) (1:ℂ))-
      (3/4:ℂ) • EuclideanSpace.single (0:Fin 2) (1:ℂ)‖<(1:ℝ)/30 := by
  have he :
      repeatedDensity.toEuclideanLin (EuclideanSpace.single (0:Fin 2) (1:ℂ))-
        (3/4:ℂ) • EuclideanSpace.single (0:Fin 2) (1:ℂ) =
      EuclideanSpace.single (0:Fin 2) (-1/4:ℂ) := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      norm_num [repeatedDensity, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  rw [he]
  norm_num

/-- The original actual site row remains the residual operator in the full consumer. -/
theorem ggmi_actual_site_dyadic_consumer {D : ℕ}
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (j : Fin D)
    (v : EuclideanSpace ℂ (Fin D)) {ell : ℝ}
    (hell : (2:ℝ)/3<ell)
    (hnorm : |‖v‖^2-1|<1/(2:ℝ)^38)
    (hres : ‖(physicalFilteredProposal H hH β (matUnit j j (1:ℂ))).toEuclideanLin v-
      (ell : ℂ) • v‖<1/(2:ℝ)^32) :
    let M := physicalFilteredProposal H hH β (matUnit j j (1:ℂ))
    let hM := (physicalFilteredProposal_site_density H hH β j).1.isHermitian
    ∃ (i : Fin D) (u : EuclideanSpace ℂ (Fin D)),
      (3:ℝ)/5<hM.eigenvalues i ∧
      (∀ k, k≠i → hM.eigenvalues k<(2:ℝ)/5) ∧
      ‖u‖=1 ∧ M.toEuclideanLin u=(hM.eigenvalues i : ℂ) • u ∧
      ‖u-v‖<1/(2:ℝ)^28 :=
  physicalFilteredProposal_site_principal_certificate H hH β j v hell hnorm hres

/-- Uniqueness is consumed with positivity and the literal matrix trace. -/
theorem ggmi_actual_unique_index {D : ℕ}
    (M : Operator D) (hM : M.IsHermitian)
    (hpos : M.PosSemidef) (htrace : Matrix.trace M=1)
    (v : EuclideanSpace ℂ (Fin D)) {ell r : ℝ}
    (hell : (2:ℝ)/3<ell) (hv : (1:ℝ)/2<‖v‖)
    (hr : r<(1:ℝ)/30)
    (hres : ‖M.toEuclideanLin v-(ell : ℂ) • v‖≤r) :
    ∃! i, (3:ℝ)/5<hM.eigenvalues i :=
  gaussianMode_unique_principal M hM hpos htrace v hell hv hr hres

end

#print axioms ggmi_complex_hamiltonian_hermitian
#print axioms ggmi_complex_seed_unit
#print axioms ggmi_actual_complex_density
#print axioms ggmi_tracial_complex_row
#print axioms ggmi_literal_trace
#print axioms ggmi_actual_site_density
#print axioms ggmi_separated_density
#print axioms ggmi_complex_trial_norm
#print axioms ggmi_complex_trial_residual
#print axioms ggmi_complex_trial_residual_norm
#print axioms ggmi_nonzero_residual_consumer
#print axioms ggmi_repeated_density
#print axioms ggmi_repeated_residual_rejected
#print axioms ggmi_actual_site_dyadic_consumer
#print axioms ggmi_actual_unique_index

end QuantumAlgorithmResearchTests

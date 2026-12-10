import QuantumAlgorithmResearch.CouplingWarmStart.CenteredChi
import QuantumAlgorithmResearchTests.CouplingWarmStartLaplacianRegression
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.Basic
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace
set_option autoImplicit false
open Matrix
open Qatlib
open QuantumAlgorithmResearch.CouplingWarmStart
open scoped BigOperators ComplexOrder MatrixOrder
namespace IndependentCenteredChi
variable {N : ℕ}

-- There is deliberately no matrix-norm scope here.
theorem actual_euclidean_operator_norm (π : Fin N → ℝ) (ρ : Operator N) :
    couplingChi π ρ = ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
      (couplingCentering N * couplingUnweight π ρ * couplingCentering N)‖ := rfl

theorem positive_input_norm_certificate (π : Fin N → ℝ) (ρ : Operator N)
    (hρ : ρ.PosSemidef) (κ : ℝ) (hκ : 0 ≤ κ) :
    couplingChi π ρ ≤ κ ↔
      ((κ : ℂ) • couplingCentering N -
        couplingCentering N * couplingUnweight π ρ * couplingCentering N).PosSemidef := by
  exact couplingChi_le_iff π ρ hρ κ hκ

theorem norm_supplies_actual_certificate (π : Fin N → ℝ) (ρ : Operator N)
    (hρ : ρ.PosSemidef) :
    ((couplingChi π ρ : ℂ) • couplingCentering N -
      couplingCentering N * couplingUnweight π ρ * couplingCentering N).PosSemidef := by
  exact couplingChi_certificate π ρ hρ

theorem nonorthogonal_gram (k : ℕ) :
    (couplingDifferenceFrame k)ᴴ * couplingDifferenceFrame k =
      (1 : Matrix (Fin k) (Fin k) ℂ) + Matrix.of (fun _ _ => (1 : ℂ)) := by
  exact couplingDifferenceFrame_gram k

theorem raw_compressed_certificate (k : ℕ) (R : Operator (k+1)) (κ : ℝ) :
    ((κ : ℂ) • couplingCentering (k+1) -
      couplingCentering (k+1) * R * couplingCentering (k+1)).PosSemidef ↔
      ((couplingDifferenceFrame k)ᴴ * ((κ : ℂ) • (1 : Operator (k+1)) - R) *
        couplingDifferenceFrame k).PosSemidef := by
  exact couplingDifferenceFrame_psd_iff k R κ

theorem actual_norm_compressed_certificate (k : ℕ) (π : Fin (k+1) → ℝ)
    (ρ : Operator (k+1)) (hρ : ρ.PosSemidef) (κ : ℝ) (hκ : 0 ≤ κ) :
    couplingChi π ρ ≤ κ ↔
      ((couplingDifferenceFrame k)ᴴ *
        ((κ : ℂ) • (1 : Operator (k+1)) - couplingUnweight π ρ) *
        couplingDifferenceFrame k).PosSemidef := by
  exact couplingChi_le_iff_gram k π ρ hρ κ hκ

theorem zero_dimension (π : Fin 0 → ℝ) (ρ : Operator 0) : couplingChi π ρ = 0 := by
  have hz : couplingCenteredInput π ρ = 0 := by ext i; exact Fin.elim0 i
  simp [couplingChi, hz]

theorem singleton_centering : couplingCentering 1 = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [couplingCentering]

theorem singleton_norm (π : Fin 1 → ℝ) (ρ : Operator 1) : couplingChi π ρ = 0 := by
  have hz : couplingCenteredInput π ρ = 0 := by
    simp [couplingCenteredInput, singleton_centering]
  simp [couplingChi, hz]

theorem literal_centering_two : couplingCentering 2 =
    (!![(1/2 : ℂ), -(1/2); -(1/2), (1/2)] : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [couplingCentering]

theorem literal_difference_two : couplingDifferenceFrame 2 =
    (!![(1 : ℂ), 0; 0, 1; -1, -1] : Matrix (Fin 3) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem literal_gram_two : (couplingDifferenceFrame 2)ᴴ * couplingDifferenceFrame 2 =
    (!![(2 : ℂ), 1; 1, 2] : Operator 2) := by
  rw [couplingDifferenceFrame_gram]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem zero_gram : (couplingDifferenceFrame 0)ᴴ * couplingDifferenceFrame 0 =
    (0 : Matrix (Fin 0) (Fin 0) ℂ) := by
  ext i
  exact Fin.elim0 i

theorem actual_source_projection (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : ρ.PosSemidef) (m : ℕ) :
    (Matrix.trace ((1 - qsampleMatrix π) * couplingIterate π C m ρ)).re ≤
      couplingChi π ρ * ∑ i : Fin N, ∑ j : Fin N, π i * π j * survival C m i j := by
  exact couplingChi_projection_bound π hπ hsum P C hC hmarginal hCP hswap hstat ρ hρ m

theorem actual_source_full_halftrace (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingChi π ρ * ∑ i : Fin N, ∑ j : Fin N, π i * π j * survival C m i j) := by
  exact couplingChi_trace_bound π hπ hsum P C hC hmarginal hCP hswap hstat ρ hρ m

theorem actual_source_survival_envelope (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (m : ℕ) (s : ℝ)
    (hs : ∀ i j, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingChi π ρ * s) := by
  exact couplingChi_trace_bound_of_survival π hπ hsum P C hC hmarginal hCP hswap
    hstat ρ hρ m s hs

-- Raw H equivalence remains valid for a negative cap in the degenerate case.
theorem negative_cap_boundary :
    (((-1 : ℝ) : ℂ) • couplingCentering 1 -
      couplingCenteredInput (fun _ : Fin 1 => 1) (1 : Operator 1)).PosSemidef ∧
      ¬ couplingChi (fun _ : Fin 1 => 1) (1 : Operator 1) ≤ -1 := by
  constructor
  · simp only [couplingCenteredInput, singleton_centering, Matrix.zero_mul,
      Matrix.mul_zero, smul_zero, sub_zero]
    exact Matrix.PosSemidef.zero
  · rw [singleton_norm]
    norm_num

private theorem norm_two_eq_cap (π : Fin 2 → ℝ) (ρ : Operator 2)
    (hρ : ρ.PosSemidef) (t : ℝ) (ht : 0 ≤ t)
    (he : couplingCenteredInput π ρ = (t : ℂ) • couplingCentering 2) :
    couplingChi π ρ = t := by
  have hu : couplingChi π ρ ≤ t := by
    apply (couplingChi_le_iff π ρ hρ t ht).mpr
    rw [he, sub_self]
    exact Matrix.PosSemidef.zero
  have hc := couplingChi_certificate π ρ hρ
  rw [he] at hc
  have hd := (Complex.nonneg_iff.mp (hc.diag_nonneg (i := (0 : Fin 2)))).1
  norm_num [couplingCentering, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, Complex.sub_re, Complex.mul_re] at hd
  linarith

private theorem diagonal_centered (π : Fin 2 → ℝ) (hp : ∀ i, 0 < π i) :
    couplingCenteredInput π (stationaryDiagonal π) = couplingCentering 2 := by
  have hw : couplingUnweight π (stationaryDiagonal π) = 1 := by
    ext i j
    simp [couplingUnweight, stationaryDiagonal_div_weight π hp, Matrix.one_apply]
  rw [couplingCenteredInput, hw, Matrix.mul_one, couplingCentering_idempotent]

-- These exact norms are checked with no default matrix norm or L2 scope in Tests.
theorem uniform_mixed_norm_one :
    couplingChi (fun _ : Fin 2 => 1/2) (stationaryDiagonal (fun _ : Fin 2 => 1/2)) = 1 := by
  have hρ := (stationaryDiagonal_density (fun _ : Fin 2 => (1/2 : ℝ))
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])).1
  apply norm_two_eq_cap _ _ hρ 1 (by norm_num)
  simpa using diagonal_centered (fun _ : Fin 2 => (1/2 : ℝ)) (fun _ => by norm_num)

theorem nonuniform_mixed_norm_one :
    couplingChi (![1/5,4/5] : Fin 2 → ℝ) (stationaryDiagonal (![1/5,4/5] : Fin 2 → ℝ)) = 1 := by
  have hρ := (stationaryDiagonal_density (![1/5,4/5] : Fin 2 → ℝ)
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])).1
  apply norm_two_eq_cap _ _ hρ 1 (by norm_num)
  simpa using diagonal_centered (![1/5,4/5] : Fin 2 → ℝ) (by intro i; fin_cases i <;> norm_num)

noncomputable def phaseDensity (z : ℂ) : Operator 2 :=
  (1/2 : ℝ) • outerProduct (![1,z] : Fin 2 → ℂ)

private theorem phase_positive (z : ℂ) : (phaseDensity z).PosSemidef := by
  change ((1/2 : ℝ) • Matrix.vecMulVec (![1,z] : Fin 2 → ℂ) (star (![1,z] : Fin 2 → ℂ))).PosSemidef
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)

private theorem uniform_weight (i j : Fin 2) :
    stationaryWeight (fun _ : Fin 2 => 1/2) i j = (1/2 : ℂ) := by
  change stationaryWeight (fun _ : Fin 2 => 1/2) i i = _
  rw [stationaryWeight_diag _ (fun _ => by norm_num)]
  norm_num

private theorem phase_centered (z : ℂ) :
    couplingCenteredInput (fun _ : Fin 2 => 1/2) (phaseDensity z) =
      couplingCentering 2 *
        (Matrix.of (fun i j => (![1,z] : Fin 2 → ℂ) i * star ((![1,z] : Fin 2 → ℂ) j))) *
          couplingCentering 2 := by
  unfold couplingCenteredInput
  congr 1
  congr 1
  ext i j
  change phaseDensity z i j / stationaryWeight (fun _ : Fin 2 => 1/2) i j = _
  rw [uniform_weight]
  simp [phaseDensity, outerProduct_apply, Complex.real_smul]
  ring

theorem positive_phase_norm_zero : couplingChi (fun _ : Fin 2 => 1/2) (phaseDensity 1) = 0 := by
  apply norm_two_eq_cap _ _ (phase_positive 1) 0 (by norm_num)
  rw [phase_centered]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [literal_centering_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, vecHead, vecTail]

theorem negative_phase_norm_two : couplingChi (fun _ : Fin 2 => 1/2) (phaseDensity (-1)) = 2 := by
  apply norm_two_eq_cap _ _ (phase_positive (-1)) 2 (by norm_num)
  rw [phase_centered]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [literal_centering_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, vecHead, vecTail]

theorem imaginary_phase_norm_one : couplingChi (fun _ : Fin 2 => 1/2) (phaseDensity Complex.I) = 1 := by
  apply norm_two_eq_cap _ _ (phase_positive Complex.I) 1 (by norm_num)
  rw [phase_centered]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [literal_centering_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, vecHead, vecTail, Complex.I_mul_I] <;> ring

private theorem negative_input_centered :
    couplingCenteredInput (fun _ : Fin 2 => 1) (-(1 : Operator 2)) = -couplingCentering 2 := by
  have hw : couplingUnweight (fun _ : Fin 2 => 1) (-(1 : Operator 2)) = -(1 : Operator 2) := by
    ext i j
    norm_num [couplingUnweight, stationaryWeight, stationaryAmplitude]
  rw [couplingCenteredInput, hw, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, couplingCentering_idempotent]

-- The raw cap-zero certificate alone cannot bound the norm for a nonpositive input.
theorem nonpositive_input_boundary :
    (¬ (-(1 : Operator 2)).PosSemidef) ∧
      ((0 : ℂ) • couplingCentering 2 -
        couplingCenteredInput (fun _ : Fin 2 => 1) (-(1 : Operator 2))).PosSemidef ∧
      0 < couplingChi (fun _ : Fin 2 => 1) (-(1 : Operator 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hd := (Complex.nonneg_iff.mp (h.diag_nonneg (i := (0 : Fin 2)))).1
    norm_num at hd
  · rw [negative_input_centered]
    simpa using couplingCentering_positive 2
  · rw [couplingChi, negative_input_centered]
    apply norm_pos_iff.mpr
    intro hz
    have he : -couplingCentering 2 = (0 : Operator 2) :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective (by simpa using hz)
    have hd := congrArg (fun A : Operator 2 => A 0 0) he
    norm_num [couplingCentering] at hd

-- Reuse the independently established existing non-grand source fixture; no CP
-- theorem is reproved and no full-matrix certificate remains as a caller input.
theorem existing_non_grand_chi (ρ : Operator 3) (hρ : IsDensityOperator ρ) (m : ℕ) :
    (¬ QuantumAlgorithmResearch.CouplingCPCharacterization.IsGrand
      (QuantumAlgorithmResearch.CouplingCPCharacterization.coupling (-(1/2 : ℝ)))) ∧
      Matrix.traceNorm (couplingIterate IndependentTrineLaplacian.pi
        IndependentTrineLaplacian.trine m ρ - qsampleMatrix IndependentTrineLaplacian.pi) / 2 ≤
      Real.sqrt (couplingChi IndependentTrineLaplacian.pi ρ *
        stationaryMeanSurvival IndependentTrineLaplacian.pi IndependentTrineLaplacian.trine m) := by
  exact IndependentTrineLaplacian.existing_non_grand_full_trace ρ hρ
    (couplingChi IndependentTrineLaplacian.pi ρ)
    (couplingChi_certificate IndependentTrineLaplacian.pi ρ hρ.1) m

-- All three coherent norm fixtures are physical density inputs with identical
-- populations. Their different chi values therefore cannot be inferred from diag rho.
theorem same_populations_physical_phases :
    IsDensityOperator (phaseDensity 1) ∧ IsDensityOperator (phaseDensity (-1)) ∧
      IsDensityOperator (phaseDensity Complex.I) ∧
      ∀ i : Fin 2, phaseDensity 1 i i = (1/2 : ℂ) ∧
        phaseDensity (-1) i i = (1/2 : ℂ) ∧ phaseDensity Complex.I i i = (1/2 : ℂ) := by
  refine ⟨⟨phase_positive 1, ?_⟩, ⟨phase_positive (-1), ?_⟩,
    ⟨phase_positive Complex.I, ?_⟩, ?_⟩
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, phaseDensity,
      outerProduct_apply, Complex.real_smul]
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, phaseDensity,
      outerProduct_apply, Complex.real_smul]
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, phaseDensity,
      outerProduct_apply, Complex.real_smul]
  · intro i
    fin_cases i <;> norm_num [phaseDensity, outerProduct_apply, Complex.real_smul]

#print axioms actual_euclidean_operator_norm
#print axioms positive_input_norm_certificate
#print axioms norm_supplies_actual_certificate
#print axioms nonorthogonal_gram
#print axioms raw_compressed_certificate
#print axioms actual_norm_compressed_certificate
#print axioms zero_dimension
#print axioms singleton_centering
#print axioms singleton_norm
#print axioms literal_centering_two
#print axioms literal_difference_two
#print axioms literal_gram_two
#print axioms zero_gram
#print axioms actual_source_projection
#print axioms actual_source_full_halftrace
#print axioms actual_source_survival_envelope
#print axioms negative_cap_boundary
#print axioms uniform_mixed_norm_one
#print axioms nonuniform_mixed_norm_one
#print axioms positive_phase_norm_zero
#print axioms negative_phase_norm_two
#print axioms imaginary_phase_norm_one
#print axioms nonpositive_input_boundary
#print axioms existing_non_grand_chi
#print axioms same_populations_physical_phases
end IndependentCenteredChi

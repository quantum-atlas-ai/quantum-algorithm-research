import QuantumAlgorithmResearch.CouplingWarmStart.PureChi
import Qatlib.Foundations.PureStateMath.Qubit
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
namespace IndependentPureChi
variable {N : ℕ}

theorem operator_chi_le_actual_centered_trace (π : Fin N → ℝ) (ρ : Operator N)
    (hρ : ρ.PosSemidef) :
    couplingChi π ρ ≤ (Matrix.trace (couplingCentering N * couplingUnweight π ρ *
      couplingCentering N)).re := by
  exact couplingChi_le_centered_trace π ρ hρ

theorem actual_complex_centered_trace (π : Fin N → ℝ) (hp : ∀ i, 0 ≤ π i)
    (X : Operator N) :
    Matrix.trace (couplingCentering N * couplingUnweight π X * couplingCentering N) =
      (∑ i, X i i / (π i : ℂ)) -
        (N : ℂ)⁻¹ * ∑ i, ∑ j, X i j / stationaryWeight π i j := by
  exact couplingCenteredInput_trace π hp X

theorem unweight_actual_pure_input (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingUnweight π (outerProduct ψ) =
      outerProduct (fun i => ψ i / stationaryAmplitude π i) := by
  exact couplingUnweight_outerProduct π ψ

theorem centered_actual_pure_input (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingCenteredInput π (outerProduct ψ) =
      outerProduct (couplingCentering N *ᵥ (fun i => ψ i / stationaryAmplitude π i)) := by
  exact couplingCenteredInput_outerProduct π ψ

theorem actual_pure_operator_norm (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) =
      ∑ i, Complex.normSq ((couplingCentering N *ᵥ
        (fun j => ψ j / stationaryAmplitude π j)) i) := by
  exact couplingChi_outerProduct π ψ

theorem actual_rank_one_trace (π : Fin N → ℝ) (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) =
      (Matrix.trace (couplingCentering N * couplingUnweight π (outerProduct ψ) *
        couplingCentering N)).re := by
  exact couplingChi_pure_trace π ψ

theorem literal_pure_scalar_formula (π : Fin N → ℝ) (hp : ∀ i, 0 ≤ π i)
    (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) =
      (∑ i, Complex.normSq (ψ i) / π i) -
        (N : ℝ)⁻¹ * Complex.normSq (∑ i, ψ i / (Real.sqrt (π i) : ℂ)) := by
  exact couplingChi_pure_formula π hp ψ

theorem full_matrix_scalar_trace_cap (π : Fin N → ℝ) (hp : ∀ i, 0 ≤ π i)
    (ρ : Operator N) (hρ : ρ.PosSemidef) :
    couplingChi π ρ ≤ ((∑ i, ρ i i / (π i : ℂ)) -
      (N : ℂ)⁻¹ * ∑ i, ∑ j, ρ i j / stationaryWeight π i j).re := by
  have h := couplingChi_le_centered_trace π ρ hρ
  rw [couplingCenteredInput_trace π hp] at h
  exact h

theorem empty_pure_formula (π : Fin 0 → ℝ) (ψ : Fin 0 → ℂ) :
    couplingChi π (outerProduct ψ) = 0 := by
  rw [couplingChi_outerProduct]
  exact Finset.sum_empty

theorem singleton_pure_zero (π : Fin 1 → ℝ) (ψ : Fin 1 → ℂ) :
    couplingChi π (outerProduct ψ) = 0 := by
  have hp : couplingCentering 1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [couplingCentering]
  rw [couplingChi_outerProduct, hp]
  simp

theorem zero_weight_extension :
    couplingChi (fun _ : Fin 2 => 0) (outerProduct (fun _ : Fin 2 => (1 : ℂ))) = 0 := by
  rw [couplingChi_pure_formula _ (fun _ => le_rfl)]
  norm_num [Fin.sum_univ_two]

noncomputable def p : Fin 2 → ℝ := ![9/25,16/25]
noncomputable def psi (z : ℂ) : Fin 2 → ℂ := ![3/5,(4/5)*z]

private theorem p_nonnegative : ∀ i, 0 ≤ p i := by intro i; fin_cases i <;> norm_num [p]
private theorem root_zero : Real.sqrt (9/25 : ℝ) = 3/5 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
private theorem root_one : Real.sqrt (16/25 : ℝ) = 4/5 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
private theorem root_nine : Real.sqrt (9 : ℝ) = 3 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
private theorem root_sixteen : Real.sqrt (16 : ℝ) = 4 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
private theorem root_twenty_five : Real.sqrt (25 : ℝ) = 5 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

theorem nonuniform_pure_positive : couplingChi p (outerProduct (psi 1)) = 0 := by
  rw [couplingChi_pure_formula p p_nonnegative]
  norm_num [p, psi, Fin.sum_univ_two, root_zero, root_one, root_nine, root_sixteen,
    root_twenty_five, Complex.normSq_apply]

theorem nonuniform_pure_negative : couplingChi p (outerProduct (psi (-1))) = 2 := by
  rw [couplingChi_pure_formula p p_nonnegative]
  norm_num [p, psi, Fin.sum_univ_two, root_zero, root_one, root_nine, root_sixteen,
    root_twenty_five, Complex.normSq_apply]

theorem nonuniform_pure_imaginary : couplingChi p (outerProduct (psi Complex.I)) = 1 := by
  rw [couplingChi_pure_formula p p_nonnegative]
  norm_num [p, psi, Fin.sum_univ_two, root_zero, root_one, root_nine, root_sixteen,
    root_twenty_five, Complex.normSq_apply]

theorem nonuniform_imaginary_physical : IsDensityOperator (outerProduct (psi Complex.I)) ∧
    ∀ i, outerProduct (psi Complex.I) i i = (p i : ℂ) := by
  have hpos : (outerProduct (psi Complex.I)).PosSemidef := by
    change (Matrix.vecMulVec (psi Complex.I) (star (psi Complex.I))).PosSemidef
    exact Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨⟨hpos, ?_⟩, ?_⟩
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, psi, outerProduct_apply, map_ofNat]
    ring_nf
    norm_num
  · intro i
    fin_cases i
    · norm_num [p, psi, outerProduct_apply, map_ofNat]
    · norm_num [p, psi, outerProduct_apply, map_ofNat]
      ring_nf
      norm_num

noncomputable def imaginaryUnit : Operator 2 := fun i j =>
  if i = 0 ∧ j = 1 then Complex.I else 0

theorem imaginary_complex_trace :
    Matrix.trace (couplingCenteredInput p imaginaryUnit) = -(25/24 : ℂ)*Complex.I := by
  rw [couplingCenteredInput_trace p p_nonnegative]
  norm_num [p, imaginaryUnit, Fin.sum_univ_two, stationaryWeight, stationaryAmplitude,
    root_zero, root_one, root_nine, root_sixteen, root_twenty_five]
  ring

-- The scalar formula consumes the same source channel, with physical input
-- normalization retained as density of the actual outer product.
theorem original_source_explicit_pure_bound (π : Fin N → ℝ) (hp : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ψ : Fin N → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m (outerProduct ψ) - qsampleMatrix π) / 2 ≤
      Real.sqrt (((∑ i, Complex.normSq (ψ i) / π i) -
        (N : ℝ)⁻¹ * Complex.normSq (∑ i, ψ i / (Real.sqrt (π i) : ℂ))) *
          stationaryMeanSurvival π C m) := by
  exact coupling_pure_trace_bound π hp hsum P C hC hmarginal hCP hswap hstat ψ hψ m

-- The scalar retains every complex coherence, rather than using populations only.
theorem literal_trace_parameter (π : Fin N → ℝ) (ρ : Operator N) :
    couplingTraceParameter π ρ = (∑ i, (ρ i i).re / π i) -
      (N : ℝ)⁻¹ * (∑ i, ∑ j, ρ i j / stationaryWeight π i j).re := rfl

theorem trace_parameter_actual_certificate (π : Fin N → ℝ) (hp : ∀ i, 0 ≤ π i)
    (ρ : Operator N) (hρ : ρ.PosSemidef) :
    (Matrix.trace (couplingCenteredInput π ρ)).re = couplingTraceParameter π ρ ∧
      couplingChi π ρ ≤ couplingTraceParameter π ρ ∧
      0 ≤ couplingTraceParameter π ρ ∧
      ((couplingTraceParameter π ρ : ℂ) • couplingCentering N -
        couplingCenteredInput π ρ).PosSemidef := by
  exact ⟨couplingCenteredInput_trace_re π hp ρ,
    couplingChi_le_traceParameter π hp ρ hρ, couplingTraceParameter_nonneg π hp ρ hρ,
    couplingTraceParameter_certificate π hp ρ hρ⟩

theorem pure_trace_parameter_exact (π : Fin N → ℝ) (hp : ∀ i, 0 ≤ π i)
    (ψ : Fin N → ℂ) :
    couplingChi π (outerProduct ψ) = couplingTraceParameter π (outerProduct ψ) := by
  exact couplingChi_pure_traceParameter π hp ψ

theorem basis_inverse_probability (π : Fin N → ℝ) (hp : ∀ i, 0 ≤ π i)
    (x : Fin N) :
    couplingChi π (outerProduct (Qatlib.Foundations.PureStateMath.Ket x)) = (1 - (N : ℝ)⁻¹) / π x := by
  exact couplingChi_basis_formula π hp x

theorem concrete_basis_loss :
    couplingChi p (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) = 25/18 ∧
      couplingChi p (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2))) = 25/32 := by
  constructor <;> rw [couplingChi_basis_formula p p_nonnegative] <;> norm_num [p]

theorem actual_source_trace_parameter (π : Fin N → ℝ) (hp : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingTraceParameter π ρ * stationaryMeanSurvival π C m) := by
  exact couplingTraceParameter_trace_bound π hp hsum P C hC hmarginal hCP hswap hstat ρ hρ m

theorem actual_source_trace_parameter_envelope (π : Fin N → ℝ) (hp : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (m : ℕ) (q : ℝ)
    (hq : ∀ i j, survival C m i j ≤ q) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingTraceParameter π ρ * q) := by
  exact couplingTraceParameter_trace_bound_of_survival π hp hsum P C hC hmarginal hCP
    hswap hstat ρ hρ m q hq

theorem actual_source_pure_envelope (π : Fin N → ℝ) (hp : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ψ : Fin N → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (m : ℕ) (q : ℝ)
    (hq : ∀ i j, survival C m i j ≤ q) :
    Matrix.traceNorm (couplingIterate π C m (outerProduct ψ) - qsampleMatrix π) / 2 ≤
      Real.sqrt (((∑ i, Complex.normSq (ψ i) / π i) -
        (N : ℝ)⁻¹ * Complex.normSq (∑ i, ψ i / (Real.sqrt (π i) : ℂ))) * q) := by
  exact coupling_pure_trace_bound_of_survival π hp hsum P C hC hmarginal hCP hswap
    hstat ψ hψ m q hq

#print axioms operator_chi_le_actual_centered_trace
#print axioms actual_complex_centered_trace
#print axioms unweight_actual_pure_input
#print axioms centered_actual_pure_input
#print axioms actual_pure_operator_norm
#print axioms actual_rank_one_trace
#print axioms literal_pure_scalar_formula
#print axioms full_matrix_scalar_trace_cap
#print axioms empty_pure_formula
#print axioms singleton_pure_zero
#print axioms zero_weight_extension
#print axioms nonuniform_pure_positive
#print axioms nonuniform_pure_negative
#print axioms nonuniform_pure_imaginary
#print axioms nonuniform_imaginary_physical
#print axioms imaginary_complex_trace
#print axioms original_source_explicit_pure_bound
#print axioms literal_trace_parameter
#print axioms trace_parameter_actual_certificate
#print axioms pure_trace_parameter_exact
#print axioms basis_inverse_probability
#print axioms concrete_basis_loss
#print axioms actual_source_trace_parameter
#print axioms actual_source_trace_parameter_envelope
#print axioms actual_source_pure_envelope
end IndependentPureChi

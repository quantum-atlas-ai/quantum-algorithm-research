import QuantumAlgorithmResearch.CouplingWarmStart.LaplacianTransport
import QuantumAlgorithmResearch.CouplingCPCharacterization.Channel
import QuantumAlgorithmResearch.CouplingCPCharacterization.Classical
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

set_option autoImplicit false

open Matrix
open Qatlib
open QuantumAlgorithmResearch.CouplingWarmStart
open scoped BigOperators ComplexOrder MatrixOrder

namespace IndependentLaplacianTransport

variable {N : ℕ}

-- Literal forward coordinates, including arbitrary imaginary matrix entries.
theorem actual_forward_coordinates (C : CouplingMatrix N) (X : Operator N)
    (a b : Fin N) :
    couplingForward C X a b = ∑ q : Fin N × Fin N, (C (a,b) q : ℂ) * X q.1 q.2 := by
  exact couplingForward_apply C X a b

-- The forward action composes in the opposite convention to the source adjoint lift.
theorem forward_product_order (C D : CouplingMatrix N) (X : Operator N) :
    couplingForward (C * D) X = couplingForward C (couplingForward D X) := by
  rw [couplingForward_mul]
  rfl

theorem original_lift_all_complex_pairing (π : Fin N → ℝ) (C : CouplingMatrix N)
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (m : ℕ) (X Y : Operator N) :
    Matrix.trace (couplingIterate π C m X * Y) =
      Matrix.trace (X * (couplingWeightedForward π C)^[m] Y) := by
  exact couplingIterate_forward_trace π C hswap m X Y

theorem original_lift_constructed_laplacian (π : Fin N → ℝ)
    (hπ : ∀ i, 0 < π i) (C : CouplingMatrix N)
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (m : ℕ) (X : Operator N) :
    Matrix.trace ((1 - qsampleMatrix π) * couplingIterate π C m X) =
      Matrix.trace (couplingUnweight π X *
        ((couplingForward C ^ m) (stationaryLaplacian π))) := by
  exact coupling_laplacian_trace_duality π hπ C hswap m X

-- CP is the actual original lift; entrywise nonnegative C alone is not substituted.
theorem actual_forward_positive (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (X : Operator N) (hX : X.PosSemidef) : (couplingForward C X).PosSemidef := by
  exact couplingForward_positive π hπ C hCP hswap X hX

theorem actual_laplacian_positive (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (C : CouplingMatrix N)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i)) (m : ℕ) :
    (((couplingForward C ^ m) (stationaryLaplacian π))).PosSemidef := by
  exact couplingLaplacian_positive π hπ hsum C hCP hswap m

-- Row centering needs the literal first marginal, with no CP or convergence hypothesis.
theorem actual_row_centered (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (m : ℕ) (a : Fin N) : ∑ b, couplingLaplacian π C m a b = 0 := by
  exact couplingLaplacian_row_zero π hπ hsum P C hmarginal m a

theorem actual_orthogonally_centered (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i)) (m : ℕ) :
    ((1 : Operator N) - Matrix.of (fun (_ _ : Fin N) => (N : ℂ)⁻¹)) * couplingLaplacian π C m *
      ((1 : Operator N) - Matrix.of (fun (_ _ : Fin N) => (N : ℂ)⁻¹)) = couplingLaplacian π C m := by
  exact couplingLaplacian_centered π hπ hsum P C hmarginal hCP hswap m

-- Exact original survival is derived from C^m, not supplied as an output/error input.
theorem actual_weighted_survival_trace (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0) (m : ℕ) :
    Matrix.trace (couplingLaplacian π C m) =
      ((∑ i : Fin N, ∑ j : Fin N, π i * π j * survival C m i j : ℝ) : ℂ) := by
  exact couplingLaplacian_trace π hπ hsum C hC hCP hswap hstat m

-- Same covariance formula at m=0, without a preparation oracle.
theorem initial_nonuniform_entry (i j : Fin 2) :
    stationaryLaplacian (![1/5,4/5] : Fin 2 → ℝ) i j =
      (if i = j then ((![1/5,4/5] : Fin 2 → ℝ) i : ℂ) else 0) -
      ((![1/5,4/5] : Fin 2 → ℝ) i : ℂ) * ((![1/5,4/5] : Fin 2 → ℝ) j : ℂ) := by
  apply stationaryLaplacian_apply
  intro i
  fin_cases i <;> norm_num

-- No positive spectral root is inferred in the singleton extension.
theorem singleton_all_steps_zero (C : CouplingMatrix 1) (m : ℕ) :
    couplingLaplacian (fun _ : Fin 1 => 1) C m = 0 := by
  have hz : stationaryLaplacian (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [stationaryLaplacian_apply _ (fun _ => by norm_num)]
    norm_num
  change (couplingForward C ^ m) (stationaryLaplacian (fun _ : Fin 1 => (1 : ℝ))) = 0
  rw [hz]
  exact map_zero _

def next (i : Fin 3) : Fin 3 := ![1,2,0] i

def cycle : CouplingMatrix 3 := fun q p =>
  if q = (next p.1, next p.2) then 1 else 0

def iE (a b : Fin 3) : Operator 3 :=
  fun i j => if i = a ∧ j = b then Complex.I else 0

theorem directed_cycle_forward : couplingForward cycle (iE 0 1) = iE 1 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [couplingForward_apply, cycle, next, iE,
      Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem directed_cycle_adjoint :
    couplingLift (fun _ : Fin 3 => 1) cycle (iE 0 1) = iE 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [couplingLift_apply, stationaryWeight, stationaryAmplitude, cycle, next,
      iE, Fintype.sum_prod_type, Fin.sum_univ_succ]

-- A nonuniform numerical covariance checks the exact D-pi*pi^T convention.
theorem initial_nonuniform_matrix :
    stationaryLaplacian (![1/5,4/5] : Fin 2 → ℝ) =
      (!![(4/25 : ℂ), -(4/25); -(4/25), (4/25)] : Operator 2) := by
  ext i j
  rw [stationaryLaplacian_apply _ (by intro a; fin_cases a <;> norm_num)]
  fin_cases i <;> fin_cases j <;> norm_num

theorem right_center_without_CP (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i) (m : ℕ) :
    couplingLaplacian π C m * couplingCentering N = couplingLaplacian π C m := by
  exact couplingLaplacian_mul_centering π hπ hsum P C hmarginal m

theorem full_complex_centered_pairing (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (m : ℕ) (X : Operator N) :
    Matrix.trace ((couplingCentering N * couplingUnweight π X * couplingCentering N) *
      couplingLaplacian π C m) =
      Matrix.trace (couplingUnweight π X * couplingLaplacian π C m) := by
  exact couplingCenteredInput_trace_laplacian π hπ hsum P C hmarginal hCP hswap m X

theorem raw_certificate_projection (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (X : Operator N) (κ : ℝ)
    (hcert : ((κ : ℂ) • couplingCentering N -
      couplingCentering N * couplingUnweight π X * couplingCentering N).PosSemidef)
    (m : ℕ) :
    (Matrix.trace ((1 - qsampleMatrix π) * couplingIterate π C m X)).re ≤
      κ * ∑ i : Fin N, ∑ j : Fin N, π i * π j * survival C m i j := by
  exact centered_coupling_projection_bound π hπ hsum P C hC hmarginal hCP hswap
    hstat X κ hcert m

theorem raw_certificate_actual_full_trace (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (κ : ℝ)
    (hcert : ((κ : ℂ) • couplingCentering N -
      couplingCentering N * couplingUnweight π ρ * couplingCentering N).PosSemidef)
    (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (κ * ∑ i : Fin N, ∑ j : Fin N, π i * π j * survival C m i j) := by
  exact centered_coupling_trace_bound π hπ hsum P C hC hmarginal hCP hswap
    hstat ρ hρ κ hcert m

-- Singleton centering imposes no artificial positivity requirement on kappa.
theorem singleton_negative_certificate (X : Operator 1) :
    (((-7 : ℝ) : ℂ) • couplingCentering 1 -
      couplingCenteredInput (fun _ : Fin 1 => 1) X).PosSemidef := by
  have hc : couplingCentering 1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [couplingCentering]
  simp only [couplingCenteredInput, hc, Matrix.zero_mul, Matrix.mul_zero, smul_zero, sub_zero]
  exact Matrix.PosSemidef.zero

-- Literal entries rule out pointwise function-one/all-ones mis-elaboration.
theorem literal_centering_two : couplingCentering 2 =
    (!![(1/2 : ℂ), -(1/2); -(1/2), (1/2)] : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [couplingCentering]

theorem literal_centering_one : couplingCentering 1 = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [couplingCentering]

theorem original_survival_envelope_full_trace (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (Fin N × Fin N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a,b) (i,j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a,b) (i,j) = C (b,a) (j,i))
    (hstat : ∀ a b : Fin N, ∑ i, π i * C (a,b) (i,i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hcert : ((κ : ℂ) • couplingCentering N -
      couplingCentering N * couplingUnweight π ρ * couplingCentering N).PosSemidef)
    (m : ℕ) (s : ℝ) (hsurvival : ∀ i j, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (κ * s) := by
  exact centered_coupling_trace_bound_of_survival π hπ hsum P C hC hmarginal hCP
    hswap hstat ρ hρ κ hκ hcert m s hsurvival

#print axioms actual_forward_coordinates
#print axioms forward_product_order
#print axioms original_lift_all_complex_pairing
#print axioms original_lift_constructed_laplacian
#print axioms actual_forward_positive
#print axioms actual_laplacian_positive
#print axioms actual_row_centered
#print axioms actual_orthogonally_centered
#print axioms actual_weighted_survival_trace
#print axioms initial_nonuniform_entry
#print axioms singleton_all_steps_zero
#print axioms directed_cycle_forward
#print axioms directed_cycle_adjoint

#print axioms initial_nonuniform_matrix
#print axioms right_center_without_CP
#print axioms full_complex_centered_pairing
#print axioms raw_certificate_projection
#print axioms raw_certificate_actual_full_trace
#print axioms singleton_negative_certificate

#print axioms literal_centering_two
#print axioms literal_centering_one

#print axioms original_survival_envelope_full_trace

end IndependentLaplacianTransport

namespace IndependentTrineLaplacian

noncomputable def trine : CouplingMatrix 3 := fun q p => QuantumAlgorithmResearch.CouplingCPCharacterization.coupling (-(1/2 : ℝ)) q.1 q.2 p.1 p.2
noncomputable def pi : Fin 3 → ℝ := fun _ => 1/3

private theorem weight_constant (i j : Fin 3) : stationaryWeight pi i j = (1/3 : ℂ) := by
  change stationaryWeight pi i i = _
  rw [stationaryWeight_diag pi (fun _ => by norm_num [pi])]
  norm_num [pi]

-- Uniform stationary cancellation is proved, not assumed from the two map names.
theorem actual_original_map :
    couplingLift pi trine = QuantumAlgorithmResearch.CouplingCPCharacterization.sourceMap (-(1/2 : ℝ)) := by
  ext A i j
  simp only [couplingLift_apply, weight_constant, trine, Fintype.sum_prod_type]
  change (1/3 : ℂ) * (∑ a : Fin 3, ∑ b : Fin 3,
    (QuantumAlgorithmResearch.CouplingCPCharacterization.coupling (-(1/2 : ℝ)) a b i j : ℂ) * (A a b / (1/3 : ℂ))) =
      ∑ a : Fin 3, ∑ b : Fin 3, (QuantumAlgorithmResearch.CouplingCPCharacterization.coupling (-(1/2 : ℝ)) a b i j : ℂ) * A a b
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  ring

private theorem classical_legal : QuantumAlgorithmResearch.CouplingCPCharacterization.IsLegal (QuantumAlgorithmResearch.CouplingCPCharacterization.coupling (-(1/2 : ℝ))) :=
  QuantumAlgorithmResearch.CouplingCPCharacterization.coupling_legal _ (by norm_num) (by norm_num)

private theorem actual_CP : CompletelyPositive (couplingLift pi trine) := by
  rw [actual_original_map]
  exact QuantumAlgorithmResearch.CouplingCPCharacterization.sourceMap_completelyPositive _ (by norm_num) (by norm_num)

private theorem positive_pi : ∀ i, 0 < pi i := by intro i; norm_num [pi]
private theorem normalized_pi : ∑ i, pi i = 1 := by norm_num [pi, Fin.sum_univ_three]

private theorem exchange : ∀ a b i j : Fin 3, trine (a,b) (i,j) = trine (b,a) (j,i) :=
  classical_legal.2.2.2.2

private theorem stochastic : trine ∈ Matrix.colStochastic ℝ (Fin 3 × Fin 3) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun q p => classical_legal.1 q.1 q.2 p.1 p.2, ?_⟩
  intro p
  simp only [Fintype.sum_prod_type, trine]
  simp_rw [classical_legal.2.1]
  norm_num [QuantumAlgorithmResearch.CouplingCPCharacterization.kernel, Fin.sum_univ_three]

private theorem stationary : ∀ a b : Fin 3,
    ∑ i, pi i * trine (a,b) (i,i) = if a = b then pi a else 0 := by
  intro a b
  simp only [trine]
  simp_rw [classical_legal.2.2.2.1]
  by_cases hab : a = b <;> simp [hab, pi, QuantumAlgorithmResearch.CouplingCPCharacterization.kernel]

-- This explicitly consumes the new original-lift theorem on an already proved
-- CP coupling which already has a formal obstruction to every grand coupling.
theorem existing_non_grand_full_trace (ρ : Operator 3) (hρ : IsDensityOperator ρ)
    (κ : ℝ) (hcert : ((κ : ℂ) • couplingCentering 3 -
      couplingCenteredInput pi ρ).PosSemidef) (m : ℕ) :
    (¬ QuantumAlgorithmResearch.CouplingCPCharacterization.IsGrand (QuantumAlgorithmResearch.CouplingCPCharacterization.coupling (-(1/2 : ℝ)))) ∧
      Matrix.traceNorm (couplingIterate pi trine m ρ - qsampleMatrix pi) / 2 ≤
        Real.sqrt (κ * stationaryMeanSurvival pi trine m) := by
  refine ⟨QuantumAlgorithmResearch.CouplingCPCharacterization.trine_not_grand, ?_⟩
  exact centered_coupling_trace_bound pi positive_pi normalized_pi QuantumAlgorithmResearch.CouplingCPCharacterization.kernel trine
    stochastic classical_legal.2.1 actual_CP exchange stationary ρ hρ κ hcert m

#print axioms actual_original_map
#print axioms existing_non_grand_full_trace
end IndependentTrineLaplacian

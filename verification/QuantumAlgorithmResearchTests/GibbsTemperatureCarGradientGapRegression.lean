import QuantumAlgorithmResearch.GibbsParentHamiltonian.TemperatureCarGradientGap
import QuantumAlgorithmResearchTests.GibbsBalancedCarGradientGapRegression
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-! Actual CAR, complex frame, original six Pauli rows, zero-length anchors,
real path powers, and nonzero-gradient parameter-boundary regressions. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

noncomputable section

private def jwCreate : Fin 2 → Operator 4 :=
  ![!![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,1,0,0],
    !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,-1,0]]
private def modeFrame : Matrix (Fin 2) (Fin 2) ℂ := !![1,3*Complex.I/5; 0,4/5]
private def inverseFrame : Matrix (Fin 2) (Fin 2) ℂ := !![1,-3*Complex.I/4; 0,5/4]
private def jwNumber (i : Fin 2) : Operator 4 := jwCreate i*(jwCreate i)ᴴ
private def jwParity (i : Fin 2) : Operator 4 := 1-(2:ℂ) • jwNumber i
private def jwPauli (q : Fin 2 × Fin 3) : Operator 4 :=
  ![![jwCreate 0+(jwCreate 0)ᴴ, Complex.I • (jwCreate 0-(jwCreate 0)ᴴ), jwParity 0],
    ![jwParity 0*(jwCreate 1+(jwCreate 1)ᴴ),
      Complex.I • (jwParity 0*(jwCreate 1-(jwCreate 1)ᴴ)), jwParity 1]] q.1 q.2
private def physicalCreate (i : Fin 2) : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (jwCreate i)

/-- The exact scalar continuation at the tracial endpoint retains exponent four. -/
theorem gtcg_tracial_powers :
    carTemperatureKappa 0=Real.sqrt 2 ∧
    carTemperaturePathPower 0=(1/2:ℝ) ∧ carTemperatureGapPower 0=4 := by
  norm_num [carTemperatureKappa,carTemperaturePathPower,carTemperatureGapPower]

/-- The strict uniform exponent uses the whole closed theta interval. -/
theorem gtcg_endpoint_exponent :
    4≤carTemperatureGapPower 1 ∧ carTemperatureGapPower 1<47/10 := by
  refine ⟨?_,carTemperatureGapPower_lt 1 (by norm_num)⟩
  rw [carTemperatureGapPower_eq]
  have h := carTemperaturePathPower_ge_half 1
  linarith only [h]

/-- Both exact commutator envelope directions are available at theta=1. -/
theorem gtcg_endpoint_kappa :
    1≤carTemperatureKappa 1 ∧ carTemperatureKappa 1≤9/5 :=
  ⟨carTemperatureKappa_ge_one 1,carTemperatureKappa_le_nine_fifths 1 (by norm_num)⟩

theorem gtcg_actual_jw_car : SourceCarRelations jwCreate := gbcg_actual_jw_car

/-- The squared frame consumer is exercised with a genuinely complex inverse. -/
theorem gtcg_actual_complex_frame_sq (ρ Y : Operator 4) :
    ∑ a, (kmsNorm ρ (jwCreate a*Y-Y*jwCreate a)^2+
      kmsNorm ρ ((jwCreate a)ᴴ*Y-Y*(jwCreate a)ᴴ)^2)≤
      4*∑ i, carPairedGradient ρ Y jwCreate (fun k => modeFrame k i)^2 :=
  gbcg_actual_complex_frame_sq ρ Y

theorem gtcg_actual_six_pauli_table (q : Fin 2 × Fin 3) :
    jwPauli q=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q := gbcg_actual_six_pauli_table q

/-- The original n=2 source has all six proposals and normalization 1/12. -/
theorem gtcg_six_source_normalization
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
      (thermalSandwich (hermGibbs H hH β) Y)=
      (1/12:ℝ)*carSourceGradient (hermGibbs H hH β)
        (fun a => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 a)) Y^2 :=
  gbcg_six_source_normalization H hH β Y

/-- Scalar inputs exercise the homogeneous zero-gradient boundary. -/
theorem gtcg_zero_gradient (ρ : Operator 4) (c : ℂ) (u : Fin 2 → ℂ) :
    carSourceGradient ρ jwPauli (c • (1:Operator 4))=0 ∧
      carPairedGradient ρ (c • (1:Operator 4)) jwCreate u=0 :=
  gbcg_zero_gradient ρ c u

theorem gtcg_actual_nonzero_gradient :
    kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0)^2=2 :=
  gbcg_actual_jw_gradient_sq

/-- The zero overlap denominator cannot pay an actual nonzero quadratic row. -/
theorem gtcg_sigma_zero_rejected :
    ¬kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0)^2≤
      (576/(0:ℝ)^2)*carSourceGradient 1 jwPauli (jwNumber 0)^2 := by
  rw [gtcg_actual_nonzero_gradient]
  norm_num

/-- A zero fixed-anchor denominator also contradicts the actual CAR gradient. -/
theorem gtcg_delta_zero_rejected :
    ¬kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0)≤
      (16*2^38/(0:ℝ))*carSourceGradient 1 jwPauli (jwNumber 0) := by
  intro h
  norm_num at h
  have hnonneg : 0≤kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0) := Real.sqrt_nonneg _
  have hs := gtcg_actual_nonzero_gradient
  nlinarith only [h,hnonneg,hs]

/-- The old singleton choice sigma=1 exceeds the sharpened absorption cap. -/
theorem gtcg_singleton_sigma_cap_rejected : ¬(1:ℝ)≤1/24 := by norm_num

/-- A zero-length anchor with an empty interval has exactly zero local cost. -/
theorem gtcg_empty_anchor_path
    (z : Fin 2 → ℝ) (k b σ p : ℝ) (hz : ∀ i, 0≤z i)
    (hk : 0≤k) (hp : 0≤p)
    (hpath : k≤Real.sqrt 2*∑ i∈(∅:Finset (Fin 2)), (0:ℝ)*z i) :
    k=0 := by
  have h := car_temperature_path_sq z (fun _ => 0) ∅ k b σ 0 p
    hz hk (by norm_num) hp (by simp)
    (by simp) hpath
  simp only [Finset.sum_empty,mul_zero] at h
  nlinarith only [h,hk]

/-- The singleton source interval retains the exact 576 local square coefficient. -/
theorem gtcg_singleton_path
    (z : Fin 2 → ℝ) (k b σ p : ℝ) (hz : ∀ i, 0≤z i)
    (hk : 0≤k) (hp : 0≤p)
    (hpath : k≤Real.sqrt 2*((12*b/σ)*z 0)) :
    k^2≤(576*b^2/σ^2)*(z 0)^2 := by
  have h := car_temperature_path_sq z (fun _ => 12*b/σ) {0} k b σ 1 p
    hz hk (by norm_num) hp (by norm_num)
    (by intro i _; simp)
    (by simpa only [Finset.sum_singleton] using hpath)
  simpa only [Real.one_rpow,mul_one,Finset.sum_singleton] using h

/-- At n=2 both fixed boundary modes use zero-length transport paths. -/
theorem gtcg_n2_zero_distances (p : ℝ) (hp : (1/2:ℝ)≤p) :
    ∑ i : Fin 2, ((![0,0] i:ℕ):ℝ)^(2*p+1)≤(2:ℝ)^(2*p+2)/4 := by
  apply car_temperature_distance_sum (by decide) _ p hp
  · intro i
    exact Nat.cast_nonneg _
  · intro i
    fin_cases i <;> norm_num

/-- The first nonzero boundary distance is included at n=3 and p=1/2. -/
theorem gtcg_n3_half_power_distances :
    (∑ i : Fin 3, ((![0,0,1] i:ℕ):ℝ)^(2*(1/2:ℝ)+1))=1 ∧
    (∑ i : Fin 3, ((![0,0,1] i:ℕ):ℝ)^(2*(1/2:ℝ)+1))≤
      (3:ℝ)^(2*(1/2:ℝ)+2)/4 := by
  refine ⟨by norm_num [Fin.sum_univ_succ],?_⟩
  apply car_temperature_distance_sum (by decide) _ (1/2) (by norm_num)
  · intro i
    exact Nat.cast_nonneg _
  · intro i
    fin_cases i <;> norm_num

/-- The finite distance sum is exercised at genuinely nonintegral powers. -/
theorem gtcg_n6_real_power_distances :
    (∑ i : Fin 6, ((![0,0,1,1,2,2] i:ℕ):ℝ)^(5/2:ℝ))≤(6:ℝ)^(7/2:ℝ)/4 := by
  have h := car_temperature_distance_sum (n:=6) (by decide)
    (fun i => ((![0,0,1,1,2,2] i:ℕ):ℝ)) (3/4) (by norm_num)
    (fun _ => Nat.cast_nonneg _)
    (by intro i; fin_cases i <;> norm_num)
  norm_num only [show 2*(3/4:ℝ)+1=5/2 by norm_num,
    show 2*(3/4:ℝ)+2=7/2 by norm_num] at h
  exact h

/-- Exact n=2 scalar specialization preserves all 24 and 12 losses. -/
theorem gtcg_n2_bounded_floor :
    (1:ℝ)/(2^105*2^4)≤
      (1/24:ℝ)^2*(1/2:ℝ)^2/(76896*(2^38)^2*1^2*2^4) := by
  have h := car_temperature_bounded_parameter_floor 1 1 (1/24) (1/2) 1 2 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [one_pow,one_mul,Real.rpow_ofNat] using h

/-- The physical endpoint uses actual lifted JW rows, the original six Pauli
proposals, and the explicitly supplied local analytic certificates. -/
theorem gtcg_actual_n2_physical_consumer
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (β J Jmin : ℝ)
    (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun a => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 a))
      physicalCreate modeFrame inverseFrame (2^38) (carTemperatureKappa (β*J)) M (δ/2))
    (q : TemperatureCarPathSourceData d σ (carTemperaturePathPower (β*J)))
    (hθ : |β*J|≤1)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M)
    (hσcost : β^2*Jmin^2≤24*σ) (hfield : M^2≤12*δ^2)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (physicalCreate a*Y-Y*physicalCreate a)^2+
        kmsNorm (hermGibbs H hH β) ((physicalCreate a)ᴴ*Y-Y*(physicalCreate a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (CFC.sqrt (hermGibbs H hH β))
      (β^4*Jmin^4/(2^105*(2:ℝ)^carTemperatureGapPower (β*J))) ∧
    β^4*Jmin^4/(2^105*(2:ℝ)^carTemperatureGapPower (β*J))≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  physicalDllPlain_temperature_bounded (by decide) H hH β J Jmin
    physicalCreate modeFrame inverseFrame σ δ M d q hθ hσ hσcap hδ hδcap hM hσcost hfield hcar

end

end QuantumAlgorithmResearchTests

/-! Audit every explicit public declaration in both new modules. -/

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperatureKappa
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperaturePathPower
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperatureGapPower
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperatureGapPower_eq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperaturePathPower_ge_half
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperaturePathPower_log
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperatureKappa_ge_one
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperatureKappa_le_nine_fifths
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_fixed_anchor_coefficient
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_rpow_square_mul
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_path_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_distance_sum
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_anchor_mass
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.TemperatureCarPathSourceData
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.TemperatureCarPathSourceData.row_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.TemperatureCarPathSourceData.sum_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_square_budget
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_square_budget_dyadic
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carTemperatureGapPower_lt
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_temperature_exact_of_carSource
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_dyadic_floor
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_parameter_floor
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_bounded_parameter_floor
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_temperature_exact
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_temperature_parameter
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_temperature_bounded
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_temperature_uniform_floor
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_temperature_bounded_uniform
#print axioms QuantumAlgorithmResearchTests.gtcg_tracial_powers
#print axioms QuantumAlgorithmResearchTests.gtcg_endpoint_exponent
#print axioms QuantumAlgorithmResearchTests.gtcg_endpoint_kappa
#print axioms QuantumAlgorithmResearchTests.gtcg_actual_jw_car
#print axioms QuantumAlgorithmResearchTests.gtcg_actual_complex_frame_sq
#print axioms QuantumAlgorithmResearchTests.gtcg_actual_six_pauli_table
#print axioms QuantumAlgorithmResearchTests.gtcg_six_source_normalization
#print axioms QuantumAlgorithmResearchTests.gtcg_zero_gradient
#print axioms QuantumAlgorithmResearchTests.gtcg_actual_nonzero_gradient
#print axioms QuantumAlgorithmResearchTests.gtcg_sigma_zero_rejected
#print axioms QuantumAlgorithmResearchTests.gtcg_delta_zero_rejected
#print axioms QuantumAlgorithmResearchTests.gtcg_singleton_sigma_cap_rejected
#print axioms QuantumAlgorithmResearchTests.gtcg_empty_anchor_path
#print axioms QuantumAlgorithmResearchTests.gtcg_singleton_path
#print axioms QuantumAlgorithmResearchTests.gtcg_n2_zero_distances
#print axioms QuantumAlgorithmResearchTests.gtcg_n3_half_power_distances
#print axioms QuantumAlgorithmResearchTests.gtcg_n6_real_power_distances
#print axioms QuantumAlgorithmResearchTests.gtcg_n2_bounded_floor
#print axioms QuantumAlgorithmResearchTests.gtcg_actual_n2_physical_consumer

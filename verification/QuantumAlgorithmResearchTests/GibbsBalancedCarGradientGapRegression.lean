import QuantumAlgorithmResearch.GibbsParentHamiltonian.BalancedCarGradientGap
import QuantumAlgorithmResearchTests.GibbsNonorthogonalCarRecoveryRegression
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-! Actual two-mode CAR matrices, all six original Pauli axes, complex inverse
frames, finite singleton paths, and nonzero-gradient endpoint checks. -/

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

/-- The fixture uses the actual four-dimensional Jordan–Wigner representation. -/
theorem gbcg_actual_jw_car : SourceCarRelations jwCreate :=
  gncr_actual_jw_car

private theorem frame_inverse : modeFrame*inverseFrame=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [modeFrame, inverseFrame, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- Both Schur directions are checked on the genuinely complex inverse frame. -/
theorem gbcg_actual_complex_frame_sq (ρ Y : Operator 4) :
    ∑ a, (kmsNorm ρ (jwCreate a*Y-Y*jwCreate a)^2+
      kmsNorm ρ ((jwCreate a)ᴴ*Y-Y*(jwCreate a)ᴴ)^2)≤
      4*∑ i, carPairedGradient ρ Y jwCreate (fun k => modeFrame k i)^2 := by
  have hcol (a : Fin 2) : ∑ i, ‖inverseFrame i a‖≤(2:ℝ) := by
    fin_cases a <;>
      norm_num [inverseFrame,Fin.sum_univ_two,norm_mul,norm_div,Complex.norm_I]
  have hrow (i : Fin 2) : ∑ a, ‖inverseFrame i a‖≤(2:ℝ) := by
    fin_cases i <;>
      norm_num [inverseFrame,Fin.sum_univ_two,norm_mul,norm_div,Complex.norm_I]
  simpa only [show (2:ℝ)^2=4 by norm_num] using
    carPairedGradient_frame_sq jwCreate modeFrame inverseFrame frame_inverse ρ Y 2
      (by norm_num) hcol hrow

/-- The same frame cannot use the false unit column-mass envelope. -/
theorem gbcg_unit_frame_mass_rejected :
    ¬(∀ a, ∑ i, ‖inverseFrame i a‖≤(1:ℝ)) := by
  intro h
  have h1 := h 1
  norm_num [inverseFrame,Fin.sum_univ_two,norm_mul,norm_div,Complex.norm_I] at h1

/-- The source fixture includes both transverse orientations at both sites. -/
theorem gbcg_actual_six_pauli_table (q : Fin 2 × Fin 3) :
    jwPauli q=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q :=
  gncr_actual_jw_pauli_table q

/-- The n=2 physical consumer retains exactly 1/12 times all six source squares. -/
theorem gbcg_six_source_normalization
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
      (thermalSandwich (hermGibbs H hH β) Y)=
      (1/12:ℝ)*carSourceGradient (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)) Y^2 := by
  rw [physicalDllPlainEnergy_eq_filteredGradient (by decide : 0<2) H hH β Y,
    carSourceGradient_sq,carSourceGradientSq_physical]
  norm_num

/-- The two paid longitudinal rows are a subset of the actual six source rows. -/
theorem gbcg_longitudinal_subset (ρ Y : Operator 4) :
    ∑ i, carLongitudinalGradient ρ jwPauli Y i^2≤carSourceGradient ρ jwPauli Y^2 :=
  carLongitudinalGradient_sq_sum ρ jwPauli Y

/-- Scalar observables have zero complete source and paired CAR gradients. -/
theorem gbcg_zero_gradient (ρ : Operator 4) (c : ℂ) (u : Fin 2 → ℂ) :
    carSourceGradient ρ jwPauli (c • (1:Operator 4))=0 ∧
      carPairedGradient ρ (c • (1:Operator 4)) jwCreate u=0 := by
  simp [carSourceGradient,carSourceGradientSq,carPairedGradient,
    kmsNorm,kmsInner]

/-- One actual CAR commutator has squared KMS norm two in the identity metric. -/
theorem gbcg_actual_jw_gradient_sq :
    kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0)^2=2 := by
  have hc : jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0= -jwCreate 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [jwCreate,jwNumber,Matrix.mul_apply,Matrix.vecMul,dotProduct,
        Matrix.cons_val_two,Matrix.cons_val_three,Matrix.one_apply,
        -Matrix.cons_mul,-Matrix.cons_val',Matrix.conjTranspose_apply,Fin.sum_univ_succ]
  rw [hc,kmsNorm_sq_eq_kmsInner_re_source]
  norm_num [kmsInner,CFC.sqrt_one,jwCreate,Matrix.trace,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Matrix.cons_val_two,Matrix.cons_val_three,
    -Matrix.cons_mul,-Matrix.cons_val',Matrix.conjTranspose_apply,Fin.sum_univ_succ]

/-- A zero path denominator would incorrectly annihilate a nonzero actual row. -/
theorem gbcg_sigma_zero_rejected :
    ¬kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0)^2≤
      (2^12/(0:ℝ)^2)*carSourceGradient 1 jwPauli (jwNumber 0)^2 := by
  rw [gbcg_actual_jw_gradient_sq]
  norm_num

/-- A zero overlap-floor denominator would likewise force a false zero anchor. -/
theorem gbcg_delta_zero_rejected :
    ¬kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0)≤
      (64*2^38*Real.sqrt 2/(0:ℝ))*carSourceGradient 1 jwPauli (jwNumber 0) := by
  intro h
  norm_num at h
  have hn : 0≤kmsNorm (1:Operator 4)
      (jwCreate 0*jwNumber 0-jwNumber 0*jwCreate 0) := Real.sqrt_nonneg _
  have hs := gbcg_actual_jw_gradient_sq
  nlinarith only [h,hn,hs]

/-- A singleton interval pays only its selected source row. -/
theorem gbcg_singleton_path
    (z : Fin 2 → ℝ) (k b σ : ℝ) (hz : ∀ i, 0≤z i)
    (hk : 0≤k) (hb : 0≤b) (hσ : 0<σ)
    (hpath : k≤(38*b/σ)*z 0) :
    k^2≤(2^12*b^2/σ^2)*(z 0)^2 := by
  have h := car_path_sq_of_coefficients z (fun _ => 38*b/σ) {0} k b σ 1
    hz hk hb hσ (by norm_num) (by norm_num)
    (by intro i _; simp) (by simpa only [Finset.sum_singleton] using hpath)
  simpa only [one_pow,mul_one,Finset.sum_singleton] using h

/-- Vanishing selected source rows force the nonnegative singleton cost to vanish. -/
theorem gbcg_singleton_zero_cost
    (z : Fin 2 → ℝ) (k b σ : ℝ) (hz : ∀ i, 0≤z i)
    (hk : 0≤k) (hb : 0≤b) (hσ : 0<σ) (hz0 : z 0=0)
    (hpath : k≤(38*b/σ)*z 0) : k=0 := by
  have h := gbcg_singleton_path z k b σ hz hk hb hσ hpath
  rw [hz0] at h
  nlinarith

/-- Two finite paths include the anchor length and satisfy the derived cube sum. -/
theorem gbcg_n2_length_budget :
    (∑ i : Fin 2, ((![1,2] i:ℕ):ℝ)^3)=9 ∧
      (∑ i : Fin 2, ((![1,2] i:ℕ):ℝ)^3)≤(2:ℝ)^4 := by
  refine ⟨by norm_num [Fin.sum_univ_two], car_path_length_cube_sum ![1,2] ?_⟩
  intro i
  fin_cases i <;> norm_num

/-- At n=2 the historical n^-5 dyadic constant has a checked exact value. -/
theorem gbcg_n2_dyadic_floor :
    (1/24:ℝ)^2*(1/2:ℝ)^2/(2^98*1^2*(2:ℝ)^5)=1/(9*2^111) := by
  norm_num

/-- The bounded-parameter specialization preserves its 24 and 12 losses. -/
theorem gbcg_n2_bounded_floor :
    (1:ℝ)/(2^111*2^5)≤
      (1/24:ℝ)^2*(1/2:ℝ)^2/(2^98*1^2*(2:ℝ)^5) := by
  simpa only [one_pow,one_mul,mul_one] using
    car_n5_bounded_parameter_floor 1 1 (1/24) (1/2) 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The complete physical n=2 consumer is bound to lifted actual JW matrices,
the original six proposals, and its explicitly supplied analytic certificates. -/
theorem gbcg_actual_n2_physical_consumer
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (β : ℝ)
    (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun q => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 q))
      physicalCreate modeFrame inverseFrame (2^38) 2 M (3*δ/(20*Real.sqrt 2)))
    (p : CarPathSourceData d σ)
    (hσ : 0<σ) (hσ1 : σ≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hM : 1≤M)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (physicalCreate a*Y-Y*physicalCreate a)^2+
        kmsNorm (hermGibbs H hH β) ((physicalCreate a)ᴴ*Y-Y*(physicalCreate a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (CFC.sqrt (hermGibbs H hH β)) (σ^2*δ^2/(2^98*M^2*(2:ℝ)^5)) ∧
    σ^2*δ^2/(2^98*M^2*(2:ℝ)^5)≤physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  physicalDllPlain_n5_of_balancedCarSource (by decide) H hH β
    physicalCreate modeFrame inverseFrame σ δ M d p hσ hσ1 hδ hδ1 hM hcar

end

end QuantumAlgorithmResearchTests

/-! Audit every explicit public declaration in the module and regression. -/

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_weighted_sum_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_schur_sq_sum
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_nonneg
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_frame_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_frame_sq_twenty_thirds
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_path_sq_of_coefficients
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_path_sq_sum
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_transport_sq_sum
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carSourceGradientSq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carSourceGradient
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carLongitudinalGradient
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carSourceGradient_nonneg
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carSourceGradient_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carLongitudinalGradient_sq_sum
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carLongitudinalGradient_le_source
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carSourceGradientSq_physical
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_number_seed_paid
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_seed_anchor_bound
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_seed_anchor_sqrt_size
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_seed_anchor_fixed
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_transport_sq_sum_parametric
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData.transportGradient
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData.transportGradient_nonneg
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData.raw_anchor_paid
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData.anchor_gradient
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData.mode_transport
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData.mode_sq_recovery
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarAnchorSourceData.bare_sq_recovery
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_path_length_cube_sum
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarPathSourceData
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarPathSourceData.row_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.CarPathSourceData.sum_sq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_source_kernel_of_formGap
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlainPositiveGap_ge_formGap
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_formGap_of_carAnchorSource
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_positiveGap_of_carAnchorSource
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_n5_square_budget
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_n5_square_budget_dyadic
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_sqrt_anchor_coefficient
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_n5_of_balancedCarSource
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_n5_bounded_parameter_floor
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_formGap_weaken
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlain_n5_bounded_of_balancedCarSource
#print axioms QuantumAlgorithmResearchTests.gbcg_actual_jw_car
#print axioms QuantumAlgorithmResearchTests.gbcg_actual_complex_frame_sq
#print axioms QuantumAlgorithmResearchTests.gbcg_unit_frame_mass_rejected
#print axioms QuantumAlgorithmResearchTests.gbcg_actual_six_pauli_table
#print axioms QuantumAlgorithmResearchTests.gbcg_six_source_normalization
#print axioms QuantumAlgorithmResearchTests.gbcg_longitudinal_subset
#print axioms QuantumAlgorithmResearchTests.gbcg_zero_gradient
#print axioms QuantumAlgorithmResearchTests.gbcg_actual_jw_gradient_sq
#print axioms QuantumAlgorithmResearchTests.gbcg_sigma_zero_rejected
#print axioms QuantumAlgorithmResearchTests.gbcg_delta_zero_rejected
#print axioms QuantumAlgorithmResearchTests.gbcg_singleton_path
#print axioms QuantumAlgorithmResearchTests.gbcg_singleton_zero_cost
#print axioms QuantumAlgorithmResearchTests.gbcg_n2_length_budget
#print axioms QuantumAlgorithmResearchTests.gbcg_n2_dyadic_floor
#print axioms QuantumAlgorithmResearchTests.gbcg_n2_bounded_floor
#print axioms QuantumAlgorithmResearchTests.gbcg_actual_n2_physical_consumer

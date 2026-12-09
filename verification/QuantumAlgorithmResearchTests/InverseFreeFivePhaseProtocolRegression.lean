import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseConfidence
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
namespace Qatlib.Tests.InverseFreeFivePhaseProtocolRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- Full public type: both stages, chosen cutoff and all-coin cost, no external prev.
example {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (hd : delta ≤ 1/32)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (1081/1152 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FivePrecisionRecord delta tau => |fivePrecisionEstimate delta tau omega-z.arg| ≤ tau),
      fivePrecisionMass B U U0 p m zero hpm delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveCombinedPower (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)),
      (freshDataQueries (fivePrecisionProgram B U0 p m zero delta tau r) : ℝ) ≤
        200000*(1/tau+delta^2/tau^2)) :=
  five_precision_success_and_queries B U U0 hB hU hU0 p m zero hpm delta tau hd hc ht0 ht1

example (L n : ℕ) (omega : FiveCombinedRecord L n) :
    (fiveCombinedRecordsEquiv L n).symm (fiveCombinedRecordsEquiv L n omega) = omega :=
  (fiveCombinedRecordsEquiv L n).symm_apply_apply omega

example (L n : ℕ) (omega : Fin (fiveCombinedSize L n) → Bool) :
    fiveCombinedRecordsEquiv L n ((fiveCombinedRecordsEquiv L n).symm omega) = omega :=
  (fiveCombinedRecordsEquiv L n).apply_symm_apply omega

example (L n : ℕ) (x : RamseyScheduleRecord L) (y : FiveFineRecord n) :
    fiveCombinedEstimate L (x,y) = fiveFineEstimate (2^L) (fiveScheduledEstimate L x) y := rfl

example (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let q := (2 : ℝ)^fiveCoherenceLevel 0 tau
    q*0^2 ≤ 1/4 ∧ q*tau ≤ Real.pi/8 ∧ q ≤ 1/tau ∧ 1/q ≤ 6*tau := by
  simpa using five_coherence_windows 0 tau (by norm_num) (by norm_num) ht0 ht1

private noncomputable def nearR : Operator 3 :=
  !![32768/32769, -1/32769, 256/32769;
     -1/32769, 32768/32769, 256/32769;
     -256/32769, -256/32769, 32767/32769]
private noncomputable def nearP : Operator 3 := !![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 1]
private theorem near_unitary : nearR ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nearR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
private theorem near_projection : IsOrthogonalProjector nearP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [nearP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
private theorem near_gram : (nearR-1).conjTranspose*(nearR-1) = (4/32769 : ℂ) • nearP := by
  simp only [Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nearR, nearP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Fin.sum_univ_succ, map_ofNat]
private theorem near_close : ‖nearR-1‖ ≤ (1/64 : ℝ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (nearR-1)
  rw [near_gram, norm_smul] at h
  have hn : ‖(4/32769 : ℂ)‖ = (4/32769 : ℝ) := by norm_num
  rw [hn] at h
  have hp := IsStarProjection.norm_le nearP near_projection
  nlinarith [norm_nonneg (nearR-1)]

private noncomputable def phase : ℂ := (65535 + 512*Complex.I)/65537
private noncomputable def phaseD : Operator 3 := !![phase, 0, 0; 0, 1, 0; 0, 0, 1]
private noncomputable def firstP : Operator 3 := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
private theorem phase_unitary : phaseD ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseD, phase, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
private theorem first_projection : IsOrthogonalProjector firstP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [firstP, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
private theorem phase_gram : (phaseD-1).conjTranspose*(phaseD-1) = (4/65537 : ℂ) • firstP := by
  simp only [Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseD, phase, firstP, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.sub_apply, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
private theorem phase_close : ‖phaseD-1‖ ≤ (1/64 : ℝ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (phaseD-1)
  rw [phase_gram, norm_smul] at h
  have hn : ‖(4/65537 : ℂ)‖ = (4/65537 : ℝ) := by norm_num
  rw [hn] at h
  have hp := IsStarProjection.norm_le firstP first_projection
  nlinarith [norm_nonneg (phaseD-1)]

private noncomputable def signal : Operator 3 := phaseD * nearR
private noncomputable def oracle : Operator 3 := nearR * signal
private noncomputable def basisB : Operator 3 := Matrix.diagonal ![1, Complex.I, 1]
private theorem signal_unitary : signal ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem phase_unitary near_unitary
private theorem oracle_unitary : oracle ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem near_unitary signal_unitary
private theorem basis_unitary : basisB ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisB, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
private theorem signal_close : ‖signal-1‖ ≤ (1/32 : ℝ) := by
  have h := l2_norm_mul_sub_mul_le phaseD nearR 1 1
  have hr := l2_norm_unitary_le_one near_unitary
  have hi := (l2_norm_one_le (I := Fin 3))
  have hp := mul_le_mul_of_nonneg_left hr (norm_nonneg (phaseD-1))
  have hq := mul_le_mul_of_nonneg_right hi (norm_nonneg (nearR-1))
  simp only [Matrix.one_mul] at h
  change ‖signal-1‖ ≤ _ at h
  nlinarith [near_close, phase_close]
private theorem oracle_close : ‖oracle-nearR‖ ≤ (1/32 : ℝ) := by
  have h := (norm_mul_le nearR (signal-1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one near_unitary)).trans signal_close)
  simpa only [oracle, Matrix.mul_sub, Matrix.mul_one] using h
private theorem relative_eq : nearR.conjTranspose * oracle = signal := by
  have h : nearR.conjTranspose*nearR = 1 := Matrix.mem_unitaryGroup_iff'.mp near_unitary
  change nearR.conjTranspose*(nearR*signal) = signal
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]
private noncomputable def actualZ : ℂ :=
  (basisB.conjTranspose*(nearR.conjTranspose*oracle)*basisB) 0 0 *
    star ((basisB.conjTranspose*(nearR.conjTranspose*oracle)*basisB) 1 1)
private theorem actual_z_eq : actualZ = ((32768/32769 : ℂ)^2)*phase := by
  unfold actualZ
  rw [relative_eq]
  norm_num [basisB, signal, phaseD, nearR, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
-- This signal is nonreal, with nonzero leakage from both signal directions.
example : actualZ.im > 1/256 ∧ signal 0 (⟨2, by decide⟩ : Fin 3) ≠ 0 ∧ signal 1 (⟨2, by decide⟩ : Fin 3) ≠ 0 := by
  rw [actual_z_eq]
  constructor
  · norm_num [phase, Complex.mul_re, Complex.mul_im]
  · constructor
    · intro h
      have hh := congrArg Complex.re h
      norm_num [signal, phaseD, nearR, phase, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_succ] at hh
    · norm_num [signal, phaseD, nearR, phase, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_succ]


-- The nonreal, leaking signal now consumes the SINGLE joint protocol at arbitrarily fine tau.
example (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    (1081/1152 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FivePrecisionRecord (1/32) tau =>
        |fivePrecisionEstimate (1/32) tau omega-actualZ.arg| ≤ tau),
      fivePrecisionMass basisB oracle nearR 0 1 2 (by decide) (1/32) tau omega) ∧
    (∀ r : FiveFreshCoins (fiveCombinedPower (fiveCoherenceLevel (1/32) tau) (fivePrecisionShots (1/32) tau)),
      (freshDataQueries (fivePrecisionProgram basisB nearR 0 1 2 (1/32) tau r) : ℝ) ≤
        200000*(1/tau+(1/32)^2/tau^2)) :=
  five_precision_success_and_queries basisB oracle nearR basis_unitary oracle_unitary near_unitary
    0 1 2 (by decide) (1/32) tau (by norm_num) ⟨1, by simp, by simpa using oracle_close⟩ ht0 ht1

example (delta tau : ℝ) : (∑ omega : FivePrecisionRecord delta tau,
    fivePrecisionMass basisB oracle nearR 0 1 2 (by decide) delta tau omega) = 1 :=
  five_combined_mass_sum basisB oracle nearR basis_unitary oracle_unitary near_unitary 0 1 2 (by decide) _ _

example (L n : ℕ) (r : FiveFreshCoins (fiveCombinedPower L n)) :
    evaluateFresh oracle 1 (fiveCombinedProgram basisB nearR 0 1 2 L n r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin 3) (fiveCombinedSize L n)) ℂ :=
  five_combined_unitary basisB oracle nearR basis_unitary oracle_unitary near_unitary 0 1 2 (by decide) L n r

example (L n : ℕ) (r : FiveFreshCoins (fiveCombinedPower L n)) :
    freshDataQueries (fiveCombinedProgram basisB nearR 0 1 2 L n r) =
      2*(∑ j ∈ Finset.range (L+1), ramseyShotCount L j*2^j)+2*n*2^L ∧
    freshInputQueries (fiveCombinedProgram basisB nearR 0 1 2 L n r) = 0 :=
  ⟨five_combined_queries _ _ _ _ _ _ _ _, five_combined_input_queries _ _ _ _ _ _ _ _⟩

-- Empty final half is retained, while the first half remains a real multiscale experiment.
example (L : ℕ) (x : RamseyScheduleRecord L) :
    fiveCombinedMass basisB oracle nearR 0 1 2 (by decide) L 0 (x, fun _ => Fin.elim0) =
      fiveScheduledMass basisB oracle nearR 0 1 2 (by decide) L x := by
  rw [five_combined_mass_product _ _ _ basis_unitary oracle_unitary near_unitary]
  rw [five_fine_mass_product _ _ _ basis_unitary oracle_unitary near_unitary]
  simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf]

-- Full strengthened endpoint: three genuinely executed trials, no assumed confidence law.
example {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (hd : delta ≤ 1/32)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 delta tau => |fiveConfidentEstimate delta tau omega-z.arg| ≤ tau),
      fiveRepeatedMass B U U0 p m zero hpm 3 delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 delta tau),
      (freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) : ℝ) ≤
        600000*(1/tau+delta^2/tau^2)) :=
  five_confident_success_and_queries B U U0 hB hU hU0 p m zero hpm delta tau hd hc ht0 ht1

-- At the exact dyadic boundary both coherence and fine angular windows may be equalities.
example : fiveCoherenceLevel (1/32) (Real.pi/2048) = 8 := by
  have hr : 8*(Real.pi/2048)/Real.pi = (1/256 : ℝ) := by field_simp; ring
  have hm : fiveCoherenceMesh (1/32) (Real.pi/2048) = (1/256 : ℝ) := by
    unfold fiveCoherenceMesh
    rw [hr]
    norm_num
  have hlog : Real.logb 2 (256 : ℝ) = 8 := by
    rw [show (256 : ℝ)=2^8 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)]
    norm_num
  rw [fiveCoherenceLevel, hm]
  norm_num only [one_div_div, div_one]
  rw [hlog]
  norm_num

example : fiveCoherenceLevel 0 (Real.pi/128) = 4 := by
  have hr : 8*(Real.pi/128)/Real.pi = (1/16 : ℝ) := by field_simp; ring
  have hm : fiveCoherenceMesh 0 (Real.pi/128) = (1/16 : ℝ) := by
    unfold fiveCoherenceMesh
    rw [hr]
    norm_num
  have hlog : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ)=2^4 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)]
    norm_num
  rw [fiveCoherenceLevel, hm]
  norm_num only [one_div_div, div_one]
  rw [hlog]
  norm_num

example : fiveMedian3 ![(100 : ℝ),1,-100] = 1 := by
  change max (min (100 : ℝ) 1) (max (min 100 (-100)) (min 1 (-100))) = 1
  norm_num
example (theta tau : ℝ) (ht : 0 ≤ tau) :
    |fiveMedian3 ![theta-tau/2, 1000000, theta+tau/2]-theta| ≤ tau := by
  apply five_median3_two_good _ _ _
  refine Or.inr (Or.inl ⟨?_, ?_⟩)
  · change |theta-tau/2-theta| ≤ tau
    rw [show theta-tau/2-theta = -tau/2 by ring, abs_div, abs_neg, abs_of_nonneg ht]
    norm_num
    linarith
  · change |theta+tau/2-theta| ≤ tau
    rw [show theta+tau/2-theta = tau/2 by ring, abs_div, abs_of_nonneg ht]
    norm_num
    linarith

-- Same nonreal leaking oracle: all three repetitions are actual paid register families.
example (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 (1/32) tau =>
        |fiveConfidentEstimate (1/32) tau omega-actualZ.arg| ≤ tau),
      fiveRepeatedMass basisB oracle nearR 0 1 2 (by decide) 3 (1/32) tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 (1/32) tau),
      (freshDataQueries (fiveRepeatedProgram basisB nearR 0 1 2 3 (1/32) tau r) : ℝ) ≤
        600000*(1/tau+(1/32)^2/tau^2)) :=
  five_confident_success_and_queries basisB oracle nearR basis_unitary oracle_unitary near_unitary
    0 1 2 (by decide) (1/32) tau (by norm_num) ⟨1, by simp, by simpa using oracle_close⟩ ht0 ht1

example (delta tau : ℝ) : fiveRepeatedMass basisB oracle nearR 0 1 2 (by decide)
    0 delta tau Fin.elim0 = 1 := by
  rw [five_repeated_mass_product _ _ _ basis_unitary oracle_unitary near_unitary]
  simp

example (delta tau : ℝ) (r : FiveFreshCoins (fiveRepeatedPower 3 delta tau)) :
    evaluateFresh oracle 1 (fiveRepeatedProgram basisB nearR 0 1 2 3 delta tau r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin 3) (fiveRepeatedSize 3 delta tau)) ℂ :=
  five_repeated_unitary basisB oracle nearR basis_unitary oracle_unitary near_unitary 0 1 2 (by decide) _ _ _ r

#print axioms five_repeated_mass_product
#print axioms five_repeated_queries
#print axioms five_median3_two_good
#print axioms five_confident_success_and_queries
#print axioms five_combined_mass_product
#print axioms five_combined_mass_sum
#print axioms five_combined_readout_complete
#print axioms five_combined_queries
#print axioms five_combined_phase_success
#print axioms five_coherence_floor
#print axioms five_coherence_windows
#print axioms five_precision_success_and_queries
end Qatlib.Tests.InverseFreeFivePhaseProtocolRegression

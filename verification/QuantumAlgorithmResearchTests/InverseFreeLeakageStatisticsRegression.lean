import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageRecovery
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageStatistics
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageGram
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LeakageSpectralRepair
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageSpectrum
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
namespace Qatlib.Tests.InverseFreeLeakageStatisticsRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

-- Independently preserve the entire frozen original-data statistics contract.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (zero : Fin d) (delta kappa : ℝ) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let N := rareLeakageSamples delta kappa
    (31/32 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : Fin 5 → Fin N → Bool => ∀ k,
        |knownLeakageReport omega k-knownLeakageProbability Pi U U0 v zero k| ≤ kappa),
      knownLeakageBatchMass Pi U U0 v zero N omega) ∧
    freshDataQueries (knownLeakageBatchProgram Pi U0 v zero N) = 5*N ∧
    ((freshDataQueries (knownLeakageBatchProgram Pi U0 v zero N) : ℝ)
      ≤ 5+800*delta^2/kappa^2) :=
  known_leakage_statistics_success_and_queries Pi U U0 v hPi hU hU0 hv ha ha1 zero delta kappa hk hc

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (zero : Fin d) (N : ℕ) :
    (∑ omega, knownLeakageBatchMass Pi U U0 v zero N omega) = 1 ∧
    evaluateFresh U 1 (knownLeakageBatchProgram Pi U0 v zero N) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (5*N)) ℂ ∧
    freshInputQueries (knownLeakageBatchProgram Pi U0 v zero N) = 0 ∧
    freshFixedGates (knownLeakageBatchProgram Pi U0 v zero N) = 10*N :=
  ⟨known_leakage_batch_mass_sum Pi U U0 v hPi hU hU0 hv ha ha1 zero N,
    known_leakage_batch_unitary Pi U U0 v hPi hU hU0 hv ha ha1 zero N,
    (known_leakage_batch_counts Pi U0 v zero N).2.1,
    (known_leakage_batch_counts Pi U0 v zero N).2.2⟩

-- Zero leakage still has one actual shot per class, and finite costs for every precision.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) :
    knownLeakageProbability Pi U U0 v zero 4 =
      polarLeakageProbability (knownFifthProjector Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero 0 true := rfl
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (k : Fin 4) :
    knownLeakageProbability Pi U U0 v zero k.castSucc =
      polarLeakageProbability (knownTargetComplement Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero k true := by
  simp [knownLeakageProbability, knownLeakageProjector, knownLeakageProbeIndex, k.isLt]

example (kappa : ℝ) : rareLeakageSamples 0 kappa = 1 := by simp [rareLeakageSamples]
example : rareLeakageSamples (1/8) (1/4) = 40 := by norm_num [rareLeakageSamples]
example (omega : Fin 5 → Fin 0 → Bool) :
    (knownLeakageRecordsEquiv 0).symm (knownLeakageRecordsEquiv 0 omega) = omega :=
  Equiv.symm_apply_apply _ _
example (N : ℕ) (omega : Fin (5*N) → Bool) :
    knownLeakageRecordsEquiv N ((knownLeakageRecordsEquiv N).symm omega) = omega :=
  Equiv.apply_symm_apply _ _

private noncomputable def embed : Matrix (Fin 3) (Fin 2) ℂ := !![1,0; 0,1; 0,0]
private noncomputable def leakP : Operator 3 := !![0,0,0; 0,0,0; 0,0,1]
private noncomputable def leakU : Operator 3 :=
  !![7/9,-4/9,-4/9; -4/9,1/9,-8/9; -4/9,-8/9,1/9]

private theorem embed_isometry : embed.conjTranspose*embed=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [embed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
private theorem leak_projector : IsOrthogonalProjector leakP := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [leakP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
private theorem leak_unitary : leakU ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leakU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]

-- The actual full-register mass transports the two physically different probes.
example : polarLeakageFreshMass (fun _ : Fin 2 => leakP) leakU 1 embed 2
    (fun i => if i=0 then 0 else 1) (fun _ => true) = (16/81)*(64/81) := by
  rw [polar_leakage_fresh_mass_product]
  norm_num [Fin.prod_univ_succ, polar_leakage_probability_eq, polarLeakageMass,
    norm_toEuclidean_fromVec_sq, leakP, leakU, embed, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, polarLeakageProbe, Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ,
    Complex.norm_def, Complex.normSq_apply, Real.sq_sqrt]

-- A non-real probe is actually prepared and measured; its positive mass is not supplied.
example : polarLeakageFreshMass (fun _ : Fin 1 => leakP) leakU 1 embed 2
    (fun _ => 3) (fun _ => true) = 40/81 := by
  rw [polar_leakage_fresh_mass_product]
  simp only [Fin.prod_univ_one]
  rw [polar_leakage_probability_eq, polarLeakageMass, norm_toEuclidean_fromVec_sq]
  have hprobe : polarLeakageProbe (3 : Fin 4) =
      ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹*Complex.I] := by
    change (Real.sqrt 2 : ℂ)⁻¹ • ![1,Complex.I] = _
    ext i
    fin_cases i <;> simp
  rw [hprobe]
  have hs : ((Real.sqrt 2 : ℝ)⁻¹)^2 = 1/2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  norm_num [leakP, leakU, embed, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ, Complex.norm_def,
    Complex.normSq_apply, Real.sq_sqrt]
  ring_nf
  norm_num [Complex.I_sq, Real.sq_sqrt]
  linear_combination (norm := (ring_nf; norm_num [Real.sq_sqrt])) 80/81 * hs

example : (∑ omega, polarLeakageFreshMass (fun _ : Fin 2 => leakP) leakU 1 embed 2
    (fun i => if i=0 then 0 else 1) omega) = 1 :=
  polar_leakage_fresh_mass_sum _ _ _ _ _ _ (fun _ => leak_projector) leak_unitary
    (Matrix.unitaryGroup _ _).one_mem embed_isometry

-- Empty batches are a full physical experiment with mass one, without a normalized frame promise.
example (omega : Fin 0 → Bool) :
    polarLeakageFreshMass (fun _ : Fin 0 => (0 : Operator 1)) 0 0
      (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 Fin.elim0 omega = 1 := by
  rw [polar_leakage_fresh_mass_product]
  simp

#print axioms known_leakage_statistics_success_and_queries
#print axioms promised_target_leakage_success_and_queries
#print axioms known_leakage_batch_marginal
#print axioms known_leakage_batch_class_tail

-- Bind both deterministic G48 contracts without physical/correctness certificates.
example (p q : Fin 4 → ℝ) (kappa : ℝ) (hk : 0 ≤ kappa)
    (hpq : ∀ k, |p k-q k| ≤ kappa) :
    (polarLeakageReconstruct p).IsHermitian ∧
    spectralFrobenius (polarLeakageReconstruct p-polarLeakageReconstruct q)
      ≤ 3*Real.sqrt 2*kappa ∧
    ‖polarLeakageReconstruct p-polarLeakageReconstruct q‖ ≤ 4*kappa :=
  polar_leakage_reconstruct_stability p q kappa hk hpq

example {d N : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (omega : Fin 5 → Fin N → Bool) (kappa : ℝ) (hk : 0 ≤ kappa)
    (hreport : ∀ k : Fin 4,
      |knownLeakageReport omega k.castSucc-
        knownLeakageProbability Pi U U0 v zero k.castSucc| ≤ kappa) :
    let F := knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v
    (knownLeakageGram omega).IsHermitian ∧
    spectralFrobenius (knownLeakageGram omega-F.conjTranspose*F) ≤ 3*Real.sqrt 2*kappa ∧
    ‖knownLeakageGram omega-F.conjTranspose*F‖ ≤ 4*kappa :=
  known_leakage_gram_accuracy Pi U U0 v zero omega kappa hk hreport

-- A genuine finite bit record gives a non-real, indefinite noisy Hermitian matrix.
private def noisyGramRecord (k : Fin 5) (j : Fin 4) : Bool :=
  decide (j.val < ![1,0,2,3,2] k)

private theorem noisyGramReports :
    (fun k : Fin 4 => knownLeakageReport noisyGramRecord k.castSucc) =
      ![1/4,0,1/2,3/4] := by
  ext k
  fin_cases k <;>
    simp only [knownLeakageReport,Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg,Fin.sum_univ_succ] <;>
    norm_num [boolIndicator,noisyGramRecord]

private theorem noisyGramMatrix : knownLeakageGram noisyGramRecord =
    !![1/4,(3/8 : ℂ)-Complex.I*(5/8); (3/8 : ℂ)+Complex.I*(5/8),0] := by
  rw [knownLeakageGram,noisyGramReports]
  have h2 : (![1/4,0,1/2,3/4] : Fin 4 → ℝ) 2 = 1/2 := rfl
  have h3 : (![1/4,0,1/2,3/4] : Fin 4 → ℝ) 3 = 3/4 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [polarLeakageReconstruct,h2,h3]
  all_goals ring

example : (knownLeakageGram noisyGramRecord).IsHermitian :=
  polar_leakage_reconstruct_hermitian _

example : (Qatlib.Foundations.PureStateMath.Inner (![1,-1] : Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (knownLeakageGram noisyGramRecord *ᵥ ![1,-1])).re = -1/2 := by
  rw [noisyGramMatrix]
  norm_num [Qatlib.Foundations.PureStateMath.Inner,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

-- Zero discrepancy transports the exact Gram, while empty reports remain total.
example (p : Fin 4 → ℝ) :
    ‖polarLeakageReconstruct p-polarLeakageReconstruct p‖ ≤ 4*(0 : ℝ) :=
  (polar_leakage_reconstruct_stability p p 0 (by norm_num) (by simp)).2.2
example (omega : Fin 5 → Fin 0 → Bool) : knownLeakageGram omega = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [knownLeakageGram,knownLeakageReport,Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg,polarLeakageReconstruct]

#print axioms polar_leakage_reconstruct_stability
#print axioms known_leakage_gram_accuracy
#print axioms known_phase_gram_success_and_queries

-- Exact full G49/G50 contracts, copied from the pre-implementation contract.
example (E T : Operator 2) (hE : E.IsHermitian) (hT : T.IsHermitian)
    (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64)
    (hlo : ∀ i, 0 ≤ orderedHermitianValues hE i)
    (hhi : ∀ i, orderedHermitianValues hE i ≤ delta^2) :
    leakageRepair delta E hE = E ∧
    (leakageRepair delta T hT).PosSemidef ∧
    (((delta^2 : ℝ) : ℂ) • (1 : Operator 2)-leakageRepair delta T hT).PosSemidef ∧
    (leakageRoot delta T hT).PosSemidef ∧
    leakageRoot delta T hT * leakageRoot delta T hT = 1-leakageRepair delta T hT ∧
    IsUnit (leakageRoot delta T hT) ∧
    ‖leakageRoot delta T hT-1‖ ≤ delta^2 ∧
    spectralFrobenius (leakageRepair delta T hT-E) ≤ spectralFrobenius (T-E) ∧
    ‖leakageRoot delta T hT-leakageRoot delta E hE‖ ≤
      (1/(2*Real.sqrt (1-delta^2)))*spectralFrobenius (T-E) :=
  leakage_repair_sqrt_stability E T hE hT delta hd0 hd hlo hhi

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (delta : ℝ)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let F := knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v
    ‖F‖ ≤ delta ∧ (F.conjTranspose*F).PosSemidef ∧
    ‖F.conjTranspose*F‖ ≤ delta^2 ∧
    (∀ i,
      0 ≤ orderedHermitianValues (Matrix.isHermitian_conjTranspose_mul_self F) i ∧
      orderedHermitianValues (Matrix.isHermitian_conjTranspose_mul_self F) i ≤ delta^2) :=
  known_leakage_spectrum_bounds Pi U U0 v hPi hU0 hv ha ha1 delta hc

-- Every Hermitian report, including repeated/negative/excess spectrum, is total at delta=0.
example (T : Operator 2) (hT : T.IsHermitian) : leakageRoot 0 T hT = 1 := by
  have h := leakageRoot_near_one T hT 0 (by norm_num) (by norm_num)
  simpa only [zero_pow (by decide : 2 ≠ 0), norm_le_zero_iff, sub_eq_zero] using h

example : leakageRoot 0 0 Matrix.isHermitian_zero = 1 := by
  have h := leakageRoot_near_one 0 Matrix.isHermitian_zero 0 (by norm_num) (by norm_num)
  simpa only [zero_pow (by decide : 2 ≠ 0), norm_le_zero_iff, sub_eq_zero] using h

-- Complex off-diagonal raw data with negative and above-cap Rayleigh values.
private def repairRaw : Operator 2 := !![-1,Complex.I;-Complex.I,2]
private theorem repairRawHermitian : repairRaw.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [repairRaw,Matrix.conjTranspose_apply]

example : (Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (repairRaw *ᵥ Qatlib.Foundations.PureStateMath.Ket 0)).re = -1 := by
  norm_num [repairRaw,Qatlib.Foundations.PureStateMath.Inner,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Qatlib.Foundations.PureStateMath.Ket]

example : (Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)) (repairRaw *ᵥ Qatlib.Foundations.PureStateMath.Ket 1)).re > (1/64 : ℝ)^2 := by
  norm_num [repairRaw,Qatlib.Foundations.PureStateMath.Inner,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Qatlib.Foundations.PureStateMath.Ket]

example : (leakageRepair (1/64) repairRaw repairRawHermitian).PosSemidef ∧
    IsUnit (leakageRoot (1/64) repairRaw repairRawHermitian) :=
  ⟨leakageRepair_posSemidef _ _ _,leakageRoot_isUnit _ _ _ (by norm_num) (by norm_num)⟩

-- This second matrix does not commute with the actual noisy bit-record Gram.
example : ¬ Commute repairRaw (knownLeakageGram noisyGramRecord) := by
  intro h
  have he := congrArg (fun A : Operator 2 => (A 0 0).im) h.eq
  rw [noisyGramMatrix] at he
  norm_num [repairRaw,Matrix.mul_apply,Fin.sum_univ_two] at he

example : ‖leakageRoot (1/64) (knownLeakageGram noisyGramRecord)
      (polar_leakage_reconstruct_hermitian _)-leakageRoot (1/64) repairRaw repairRawHermitian‖ ≤
    (1/(2*Real.sqrt (1-(1/64 : ℝ)^2)))*
      spectralFrobenius (knownLeakageGram noisyGramRecord-repairRaw) :=
  leakageRoot_operator_stability _ _ _ _ _ (by norm_num) (by norm_num)

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ 0) :
    knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v = 0 := by
  exact norm_le_zero_iff.mp (known_leakage_spectrum_bounds Pi U U0 v hPi hU0 hv ha ha1 0 hc).1

#print axioms leakage_repair_sqrt_stability
#print axioms known_leakage_spectrum_bounds


-- Independently bind the pre-implementation G53 contracts.
example {N : ℕ} (omega : Fin 5 → Fin N → Bool)
    (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    (knownLeakageRepair delta omega).PosSemidef ∧
    (((delta^2 : ℝ) : ℂ) • (1 : Operator 2)-knownLeakageRepair delta omega).PosSemidef ∧
    (knownLeakageRoot delta omega).PosSemidef ∧
    knownLeakageRoot delta omega * knownLeakageRoot delta omega = 1-knownLeakageRepair delta omega ∧
    IsUnit (knownLeakageRoot delta omega) ∧
    ‖knownLeakageRoot delta omega-1‖ ≤ delta^2 :=
  known_leakage_root_total omega delta hd0 hd

#print axioms known_leakage_root_total

example {d N : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1)
    (omega : Fin 5 → Fin N → Bool) (delta kappa : ℝ)
    (hd : delta ≤ 1/64) (hk : 0 ≤ kappa)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta)
    (hreport : ∀ k : Fin 4,
      |knownLeakageReport omega k.castSucc-
        knownLeakageProbability Pi U U0 v zero k.castSucc| ≤ kappa) :
    spectralFrobenius (knownLeakageRepair delta omega-
      (knownLeakageMap Pi U U0 v).conjTranspose * knownLeakageMap Pi U U0 v) ≤ 3*Real.sqrt 2*kappa ∧
    ‖knownLeakageRoot delta omega-knownReferenceRoot Pi U U0 v delta‖ ≤ 3*kappa :=
  known_leakage_root_accuracy Pi U U0 v zero hPi hU0 hv ha ha1 omega delta kappa hd hk hc hreport

#print axioms known_leakage_root_accuracy

example {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta ≤ 1/64)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    (knownReferenceRoot Pi U U0 v delta).PosSemidef ∧
    IsUnit (knownReferenceRoot Pi U U0 v delta) ∧
    knownReferenceRoot Pi U U0 v delta * knownReferenceRoot Pi U U0 v delta =
      (knownResidualCompression Pi U U0 v).conjTranspose * knownResidualCompression Pi U U0 v ∧
    ‖knownReferenceRoot Pi U U0 v delta-1‖ ≤ delta^2 :=
  known_reference_root_gram Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc

#print axioms known_reference_root_gram

-- No accuracy premise is needed for the root of an arbitrary, even bad record.
example {N : ℕ} (omega : Fin 5 → Fin N → Bool) : knownLeakageRoot 0 omega = 1 := by
  have h := (known_leakage_root_total omega 0 (by norm_num) (by norm_num)).2.2.2.2.2
  simpa only [zero_pow (by decide : 2 ≠ 0),norm_le_zero_iff,sub_eq_zero] using h

example : (knownLeakageRoot (1/64) noisyGramRecord).PosSemidef ∧
    IsUnit (knownLeakageRoot (1/64) noisyGramRecord) := by
  have h := known_leakage_root_total noisyGramRecord (1/64) (by norm_num) (by norm_num)
  exact ⟨h.2.2.1,h.2.2.2.2.1⟩

end Qatlib.Tests.InverseFreeLeakageStatisticsRegression

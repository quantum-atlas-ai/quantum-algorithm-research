import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaOriginalReadout
import QuantumAlgorithmResearch.DenseHistory.PauliClockAEParameters
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
One actual native AE execution for the original full-chain Majorana integral.
The finite Aword is precisely OriginalReadout.instructions, including the
paid preparation and every data/purifier wire. Its actual false wire-zero
event and full zero seed fix the amplitude, Frozen same-record law and
actual native program. No extra Hadamard test or success law is supplied.

The finite normalization selects counter/decoder precision without reading
an amplitude or an integral. The native whole-event error costs 1/32 in
success probability. The original systematic 3eps/16 occurs once, giving
the signed scaled decoder radius 7eps/16 with success at least 3/4.

All quantum operations are the existing paid finite known instructions;
P/P-adjoint/controlled-P are inside the actual Aword and full gateBudget.
QueryCount zero is syntactic, not free classical preparation or synthesis.
This file does not implement fresh median, a zero-spin bypass, a general
fixed alphabet compiler, or a classical bit/runtime theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAEStatistics

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n)
open scoped Classical BigOperators Matrix.Norms.L2Operator

def weight (x : Input) (T eps : ℚ) : ℚ :=
  BoundaryMajoranaOriginalReadout.normalization x T eps

def counterBits (w eps : ℚ) : ℕ :=
  max 1 (FilteredEvolution.Clock.dyadicBits (128*w/eps))

def decoderBits (w eps : ℚ) : ℕ := FilteredEvolution.Clock.dyadicBits (32*w/eps)

def gridBits (x : Input) (T eps : ℚ) : ℕ := counterBits (weight x T eps) eps
def decodeBits (x : Input) (T eps : ℚ) : ℕ := decoderBits (weight x T eps) eps

def physicalWidth (x : Input) (e : ℕ) (T eps : ℚ) : ℕ :=
  PaidAECommonFrame.physicalWidth (gridBits x T eps) (n x+e)

def Aword {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : List (Instruction (n x+e)) :=
  BoundaryMajoranaOriginalReadout.instructions x T eps hn Pprep

/-- Old data wire zero, distinct from the extra AE flag in CommonFrame. -/
def readout (x : Input) (e : ℕ) (hn : 0<n x) : Fin (n x+e) := Fin.castAdd e ⟨0,hn⟩

def instructions {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : List (Instruction (physicalWidth x e T eps)) :=
  PaidAEPhysicalStatistics.instructions (gridBits x T eps) (n x+e)
    (Aword x T eps hn Pprep) (readout x e hn)

noncomputable def output {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : QState (Reg (physicalWidth x e T eps)) :=
  PaidAEPhysicalStatistics.output (gridBits x T eps) (n x+e)
    (Aword x T eps hn Pprep) (readout x e hn)

def labelEstimate (x : Input) (T eps : ℚ) (z : Fin (2^(gridBits x T eps))) : ℚ :=
  weight x T eps*(2*nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z-1)

/-- Rational postprocessing of the actually measured counter in the complete
physical record; no other coordinate is postselected. -/
def estimate (x : Input) (e : ℕ) (T eps : ℚ) (z : Reg (physicalWidth x e T eps)) : ℚ :=
  labelEstimate x T eps (PaidAEMeasurement.label (gridBits x T eps) (n x+e) z)

theorem weight_nonneg (x : Input) (T eps : ℚ) : 0≤weight x T eps :=
  BoundaryMajoranaOriginalReadout.normalization_nonneg x T eps

theorem counterBits_positive (w eps : ℚ) : 1≤counterBits w eps := le_max_left _ _

theorem two_le_grid (x : Input) (T eps : ℚ) : 2≤2^(gridBits x T eps) :=
  PaidAEPhysicalStatistics.two_le_counter _ (counterBits_positive _ _)

theorem Aword_legal {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((Aword x T eps hn Pprep).map interpret) :=
  BoundaryMajoranaOriginalReadout.instructions_legal x T eps hn Pprep hP

theorem Aword_unitary {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (Aword x T eps hn Pprep)∈Matrix.unitaryGroup (Reg (n x+e)) ℂ :=
  reflectionProgramMatrix_unitary _ (Aword_legal x T eps hn Pprep hP)

noncomputable def amplitude {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : ℝ :=
  MeasureProb (preparedAAState (matrix (Aword x T eps hn Pprep)) (ZeroStr (n x+e)))
    (PaidAEReference.goodEvent (readout x e hn))

theorem amplitude_eq_probability {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) :
    amplitude x T eps hn Pprep=BoundaryMajoranaOriginalReadout.probability x T eps hn Pprep false := rfl

theorem amplitude_nonneg {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : 0≤amplitude x T eps hn Pprep :=
  measureProb_nonneg _ _

theorem amplitude_le_one {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    amplitude x T eps hn Pprep≤1 :=
  measureProb_le_one
    (normalized_applyGate (Aword_unitary x T eps hn Pprep hP) (normalized_ket _)) _

/-- The affine identity is derived from the actual two-outcome Born partition. -/
theorem mean_affine {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    2*amplitude x T eps hn Pprep-1=BoundaryMajoranaOriginalReadout.mean x T eps hn Pprep := by
  have hh := BoundaryMajoranaOriginalReadout.probability_false x T eps hn Pprep hP
  rw [← amplitude_eq_probability] at hh
  linarith

theorem counter_request (w eps : ℚ) : 128*w/eps≤(2:ℚ)^(counterBits w eps) :=
  (FilteredEvolution.Clock.dyadicBits_bound _).trans
    (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))

theorem counter_budget_rat (w eps : ℚ) (heps : 0<eps) :
    24*w/(2:ℚ)^(counterBits w eps)≤3*eps/16 := by
  have hh := (div_le_iff₀ heps).mp (counter_request w eps)
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^(counterBits w eps))).mpr
  nlinarith

theorem decoder_budget_rat (w eps : ℚ) (heps : 0<eps) :
    2*w/(2:ℚ)^(decoderBits w eps)≤eps/16 := by
  have hb := FilteredEvolution.Clock.dyadicBits_bound (32*w/eps)
  change _≤(2:ℚ)^(decoderBits w eps) at hb
  have hh := (div_le_iff₀ heps).mp hb
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^(decoderBits w eps))).mpr
  nlinarith

theorem counter_budget (w eps : ℚ) (heps : 0<eps) :
    24*(w:ℝ)/(2:ℝ)^(counterBits w eps)≤3*(eps:ℝ)/16 := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr (counter_budget_rat w eps heps)
  push_cast at hh
  exact hh

theorem decoder_budget (w eps : ℚ) (heps : 0<eps) :
    2*(w:ℝ)/(2:ℝ)^(decoderBits w eps)≤(eps:ℝ)/16 := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr (decoder_budget_rat w eps heps)
  push_cast at hh
  exact hh

/-- Slightly sharper than the existing 32/M bound, using the same elementary
sqrt-amplitude lemma. No amplitude-dependent precision is selected. -/
private theorem doubled_bhmt_le24 (M : ℕ) (hM : 2≤M) (a : ℝ)
    (ha0 : 0≤a) (ha1 : a≤1) : 2*PauliClockAEStatistics.bhmtRadius M a≤24/(M:ℝ) := by
  have hm : (2:ℝ)≤M := by exact_mod_cast hM
  have hmpos : (0:ℝ)<M := by linarith
  have hs := PauliClockAEParameters.sqrt_amplitude_le_half a ha0 ha1
  have hs0 := Real.sqrt_nonneg (a*(1-a))
  have hpi : Real.pi≤4 := Real.pi_lt_four.le
  have hpisq : Real.pi^2≤16 := by
    nlinarith [mul_self_le_mul_self Real.pi_pos.le hpi]
  have hprod : Real.pi*Real.sqrt (a*(1-a))≤2 := by
    have hh := mul_le_mul hpi hs hs0 (by norm_num : (0:ℝ)≤4)
    norm_num at hh
    exact hh
  have hfirst : 4*Real.pi*Real.sqrt (a*(1-a))/(M:ℝ)≤8/(M:ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hmpos.le
  have hsecond : 2*Real.pi^2/(M:ℝ)^2≤16/(M:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hmpos)).mpr
    have he : (16/(M:ℝ))*(M:ℝ)^2=16*(M:ℝ) := by field_simp [ne_of_gt hmpos]
    rw [he]
    nlinarith
  calc
    _ = 4*Real.pi*Real.sqrt (a*(1-a))/(M:ℝ)+2*Real.pi^2/(M:ℝ)^2 := by
      unfold PauliClockAEStatistics.bhmtRadius
      ring
    _ ≤ 8/(M:ℝ)+16/(M:ℝ) := add_le_add hfirst hsecond
    _ = _ := by ring

theorem statistical_budget (w eps : ℚ) (hw : 0≤w) (heps : 0<eps)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1) :
    (w:ℝ)*(2*PauliClockAEStatistics.bhmtRadius (2^(counterBits w eps)) a+
      2*((2:ℝ)⁻¹)^(decoderBits w eps))≤(eps:ℝ)/4 := by
  have hwR : (0:ℝ)≤w := by exact_mod_cast hw
  have hM := PaidAEPhysicalStatistics.two_le_counter _ (counterBits_positive w eps)
  have hb := mul_le_mul_of_nonneg_left (doubled_bhmt_le24 _ hM a ha0 ha1) hwR
  have hb' : (w:ℝ)*(2*PauliClockAEStatistics.bhmtRadius (2^(counterBits w eps)) a)≤
      3*(eps:ℝ)/16 := by
    have he : (w:ℝ)*(24/((2^(counterBits w eps):ℕ):ℝ))=
        24*(w:ℝ)/(2:ℝ)^(counterBits w eps) := by push_cast; ring
    rw [he] at hb
    exact hb.trans (counter_budget w eps heps)
  have hd : (w:ℝ)*(2*((2:ℝ)⁻¹)^(decoderBits w eps))≤(eps:ℝ)/16 := by
    have he : (w:ℝ)*(2*((2:ℝ)⁻¹)^(decoderBits w eps))=
        2*(w:ℝ)/(2:ℝ)^(decoderBits w eps) := by rw [inv_pow]; ring
    rw [he]
    exact decoder_budget w eps heps
  rw [mul_add]
  linarith

noncomputable def labelLaw {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    FinDist (Fin (2^(gridBits x T eps))) :=
  aeLaw (2^(gridBits x T eps)) (matrix (Aword x T eps hn Pprep)) (ZeroStr (n x+e))
    (PaidAEReference.goodEvent (readout x e hn)) (Aword_unitary x T eps hn Pprep hP)
    (two_le_grid x T eps)

private theorem native_reference_success {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin (2^(gridBits x T eps)) =>
      |(nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z:ℝ)-
          amplitude x T eps hn Pprep|≤
        PauliClockAEStatistics.bhmtRadius (2^(gridBits x T eps)) (amplitude x T eps hn Pprep)+
          ((2:ℝ)⁻¹)^(decodeBits x T eps)),
      (labelLaw x T eps hn Pprep hP).prob z)≥8/Real.pi^2 := by
  simpa only [labelLaw,amplitude,PauliClockAEStatistics.bhmtRadius] using
    native_ae_same_record_bhmt_success (Reg (n x+e)) (2^(gridBits x T eps))
      (decodeBits x T eps) (two_le_grid x T eps) (matrix (Aword x T eps hn Pprep))
      (ZeroStr (n x+e)) (PaidAEReference.goodEvent (readout x e hn))
      (Aword_unitary x T eps hn Pprep hP)

private theorem label_error_of_good {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (z : Fin (2^(gridBits x T eps)))
    (hz : |(nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z:ℝ)-
        amplitude x T eps hn Pprep|≤
      PauliClockAEStatistics.bhmtRadius (2^(gridBits x T eps)) (amplitude x T eps hn Pprep)+
        ((2:ℝ)⁻¹)^(decodeBits x T eps)) :
    |(labelEstimate x T eps z:ℝ)-BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤
      7*(eps:ℝ)/16 := by
  let lam : ℝ := (weight x T eps:ℝ)
  have hlam : 0≤lam := by
    dsimp only [lam]
    exact_mod_cast weight_nonneg x T eps
  have hs : (labelEstimate x T eps z:ℝ)=lam*
      (2*(nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z:ℝ)-1) := by
    simp only [labelEstimate,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one,lam]
  have he : (labelEstimate x T eps z:ℝ)-
      BoundaryMajoranaOriginalReadout.scaledMean x T eps hn Pprep=
      lam*2*((nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z:ℝ)-
        amplitude x T eps hn Pprep) := by
    rw [hs,BoundaryMajoranaOriginalReadout.scaledMean,← mean_affine x T eps hn Pprep hP]
    change lam*(2*(nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z:ℝ)-1)-
      lam*(2*amplitude x T eps hn Pprep-1)=_
    ring
  have hsys := BoundaryMajoranaOriginalReadout.scaledMean_error x T eps heps hn Pprep hP
  have hstat := statistical_budget (weight x T eps) eps (weight_nonneg x T eps) heps
    (amplitude x T eps hn Pprep) (amplitude_nonneg x T eps hn Pprep)
    (amplitude_le_one x T eps hn Pprep hP)
  calc
    _ ≤ |(labelEstimate x T eps z:ℝ)-BoundaryMajoranaOriginalReadout.scaledMean x T eps hn Pprep|+
        |BoundaryMajoranaOriginalReadout.scaledMean x T eps hn Pprep-
          BoundaryMajoranaOriginalReadout.targetMean x T Pprep| := abs_sub_le _ _ _
    _ = lam*2*|(nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z:ℝ)-
        amplitude x T eps hn Pprep|+
        |BoundaryMajoranaOriginalReadout.scaledMean x T eps hn Pprep-
          BoundaryMajoranaOriginalReadout.targetMean x T Pprep| := by
      rw [he,abs_mul,abs_of_nonneg (mul_nonneg hlam (by norm_num))]
    _ ≤ lam*2*(PauliClockAEStatistics.bhmtRadius (2^(gridBits x T eps))
        (amplitude x T eps hn Pprep)+((2:ℝ)⁻¹)^(decodeBits x T eps))+3*(eps:ℝ)/16 :=
      add_le_add (mul_le_mul_of_nonneg_left hz (mul_nonneg hlam (by norm_num))) hsys
    _ ≤ 7*(eps:ℝ)/16 := by
      change lam*(2*PauliClockAEStatistics.bhmtRadius (2^(gridBits x T eps))
        (amplitude x T eps hn Pprep)+2*((2:ℝ)⁻¹)^(decodeBits x T eps))≤(eps:ℝ)/4 at hstat
      nlinarith

noncomputable def goodLabels {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) : Finset (Fin (2^(gridBits x T eps))) :=
  Finset.univ.filter (fun z => |(labelEstimate x T eps z:ℝ)-
    BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤7*(eps:ℝ)/16)

private theorem reference_good_mass {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    (∑ z ∈ goodLabels x T eps Pprep,(labelLaw x T eps hn Pprep hP).prob z)≥8/Real.pi^2 := by
  have hsub : Finset.univ.filter (fun z : Fin (2^(gridBits x T eps)) =>
      |(nativeAEDecode (2^(gridBits x T eps)) (decodeBits x T eps) z:ℝ)-
        amplitude x T eps hn Pprep|≤
      PauliClockAEStatistics.bhmtRadius (2^(gridBits x T eps)) (amplitude x T eps hn Pprep)+
        ((2:ℝ)⁻¹)^(decodeBits x T eps)) ⊆ goodLabels x T eps Pprep := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      label_error_of_good x T eps heps hn Pprep hP z (Finset.mem_filter.mp hz).2⟩
  exact (native_reference_success x T eps hn Pprep hP).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (labelLaw x T eps hn Pprep hP).nonneg z))

theorem physical_goodLabels {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) :
    PaidAEMeasurement.physicalEvent (gridBits x T eps) (n x+e) (goodLabels x T eps Pprep)=
      Finset.univ.filter (fun z => |(estimate x e T eps z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤7*(eps:ℝ)/16) := by
  ext z
  simp only [physicalWidth, PaidAEMeasurement.physicalEvent,goodLabels,estimate,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- Actual finite native output, with the whole-event perturbation paid once.
There is no external native/reference or sampling-law premise. -/
theorem success_bhmt {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0<eps) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps hn Pprep)
      (Finset.univ.filter (fun z => |(estimate x e T eps z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤7*(eps:ℝ)/16))≥
        8/Real.pi^2-1/32 := by
  have he := PaidAEPhysicalStatistics.probability_aeLaw_error (gridBits x T eps) (n x+e)
    (Aword x T eps hn Pprep) (readout x e hn) (Aword_legal x T eps hn Pprep hP)
    (two_le_grid x T eps) (goodLabels x T eps Pprep)
  change |PaidAEPhysicalStatistics.probability (gridBits x T eps) (n x+e)
    (Aword x T eps hn Pprep) (readout x e hn) (goodLabels x T eps Pprep)-
      ∑ z ∈ goodLabels x T eps Pprep,(labelLaw x T eps hn Pprep hP).prob z|≤1/32 at he
  have hs := reference_good_mass x T eps heps hn Pprep hP
  have hl := (abs_le.mp he).1
  have hout : PaidAEPhysicalStatistics.probability (gridBits x T eps) (n x+e)
      (Aword x T eps hn Pprep) (readout x e hn) (goodLabels x T eps Pprep)≥
        8/Real.pi^2-1/32 := by linarith
  simpa only [PaidAEPhysicalStatistics.probability,physical_goodLabels,output] using hout

theorem success_three_quarters {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps hn Pprep)
      (Finset.univ.filter (fun z => |(estimate x e T eps z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤7*(eps:ℝ)/16))≥3/4 :=
  PaidAEPhysicalStatistics.success_constant.trans (success_bhmt x T eps heps hn Pprep hP)

/-- Original-input endpoint at the requested eps, on the same full physical
zero execution and the same rational estimator. -/
theorem original_integral_success {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (output x T eps hn Pprep)
      (Finset.univ.filter (fun z => |(estimate x e T eps z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤(eps:ℝ)))≥3/4 := by
  have hepsR : (0:ℝ)<eps := by exact_mod_cast heps
  have hsub : Finset.univ.filter (fun z : Reg (physicalWidth x e T eps) =>
      |(estimate x e T eps z:ℝ)-BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤7*(eps:ℝ)/16) ⊆
      Finset.univ.filter (fun z => |(estimate x e T eps z:ℝ)-
        BoundaryMajoranaOriginalReadout.targetMean x T Pprep|≤(eps:ℝ)) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.trans (by linarith)⟩
  exact (success_three_quarters x T eps heps hn Pprep hP).trans
    (measureProb_mono (output x T eps hn Pprep) hsub)

theorem output_execution {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) :
    output x T eps hn Pprep=
      Run 1 (reflectionCompile ((instructions x T eps hn Pprep).map interpret))
        (Ket (ZeroStr (physicalWidth x e T eps))) := rfl

theorem output_normalized {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    Normalized (output x T eps hn Pprep) :=
  PaidAEPhysicalStatistics.output_normalized (gridBits x T eps) (n x+e)
    (Aword x T eps hn Pprep) (readout x e hn) (Aword_legal x T eps hn Pprep hP)

theorem resources {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps hn Pprep).map interpret) ∧
      QueryCount (reflectionCompile ((instructions x T eps hn Pprep).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x T eps hn Pprep).map interpret))≤
        PaidAEProgram.gateBudget (gridBits x T eps) (n x+e) (Aword x T eps hn Pprep) :=
  PaidAEPhysicalStatistics.resources (gridBits x T eps) (n x+e)
    (Aword x T eps hn Pprep) (readout x e hn) (Aword_legal x T eps hn Pprep hP)

theorem inverse_resources {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions x T eps hn Pprep)).map interpret) ∧
      (wordAdjoint (instructions x T eps hn Pprep)).length=(instructions x T eps hn Pprep).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep)).map interpret))≤
        PaidAEProgram.gateBudget (gridBits x T eps) (n x+e) (Aword x T eps hn Pprep) :=
  PaidAEPrecision.inverse_resources (gridBits x T eps) (n x+e)
    (Aword x T eps hn Pprep) (readout x e hn) (Aword_legal x T eps hn Pprep hP)

theorem Aword_length {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) :
    (Aword x T eps hn Pprep).length=Pprep.length+(14*n x-2) :=
  BoundaryMajoranaOriginalReadout.instructions_length x T eps hn Pprep

/-- Includes every Pprep occurrence inside initial/controlled/inverse A and
the complete D=n+e zero reflection, not only the n original data wires. -/
theorem gateBudget_expand {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) :
    PaidAEProgram.gateBudget (gridBits x T eps) (n x+e) (Aword x T eps hn Pprep)=
      (Pprep.length+(14*n x-2))+(2^(gridBits x T eps)-1)*
        (62*(Pprep.length+(14*n x-2))+31*TaylorZeroReflection.cost (n x+e)+5+
          2*(600*(gridBits x T eps)+301))+
        2*PaidNumericalQFT.gateBudget (localQFT (gridBits x T eps)) := by
  simp only [PaidAEProgram.gateBudget,PaidAEProgram.blockCost,Aword_length]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAEStatistics

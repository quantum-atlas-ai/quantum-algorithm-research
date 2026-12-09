import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAEStatistics
import QuantumAlgorithmResearch.DenseHistory.PaidFiniteFreshMedian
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
Actual native AE for one finite Majorana coefficient array and one paid
purification word. The constructor reads only the array, rational accuracy
and finite preparation word. No density, amplitude, center or success proof
enters the emitted word or rational decoder. Existing native AE lowering is
reused unchanged; the dense ODE producer is not called.

The array readout contributes eps/8 and the statistical radius eps/4.
A separate proof-side center comparison may contribute eps/16 once. The
original sparse-input consumer must discharge that comparison internally.
All preparation, inverse/control preparation and purifier reflection wires
are included in the same native word budget. Query zero is syntactic and
does not certify classical preprocessing time or a fixed alphabet compiler.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayAE

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

def weight {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) : ℚ :=
  BoundaryMajoranaPrecision.upper y.v eps

def gridBits {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) : ℕ :=
  BoundaryMajoranaAEStatistics.counterBits (weight y eps) eps

def decodeBits {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) : ℕ :=
  BoundaryMajoranaAEStatistics.decoderBits (weight y eps) eps

def physicalWidth {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (e : ℕ)
    (eps : ℚ) : ℕ := PaidAECommonFrame.physicalWidth (gridBits y eps) (n+e)

def Aword {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) (hn : 0<n)
    (Pprep : List (Instruction (n+e))) : List (Instruction (n+e)) :=
  BoundaryMajoranaPreparedReadout.instructions y eps hn Pprep

def readout (n e : ℕ) (hn : 0<n) : Fin (n+e) := Fin.castAdd e ⟨0,hn⟩

def instructions {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    List (Instruction (physicalWidth y e eps)) :=
  PaidAEPhysicalStatistics.instructions (gridBits y eps) (n+e)
    (Aword y eps hn Pprep) (readout n e hn)

def labelEstimate {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ)
    (z : Fin (2^(gridBits y eps))) : ℚ :=
  weight y eps*(2*nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z-1)

def estimate {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (e : ℕ) (eps : ℚ)
    (z : Reg (physicalWidth y e eps)) : ℚ :=
  labelEstimate y eps (PaidAEMeasurement.label (gridBits y eps) (n+e) z)

/-- No success, target or law field; the only executable payload is finite. -/
def trial {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) (hn : 0<n)
    (Pprep : List (Instruction (n+e))) : PaidFiniteFreshMedian.Trial where
  width := physicalWidth y e eps
  word := instructions y eps hn Pprep
  decode := estimate y e eps

noncomputable def output {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    QState (Reg (physicalWidth y e eps)) :=
  PaidAEPhysicalStatistics.output (gridBits y eps) (n+e)
    (Aword y eps hn Pprep) (readout n e hn)

theorem execute_trial {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    PaidFiniteFreshMedian.execute (trial y eps hn Pprep)=output y eps hn Pprep := rfl

theorem weight_nonneg {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) :
    0≤weight y eps := BoundaryMajoranaPrecision.upper_nonneg y.v eps

theorem two_le_grid {n : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) :
    2≤2^(gridBits y eps) :=
  PaidAEPhysicalStatistics.two_le_counter _
    (BoundaryMajoranaAEStatistics.counterBits_positive _ _)

theorem Aword_legal {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((Aword y eps hn Pprep).map interpret) :=
  BoundaryMajoranaPreparedReadout.instructions_legal y eps hn Pprep hP

theorem Aword_unitary {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (Aword y eps hn Pprep)∈Matrix.unitaryGroup (Reg (n+e)) ℂ :=
  reflectionProgramMatrix_unitary _ (Aword_legal y eps hn Pprep hP)

noncomputable def amplitude {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) : ℝ :=
  MeasureProb (preparedAAState (matrix (Aword y eps hn Pprep)) (ZeroStr (n+e)))
    (PaidAEReference.goodEvent (readout n e hn))

theorem amplitude_eq_probability {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    amplitude y eps hn Pprep=BoundaryMajoranaPreparedReadout.probability y eps hn Pprep false := rfl

theorem amplitude_nonneg {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    0≤amplitude y eps hn Pprep := measureProb_nonneg _ _

theorem amplitude_le_one {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) : amplitude y eps hn Pprep≤1 :=
  measureProb_le_one
    (normalized_applyGate (Aword_unitary y eps hn Pprep hP) (normalized_ket _)) _

theorem mean_affine {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    2*amplitude y eps hn Pprep-1=BoundaryMajoranaPreparedReadout.mean y eps hn Pprep := by
  have hh := BoundaryMajoranaPreparedReadout.probability_false y eps hn Pprep hP
  rw [← amplitude_eq_probability] at hh
  linarith

noncomputable def labelLaw {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) : FinDist (Fin (2^(gridBits y eps))) :=
  aeLaw (2^(gridBits y eps)) (matrix (Aword y eps hn Pprep)) (ZeroStr (n+e))
    (PaidAEReference.goodEvent (readout n e hn)) (Aword_unitary y eps hn Pprep hP)
    (two_le_grid y eps)

private theorem native_reference_success {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin (2^(gridBits y eps)) =>
      |(nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z:ℝ)-amplitude y eps hn Pprep|≤
        PauliClockAEStatistics.bhmtRadius (2^(gridBits y eps)) (amplitude y eps hn Pprep)+
          ((2:ℝ)⁻¹)^(decodeBits y eps)),(labelLaw y eps hn Pprep hP).prob z)≥8/Real.pi^2 := by
  simpa only [labelLaw,amplitude,PauliClockAEStatistics.bhmtRadius] using
    native_ae_same_record_bhmt_success (Reg (n+e)) (2^(gridBits y eps)) (decodeBits y eps)
      (two_le_grid y eps) (matrix (Aword y eps hn Pprep)) (ZeroStr (n+e))
      (PaidAEReference.goodEvent (readout n e hn)) (Aword_unitary y eps hn Pprep hP)

private theorem label_error_of_good {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (heps : 0<eps) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (z : Fin (2^(gridBits y eps)))
    (hz : |(nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z:ℝ)-amplitude y eps hn Pprep|≤
      PauliClockAEStatistics.bhmtRadius (2^(gridBits y eps)) (amplitude y eps hn Pprep)+
        ((2:ℝ)⁻¹)^(decodeBits y eps)) :
    |(labelEstimate y eps z:ℝ)-BoundaryMajoranaPreparedReadout.targetMean y Pprep|≤3*(eps:ℝ)/8 := by
  let lam : ℝ := (weight y eps:ℝ)
  have hlam : 0≤lam := by
    dsimp only [lam]
    exact_mod_cast weight_nonneg y eps
  have hs : (labelEstimate y eps z:ℝ)=lam*
      (2*(nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z:ℝ)-1) := by
    simp only [labelEstimate,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one,lam]
  have he : (labelEstimate y eps z:ℝ)-BoundaryMajoranaPreparedReadout.scaledMean y eps hn Pprep=
      lam*2*((nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z:ℝ)-amplitude y eps hn Pprep) := by
    rw [hs,BoundaryMajoranaPreparedReadout.scaledMean,← mean_affine y eps hn Pprep hP]
    change lam*(2*(nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z:ℝ)-1)-
      lam*(2*amplitude y eps hn Pprep-1)=_
    ring
  have hsys := BoundaryMajoranaPreparedReadout.scaledMean_error y eps heps hn Pprep hP
  have hstat := BoundaryMajoranaAEStatistics.statistical_budget (weight y eps) eps
    (weight_nonneg y eps) heps (amplitude y eps hn Pprep)
    (amplitude_nonneg y eps hn Pprep) (amplitude_le_one y eps hn Pprep hP)
  calc
    _ ≤ |(labelEstimate y eps z:ℝ)-BoundaryMajoranaPreparedReadout.scaledMean y eps hn Pprep|+
        |BoundaryMajoranaPreparedReadout.scaledMean y eps hn Pprep-
          BoundaryMajoranaPreparedReadout.targetMean y Pprep| := abs_sub_le _ _ _
    _ = lam*2*|(nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z:ℝ)-amplitude y eps hn Pprep|+
        |BoundaryMajoranaPreparedReadout.scaledMean y eps hn Pprep-
          BoundaryMajoranaPreparedReadout.targetMean y Pprep| := by
      rw [he,abs_mul,abs_of_nonneg (mul_nonneg hlam (by norm_num))]
    _ ≤ lam*2*(PauliClockAEStatistics.bhmtRadius (2^(gridBits y eps)) (amplitude y eps hn Pprep)+
        ((2:ℝ)⁻¹)^(decodeBits y eps))+(eps:ℝ)/8 :=
      add_le_add (mul_le_mul_of_nonneg_left hz (mul_nonneg hlam (by norm_num))) hsys
    _ ≤ 3*(eps:ℝ)/8 := by
      change lam*(2*PauliClockAEStatistics.bhmtRadius (2^(gridBits y eps)) (amplitude y eps hn Pprep)+
        2*((2:ℝ)⁻¹)^(decodeBits y eps))≤(eps:ℝ)/4 at hstat
      nlinarith

noncomputable def goodLabels {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (Pprep : List (Instruction (n+e))) : Finset (Fin (2^(gridBits y eps))) :=
  Finset.univ.filter (fun z => |(labelEstimate y eps z:ℝ)-
    BoundaryMajoranaPreparedReadout.targetMean y Pprep|≤3*(eps:ℝ)/8)

private theorem reference_good_mass {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (heps : 0<eps) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    (∑ z ∈ goodLabels y eps Pprep,(labelLaw y eps hn Pprep hP).prob z)≥8/Real.pi^2 := by
  have hsub : Finset.univ.filter (fun z : Fin (2^(gridBits y eps)) =>
      |(nativeAEDecode (2^(gridBits y eps)) (decodeBits y eps) z:ℝ)-amplitude y eps hn Pprep|≤
        PauliClockAEStatistics.bhmtRadius (2^(gridBits y eps)) (amplitude y eps hn Pprep)+
          ((2:ℝ)⁻¹)^(decodeBits y eps)) ⊆ goodLabels y eps Pprep := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      label_error_of_good y eps heps hn Pprep hP z (Finset.mem_filter.mp hz).2⟩
  exact (native_reference_success y eps hn Pprep hP).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (labelLaw y eps hn Pprep hP).nonneg z))

theorem physical_goodLabels {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (Pprep : List (Instruction (n+e))) :
    PaidAEMeasurement.physicalEvent (gridBits y eps) (n+e) (goodLabels y eps Pprep)=
      Finset.univ.filter (fun z => |(estimate y e eps z:ℝ)-
        BoundaryMajoranaPreparedReadout.targetMean y Pprep|≤3*(eps:ℝ)/8) := by
  ext z
  simp only [physicalWidth,PaidAEMeasurement.physicalEvent,goodLabels,estimate,
    Finset.mem_filter,Finset.mem_univ,true_and]

theorem success_array {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (heps : 0<eps) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    MeasureProb (PaidFiniteFreshMedian.execute (trial y eps hn Pprep))
      (Finset.univ.filter (fun z => |((trial y eps hn Pprep).decode z:ℝ)-
        BoundaryMajoranaPreparedReadout.targetMean y Pprep|≤3*(eps:ℝ)/8))≥3/4 := by
  have he := PaidAEPhysicalStatistics.probability_aeLaw_error (gridBits y eps) (n+e)
    (Aword y eps hn Pprep) (readout n e hn) (Aword_legal y eps hn Pprep hP)
    (two_le_grid y eps) (goodLabels y eps Pprep)
  change |PaidAEPhysicalStatistics.probability (gridBits y eps) (n+e)
    (Aword y eps hn Pprep) (readout n e hn) (goodLabels y eps Pprep)-
      ∑ z ∈ goodLabels y eps Pprep,(labelLaw y eps hn Pprep hP).prob z|≤1/32 at he
  have hs := reference_good_mass y eps heps hn Pprep hP
  have hl := (abs_le.mp he).1
  have hout : PaidAEPhysicalStatistics.probability (gridBits y eps) (n+e)
      (Aword y eps hn Pprep) (readout n e hn) (goodLabels y eps Pprep)≥
        8/Real.pi^2-1/32 := by linarith
  have hh := PaidAEPhysicalStatistics.success_constant.trans hout
  have hh' : MeasureProb (output y eps hn Pprep)
      (Finset.univ.filter (fun z => |(estimate y e eps z:ℝ)-
        BoundaryMajoranaPreparedReadout.targetMean y Pprep|≤3*(eps:ℝ)/8))≥3/4 := by
    simpa only [PaidAEPhysicalStatistics.probability,physical_goodLabels,output] using hh
  change MeasureProb (output y eps hn Pprep)
    (Finset.univ.filter (fun z => |(estimate y e eps z:ℝ)-
      BoundaryMajoranaPreparedReadout.targetMean y Pprep|≤3*(eps:ℝ)/8))≥3/4
  exact hh'

theorem single_success_to_center {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (heps : 0<eps) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) (mu : ℝ)
    (hc : |BoundaryMajoranaPreparedReadout.targetMean y Pprep-mu|≤(eps:ℝ)/16) :
    MeasureProb (PaidFiniteFreshMedian.execute (trial y eps hn Pprep))
      (Finset.univ.filter (fun z => |((trial y eps hn Pprep).decode z:ℝ)-mu|≤7*(eps:ℝ)/16))≥3/4 := by
  apply (success_array y eps heps hn Pprep hP).trans
  apply measureProb_mono
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hh := abs_sub_le ((trial y eps hn Pprep).decode z:ℝ)
    (BoundaryMajoranaPreparedReadout.targetMean y Pprep) mu
  have hz' := (Finset.mem_filter.mp hz).2
  linarith

def gateBudget {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n) (eps : ℚ) (hn : 0<n)
    (Pprep : List (Instruction (n+e))) : ℕ :=
  PaidAEProgram.gateBudget (gridBits y eps) (n+e) (Aword y eps hn Pprep)

theorem resources {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((trial y eps hn Pprep).word.map interpret) ∧
      QueryCount (reflectionCompile ((trial y eps hn Pprep).word.map interpret))=0 ∧
      GateCount (reflectionCompile ((trial y eps hn Pprep).word.map interpret))≤gateBudget y eps hn Pprep :=
  PaidAEPhysicalStatistics.resources (gridBits y eps) (n+e)
    (Aword y eps hn Pprep) (readout n e hn) (Aword_legal y eps hn Pprep hP)

theorem trial_legal {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((trial y eps hn Pprep).word.map interpret) :=
  (resources y eps hn Pprep hP).1

theorem output_normalized {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    Normalized (PaidFiniteFreshMedian.execute (trial y eps hn Pprep)) :=
  PaidFreshWordProduct.singleOutput_normalized _ (trial_legal y eps hn Pprep hP)

theorem inverse_resources {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (trial y eps hn Pprep).word).map interpret) ∧
      (wordAdjoint (trial y eps hn Pprep).word).length=(trial y eps hn Pprep).word.length ∧
      QueryCount (reflectionCompile ((wordAdjoint (trial y eps hn Pprep).word).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (trial y eps hn Pprep).word).map interpret))≤gateBudget y eps hn Pprep :=
  PaidAEPrecision.inverse_resources (gridBits y eps) (n+e)
    (Aword y eps hn Pprep) (readout n e hn) (Aword_legal y eps hn Pprep hP)

theorem inverse_matrix {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (trial y eps hn Pprep).word)=(matrix (trial y eps hn Pprep).word)ᴴ :=
  matrix_wordAdjoint _ (trial_legal y eps hn Pprep hP)

theorem Aword_length {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    (Aword y eps hn Pprep).length=Pprep.length+(14*n-2) :=
  BoundaryMajoranaPreparedReadout.instructions_length y eps hn Pprep

theorem word_length_le {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    (trial y eps hn Pprep).word.length≤gateBudget y eps hn Pprep := by
  simpa only [gateCount_reflectionCompile,List.length_map] using (resources y eps hn Pprep hP).2.2

theorem gateBudget_expand {n e : ℕ} (y : BoundaryMajoranaTailWord.Input n)
    (eps : ℚ) (hn : 0<n) (Pprep : List (Instruction (n+e))) :
    gateBudget y eps hn Pprep=(Pprep.length+(14*n-2))+(2^(gridBits y eps)-1)*
      (62*(Pprep.length+(14*n-2))+31*TaylorZeroReflection.cost (n+e)+5+
        2*(600*(gridBits y eps)+301))+
      2*PaidNumericalQFT.gateBudget (localQFT (gridBits y eps)) := by
  simp only [gateBudget,PaidAEProgram.gateBudget,PaidAEProgram.blockCost,Aword_length]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayAE

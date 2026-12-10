import QuantumAlgorithmResearch.DenseHistory.PauliClockPhysicalSignal
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.NativeAeReadout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
Statistical reference-law consumer for the actual paid Pauli-clock readout.
The preparation matrix A is the matrix of the same actual finite readout
word, its seed is the complete physical zero string, and its good event is
the actual false Hadamard-readout wire.  All three are fixed below from one
set of existing physical input arguments.  No second density or preparation
matrix, and no preparation-success law, is an input.

The executable rational estimator is 2*nativeAEDecode-1 on the same label.
Its BHMT window is doubled, its decoder tolerance is doubled, and the fixed
physical signal bias is then added once.  That bias is not multiplied by M.

labelLaw is the Frozen aeLaw reference using preparation/reflection/Fourier
matrix macros and supplied controlled-mark access.  This module does NOT
identify it with an executed native AE word, charge such a word, generate
fresh repetitions, or prove a median bound.  In particular this statistical
consumer is not a certification of native AE lowering.
Frozen's AE flag is outside Reg(width x); its good event reads the actual
Hadamard readout inside Reg(width x), not that additional AE flag.

Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockAEStatistics

open Matrix Qatlib TaylorFiniteInstructions
open DyadicClockPulses
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- A package of exactly the existing physical readout arguments.  It stores
no matrix, density, successful action certificate or AE execution law. -/
structure Input where
  n : ℕ
  R : ℕ
  hRn : R≤n
  q : ℕ
  s : ℕ
  m : ℕ
  d : ℕ
  bw : ℕ
  e : ℕ
  br : ℕ
  h : ℕ → ℚ
  J : ℕ → ℚ
  ps : List (Pulse q)
  primitive : Bool
  Pprep : List (Instruction (n+e))

def sourceWidth (x : Input) : ℕ :=
  PaidPauliClockReadout.totalWidth x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e
    x.h x.J x.ps x.primitive

def width (x : Input) : ℕ := sourceWidth x+2

def preparation (x : Input) : List (Instruction (sourceWidth x)) :=
  PaidPauliClockReadout.preparation x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e
    x.h x.J x.ps x.primitive x.Pprep

def signal (x : Input) : List (Instruction (sourceWidth x)) :=
  PaidPauliClockReadout.signal x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e
    x.h x.J x.ps x.primitive

/-- The unchanged actual finite A word, including its paid preparation. -/
def Aword (x : Input) : List (Instruction (width x)) :=
  PaidPauliClockReadout.instructions x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e x.br
    x.h x.J x.ps x.primitive x.Pprep

noncomputable def matrixA (x : Input) : Matrix (Reg (width x)) (Reg (width x)) ℂ :=
  FiniteKnownControlWord.matrix (Aword x)

noncomputable def goodEvent (x : Input) : Finset (Reg (width x)) :=
  PaidKnownReadout.outerEvent (sourceWidth x) false

noncomputable def physicalOutput (x : Input) : QState (Reg (width x)) :=
  PaidPauliClockReadout.physicalOutput x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e x.br
    x.h x.J x.ps x.primitive x.Pprep

noncomputable def physicalMean (x : Input) : ℝ :=
  PaidPauliClockReadout.mean x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e x.br
    x.h x.J x.ps x.primitive x.Pprep

noncomputable def targetMean (x : Input) : ℝ :=
  PaidPauliClockReadout.targetMean x.n x.R x.q x.m x.d x.bw x.e
    x.h x.J x.ps x.primitive x.Pprep

noncomputable def clockSignal (x : Input) : ℝ :=
  FilteredEvolution.Clock.signal
    (PauliClockSignalExpectation.actualWeight x.q x.m x.d x.bw x.primitive)
    (fun z => PauliClockSignalExpectation.scalarObservable x.R x.h x.J x.Pprep
      (PauliClockSignalExpectation.activeTime x.ps z))

/-- The fixed bias of this actual table and its actual environment-prefix word. -/
noncomputable def signalBias (x : Input) : ℝ :=
  2*((x.ps.length:ℝ)/(2:ℝ)^x.s)+
    16*(FiniteKnownControlWhole.rotationCount (signal x):ℝ)/(2:ℝ)^x.br

theorem preparation_legal (x : Input) (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionLegal ((preparation x).map interpret) :=
  PaidPauliClockReadout.preparation_legal x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e
    x.h x.J x.ps x.primitive x.Pprep hP

theorem Aword_legal (x : Input) (hP : reflectionLegal (x.Pprep.map interpret)) :
    reflectionLegal ((Aword x).map interpret) :=
  (PaidPauliClockReadout.resources x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e x.br
    x.h x.J x.ps x.primitive x.Pprep hP).1

theorem matrixA_unitary (x : Input) (hP : reflectionLegal (x.Pprep.map interpret)) :
    matrixA x ∈ Matrix.unitaryGroup (Reg (width x)) ℂ :=
  reflectionProgramMatrix_unitary _ (Aword_legal x hP)

/-- The actual Run/compiled-word bridge, on the complete physical zero seed. -/
theorem prepared_state_eq_output (x : Input) :
    preparedAAState (matrixA x) (ZeroStr (width x))=physicalOutput x := by
  unfold physicalOutput PaidPauliClockReadout.physicalOutput
  rw [run_reflectionCompile]
  rfl

noncomputable def amplitude (x : Input) : ℝ :=
  MeasureProb (preparedAAState (matrixA x) (ZeroStr (width x))) (goodEvent x)

theorem amplitude_eq_actualProbability (x : Input) :
    amplitude x=PaidPauliClockReadout.probability x.n x.R x.hRn x.q x.s x.m x.d x.bw
      x.e x.br x.h x.J x.ps x.primitive x.Pprep false := by
  unfold amplitude
  rw [prepared_state_eq_output]
  rfl

theorem amplitude_eq_paidProbability (x : Input) :
    amplitude x=PaidKnownReadout.probability (preparation x) (signal x)
      (ZeroStr (sourceWidth x)) x.br false := by
  unfold amplitude
  rw [prepared_state_eq_output]
  unfold physicalOutput
  rw [PaidPauliClockReadout.physicalOutput_eq_paid]
  rfl

/-- A physical binary partition identity, not a supplied probability law. -/
theorem physicalMean_affine (x : Input) (hP : reflectionLegal (x.Pprep.map interpret)) :
    2*amplitude x-1=physicalMean x := by
  have hp := PaidKnownReadout.pfalse_eq (preparation x) (signal x)
    (ZeroStr (sourceWidth x)) x.br (preparation_legal x hP)
  have hm : physicalMean x=PaidKnownReadout.mean (preparation x) (signal x)
      (ZeroStr (sourceWidth x)) x.br :=
    PaidPauliClockReadout.mean_eq_paid x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e x.br
      x.h x.J x.ps x.primitive x.Pprep
  rw [amplitude_eq_paidProbability,hm]
  linarith

theorem physicalMean_target_error (x : Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    |physicalMean x-targetMean x| ≤ signalBias x := by
  simpa only [physicalMean,targetMean,signalBias,signal,PauliClockWeightedSignal.error] using
    PaidPauliClockReadout.mean_error x.n x.R x.hRn x.q x.s x.m x.d x.bw x.e x.br
      x.h x.J x.ps x.primitive x.Pprep hP

theorem targetMean_eq_clockSignal (x : Input) : targetMean x=clockSignal x :=
  PauliClockPhysicalSignal.targetMean_eq_signal x.n x.R x.q x.m x.d x.bw x.e
    x.h x.J x.ps x.primitive x.Pprep

/-- Frozen statistical reference only; no actual native-AE execution is claimed. -/
noncomputable def labelLaw (x : Input) (hP : reflectionLegal (x.Pprep.map interpret))
    (M : ℕ) (hM : 2≤M) : FinDist (Fin M) :=
  aeLaw M (matrixA x) (ZeroStr (width x)) (goodEvent x) (matrixA_unitary x hP) hM

noncomputable def bhmtRadius (M : ℕ) (a : ℝ) : ℝ :=
  2*Real.pi*Real.sqrt (a*(1-a))/(M:ℝ)+Real.pi^2/(M:ℝ)^2

/-- A genuine finite rational postprocessor of a measured label. -/
def signedEstimate (M k : ℕ) (z : Fin M) : ℚ := 2*nativeAEDecode M k z-1

noncomputable def radius (x : Input) (M k : ℕ) : ℝ :=
  2*bhmtRadius M (amplitude x)+2*((2:ℝ)⁻¹)^k+signalBias x

/-- The baseline BHMT window and label endpoints for precisely this A and event.
The endpoint claims concern the ideal aeEstimate and the same reference law. -/
theorem bhmt_success_and_endpoints (x : Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (M : ℕ) (hM : 2≤M) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
      |aeEstimate M z-amplitude x|≤bhmtRadius M (amplitude x)),
        (labelLaw x hP M hM).prob z) ≥ 8/Real.pi^2 ∧
    (amplitude x=0 → (labelLaw x hP M hM).prob ⟨0,by omega⟩=1) ∧
    (amplitude x=1 → 2∣M → ∑ z ∈ Finset.univ.filter (fun z => aeEstimate M z=1),
      (labelLaw x hP M hM).prob z=1) := by
  simpa only [labelLaw,amplitude,bhmtRadius] using
    prepared_ae_bhmt_error_and_endpoints M hM (matrixA x) (ZeroStr (width x))
      (goodEvent x) (matrixA_unitary x hP)

/-- Native decoder on the same labels, with its independent decoder tolerance. -/
theorem native_amplitude_success (x : Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (M k : ℕ) (hM : 2≤M) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
      |(nativeAEDecode M k z:ℝ)-amplitude x|≤
        bhmtRadius M (amplitude x)+((2:ℝ)⁻¹)^k),
      (labelLaw x hP M hM).prob z) ≥ 8/Real.pi^2 := by
  simpa only [labelLaw,amplitude,bhmtRadius] using
    native_ae_same_record_bhmt_success (Reg (width x)) M k hM (matrixA x)
      (ZeroStr (width x)) (goodEvent x) (matrixA_unitary x hP)

private theorem signed_error_of_good (x : Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (M k : ℕ) (z : Fin M)
    (hz : |(nativeAEDecode M k z:ℝ)-amplitude x|≤
      bhmtRadius M (amplitude x)+((2:ℝ)⁻¹)^k) :
    |(signedEstimate M k z:ℝ)-targetMean x|≤radius x M k := by
  have hs : (signedEstimate M k z:ℝ)=2*(nativeAEDecode M k z:ℝ)-1 := by
    simp [signedEstimate]
  have he : (signedEstimate M k z:ℝ)-physicalMean x=
      2*((nativeAEDecode M k z:ℝ)-amplitude x) := by
    rw [hs,← physicalMean_affine x hP]
    ring
  calc
    _ ≤ |(signedEstimate M k z:ℝ)-physicalMean x|+|physicalMean x-targetMean x| :=
      abs_sub_le _ _ _
    _ ≤ 2*|(nativeAEDecode M k z:ℝ)-amplitude x|+signalBias x := by
      rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact add_le_add le_rfl (physicalMean_target_error x hP)
    _ ≤ radius x M k := by unfold radius; linarith

/-- Signed rational estimate of this same actual original-cut clipped target.
The fixed signal bias occurs once; the AE grid M multiplies no such term. -/
theorem signed_target_success (x : Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (M k : ℕ) (hM : 2≤M) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
      |(signedEstimate M k z:ℝ)-targetMean x|≤radius x M k),
      (labelLaw x hP M hM).prob z) ≥ 8/Real.pi^2 := by
  have hsub :
      Finset.univ.filter (fun z : Fin M => |(nativeAEDecode M k z:ℝ)-amplitude x|≤
        bhmtRadius M (amplitude x)+((2:ℝ)⁻¹)^k) ⊆
      Finset.univ.filter (fun z : Fin M =>
        |(signedEstimate M k z:ℝ)-targetMean x|≤radius x M k) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      signed_error_of_good x hP M k z (Finset.mem_filter.mp hz).2⟩
  exact (native_amplitude_success x hP M k hM).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => (labelLaw x hP M hM).nonneg z))

/-- Same law, estimator and radius, written as the actual clipped Clock.signal. -/
theorem signed_clockSignal_success (x : Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (M k : ℕ) (hM : 2≤M) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
      |(signedEstimate M k z:ℝ)-clockSignal x|≤radius x M k),
      (labelLaw x hP M hM).prob z) ≥ 8/Real.pi^2 := by
  simpa only [targetMean_eq_clockSignal] using signed_target_success x hP M k hM

end QuantumAlgorithmResearch.DenseHistory.PauliClockAEStatistics

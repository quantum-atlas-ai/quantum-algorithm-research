import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalGeneratedTrial
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalReset
import Qatlib.Concepts.MixedInstrument.ClockBridge.MixedInstrumentClock
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual wire-reset, paid source flips, the generated word and label instrument.
The returned receipt keeps the real reset leaf and its costs, together with the
post-measurement density. A unitary channel below interprets the already-paid
word; it is never counted as a free single gate. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

def localPhysicalQubits (n : ℕ) : ℕ := (2+n)+((2+n)-1)
abbrev LocalPhysicalDensity (n : ℕ) := ClockDensity (2 ^ localPhysicalQubits n)
abbrev LocalResetLeaf (n : ℕ) :=
  Fin (observedLeafCount (wireResetProgram (localPhysicalQubits n)))
def localPhysicalFinCode (n : ℕ) : LocalPhysicalRegister n ≃ Fin (2 ^ localPhysicalQubits n) :=
  bitVecEquiv (localPhysicalQubits n)
def localPhysicalFinSuccess (n : ℕ) : Finset (Fin (2 ^ localPhysicalQubits n)) :=
  (localPhysicalSuccessSet n).map (localPhysicalFinCode n).toEmbedding

def localPhysicalFlagProgram (n : ℕ) : ObservedCircuit (Fin (2 ^ localPhysicalQubits n)) :=
  .project (Projector (localPhysicalFinSuccess n)) (.halt false) (.halt true)
def localPhysicalFlagInstrument (n : ℕ) :
    Instrument Bool (2 ^ localPhysicalQubits n) (2 ^ localPhysicalQubits n) :=
  (observedInstrument 1 (by simp) (localPhysicalFlagProgram n)
    (by exact ⟨projector_isOrthogonalProjector _, trivial, trivial⟩)).coarsen
      (fun i => (observedLeaf 1 (localPhysicalFlagProgram n) i).accepted)

def localInitializedWordMatrix (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ) :
    Operator (2 ^ localPhysicalQubits n) :=
  relabelGate (localPhysicalFinCode n)
    (evaluate (localPhysicalInput n B) (rationalLocalGeneratedWord n p q a ω t ε i₀ r) *
      reflectionProgramMatrix (localPhysicalInitializationFlips n i₀))

theorem localInitializedWordMatrix_unitary (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    localInitializedWordMatrix n p q B a ω t ε i₀ r ∈
      Matrix.unitaryGroup (Fin (2 ^ localPhysicalQubits n)) ℂ := by
  apply (relabelGate_mem_unitaryGroup (localPhysicalFinCode n) _).mpr
  apply Submonoid.mul_mem
  · exact ((rational_local_generated_runs n p q B a ω t ε i₀ hB).2.2.2.2 r).1.evaluate_unitary
      (localPhysicalInput_unitary n B hB)
  · exact reflectionProgramMatrix_unitary _ (local_source_flips_legal _ _)

def localInitializedInstrument (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    Instrument (LocalResetLeaf n × Bool)
      (2 ^ localPhysicalQubits n) (2 ^ localPhysicalQubits n) :=
  ((wireResetInstrument (localPhysicalQubits n)).seq
    ((unitaryInstrument (localInitializedWordMatrix n p q B a ω t ε i₀ r)
      (localInitializedWordMatrix_unitary n p q B a ω t ε i₀ r hB)).seq
        (localPhysicalFlagInstrument n))).coarsen (fun z => (z.1, z.2.2))

def localInitializedRawLaw (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n) :
    CostedLaw (LocalResetLeaf n × Reg (s+1) × Bool) :=
  PMF.bind (fairBitsCosted (s+1)) fun z =>
    (instrumentPMF
      (localInitializedInstrument n p q B a ω t ε i₀
        (rationalWindowRound s z.1).val hB) ρ.property).map
          (fun o => ((o.1, z.1, o.2), z.2))

structure LocalInitializedReceipt (n : ℕ) where
  output : Option (Qatlib.Foundations.PureStateMath.QState (Reg n))
  physical : LocalPhysicalDensity n
  core : RationalResourceLedger
  resetLeaf : LocalResetLeaf n
  initializationGates : ℕ
  initializationMeasurements : ℕ
  labelMeasurements : ℕ

def localInitializedTrial (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (ρ : LocalPhysicalDensity n) :
    PMF (LocalInitializedReceipt n) :=
  (localInitializedRawLaw n p q B a ω t ε i₀ s hB ρ).map (fun z =>
    let κ := z.1.1
    let bits := z.1.2.1
    let o := z.1.2.2
    let r := (rationalWindowRound s bits).val
    let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
    let J := localInitializedInstrument n p q B a ω t ε i₀ r hB
    let leaf := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) κ
    { output := if o then ConditionalState
        (localPhysicalReadData n (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) else none
      physical := clockConditional J ρ (κ, o)
      core := ![z.2, 0, adjointQueryCount word, adjointGateCount word]
      resetLeaf := κ
      initializationGates := leaf.gates + (localPhysicalInitializationFlips n i₀).length
      initializationMeasurements := leaf.measurements
      labelMeasurements := 1 })

def localInitializedQuantumOverhead {n : ℕ} (z : LocalInitializedReceipt n) : ℕ :=
  z.core 3 + z.initializationGates + z.initializationMeasurements + z.labelMeasurements

end QuantumAlgorithmResearch.LCHSCommutatorScaling

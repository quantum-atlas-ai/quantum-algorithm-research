import QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabelModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedTrial
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Complete original-input initialized-trial specification. This file fixes the
objects and endpoint; it does not prove that endpoint.

This endpoint consumes the actual G107 output through `decode`. It interprets
complete records in reverse record order using ordinary direction-tagged query
tokens, then uses the actual two-measurement FineLabel instrument. Neither
unknown inverse calls nor an entire word is inserted as a free known gate.

The CP fold is an operator semantics. Pure decoding, List.reverse, this fold,
fair-bit PMFs, and instrument sequencing do not claim a paid binary record
parser/LIFO dispatcher, an instruction-fetch machine, or a feedback/retry
controller. Those implementation and total-classical-cost obligations remain.
The numerical window is exactly the existing family window from the original
producer, not the later mathematical pointwise window.

The instrument family J in the complete specification is an existential proof
witness, after the original inputs/backend and before every incoming density,
sample and outcome. Equality on every operator uniquely fixes its branches to
the concrete reset/mask/decoded-fold/fine-measurement maps below. No CP,
trace-preservation, normalization, success, target-word or run certificate is
an external premise. Constructing J is part of the theorem.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ENNReal

abbrev Dimension (n : ℕ) := 2 ^ localPhysicalQubits n
abbrev Density (n : ℕ) := LocalPhysicalDensity n
abbrev Outcome (n : ℕ) := LocalResetLeaf n × FineLabel.Outcome

/-- A total consumer of decoded bytes. Parse failure and a mismatching header
give an empty word. The complete specification proves neither fallback occurs
on the actual G107 output. No expected word is used in this definition. -/
def decodedRecords (n : ℕ) (input : NativeWord.Bits) : List NativeWord.Opcode :=
  match NativeWord.decode input with
  | some (m, ops) => if m = n then ops else []
  | none => []

/-- Reverse whole records, preserving all fields within each record. -/
def chronologicalRecords (n : ℕ) (input : NativeWord.Bits) : List NativeWord.Opcode :=
  (decodedRecords n input).reverse

/-- This syntax depends only on public emitted bytes, never on B. -/
def steps (n : ℕ) (input : NativeWord.Bits) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  (chronologicalRecords n input).map (NativeWord.denoteOpcode n)

def forwardCalls {H : Type*} : List (AdjointStep H) → ℕ
  | [] => 0
  | .forward :: rest => forwardCalls rest + 1
  | _ :: rest => forwardCalls rest

def backwardCalls {H : Type*} : List (AdjointStep H) → ℕ
  | [] => 0
  | .backward :: rest => backwardCalls rest + 1
  | _ :: rest => backwardCalls rest

/-- Chronological pure execution. Both query directions use instructionMatrix,
whose forward/backward clauses are O and O conjugate transpose. -/
def chronologicalRun {H : Type*} [Fintype H] [DecidableEq H]
    (O : Matrix H H ℂ) (word : List (AdjointStep H)) (ψ : Qatlib.Foundations.PureStateMath.QState H) : Qatlib.Foundations.PureStateMath.QState H :=
  word.foldl (fun state token => ApplyGate (instructionMatrix O token) state) ψ

/-- One direction-tagged CP action. The known-gate matrix in a token is public;
the only B-dependent cases of instructionMatrix are the two charged queries. -/
def stepMap (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (token : AdjointStep (LocalPhysicalRegister n)) :
    Operator (Dimension n) →ₗ[ℂ] Operator (Dimension n) :=
  conjBranch (relabelGate (localPhysicalFinCode n)
    (instructionMatrix (localPhysicalInput n B) token))

/-- Actual chronological composition of the per-token CP actions. -/
def cpFold (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) :
    List (AdjointStep (LocalPhysicalRegister n)) →
      (Operator (Dimension n) →ₗ[ℂ] Operator (Dimension n))
  | [] => LinearMap.id
  | token :: rest => (cpFold n B rest).comp (stepMap n B token)

def emittedBytes (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) : NativeWord.Bits :=
  NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds

def emittedSteps (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  steps n (emittedBytes A Ω T E Z n p q i₀ rounds)

def run (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (rounds : ℕ) : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n) :=
  chronologicalRun (localPhysicalInput n B)
    (emittedSteps A Ω T E Z n p q i₀ rounds)
    (Qatlib.Foundations.PureStateMath.Ket (localPhysicalCode n (none, i₀)))

def sourceMask (n : ℕ) (i₀ : Reg n) : Operator (Dimension n) :=
  relabelGate (localPhysicalFinCode n)
    (reflectionProgramMatrix (localPhysicalInitializationFlips n i₀))

/-- The concrete branch map, before any normalization. Reset is the actual
wire-reset leaf, followed by the actual source flips, decoded token fold and
the actual two-label observed instrument. -/
def initializedBranch (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (rounds : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome) :
    Operator (Dimension n) →ₗ[ℂ] Operator (Dimension n) :=
  ((FineLabel.instrument n).branch z).comp
    ((cpFold n B (emittedSteps A Ω T E Z n p q i₀ rounds)).comp
      ((conjBranch (sourceMask n i₀)).comp
        ((wireResetInstrument (localPhysicalQubits n)).branch κ)))

def windowBits (A Ω T E Z : BinaryRationalInput) : ℕ :=
  (computedRawSchedule A Ω T E Z).value.windowBits

/-- The four fine outcomes remain in the raw readout. Fair bits are fresh and
their actual s+1 cost is retained. J is fixed before the incoming density. -/
def rawLaw (n s : ℕ) (J : ℕ → Instrument (Outcome n) (Dimension n) (Dimension n))
    (ρ : Density n) : CostedLaw (LocalResetLeaf n × Reg (s+1) × FineLabel.Outcome) :=
  PMF.bind (fairBitsCosted (s+1)) fun z =>
    (instrumentPMF (J (rationalWindowRound s z.1).val) ρ.property).map
      (fun out => ((out.1, z.1, out.2), z.2))

structure Receipt (n s : ℕ) where
  output : Option (Qatlib.Foundations.PureStateMath.QState (Reg n))
  physical : Density n
  core : RationalResourceLedger
  resetLeaf : LocalResetLeaf n
  sample : Reg (s+1)
  rounds : ℕ
  labels : FineLabel.Outcome
  forwardQueries : ℕ
  backwardQueries : ℕ
  initializationGates : ℕ
  initializationMeasurements : ℕ
  labelMeasurements : ℕ

def receipt (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (s : ℕ) (J : ℕ → Instrument (Outcome n) (Dimension n) (Dimension n))
    (ρ : Density n)
    (z : (LocalResetLeaf n × Reg (s+1) × FineLabel.Outcome) × ℕ) : Receipt n s :=
  let r := (rationalWindowRound s z.1.2.1).val
  let word := emittedSteps A Ω T E Z n p q i₀ r
  let leaf := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) z.1.1
  { output := if FineLabel.accept z.1.2.2 then
      ConditionalState (localPhysicalReadData n (run A Ω T E Z n p q i₀ B r)) else none
    physical := clockConditional (J r) ρ (z.1.1, z.1.2.2)
    core := ![z.2, 0, forwardCalls word + backwardCalls word, adjointGateCount word]
    resetLeaf := z.1.1
    sample := z.1.2.1
    rounds := r
    labels := z.1.2.2
    forwardQueries := forwardCalls word
    backwardQueries := backwardCalls word
    initializationGates := leaf.gates + (localPhysicalInitializationFlips n i₀).length
    initializationMeasurements := leaf.measurements
    labelMeasurements := 2 }

def trial (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (s : ℕ) (J : ℕ → Instrument (Outcome n) (Dimension n) (Dimension n))
    (ρ : Density n) : PMF (Receipt n s) :=
  (rawLaw n s J ρ).map (receipt A Ω T E Z n p q i₀ B s J ρ)

def quantumOverhead {n s : ℕ} (z : Receipt n s) : ℕ :=
  z.core 3 + z.initializationGates + z.initializationMeasurements + z.labelMeasurements

def targetDensity (A Ω T : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) :=
  staticLchsOutputDensity
    (NormedSpace.exp ((T.value : ℝ) • (-(A.value : ℂ) •
      (1 : Matrix (Reg n) (Reg n) ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) A.value Ω.value)) *ᵥ
      (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))

/-- Complete endpoint. G107's complete producer is reused without
copying its checkpoint conjunction. All following actions consume its exact
output via decode. No paid decoder/reversal or controller runtime is claimed.

J precedes ρ, every sampled bit string and every observed outcome; its branch
equality is imposed on all operators. The same J supplies the raw Born law,
the actual conditional physical density and every receipt below. -/
def NativeInitializedSpecification : Prop :=
  NativeWord.NativeWordSpecification ∧
  ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ),
    B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    regPauliString n p * regPauliString n q =
      -(regPauliString n q * regPauliString n p) →
    let s := windowBits A Ω T E Z
    let M := 2 ^ s
    let oldY := rationalLocalGeneratedRun n p q B A.value Ω.value T.value E.value i₀
    let nativeY := run A Ω T E Z n p q i₀ B
    s = rationalAmplificationBits
      (rationalTightFamilyRadius A.value Ω.value T.value E.value) ∧
    (∀ r : ℕ,
      let bytes := emittedBytes A Ω T E Z n p q i₀ r
      let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
      let word := emittedSteps A Ω T E Z n p q i₀ r
      NativeWord.decode bytes = some (n, ops) ∧
      chronologicalRecords n bytes = ops.reverse ∧
      word = (NativeWord.denote n ops).reverse ∧
      WellFormedAdjointCircuit word ∧
      forwardCalls word = r+1 ∧ backwardCalls word = r ∧
      adjointQueryCount word = forwardCalls word + backwardCalls word ∧
      adjointGateCount word = adjointGateCount
        (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r) ∧
      nativeY r = oldY r ∧
      (∀ X : Operator (Dimension n),
        cpFold n B word X = conjBranch
          (relabelGate (localPhysicalFinCode n)
            (evaluate (localPhysicalInput n B)
              (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r))) X)) ∧
    ∃ (J : ℕ → Instrument (Outcome n) (Dimension n) (Dimension n))
      (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (oldY r)),
      (∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome),
        (J r).branch (κ,z) = initializedBranch A Ω T E Z n p q i₀ B r κ z) ∧
      (∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome)
          (X : Operator (Dimension n)),
        (J r).branch (κ,z) X =
          Matrix.trace ((wireResetInstrument (localPhysicalQubits n)).branch κ X) •
            (FineLabel.instrument n).branch z
              (outerProduct (relabelState (localPhysicalFinCode n) (nativeY r)))) ∧
      ∀ ρ : Density n,
        let raw := rawLaw n s J ρ
        let law := trial A Ω T E Z n p q i₀ B s J ρ
        raw.map (fun z => ((z.1.2.1, FineLabel.accept z.1.2.2), z.2)) =
          rationalBornTrialLaw s oldY hy (localPhysicalSuccessSet n) ∧
        law.map (fun z => (z.output, z.core)) =
          rationalLocalGeneratedTrial n p q B A.value Ω.value T.value E.value i₀ s hy ∧
        Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun z => z.output = none) ≤ ENNReal.ofReal (7/8 : ℝ) ∧
        (∀ (κ : LocalResetLeaf n) (bits : Reg (s+1))
            (z : FineLabel.Outcome) (k : ℕ),
          raw ((κ,bits,z),k) = fairBitsCosted (s+1) (bits,k) *
            ENNReal.ofReal (instrumentProb (J (rationalWindowRound s bits).val)
              ρ.val (κ,z))) ∧
        (∀ z ∈ law.support,
          let leaf := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) z.resetLeaf
          z.rounds = (rationalWindowRound s z.sample).val ∧
          z.forwardQueries = z.rounds+1 ∧ z.backwardQueries = z.rounds ∧
          z.core 0 = s+1 ∧ z.core 1 = 0 ∧
          z.core 2 = z.forwardQueries+z.backwardQueries ∧ z.core 2 ≤ 2*M-1 ∧
          z.core 3 ≤ M*(38*n+83) ∧
          z.initializationGates = leaf.gates + (localPhysicalInitializationFlips n i₀).length ∧
          z.initializationMeasurements = leaf.measurements ∧
          z.initializationGates ≤ localPhysicalQubits n+(2+n) ∧
          z.initializationMeasurements = localPhysicalQubits n ∧
          z.labelMeasurements = 2 ∧
          (∃ i : FineLabel.Leaf n,
            FineLabel.outcome n i = z.labels ∧
            let l := observedLeaf 1 (FineLabel.program n) i
            l.accepted = FineLabel.accept z.labels ∧
            l.queries = 0 ∧ l.gates = 0 ∧ l.measurements = z.labelMeasurements) ∧
          quantumOverhead z ≤ M*(38*n+83)+2*localPhysicalQubits n+(2+n)+2 ∧
          (∀ φ, z.output = some φ → Qatlib.Foundations.PureStateMath.Normalized φ ∧
            z.physical.val = outerProduct (relabelState (localPhysicalFinCode n)
              (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
            Matrix.traceNorm (outerProduct φ-targetDensity A Ω T n p q i₀ B) ≤
              (E.value : ℝ)))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized

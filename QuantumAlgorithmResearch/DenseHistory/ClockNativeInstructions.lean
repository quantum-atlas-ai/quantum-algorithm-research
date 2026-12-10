import QuantumAlgorithmResearch.DenseHistory.TaylorBooleanInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.RiskEstimation.PolyRotation
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Computable native tags for the actual clock threshold-comparison word.
The existing corrected subset macro is used only at the fixed angle 2*pi.
Its six-step central table is I, CNOT, R(-pi), CNOT, R(pi), I. These
matrices are exactly realRotation(1,0), realRotation(0,1), and
realRotation(0,-1), with the sign convention of TaylorFiniteInstructions.
The final dummy gate is realRotation(-1,0), exactly -I on BOTH dummy values.
It is retained even at b=0; dropping it would change the signed corner and
the relative phase of a subsequent controlled use.

No real angle, semantic matrix, Euler extraction, or output-success law is
read by any producer. Identity rotation tags are kept so the interpreted
list equals the existing complete list and all old charges are retained.
The arithmetic graph, literal inverse, comparison scratch, dummy, output
bits, and arbitrary appended spectator wires all have the existing layout.
The matrix equality is on the full register, including dirty inputs; only
the existing block-corner theorem selects the actual zero auxiliary frame.

No approximation error is added here. The pre-existing threshold clipping
error 2/2^b, polynomial/quadrature errors, and signal composition obligations
remain separate. This fixed comparator does not solve general PREPARE
rotation compilation, fixed-alphabet synthesis, or machine bit-time cost.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.ClockNativeInstructions

open Matrix
open TaylorFiniteInstructions TaylorInstructionEmbedding
open QuantumAlgorithmResearch.RitzQuantumAccess
open FilteredEvolution.Clock
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem pure_rotation (θ : ℝ) :
    knownQubitUnitary ⟨0,0,θ,0⟩ = qubitEulerRotation θ := by
  simp [knownQubitUnitary,qubitEulerPhase_zero]

private theorem rotation_zero :
    qubitEulerRotation 0 = TaylorTreeRotation.realRotation (1,0) := by
  ext i j
  cases i <;> cases j <;> simp [qubitEulerRotation,TaylorTreeRotation.realRotation]

private theorem rotation_pi :
    qubitEulerRotation Real.pi = TaylorTreeRotation.realRotation (0,-1) := by
  ext i j
  cases i <;> cases j <;> norm_num [qubitEulerRotation,TaylorTreeRotation.realRotation]

private theorem rotation_neg_pi :
    qubitEulerRotation (-Real.pi) = TaylorTreeRotation.realRotation (0,1) := by
  have hh : (-Real.pi)/2 = -(Real.pi/2) := by ring
  ext i j
  cases i <;> cases j <;>
    norm_num [qubitEulerRotation,TaylorTreeRotation.realRotation,hh]

private theorem rotation_two_pi :
    qubitEulerRotation (2*Real.pi) = TaylorTreeRotation.realRotation (-1,0) := by
  have hh : (2*Real.pi)/2=Real.pi := by ring
  ext i j
  cases i <;> cases j <;>
    norm_num [qubitEulerRotation,TaylorTreeRotation.realRotation,hh]

/-- The four factors of the ACTUAL fixed-2pi six-gate table. -/
private theorem pair_factors :
    knownQubitUnitary (knownControlC ⟨0,0,2*Real.pi,0⟩)=
        TaylorTreeRotation.realRotation (1,0) ∧
    knownQubitUnitary (knownControlB ⟨0,0,2*Real.pi,0⟩)=
        TaylorTreeRotation.realRotation (0,1) ∧
    knownQubitUnitary (knownControlA ⟨0,0,2*Real.pi,0⟩)=
        TaylorTreeRotation.realRotation (0,-1) ∧
    knownQubitUnitary (knownControlE ⟨0,0,2*Real.pi,0⟩)=
        TaylorTreeRotation.realRotation (1,0) := by
  have hc : knownControlC ⟨0,0,2*Real.pi,0⟩=⟨0,0,0,0⟩ := by
    simp [knownControlC]
  have hb : knownControlB ⟨0,0,2*Real.pi,0⟩=⟨0,0,-Real.pi,0⟩ := by
    have hh : -(2*Real.pi)/2 = -Real.pi := by ring
    simp [knownControlB,hh]
  have ha : knownControlA ⟨0,0,2*Real.pi,0⟩=⟨0,0,Real.pi,0⟩ := by
    have hh : (2*Real.pi)/2 = Real.pi := by ring
    simp [knownControlA,hh]
  have he : knownControlE ⟨0,0,2*Real.pi,0⟩=⟨0,0,0,0⟩ := by
    simp [knownControlE]
  simp only [hc,hb,ha,he,pure_rotation]
  exact ⟨rotation_zero,rotation_neg_pi,rotation_pi,rotation_zero⟩

/-- All constants are literal finite rational pairs; identities remain charged. -/
def pairInstructions {N : ℕ} (c t : Fin N) : List (Instruction N) :=
  [.rotate t (1,0), .cnot c t, .rotate t (0,1), .cnot c t,
    .rotate t (0,-1), .rotate c (1,0)]

theorem interpret_pairInstructions {N : ℕ} (c t : Fin N) :
    (pairInstructions c t).map interpret = multiKnownPairSteps c t ⟨0,0,2*Real.pi,0⟩ := by
  obtain ⟨hc,hb,ha,he⟩ := pair_factors
  simp only [pairInstructions,List.map_cons,List.map_nil,interpret,multiKnownPairSteps,
    hc,hb,ha,he]

def subsetInstructions {N : ℕ} (S ws : List (Fin N)) (t : Fin N) :
    List (Instruction N) :=
  match S with
  | [] => [.rotate t (-1,0)]
  | _::_ => andLadderInstructions S ws ++
      pairInstructions (TaylorFiniteInstructions.flagWire S t ws) t ++
      wordAdjoint (andLadderInstructions S ws)

theorem interpret_subsetInstructions {N : ℕ} (S ws : List (Fin N)) (t : Fin N) :
    (subsetInstructions S ws t).map interpret = subsetRotationStepsCorrected S t ws (2*Real.pi) := by
  cases S with
  | nil => simp only [subsetInstructions,subsetRotationStepsCorrected,List.map_cons,
      List.map_nil,interpret,rotation_two_pi]
  | cons a S => simp only [subsetInstructions,subsetRotationStepsCorrected,List.map_append,
      interpret_andLadderInstructions,interpret_pairInstructions,interpret_wordAdjoint,
      TaylorFiniteInstructions.flagWire_eq]

def comparisonMask (b : ℕ) (i : Fin b) : List (Instruction (Q1ComparisonWires b)) :=
  flipInstructions (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i])

theorem interpret_comparisonMask (b : ℕ) (i : Fin b) :
    (comparisonMask b i).map interpret = q1ComparisonMask b i := by
  simpa only [comparisonMask,q1ComparisonMask,knownFlipSteps] using
    interpret_flipInstructions (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i])

def comparisonCompute (b : ℕ) : List (Instruction (Q1ComparisonWires b)) :=
  (List.finRange b).flatMap fun i =>
    [.cnot (q1ComparisonMWire b i) (q1ComparisonDiffWire b i),
      .cnot (q1ComparisonUWire b i) (q1ComparisonDiffWire b i)]

theorem interpret_comparisonCompute (b : ℕ) :
    (comparisonCompute b).map interpret = q1ComparisonComputeSteps b := by
  simp only [comparisonCompute,q1ComparisonComputeSteps,List.map_flatMap,
    List.map_cons,List.map_nil,interpret]

def comparisonTerm (b : ℕ) (i : Fin b) : List (Instruction (Q1ComparisonWires b)) :=
  comparisonMask b i ++
    subsetInstructions (q1ComparisonControls b i) (q1ComparisonWorks b) (q1ComparisonDummyWire b) ++
    wordAdjoint (comparisonMask b i)

theorem interpret_comparisonTerm (b : ℕ) (i : Fin b) :
    (comparisonTerm b i).map interpret = q1ComparisonTermSteps b i := by
  simp only [comparisonTerm,q1ComparisonTermSteps,List.map_append,interpret_comparisonMask,
    interpret_subsetInstructions,interpret_wordAdjoint]

def comparisonPhase (b : ℕ) : List (Instruction (Q1ComparisonWires b)) :=
  comparisonCompute b ++ (List.finRange b).flatMap (comparisonTerm b) ++
    [.rotate (q1ComparisonDummyWire b) (-1,0)] ++ wordAdjoint (comparisonCompute b)

theorem interpret_comparisonPhase (b : ℕ) :
    (comparisonPhase b).map interpret = q1ComparisonPhaseSteps b := by
  simp only [comparisonPhase,q1ComparisonPhaseSteps,List.map_append,List.map_flatMap,
    interpret_comparisonCompute,interpret_comparisonTerm,interpret_wordAdjoint,
    List.map_cons,List.map_nil,interpret,rotation_two_pi]

def comparisonHadamards (b : ℕ) : List (Instruction (Q1ComparisonWires b)) :=
  (List.finRange b).map (fun i => .h (q1ComparisonUWire b i))

theorem interpret_comparisonHadamards (b : ℕ) :
    (comparisonHadamards b).map interpret = q1ComparisonHadamardSteps b := by
  simp only [comparisonHadamards,q1ComparisonHadamardSteps,List.map_map,
    Function.comp_def,interpret]

def comparisonMean (b : ℕ) : List (Instruction (Q1ComparisonWires b)) :=
  comparisonHadamards b ++ comparisonPhase b ++ wordAdjoint (comparisonHadamards b)

theorem interpret_comparisonMean (b : ℕ) :
    (comparisonMean b).map interpret = q1ComparisonMeanSteps b := by
  simp only [comparisonMean,q1ComparisonMeanSteps,List.map_append,
    interpret_comparisonHadamards,interpret_comparisonPhase,interpret_wordAdjoint]

/-- b=0 retains the physical minus identity on the one real dummy wire. -/
theorem comparisonMean_zero : comparisonMean 0=[.rotate (q1ComparisonDummyWire 0) (-1,0)] := rfl

theorem comparisonMean_resources (b : ℕ) :
    reflectionLegal ((comparisonMean b).map interpret) ∧
      (comparisonMean b).length=16*b^2+28*b+1 ∧
      QueryCount (reflectionCompile ((comparisonMean b).map interpret))=0 ∧
      GateCount (reflectionCompile ((comparisonMean b).map interpret))=16*b^2+28*b+1 := by
  have hr := q1_comparison_mean_resources b
  have hl : (comparisonMean b).length=16*b^2+28*b+1 := by
    have he := congrArg List.length (interpret_comparisonMean b)
    simp only [List.length_map] at he
    exact he.trans hr.2.1
  refine ⟨?_,hl,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_comparisonMean]
    exact hr.1
  · rw [gateCount_reflectionCompile,List.length_map,hl]

/-- The same paid Boolean-DAG arithmetic, at its actual injection. -/
def arithmetic {M b : ℕ} (p : BooleanDAGWord M b) :
    List (Instruction (q1ComputedMeanWires p)) :=
  renameWord (q1ComputedMeanArithInject p) (TaylorBooleanInstructions.produce p.graph p.output)

theorem interpret_arithmetic {M b : ℕ} (p : BooleanDAGWord M b) :
    (arithmetic p).map interpret=q1ComputedMeanArithSteps p := by
  rw [arithmetic,interpret_renameWord,TaylorBooleanInstructions.interpret_produce]
  rfl

/-- The complete generic finite-input producer, including both arithmetic passes. -/
def meanInstructions {M b : ℕ} (p : BooleanDAGWord M b) :
    List (Instruction (q1ComputedMeanWires p)) :=
  arithmetic p ++ renameWord (q1ComputedMeanCompareInject p) (comparisonMean b) ++
    wordAdjoint (arithmetic p)

theorem interpret_meanInstructions {M b : ℕ} (p : BooleanDAGWord M b) :
    (meanInstructions p).map interpret=q1ComputedMeanSteps p := by
  simp only [meanInstructions,q1ComputedMeanSteps,q1ComputedMeanCompareSteps,
    List.map_append,interpret_arithmetic,interpret_renameWord,interpret_comparisonMean,
    interpret_wordAdjoint]

theorem meanInstructions_legal {M b : ℕ} (p : BooleanDAGWord M b) :
    reflectionLegal ((meanInstructions p).map interpret) := by
  rw [interpret_meanInstructions]
  exact (q1_computed_mean_resources M b p).1

theorem meanInstructions_length_eq {M b : ℕ} (p : BooleanDAGWord M b) :
    (meanInstructions p).length=(q1ComputedMeanSteps p).length := by
  simpa only [List.length_map] using congrArg List.length (interpret_meanInstructions p)

/-- This exact equality covers the entire dirty computational space. -/
theorem meanInstructions_matrix {M b : ℕ} (p : BooleanDAGWord M b) :
    reflectionProgramMatrix ((meanInstructions p).map interpret)=
      reflectionProgramMatrix (q1ComputedMeanSteps p) := by
  rw [interpret_meanInstructions]

/-- The native word is really placed before s physical spectator wires. -/
def physicalInstructions {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    List (Instruction (q1ComputedMeanWires p+s)) :=
  TaylorPrefixLift.prefixWord s (meanInstructions p)

theorem interpret_physicalInstructions {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    (physicalInstructions p s).map interpret=q1ComputedMeanPhysicalSteps p s := by
  rw [physicalInstructions,TaylorPrefixLift.interpret_prefixWord,interpret_meanInstructions,
    TaylorPrefixLift.prefixEmbedding_eq_known]
  rfl

theorem physicalInstructions_legal {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    reflectionLegal ((physicalInstructions p s).map interpret) := by
  rw [interpret_physicalInstructions]
  exact q1_computed_mean_physical_legal p s

theorem physicalInstructions_length_eq {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    (physicalInstructions p s).length=(q1ComputedMeanSteps p).length := by
  rw [physicalInstructions,TaylorPrefixLift.prefixWord_length,meanInstructions_length_eq]

theorem physical_resources {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    reflectionLegal ((physicalInstructions p s).map interpret) ∧
      (physicalInstructions p s).length=2*(booleanDAGSteps p.graph p.output).length+16*b^2+28*b+1 ∧
      (physicalInstructions p s).length≤60*p.nodes+16*b^2+30*b+1 ∧
      QueryCount (reflectionCompile ((physicalInstructions p s).map interpret))=0 ∧
      GateCount (reflectionCompile ((physicalInstructions p s).map interpret))=
        (physicalInstructions p s).length := by
  have hr := q1_computed_mean_resources M b p
  refine ⟨physicalInstructions_legal p s,?_,?_,queryCount_reflectionCompile _,?_⟩
  · rw [physicalInstructions_length_eq]
    exact hr.2.1
  · rw [physicalInstructions_length_eq]
    exact hr.2.2.1
  · rw [gateCount_reflectionCompile,List.length_map]

/-- Actual full-space prefix/spectator matrix, before any clean-frame selection. -/
theorem physical_tensor_matrix {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    relabelGate (regAppendEquiv (q1ComputedMeanWires p) s)
      (reflectionProgramMatrix ((physicalInstructions p s).map interpret))=
      TensorGate (reflectionProgramMatrix (q1ComputedMeanSteps p))
        (1 : Matrix (Reg s) (Reg s) ℂ) := by
  rw [interpret_physicalInstructions]
  exact q1_prefix_local_program_matrix _ _ _ (q1_computed_mean_resources M b p).1

/-- This is a display of the actual native program in the existing physical fiber reader. -/
noncomputable def physicalMatrix {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    Matrix (Reg (q1ComputedMeanAuxWires p) × (Reg M × Reg s))
      (Reg (q1ComputedMeanAuxWires p) × (Reg M × Reg s)) ℂ :=
  relabelGate (q1ComputedMeanPhysicalToFiber p s)
    (reflectionProgramMatrix ((physicalInstructions p s).map interpret))

theorem physicalMatrix_eq {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    physicalMatrix p s=q1ComputedMeanPhysicalMatrix p s := by
  unfold physicalMatrix q1ComputedMeanPhysicalMatrix
  rw [interpret_physicalInstructions]

/-- Arbitrary joint auxiliary/input/spectator states, including entangled states,
run the exact same physical matrix. The fiber reader is a proof coordinate map. -/
theorem physical_fiber_run {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanAuxWires p) × (Reg M × Reg s))) :
    Run 1 (relabelCircuit (q1ComputedMeanPhysicalToFiber p s)
      (reflectionCompile ((physicalInstructions p s).map interpret))) ψ =
      ApplyGate (q1ComputedMeanSpectatorMatrix p (Reg s)) ψ := by
  rw [interpret_physicalInstructions]
  exact q1_computed_mean_physical_fiber_run p s ψ

theorem physical_blockEncoding {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    BlockEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg M =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ)))
        (1 : Matrix (Reg s) (Reg s) ℂ))
      (physicalMatrix p s) (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) 1 0 := by
  rw [physicalMatrix_eq]
  exact q1_computed_mean_physical_blockEncoding p s

/-- Literal inverse of the very same complete paid physical word. -/
theorem physical_inverse {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    reflectionLegal ((wordAdjoint (physicalInstructions p s)).map interpret) ∧
      (wordAdjoint (physicalInstructions p s)).length=(physicalInstructions p s).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (physicalInstructions p s)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (physicalInstructions p s)).map interpret))=
        (physicalInstructions p s).length ∧
      reflectionProgramMatrix ((wordAdjoint (physicalInstructions p s)).map interpret)=
        (reflectionProgramMatrix ((physicalInstructions p s).map interpret))ᴴ := by
  have hl := physicalInstructions_legal p s
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ hl
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length]
  · rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ hl]

/-- The real Horner/division/clip/reversal graph, directly consumed by native tags. -/
def clockInstructions (q m d b : ℕ) (primitive : Bool) (s : ℕ) :
    List (Instruction (q1ComputedMeanWires (clockWeightProgram q m d b primitive)+s)) :=
  physicalInstructions (clockWeightProgram q m d b primitive) s

theorem clock_interpret (q m d b : ℕ) (primitive : Bool) (s : ℕ) :
    (clockInstructions q m d b primitive s).map interpret=
      q1ComputedMeanPhysicalSteps (clockWeightProgram q m d b primitive) s :=
  interpret_physicalInstructions _ s

theorem clock_resources (q m d b : ℕ) (primitive : Bool) (s : ℕ) :
    reflectionLegal ((clockInstructions q m d b primitive s).map interpret) ∧
      (clockInstructions q m d b primitive s).length ≤
        60*clockWeightNodeBound q m d b primitive+16*b^2+30*b+1 ∧
      QueryCount (reflectionCompile ((clockInstructions q m d b primitive s).map interpret))=0 ∧
      GateCount (reflectionCompile ((clockInstructions q m d b primitive s).map interpret))=
        (clockInstructions q m d b primitive s).length ∧
      q1ComputedMeanWires (clockWeightProgram q m d b primitive)+s ≤
        q+clockWeightNodeBound q m d b primitive+4*b+1+s := by
  have hr := physical_resources (clockWeightProgram q m d b primitive) s
  have hn := clock_weight_nodes q m d b primitive
  refine ⟨hr.1,?_,hr.2.2.2.1,hr.2.2.2.2,?_⟩
  · have hg := hr.2.2.1
    change (physicalInstructions (clockWeightProgram q m d b primitive) s).length ≤ _
    omega
  · dsimp only [q1ComputedMeanWires]
    omega

/-- Exact clock coefficient block implemented by the actual computable word.
Only the existing rational polynomial bound needs Odd d; no circuit law is supplied. -/
theorem clock_blockEncoding (q m d b : ℕ) (hd : Odd d) (primitive : Bool) (s : ℕ) :
    let p := clockWeightProgram q m d b primitive
    BlockEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg q =>
        (thresholdWeight b (rationalClockWeight q m d primitive x) : ℂ)))
        (1 : Matrix (Reg s) (Reg s) ℂ))
      (relabelGate (q1ComputedMeanPhysicalToFiber p s)
        (reflectionProgramMatrix ((clockInstructions q m d b primitive s).map interpret)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) 1 0 := by
  dsimp only
  rw [clock_interpret]
  exact clock_weight_physical_blockEncoding q m d b hd primitive s

end QuantumAlgorithmResearch.DenseHistory.ClockNativeInstructions

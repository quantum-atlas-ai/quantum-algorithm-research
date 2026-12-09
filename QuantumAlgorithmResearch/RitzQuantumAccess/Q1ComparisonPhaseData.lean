import Qatlib.Concepts.RiskEstimation.PolyRotation.PolyControlledRotationCorrected
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.RiskEstimation.PolyRotation

/-!
# Uniform variable-threshold comparison phase data

The physical program depends only on the bit width, never on the value of the
threshold register. The intended action computes XOR differences, phases the
first differing bit, and uncomputes every work bit. The resource certificate is
separate from the full comparison/clean-work proof in `Q1ComparisonSemantics`.
The register convention is the existing MSB-first `bitVecEquiv` convention.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open scoped BigOperators

/-- Threshold, sample, XOR, shared AND work, and one dummy target. -/
abbrev Q1ComparisonWires (b : ℕ) := 4*b+1

def q1ComparisonMWire (b : ℕ) (i : Fin b) : Fin (Q1ComparisonWires b) :=
  ⟨i.val, by have := i.isLt; dsimp [Q1ComparisonWires]; omega⟩

def q1ComparisonUWire (b : ℕ) (i : Fin b) : Fin (Q1ComparisonWires b) :=
  ⟨b+i.val, by have := i.isLt; dsimp [Q1ComparisonWires]; omega⟩

def q1ComparisonDiffWire (b : ℕ) (i : Fin b) : Fin (Q1ComparisonWires b) :=
  ⟨2*b+i.val, by have := i.isLt; dsimp [Q1ComparisonWires]; omega⟩

def q1ComparisonWorkWire (b : ℕ) (i : Fin b) : Fin (Q1ComparisonWires b) :=
  ⟨3*b+i.val, by have := i.isLt; dsimp [Q1ComparisonWires]; omega⟩

def q1ComparisonDummyWire (b : ℕ) : Fin (Q1ComparisonWires b) :=
  ⟨4*b, by dsimp [Q1ComparisonWires]; omega⟩

/-- More significant XOR wires, in the actual MSB-first order. -/
def q1ComparisonPrefix (b : ℕ) (i : Fin b) : List (Fin (Q1ComparisonWires b)) :=
  (List.finRange i.val).map fun j =>
    q1ComparisonDiffWire b ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩

def q1ComparisonControls (b : ℕ) (i : Fin b) : List (Fin (Q1ComparisonWires b)) :=
  q1ComparisonPrefix b i ++ [q1ComparisonMWire b i, q1ComparisonUWire b i]

def q1ComparisonWorks (b : ℕ) : List (Fin (Q1ComparisonWires b)) :=
  (List.finRange b).map (q1ComparisonWorkWire b)

noncomputable def q1ComparisonMask (b : ℕ) (i : Fin b) :
    List (ReflectionGate (Q1ComparisonWires b)) :=
  (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i]).map fun w => .inl (w, PauliX)

/-- Two CNOTs per bit compute the actual XOR of the two input registers. -/
def q1ComparisonComputeSteps (b : ℕ) : List (ReflectionGate (Q1ComparisonWires b)) :=
  (List.finRange b).flatMap fun i =>
    [.inr (q1ComparisonMWire b i, q1ComparisonDiffWire b i),
     .inr (q1ComparisonUWire b i, q1ComparisonDiffWire b i)]

/-- The signed phase of one first-difference event, using the actual clean-AND macro. -/
noncomputable def q1ComparisonTermSteps (b : ℕ) (i : Fin b) :
    List (ReflectionGate (Q1ComparisonWires b)) :=
  q1ComparisonMask b i ++
    subsetRotationStepsCorrected (q1ComparisonControls b i) (q1ComparisonDummyWire b)
      (q1ComparisonWorks b) (2*Real.pi) ++
    reflectionAdjoint (q1ComparisonMask b i)

/-- One uniform physical program for all coherent threshold values. -/
noncomputable def q1ComparisonPhaseSteps (b : ℕ) : List (ReflectionGate (Q1ComparisonWires b)) :=
  q1ComparisonComputeSteps b ++
    (List.finRange b).flatMap (q1ComparisonTermSteps b) ++
    [.inl (q1ComparisonDummyWire b, qubitEulerRotation (2*Real.pi))] ++
    reflectionAdjoint (q1ComparisonComputeSteps b)

noncomputable def q1ComparisonHadamardSteps (b : ℕ) :
    List (ReflectionGate (Q1ComparisonWires b)) :=
  (List.finRange b).map fun i => .inl (q1ComparisonUWire b i, Hadamard)

/-- Real Hadamard gates before and after the same comparison phase program. -/
noncomputable def q1ComparisonMeanSteps (b : ℕ) : List (ReflectionGate (Q1ComparisonWires b)) :=
  q1ComparisonHadamardSteps b ++ q1ComparisonPhaseSteps b ++
    reflectionAdjoint (q1ComparisonHadamardSteps b)

/-- Explicit clean-work basis input; the dummy bit may be arbitrary. -/
def q1ComparisonInput (b : ℕ) (m u : Reg b) (q : Bool) : Reg (Q1ComparisonWires b) :=
  fun w => if h : w.val < b then m ⟨w.val, h⟩
    else if h : w.val < 2*b then u ⟨w.val-b, by omega⟩
    else if w.val = 4*b then q else false

/-- Linear clean-work embedding of arbitrary coherent threshold/sample/dummy states. -/
noncomputable def q1ComparisonEmbed (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState ((Reg b × Reg b) × Bool)) :
    Qatlib.Foundations.PureStateMath.QState (Reg (Q1ComparisonWires b)) :=
  ∑ p, ψ p • Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b p.1.1 p.1.2 p.2)

/-- The threshold register frame with the sample, dummy and all work initially zero. -/
noncomputable def q1ComparisonFrame (b : ℕ) : Matrix (Reg (Q1ComparisonWires b)) (Reg b) ℂ :=
  fun x m => if x = q1ComparisonInput b m (ZeroStr b) false then 1 else 0

/-- The exact dyadic signed amplitude of the threshold value in the existing encoding. -/
noncomputable def q1ComparisonValue (b : ℕ) (m : Reg b) : ℝ :=
  2 * ((bitVecEquiv b m).val : ℝ) / ((2^b : ℕ) : ℝ) - 1

end QuantumAlgorithmResearch.RitzQuantumAccess

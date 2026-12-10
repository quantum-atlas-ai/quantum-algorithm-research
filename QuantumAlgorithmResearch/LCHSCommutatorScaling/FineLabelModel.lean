import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedTrialModel
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
This file fixes a two-measurement physical
label instrument. It contains definitions and the complete endpoint,
not an implementation of that endpoint's proof. Its only inline proof terms
construct the already-defined observed instrument from a syntactically valid
measurement-only program.

Both label wires are measured even when the first outcome is one. All four
leaves, including zero-mass leaves, remain present. No assumption is made about
the input operator, the work register, numerical parameters, Pauli strings, or
the number of data qubits. In particular n=0 is included.

The failure branch is the sum of the three fine branches. It is not identified
with the old coherent complementary projection. Only its trace and its image
under each actual subsequent reset leaf are identified with that projection.
This endpoint does not select an amplification window, consume a generated
word, implement a classical parser, or close a randomized retry controller.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped BigOperators

abbrev Basis (n : ℕ) := Fin (2 ^ localPhysicalQubits n)
abbrev Outcome := Bool × Bool

/-- Physical label positions are the first two data positions. This definition
uses the existing register embeddings, including at n=0. -/
def labelWire (n : ℕ) (j : Fin 2) : Fin (localPhysicalQubits n) :=
  reflectionDataWire (2 + n) (Fin.castAdd n j)

/-- The actual one-wire computational-basis readout used by WireReset. -/
def readout (n : ℕ) (j : Fin 2) : Basis n → Fin 2 :=
  wireResetLabel (localPhysicalQubits n) (labelWire n j)

def accept (z : Outcome) : Bool := (!z.1) && (!z.2)

/-- Two real .measure constructors, with no early-exit branch. There are no
fixed gates, queries, macro gates, or an abstract two-label projection here. -/
def program (n : ℕ) : ObservedCircuit (Basis n) :=
  .measure 2 (readout n 0) fun b₀ =>
    .measure 2 (readout n 1) fun b₁ =>
      .halt (decide (b₀ = 0 ∧ b₁ = 0))

abbrev Leaf (n : ℕ) := Fin (observedLeafCount (program n))

/-- Lexicographic order of the actual nested .measure enumeration:
00, 01, 10, 11. Bijectivity and agreement with recorded outcomes are obligations
of InstructionSpecification below, not assumptions used to delete leaves. -/
def outcome (n : ℕ) (i : Leaf n) : Outcome :=
  (decide (i.val / 2 = 1), decide (i.val % 2 = 1))

/-- The physical instrument comes from the actual program. Coarsening merely
renames its four leaf positions by their two observed bits. -/
def instrument (n : ℕ) :
    Instrument Outcome (2 ^ localPhysicalQubits n) (2 ^ localPhysicalQubits n) :=
  (observedInstrument 1 (Submonoid.one_mem _) (program n)
    (by intro b₀ b₁; trivial)).coarsen (outcome n)

/-- Acceptance forgets which of the three nonzero label strings was observed.
It does not replace their sum by the coherent complementary projector. -/
def acceptedInstrument (n : ℕ) :
    Instrument Bool (2 ^ localPhysicalQubits n) (2 ^ localPhysicalQubits n) :=
  (instrument n).coarsen accept

def labelSet (n : ℕ) (z : Outcome) : Finset (Basis n) :=
  Finset.univ.filter fun x =>
    readout n 0 x = boolEquivFin2 z.1 ∧
    readout n 1 x = boolEquivFin2 z.2

def labelProjector (n : ℕ) (z : Outcome) : Operator (2 ^ localPhysicalQubits n) :=
  Projector (labelSet n z)

/-- Fixed instruction support, all four actual leaves and their full ledger.
The matrix identity and outcome history fix both coordinate order and labeling.
The zero outcome set is the old label-only set, with no work postselection. -/
def InstructionSpecification : Prop :=
  ∀ n : ℕ,
    observedWellFormed (program n) ∧
    observedLeafCount (program n) = 4 ∧
    Function.Bijective (outcome n) ∧
    labelSet n (false, false) = localPhysicalFinSuccess n ∧
    (∀ (j : Fin 2) (b : Fin 2),
      Projector (Finset.univ.filter fun x : Basis n => readout n j x = b) =
        tensorPauliWireGate (localPhysicalQubits n) (labelWire n j) (Projector {b})) ∧
    (∀ (O : Operator (2 ^ localPhysicalQubits n)) (i : Leaf n),
      let l := observedLeaf O (program n) i
      let z := outcome n i
      l.operator = labelProjector n z ∧
      l.accepted = accept z ∧
      l.queries = 0 ∧ l.gates = 0 ∧ l.measurements = 2 ∧
      l.outcomes = [(2, (boolEquivFin2 z.1).val),
                    (2, (boolEquivFin2 z.2).val)])

/-- Exact unnormalized branch maps on every operator. This automatically
covers positive and density inputs, all zero-mass cases, and later unitary or
channel compositions, without a positivity or probability premise. -/
def BranchSpecification : Prop :=
  ∀ (n : ℕ) (z : Outcome) (X : Operator (2 ^ localPhysicalQubits n)),
    (instrument n).branch z X = conjBranch (labelProjector n z) X

/-- The old coarse device has the same successful map and failure mass.
After each actual full wire-reset leaf, its failed map agrees with the fine
device. Reset outcome/correction-cost records can therefore be retained.
No equality of the pre-reset failed physical states is asserted. -/
def CoarseResetSpecification : Prop :=
  ∀ (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n)),
    (acceptedInstrument n).branch true X =
      (localPhysicalFlagInstrument n).branch true X ∧
    Matrix.trace ((acceptedInstrument n).branch false X) =
      Matrix.trace ((localPhysicalFlagInstrument n).branch false X) ∧
    (∀ κ : LocalResetLeaf n,
      (wireResetInstrument (localPhysicalQubits n)).branch κ
          ((acceptedInstrument n).branch false X) =
        (wireResetInstrument (localPhysicalQubits n)).branch κ
          ((localPhysicalFlagInstrument n).branch false X))

/-- Complete endpoint. The input is the actual measurement program,
not a postulated CP instrument or a supplied branch-correctness certificate. -/
def FineLabelSpecification : Prop :=
  InstructionSpecification ∧ BranchSpecification ∧ CoarseResetSpecification

end QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel

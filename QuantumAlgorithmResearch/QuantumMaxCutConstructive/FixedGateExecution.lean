import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownQubitEuler
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
import Mathlib.Tactic.DeriveFintype
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Execution of the R05 fixed gate alphabet

The syntax contains seven fixed one-qubit opcodes and a distinct-wire CNOT.
Wire indices are `Fin n`; no arbitrary matrix or angle can be inserted into a
word. The matrices are derived from the fixed angle `2*pi*sqrt(2)` and existing
Frozen local-gate semantics. In particular our standard half-angle `Ry` and
`Rz` use the negatives of Frozen's Euler rotation and Euler phase parameters.

Words execute head first through the existing `Circuit`/`Run`. An explicit
coordinatewise Bool-to-Fin-2 equivalence transports the execution to exactly
the basis used by the existing global graph Hamiltonian. Starting in the
all-zero ket gives a normalized vector and hence a PSD, trace-one density for
every word and every seed, with no physicality premise. Query count is zero
and elementary gate count is precisely the word length.

This is a concrete fixed-word execution layer. It does not construct the
finite-precision compiler, its numerical acceptance test, a sampling program,
or a polynomial bound on a seed-dependent word generator.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Qatlib Matrix
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution

/-- All one-qubit opcodes in the fixed R05 table; inverse rotations are paid
letters, while H, X, and Z are self-adjoint letters. -/
inductive OneQubitOpcode where
  | ry | ryInv | rz | rzInv | h | x | z
  deriving DecidableEq, Repr, Fintype

theorem oneQubitOpcode_card : Fintype.card OneQubitOpcode = 7 := by decide

/-- Finite local descriptions with in-range wires and a distinct CNOT control
and target. Legality is in the syntax, not an assumed matrix property. -/
abbrev LocalGate (n : ℕ) :=
  Sum (OneQubitOpcode × Fin n) {p : Fin n × Fin n // p.1 ≠ p.2}

instance (n : ℕ) : Fintype (LocalGate n) := inferInstance

/-- One fixed irrational angle, shared by the whole finite alphabet. -/
noncomputable def fixedAngle : ℝ := 2 * Real.pi * Real.sqrt 2

/-- Exact fixed matrices. `qubitEulerRotation (-theta)` is the standard
`Ry(theta)`; `qubitEulerPhase (-theta)` is the determinant-one `Rz(theta)`.
Frozen's other `Rz=diag(1,exp(i theta))` is not used here. -/
noncomputable def oneQubitMatrix : OneQubitOpcode → Matrix Bool Bool ℂ
  | .ry => qubitEulerRotation (-fixedAngle)
  | .ryInv => qubitEulerRotation fixedAngle
  | .rz => qubitEulerPhase (-fixedAngle)
  | .rzInv => qubitEulerPhase fixedAngle
  | .h => Hadamard
  | .x => PauliX
  | .z => PauliZ

/-- Standard half-angle entries of the chosen Ry, including the off-diagonal
signs. The inverse opcode uses the opposite angle. -/
theorem oneQubitMatrix_ry_entries :
    oneQubitMatrix .ry false false = (Real.cos (fixedAngle / 2) : ℂ) ∧
    oneQubitMatrix .ry false true = -(Real.sin (fixedAngle / 2) : ℂ) ∧
    oneQubitMatrix .ry true false = (Real.sin (fixedAngle / 2) : ℂ) ∧
    oneQubitMatrix .ry true true = (Real.cos (fixedAngle / 2) : ℂ) := by
  simp [oneQubitMatrix, qubitEulerRotation_apply, neg_div, Real.cos_neg, Real.sin_neg]

/-- Standard determinant-one half-angle entries of the chosen Rz. -/
theorem oneQubitMatrix_rz_entries :
    oneQubitMatrix .rz false false = Complex.exp (((-(fixedAngle / 2) : ℝ) : ℂ) * Complex.I) ∧
    oneQubitMatrix .rz false true = 0 ∧
    oneQubitMatrix .rz true false = 0 ∧
    oneQubitMatrix .rz true true = Complex.exp (((fixedAngle / 2 : ℝ) : ℂ) * Complex.I) := by
  simp [oneQubitMatrix, qubitEulerPhase_ff, qubitEulerPhase_ft,
    qubitEulerPhase_tf, qubitEulerPhase_tt, neg_div]

theorem oneQubitMatrix_unitary (g : OneQubitOpcode) :
    oneQubitMatrix g ∈ Matrix.unitaryGroup Bool ℂ := by
  cases g with
  | ry => exact qubitEulerRotation_unitary _
  | ryInv => exact qubitEulerRotation_unitary _
  | rz => exact qubitEulerPhase_unitary _
  | rzInv => exact qubitEulerPhase_unitary _
  | h => exact hadamard_unitary
  | x => exact pauliX_unitary
  | z => exact pauliZ_unitary

/-- The finite inverse-opcode table. -/
def opcodeAdjoint : OneQubitOpcode → OneQubitOpcode
  | .ry => .ryInv
  | .ryInv => .ry
  | .rz => .rzInv
  | .rzInv => .rz
  | .h => .h
  | .x => .x
  | .z => .z

theorem opcodeAdjoint_matrix (g : OneQubitOpcode) :
    oneQubitMatrix (opcodeAdjoint g) = (oneQubitMatrix g)ᴴ := by
  have hx : PauliXᴴ = PauliX :=
    permMatrix_conjTranspose (fun b : Bool => by cases b <;> rfl)
  cases g <;> simp [opcodeAdjoint, oneQubitMatrix, qubitEulerRotation_conjTranspose,
    qubitEulerPhase_conjTranspose, hadamard_conjTranspose, hx, pauliZ_conjTranspose]

/-- Convert fixed finite data to the existing local reflection-gate language.
The only matrix argument here is computed from one of the seven opcodes. -/
noncomputable def toReflectionGate {n : ℕ} : LocalGate n → ReflectionGate n
  | .inl (g, w) => .inl (w, oneQubitMatrix g)
  | .inr p => .inr p.val

theorem toReflectionGate_legal {n : ℕ} (g : LocalGate n) :
    reflectionGateLegal (toReflectionGate g) := by
  cases g with
  | inl p => exact oneQubitMatrix_unitary p.1
  | inr p => exact p.property

/-- Head-first compilation on Frozen's Boolean register. -/
noncomputable def boolCircuit {n : ℕ} (word : List (LocalGate n)) : Circuit (Reg n) :=
  reflectionCompile (word.map toReflectionGate)

theorem boolCircuit_unitary {n : ℕ} (word : List (LocalGate n)) :
    IsUnitaryCircuit (boolCircuit word) := by
  apply (local_reflection_gate_support_unitarity_counts n (word.map toReflectionGate) ?_).1
  intro g hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  exact toReflectionGate_legal a

theorem boolCircuit_counts {n : ℕ} (word : List (LocalGate n)) :
    QueryCount (boolCircuit word) = 0 ∧ GateCount (boolCircuit word) = word.length := by
  exact ⟨queryCount_reflectionCompile _, by
    simp only [boolCircuit, gateCount_reflectionCompile, List.length_map]⟩

/-- The explicit basis identification used by the existing physical graph
state and Hamiltonian APIs; it does not permute wire positions. -/
def registerEquiv (n : ℕ) : Reg n ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight (fun _ => boolEquivFin2)

@[simp] theorem registerEquiv_apply (n : ℕ) (x : Reg n) (i : Fin n) :
    registerEquiv n x i = boolEquivFin2 (x i) := rfl

@[simp] theorem registerEquiv_symm_apply (n : ℕ) (x : Fin n → Fin 2) (i : Fin n) :
    (registerEquiv n).symm x i = boolEquivFin2.symm (x i) := rfl

/-- Computational basis states are transported by the same explicit label map. -/
theorem registerEquiv_ket (n : ℕ) (x : Reg n) :
    relabelState (registerEquiv n) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (registerEquiv n x) := by
  ext y
  simp [relabelState, Qatlib.Foundations.PureStateMath.Ket, Equiv.symm_apply_eq]

/-- The actual same-wire gate on the graph Hamiltonian's basis. -/
noncomputable def localMatrix {n : ℕ} (g : LocalGate n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  relabelGate (registerEquiv n) (reflectionGateMatrix (toReflectionGate g))

/-- A fixed one-qubit instruction is exactly the existing physical one-qubit
embedding, not merely an arbitrary unitary matrix on the full register. -/
theorem localMatrix_oneQubit {n : ℕ} (g : OneQubitOpcode) (w : Fin n) :
    localMatrix (.inl (g, w)) =
      embedOneQubit w (relabelGate boolEquivFin2 (oneQubitMatrix g)) := by
  ext x y
  simp only [localMatrix, toReflectionGate, reflectionGateMatrix, relabelGate,
    Matrix.reindex_apply, Matrix.submatrix_apply, wireGate_apply,
    registerEquiv_symm_apply, embedOneQubit, Equiv.apply_eq_iff_eq]

/-- The CNOT really updates the target bit by XOR with the control bit, and
leaves every other wire fixed, on the graph Hamiltonian's basis. -/
theorem localMatrix_cnot_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Reg n) :
    ApplyGate (localMatrix (.inr ⟨(c, t), hct⟩)) (Qatlib.Foundations.PureStateMath.Ket (registerEquiv n x)) =
      Qatlib.Foundations.PureStateMath.Ket (registerEquiv n (Function.update x t (x t ^^ x c))) := by
  rw [← registerEquiv_ket]
  change ApplyGate (relabelGate (registerEquiv n) (cnotGate n c t))
    (relabelState (registerEquiv n) (Qatlib.Foundations.PureStateMath.Ket x)) = _
  rw [applyGate_relabelGate, applyGate_cnotGate_ket n c t hct, registerEquiv_ket]

/-- Reindex the existing program, retaining the actual one/two-qubit fixed
gate at each step and the execution order. -/
noncomputable def fixedCircuit {n : ℕ} (word : List (LocalGate n)) :
    Circuit (Fin n → Fin 2) :=
  relabelCircuit (registerEquiv n) (boolCircuit word)

theorem fixedCircuit_eq_map {n : ℕ} (word : List (LocalGate n)) :
    fixedCircuit word = word.map (fun g => Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (localMatrix g)) := by
  simp [fixedCircuit, boolCircuit, reflectionCompile, relabelCircuit,
    localMatrix, List.map_map, Function.comp_def]

theorem fixedCircuit_unitary {n : ℕ} (word : List (LocalGate n)) :
    IsUnitaryCircuit (fixedCircuit word) :=
  (relabelCircuit_legality_resources (registerEquiv n) (boolCircuit word)).1.mpr
    (boolCircuit_unitary word)

/-- Since each letter is one fixed one/two-qubit gate, the existing counted
program measures exactly elementary gates here. It has no oracle queries. -/
theorem fixedCircuit_counts {n : ℕ} (word : List (LocalGate n)) :
    QueryCount (fixedCircuit word) = 0 ∧
      GateCount (fixedCircuit word) = word.length ∧ Size (fixedCircuit word) = word.length := by
  have h := relabelCircuit_legality_resources (registerEquiv n) (boolCircuit word)
  refine ⟨h.2.1.trans (boolCircuit_counts word).1,
    h.2.2.1.trans (boolCircuit_counts word).2, ?_⟩
  rw [fixedCircuit_eq_map]
  simp [Size]

/-- Actual execution on the all-zero computational basis vector. -/
noncomputable def executeState {n : ℕ} (word : List (LocalGate n)) :
    Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) :=
  Run 1 (fixedCircuit word) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0))

/-- This is exactly Frozen's Boolean-register execution from `ZeroStr`, with
only the basis labels changed. The all-zero input is not replaced by an
unspecified state preparation oracle. -/
theorem executeState_eq_relabel_bool {n : ℕ} (word : List (LocalGate n)) :
    executeState word = relabelState (registerEquiv n)
      (Run 1 (boolCircuit word) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n))) := by
  have h := (run_relabelCircuit_readout (registerEquiv n) 1 (boolCircuit word)
    (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n)) ∅).1
  have hz : registerEquiv n (ZeroStr n) = (fun _ : Fin n => (0 : Fin 2)) := rfl
  rw [Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one, registerEquiv_ket, hz] at h
  exact h

theorem executeState_normalized {n : ℕ} (word : List (LocalGate n)) :
    Qatlib.Foundations.PureStateMath.Normalized (executeState word) :=
  (fixedCircuit_unitary word).normalized_run (Matrix.unitaryGroup _ ℂ).one_mem
    (normalized_ket _)

/-- The actual pure density emitted by the executed word. -/
noncomputable def executeDensity {n : ℕ} (word : List (LocalGate n)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := outerProduct (executeState word)

/-- No physicality certificate is an input: it follows from the fixed alphabet,
legal wire syntax, unitary execution, and the normalized all-zero ket. -/
theorem executeDensity_physical {n : ℕ} (word : List (LocalGate n)) :
    (executeDensity word).PosSemidef ∧ Matrix.trace (executeDensity word) = 1 :=
  outerProduct_density (executeState_normalized word)

/-- Concatenated words execute their second part on the first part's output. -/
theorem fixedCircuit_run_append {n : ℕ} (word₁ word₂ : List (LocalGate n))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (word₁ ++ word₂)) ψ =
      Run 1 (fixedCircuit word₂) (Run 1 (fixedCircuit word₁) ψ) := by
  simp only [fixedCircuit_eq_map, List.map_append, run_append]

/-- Any seed-to-word generator has actual physical outputs on every seed and
exact gate/query costs. Computability and a length bound for that generator
remain separate implementation obligations. -/
theorem seededExecution_physical_and_counts {S : Type*} {n : ℕ}
    (program : S → List (LocalGate n)) (s : S) :
    (executeDensity (program s)).PosSemidef ∧
      Matrix.trace (executeDensity (program s)) = 1 ∧
      QueryCount (fixedCircuit (program s)) = 0 ∧
      GateCount (fixedCircuit (program s)) = (program s).length :=
  ⟨(executeDensity_physical _).1, (executeDensity_physical _).2,
    (fixedCircuit_counts _).1, (fixedCircuit_counts _).2.1⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution

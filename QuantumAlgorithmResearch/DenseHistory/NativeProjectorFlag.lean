import QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions
import QuantumAlgorithmResearch.DenseHistory.BinaryClockSignalWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual finite equality/NOT flag. The local register is [m input bits, clean
comparison nodes, one arbitrary flag]. Equality is computed/copied/uncomputed
by the existing finite DAG word; one REAL final X turns XOR(allZero) into
XOR(!allZero). Every node is retained and restored. An arbitrary spectator is
lifted instruction by instruction, rather than making the full word one gate.
No semantic predicate macro, supplied success law or free scratch reset is used.
This file proves the full clean-node action, not the same law on dirty nodes.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.NativeProjectorFlag

open Matrix TaylorFiniteInstructions
open scoped Classical BigOperators Kronecker

def nodes (m : ℕ) : ℕ := (TaylorConstantCompare.eqProgram m 0).nodes
def width (m : ℕ) : ℕ := m + nodes m + 1

def flagWire (m : ℕ) : Fin (width m) := ⟨m + nodes m, by dsimp [width]; omega⟩
def dataWire (m : ℕ) (i : Fin m) : Fin (width m) := ⟨i.val, by have := i.isLt; dsimp [width]; omega⟩
def workWire (m : ℕ) (j : Fin (nodes m)) : Fin (width m) :=
  ⟨m + j.val, by have := j.isLt; dsimp [width]; omega⟩

/-- Only finite integer data is read. In particular m=0 has a real output bit. -/
def instructions (m : ℕ) : List (Instruction (width m)) :=
  TaylorLengthFlags.equalityInstructions m 0 ++ [.x (flagWire m)]

def point (m : ℕ) (x : Reg m) (b : Bool) : Reg (width m) :=
  booleanDAGInput m (nodes m) 1 x (fun _ => b)

def result (m : ℕ) (x : Reg m) (b : Bool) : Bool :=
  b ^^ !decide (booleanWordLSBValue m x = 0)

theorem value_zero_iff (m : ℕ) (x : Reg m) :
    booleanWordLSBValue m x = 0 ↔ x = ZeroStr m := by
  constructor
  · intro hx
    have hv : bitVecEquiv m (fun j => x (Fin.rev j)) = 0 := Fin.ext hx
    have hr : (fun j => x (Fin.rev j)) = ZeroStr m :=
      (bitVecEquiv m).injective (hv.trans (bitVecEquiv_zeroStr m).symm)
    funext i
    have hi := congrFun hr (Fin.rev i)
    simpa only [Fin.rev_rev, ZeroStr] using hi
  · intro hx
    subst x
    change (bitVecEquiv m (ZeroStr m)).val = 0
    exact congrArg Fin.val (bitVecEquiv_zeroStr m)

theorem result_false_iff (m : ℕ) (x : Reg m) :
    result m x false = false ↔ x = ZeroStr m := by
  simp only [result, Bool.false_xor, Bool.not_eq_false_eq_eq_true, decide_eq_true_eq]
  exact value_zero_iff m x

theorem point_data (m : ℕ) (x : Reg m) (b : Bool) (i : Fin m) :
    point m x b (dataWire m i) = x i := by
  simp [point, booleanDAGInput, dataWire, i.isLt]

theorem point_flag (m : ℕ) (x : Reg m) (b : Bool) : point m x b (flagWire m) = b := by
  have hm : ¬ m + nodes m < m := by omega
  simp [point, booleanDAGInput, flagWire, hm]

theorem point_work (m : ℕ) (x : Reg m) (b : Bool) (j : Fin (nodes m)) :
    point m x b (workWire m j) = false := by
  have hm : ¬ m + j.val < m := by omega
  have hn : m + j.val < m + nodes m := by have := j.isLt; omega
  simp [point, booleanDAGInput, workWire, hm, hn]

theorem point_injective (m : ℕ) : Function.Injective (fun y : Reg m × Bool => point m y.1 y.2) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  apply Prod.ext
  · funext i
    simpa only [point_data] using congrArg (fun z => z (dataWire m i)) h
  · simpa only [point_flag] using congrArg (fun z => z (flagWire m)) h

private theorem point_flip (m : ℕ) (x : Reg m) (b : Bool) :
    Function.update (point m x b) (flagWire m) (!b) = point m x (!b) := by
  funext i
  by_cases hi : i = flagWire m
  · subst i
    simp only [Function.update_self, point_flag]
  · rw [Function.update_of_ne hi]
    by_cases hd : i.val < m
    · simp [point, booleanDAGInput, hd]
    · by_cases hw : i.val < m + nodes m
      · simp [point, booleanDAGInput, hd, hw]
      · have hv : i.val < m + nodes m + 1 := i.isLt
        have he : i = flagWire m := Fin.ext (by change i.val = m + nodes m; omega)
        exact False.elim (hi he)

private theorem wire_x_basis (N : ℕ) (t : Fin N) (x : Reg N) :
    ApplyGate (wireGate N t PauliX) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  rw [applyGate_wireGate_ket]
  cases hx : x t <;> simp [PauliX, permMatrix]

theorem instructions_legal (m : ℕ) : reflectionLegal ((instructions m).map interpret) := by
  dsimp only [instructions, width, nodes]
  rw [List.map_append, reflectionLegal_append]
  refine ⟨(TaylorLengthFlags.equality_resources m 0).1, ?_⟩
  intro g hg
  have he : g = .inl (flagWire m, PauliX) := by simpa only [List.map_cons, List.map_nil,
    interpret, List.mem_singleton] using hg
  subst g
  exact pauliX_unitary

theorem node_bound (m : ℕ) : nodes m ≤ 20*m+10 :=
  TaylorConstantCompare.eqProgram_nodes_le m 0

theorem width_bound (m : ℕ) : width m ≤ 21*m+11 := by
  have := node_bound m
  dsimp only [width]
  omega

theorem length_eq (m : ℕ) :
    (instructions m).length = (TaylorLengthFlags.equalityInstructions m 0).length + 1 := by
  dsimp only [instructions, width, nodes]
  simp only [List.length_append, List.length_cons, List.length_nil]

theorem length_bound (m : ℕ) : (instructions m).length ≤ 600*m+302 := by
  have := (TaylorLengthFlags.equality_resources m 0).2.1
  rw [length_eq]
  omega

theorem resources (m : ℕ) : reflectionLegal ((instructions m).map interpret) ∧
    QueryCount (reflectionCompile ((instructions m).map interpret)) = 0 ∧
    GateCount (reflectionCompile ((instructions m).map interpret)) = (instructions m).length :=
  ⟨instructions_legal m, queryCount_reflectionCompile _, by
    rw [gateCount_reflectionCompile, List.length_map]⟩

noncomputable def matrix (m : ℕ) : Matrix (Reg (width m)) (Reg (width m)) ℂ :=
  reflectionProgramMatrix ((instructions m).map interpret)

theorem matrix_unitary (m : ℕ) : matrix m ∈ Matrix.unitaryGroup _ ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal m)

/-- Real equality compute/copy/uncompute followed by the actual final X. -/
theorem basis (m : ℕ) (x : Reg m) (b : Bool) :
    matrix m *ᵥ Qatlib.Foundations.PureStateMath.Ket (point m x b) = Qatlib.Foundations.PureStateMath.Ket (point m x (result m x b)) := by
  have he := TaylorLengthFlags.equality_basis m 0 x (fun _ => b)
  change Run 1 (reflectionCompile ((TaylorLengthFlags.equalityInstructions m 0).map interpret))
    (Qatlib.Foundations.PureStateMath.Ket (point m x b)) =
      Qatlib.Foundations.PureStateMath.Ket (point m x (b ^^ decide (booleanWordLSBValue m x = 0))) at he
  dsimp only [width, nodes] at he
  have hrun : Run 1 (reflectionCompile ((instructions m).map interpret)) (Qatlib.Foundations.PureStateMath.Ket (point m x b)) =
      Qatlib.Foundations.PureStateMath.Ket (point m x (result m x b)) := by
    dsimp only [instructions, width, nodes]
    rw [List.map_append, reflectionCompile_append, run_append]
    have hstep := congrArg
      (fun v : Qatlib.Foundations.PureStateMath.QState (Reg (width m)) =>
        Run 1 (reflectionCompile ([Instruction.x (flagWire m)].map interpret)) v) he
    refine hstep.trans ?_
    change ApplyGate (wireGate (width m) (flagWire m) PauliX)
      (Qatlib.Foundations.PureStateMath.Ket (point m x (b ^^ decide (booleanWordLSBValue m x = 0)))) = _
    rw [wire_x_basis, point_flag, point_flip]
    apply congrArg (fun f : Bool => Qatlib.Foundations.PureStateMath.Ket (point m x f))
    cases b <;> cases h : decide (booleanWordLSBValue m x = 0) <;> simp [result, h]
  rw [run_reflectionCompile] at hrun
  exact hrun

private noncomputable abbrev matmul {X Y Z : Type} [Fintype Y]
    (M : Matrix X Y ℂ) (N : Matrix Y Z ℂ) : Matrix X Z ℂ :=
  @HMul.hMul (Matrix X Y ℂ) (Matrix Y Z ℂ) (Matrix X Z ℂ)
    Matrix.instHMulOfFintypeOfMulOfAddCommMonoid M N

/-- Clean nodes are actual retained coordinates; the flag input may be dirty. -/
noncomputable def localFrame (m : ℕ) : Matrix (Reg (width m)) (Reg m × Bool) ℂ :=
  fun z y => Qatlib.Foundations.PureStateMath.Ket (point m y.1 y.2) z

noncomputable def localTargetFrame (m : ℕ) : Matrix (Reg (width m)) (Reg m × Bool) ℂ :=
  fun z y => Qatlib.Foundations.PureStateMath.Ket (point m y.1 (result m y.1 y.2)) z

theorem localFrame_isometry (m : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (localFrame m) := by
  change matmul (localFrame m)ᴴ (localFrame m) = 1
  have hp (y z : Reg m × Bool) : point m y.1 y.2 = point m z.1 z.2 ↔ y = z :=
    (point_injective m).eq_iff
  ext y z
  simp [matmul, localFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Qatlib.Foundations.PureStateMath.Ket, hp, Matrix.one_apply]
  simp only [eq_comm]

theorem local_intertwining (m : ℕ) :
    matmul (matrix m) (localFrame m) = localTargetFrame m := by
  ext z ⟨x,b⟩
  change (matrix m *ᵥ Qatlib.Foundations.PureStateMath.Ket (point m x b)) z = Qatlib.Foundations.PureStateMath.Ket (point m x (result m x b)) z
  exact congrFun (basis m x b) z

/-- This really compiles the entire finite tag list; it is not `.gate (matrix m)`. -/
noncomputable def compiled (m : ℕ) : List (AdjointStep (Reg (width m))) :=
  TaylorQueryInstructions.compile ((instructions m).map TaylorQueryInstructions.Instruction.known)

theorem compiled_evaluate (m : ℕ) (O : Matrix (Reg (width m)) (Reg (width m)) ℂ) :
    evaluate O (compiled m) = matrix m :=
  TaylorQueryInstructions.evaluate_known O (instructions m)

private theorem known_counts {N : ℕ} (ts : List (Instruction N)) :
    adjointQueryCount (TaylorQueryInstructions.compile
      (ts.map TaylorQueryInstructions.Instruction.known)) = 0 ∧
    adjointGateCount (TaylorQueryInstructions.compile
      (ts.map TaylorQueryInstructions.Instruction.known)) = ts.length := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    simp only [List.map_cons, TaylorQueryInstructions.compile_cons]
    constructor
    · simp only [adjointQueryCount_append, TaylorQueryInstructions.interpret,
        adjointQueryCount, ih.1, Nat.add_zero]
    · simp only [adjointGateCount_append, TaylorQueryInstructions.interpret,
        adjointGateCount, ih.2, List.length_cons]

section Spectator

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def word (m : ℕ) : List (AdjointStep (S × Reg (width m))) :=
  BinaryClockSignalWord.spectatorWord (C := S) (compiled m)

noncomputable def frame (m : ℕ) : Matrix (S × Reg (width m)) (S × (Reg m × Bool)) ℂ :=
  BinaryClockSignalWord.liftFrame (localFrame m)

noncomputable def targetFrame (m : ℕ) : Matrix (S × Reg (width m)) (S × (Reg m × Bool)) ℂ :=
  BinaryClockSignalWord.liftFrame (localTargetFrame m)

theorem frame_isometry (m : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame (S := S) m) :=
  BinaryClockSignalWord.liftFrame_isometry _ (localFrame_isometry m)

theorem word_evaluate (m : ℕ) (O : Matrix (Reg (width m)) (Reg (width m)) ℂ) :
    evaluate (parallelOracle (J := S) O) (word m) = parallelOracle (J := S) (matrix m) := by
  rw [word, BinaryClockSignalWord.spectatorWord_evaluate, compiled_evaluate]

/-- Full rectangular law, including arbitrary source/flag/spectator entanglement. -/
theorem intertwining (m : ℕ) (O : Matrix (Reg (width m)) (Reg (width m)) ℂ) :
    matmul (evaluate (parallelOracle (J := S) O) (word m)) (frame m) = targetFrame m := by
  have hlocal := local_intertwining m
  change @HMul.hMul (Matrix (Reg (width m)) (Reg (width m)) ℂ)
    (Matrix (Reg (width m)) (Reg m × Bool) ℂ)
    (Matrix (Reg (width m)) (Reg m × Bool) ℂ)
    Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (matrix m) (localFrame m) =
      localTargetFrame m at hlocal
  rw [word_evaluate]
  simp only [frame, targetFrame, BinaryClockSignalWord.liftFrame,
    parallelOracle_eq_kronecker, matmul]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hlocal]

theorem coherent (m : ℕ) (O : Matrix (Reg (width m)) (Reg (width m)) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (S × (Reg m × Bool))) :
    evaluate (parallelOracle (J := S) O) (word m) *ᵥ (frame m *ᵥ psi) = targetFrame m *ᵥ psi := by
  calc
    _ = matmul (evaluate (parallelOracle (J := S) O) (word m)) (frame m) *ᵥ psi :=
      Matrix.mulVec_mulVec _ _ _
    _ = _ := by rw [intertwining]

theorem word_resources (m : ℕ) : WellFormedAdjointCircuit (word (S := S) m) ∧
    adjointQueryCount (word (S := S) m) = 0 ∧
    adjointGateCount (word (S := S) m) = (instructions m).length := by
  refine ⟨BinaryClockSignalWord.spectatorWord_wellFormed _
    (TaylorQueryInstructions.compile_wellFormed _
      (TaylorQueryInstructions.legal_known _ (instructions_legal m))), ?_, ?_⟩
  · rw [word, BinaryClockSignalWord.spectatorWord_queryCount]
    exact (known_counts (instructions m)).1
  · rw [word, BinaryClockSignalWord.spectatorWord_gateCount]
    exact (known_counts (instructions m)).2

theorem inverse_resources (m : ℕ) :
    WellFormedAdjointCircuit (adjointCircuit (word (S := S) m)) ∧
    adjointQueryCount (adjointCircuit (word (S := S) m)) = 0 ∧
    adjointGateCount (adjointCircuit (word (S := S) m)) = (instructions m).length :=
  ⟨(word_resources m).1.adjointCircuit,
    (adjointQueryCount_adjointCircuit _).trans (word_resources m).2.1,
    (adjointGateCount_adjointCircuit _).trans (word_resources m).2.2⟩

end Spectator

/-- The finite literal inverse, with every node and tag still paid. -/
theorem native_inverse (m : ℕ) :
    reflectionLegal ((wordAdjoint (instructions m)).map interpret) ∧
    (wordAdjoint (instructions m)).length = (instructions m).length ∧
    reflectionProgramMatrix ((wordAdjoint (instructions m)).map interpret) = (matrix m)ᴴ := by
  refine ⟨?_, wordAdjoint_length _, ?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal m)
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_matrix _ (instructions_legal m)

end QuantumAlgorithmResearch.DenseHistory.NativeProjectorFlag

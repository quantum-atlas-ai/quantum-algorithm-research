import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlConstants
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlRotation
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryPrefixLift
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite paid external-control words. The physical layout is outer wire zero,
old wire i at i+1, and one additional AND scratch at the last wire. All word
constructors inspect finite tags, addresses and precision only. An aliased
old CNOT has an empty fallback; no semantics for that invalid old tag is
claimed. Every emitted word is physically legal.

This module supplies the actual constructors and complete paid
resources, true prefix-rotation and T/T-adjoint intertwinings, actual constant
context laws, and restoration of the new AND scratch in each phase component. It also
supplies the algebra for composing strong intertwinings and their adjoints.
The uniform whole-word M J = J Vtilde theorem and the accumulated rotation
error are supplied by FiniteKnownControlWhole, after the actual constant
context-to-global-frame bridges. No assumed gate action or caller whole-word
success law is used. No fixed-alphabet or AE result is added.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding
open scoped Classical BigOperators Matrix.Norms.L2Operator

def outer (N : ℕ) : Fin (N + 2) := 0
def oldWire {N : ℕ} (i : Fin N) : Fin (N + 2) := ⟨i.val + 1, by omega⟩
def work (N : ℕ) : Fin (N + 2) := Fin.last (N + 1)

private def localAddress {N : ℕ} (t : Fin N) (i : Fin 3) : Fin (N + 2) :=
  if i = 0 then outer N else if i = 1 then oldWire t else work N

/-- Local (outer,target,new AND work), with all old spectators retained. -/
def localFin3 {N : ℕ} (t : Fin N) : Fin 3 ↪ Fin (N + 2) where
  toFun := localAddress t
  inj' := by
    intro i j hij
    have hv := congrArg Fin.val hij
    have ht := t.isLt
    fin_cases i <;> fin_cases j <;>
      simp [localAddress, outer, oldWire, work] at hv ⊢ <;> omega

@[simp] theorem localFin3_zero {N : ℕ} (t : Fin N) : localFin3 t 0 = outer N := rfl
@[simp] theorem localFin3_one {N : ℕ} (t : Fin N) : localFin3 t 1 = oldWire t := rfl
@[simp] theorem localFin3_two {N : ℕ} (t : Fin N) : localFin3 t 2 = work N := rfl

private def toffoliAddress {N : ℕ} (c t : Fin N) (i : Fin 3) : Fin (N + 2) :=
  if i = 0 then outer N else if i = 1 then oldWire c else oldWire t

/-- Local Toffoli uses outer, old control and old target. Its third wire
is old data, and is never identified with the new AND scratch. -/
def localToffoli {N : ℕ} (c t : Fin N) (hct : c ≠ t) : Fin 3 ↪ Fin (N + 2) where
  toFun := toffoliAddress c t
  inj' := by
    intro i j hij
    have hv := congrArg Fin.val hij
    have hval : c.val ≠ t.val := fun he => hct (Fin.ext he)
    fin_cases i <;> fin_cases j <;>
      simp [toffoliAddress, outer, oldWire] at hv ⊢ <;> omega

@[simp] theorem localToffoli_zero {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    localToffoli c t hct 0 = outer N := rfl
@[simp] theorem localToffoli_one {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    localToffoli c t hct 1 = oldWire c := rfl
@[simp] theorem localToffoli_two {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    localToffoli c t hct 2 = oldWire t := rfl

/-- Controlled rotations use the actual same finite D.word before lifting
the untouched additional scratch, without regenerating any rotation data. -/
def rotationPrefix {N : ℕ} (t : Fin N) (z : GaussianRat) (b : ℕ) :
    List (Instruction (N + 1)) :=
  FiniteKnownControlRotation.word 0 t.succ z b

def stepWord {N : ℕ} (b : ℕ) : Instruction N → List (Instruction (N + 2))
  | .rotate t z => TaylorPrefixLift.prefixWord 1 (rotationPrefix t z b)
  | .cnot c t => if hct : c ≠ t then
      renameWord (localToffoli c t hct) FiniteKnownControlConstants.controlledCNOT else []
  | .x t => renameWord (localFin3 t) FiniteKnownControlConstants.controlledX
  | .h t => renameWord (localFin3 t) FiniteKnownControlConstants.controlledH
  | .t t => renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT false)
  | .tadj t => renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT true)

/-- Chronological finite concatenation, not a semantic control oracle call. -/
def controlWord {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    List (Instruction (N + 2)) := word.flatMap (stepWord b)

theorem controlWord_nil (N b : ℕ) : controlWord ([] : List (Instruction N)) b = [] := rfl

theorem controlWord_cons {N : ℕ} (g : Instruction N) (word : List (Instruction N)) (b : ℕ) :
    controlWord (g :: word) b = stepWord b g ++ controlWord word b := rfl

theorem controlWord_append {N : ℕ} (u v : List (Instruction N)) (b : ℕ) :
    controlWord (u ++ v) b = controlWord u b ++ controlWord v b := List.flatMap_append

theorem rotationPrefix_legal {N : ℕ} (t : Fin N) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((rotationPrefix t z b).map interpret) :=
  FiniteKnownControlRotation.word_legal 0 t.succ (Ne.symm (Fin.succ_ne_zero t)) z b

/-- This physical legality does not require the invalid old tag to be legal:
the aliased-CNOT fallback emits no gate. Correctness for it is not asserted. -/
theorem stepWord_legal {N : ℕ} (g : Instruction N) (b : ℕ) :
    reflectionLegal ((stepWord b g).map interpret) := by
  cases g with
  | rotate t z =>
    exact (TaylorPrefixLift.prefixWord_resources 1 (rotationPrefix t z b)
      (rotationPrefix_legal t z b)).1
  | cnot c t =>
    simp only [stepWord]
    split
    · exact renameWord_legal _ _ FiniteKnownControlConstants.controlledCNOT_legal
    · intro d hd; cases hd
  | x t => exact renameWord_legal _ _ FiniteKnownControlConstants.controlledX_legal
  | h t => exact renameWord_legal _ _ FiniteKnownControlConstants.controlledH_legal
  | t t => exact renameWord_legal _ _ (FiniteKnownControlConstants.controlledT_legal false)
  | tadj t => exact renameWord_legal _ _ (FiniteKnownControlConstants.controlledT_legal true)

theorem stepWord_length_le {N : ℕ} (g : Instruction N) (b : ℕ) :
    (stepWord b g).length ≤ 31 := by
  cases g with
  | rotate t z =>
    rw [stepWord, TaylorPrefixLift.prefixWord_length]
    exact (FiniteKnownControlRotation.word_length_le 0 t.succ z b).trans (by norm_num)
  | cnot c t =>
    simp only [stepWord]
    split
    · rw [renameWord_length, FiniteKnownControlConstants.controlledCNOT_length]
      norm_num
    · simp
  | x t => simp only [stepWord, renameWord_length, FiniteKnownControlConstants.controlledX_length]; norm_num
  | h t => simp only [stepWord, renameWord_length, FiniteKnownControlConstants.controlledH_length]; norm_num
  | t t => simp only [stepWord, renameWord_length, FiniteKnownControlConstants.controlledT_length]; norm_num
  | tadj t => simp only [stepWord, renameWord_length, FiniteKnownControlConstants.controlledT_length]; norm_num

theorem controlWord_legal {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((controlWord word b).map interpret) := by
  intro g hg
  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hg
  obtain ⟨old, hold, htag⟩ := List.mem_flatMap.mp htag
  exact stepWord_legal old b (interpret tag) (List.mem_map.mpr ⟨tag, htag, rfl⟩)

theorem controlWord_length_le {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    (controlWord word b).length ≤ 31 * word.length := by
  induction word with
  | nil => simp [controlWord]
  | cons g word ih =>
    rw [controlWord_cons, List.length_append, List.length_cons]
    have hs := stepWord_length_le g b
    omega

theorem controlWord_resources {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((controlWord word b).map interpret) ∧
      QueryCount (reflectionCompile ((controlWord word b).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((controlWord word b).map interpret)) ≤ 31 * word.length := by
  refine ⟨controlWord_legal word b, queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, List.length_map]
  exact controlWord_length_le word b

theorem inverse_resources {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((wordAdjoint (controlWord word b)).map interpret) ∧
      (wordAdjoint (controlWord word b)).length = (controlWord word b).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (controlWord word b)).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((wordAdjoint (controlWord word b)).map interpret)) ≤
        31 * word.length := by
  refine ⟨?_, wordAdjoint_length _, queryCount_reflectionCompile _, ?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (controlWord_legal word b)
  · rw [gateCount_reflectionCompile, List.length_map, wordAdjoint_length]
    exact controlWord_length_le word b

noncomputable def matrix {N : ℕ} (word : List (Instruction N)) : Matrix (Reg N) (Reg N) ℂ :=
  reflectionProgramMatrix (word.map interpret)

theorem controlWord_unitary {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    matrix (controlWord word b) ∈ Matrix.unitaryGroup (Reg (N + 2)) ℂ :=
  reflectionProgramMatrix_unitary _ (controlWord_legal word b)

theorem matrix_append {N : ℕ} (u v : List (Instruction N)) : matrix (u ++ v) = matrix v * matrix u := by
  simp only [matrix, List.map_append, reflectionProgramMatrix_append]

theorem matrix_wordAdjoint {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) : matrix (wordAdjoint word) = (matrix word)ᴴ := by
  simp only [matrix, interpret_wordAdjoint, reflectionAdjoint_matrix _ hw]

/-- This J retains the entire outer+old physical state and only initializes
the extra AND scratch. No old work is required to be clean. -/
noncomputable def cleanFrame (N : ℕ) : Matrix (Reg (N + 2)) (Reg (N + 1)) ℂ :=
  TaylorQueryPrefixLift.cleanFrame (N + 1) 1

theorem cleanFrame_isometry (N : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (cleanFrame N) :=
  TaylorQueryPrefixLift.cleanFrame_isometry (N + 1) 1

/-- Generic actual known-prefix bridge. The argument is the real known word,
and gate legality is the only premise; no matrix-action law is supplied. -/
theorem prefix_intertwining {N : ℕ} (word : List (Instruction (N + 1)))
    (hw : reflectionLegal (word.map interpret)) :
    matrix (TaylorPrefixLift.prefixWord 1 word) * cleanFrame N = cleanFrame N * matrix word := by
  have hlift : TaylorQueryPrefixLift.prefixWord 1
      (word.map TaylorQueryInstructions.Instruction.known) =
      (TaylorPrefixLift.prefixWord 1 word).map TaylorQueryInstructions.Instruction.known := by
    simp only [TaylorQueryPrefixLift.prefixWord, TaylorPrefixLift.prefixWord,
      renameWord, List.map_map, Function.comp_def, TaylorQueryPrefixLift.instruction]
  have hh := TaylorQueryPrefixLift.clean_intertwining 1
    (word.map TaylorQueryInstructions.Instruction.known)
    (TaylorQueryInstructions.legal_known word hw)
    (1 : Matrix (Reg (N + 1)) (Reg (N + 1)) ℂ)
  simp only [hlift, TaylorQueryInstructions.evaluate_known] at hh
  exact hh

/-- The rotation reference is the actual finite prefix matrix, with exactly
the same packet data as the physical rotation word. -/
theorem rotation_intertwining {N : ℕ} (t : Fin N) (z : GaussianRat) (b : ℕ) :
    matrix (stepWord b (.rotate t z)) * cleanFrame N =
      cleanFrame N * matrix (rotationPrefix t z b) :=
  prefix_intertwining _ (rotationPrefix_legal t z b)

theorem rotation_reference_unitary {N : ℕ} (t : Fin N) (z : GaussianRat) (b : ℕ) :
    matrix (rotationPrefix t z b) ∈ Matrix.unitaryGroup (Reg (N + 1)) ℂ :=
  reflectionProgramMatrix_unitary _ (rotationPrefix_legal t z b)

theorem rotation_reference_error {N : ℕ} (t : Fin N) (z : GaussianRat) (b : ℕ)
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    ‖matrix (rotationPrefix t z b) -
      FiniteKnownControlRotation.controlledMatrix 0 t.succ (TaylorTreeRotation.realRotation z)‖ ≤
        4 / (2 : ℝ) ^ b :=
  FiniteKnownControlRotation.word_error 0 t.succ (Ne.symm (Fin.succ_ne_zero t)) z b hz

/-- The actual local constant word is transported to all outside backgrounds.
This theorem is full-state transport, with no promise about old data/work. -/
theorem constant_context {N : ℕ} (t : Fin N) (s : Reg (N + 2))
    (word : List (Instruction 3)) (hw : reflectionLegal (word.map interpret))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 3)) :
    ApplyGate (matrix (renameWord (localFin3 t) word)) (wireContextEmbed (localFin3 t) s ψ) =
      wireContextEmbed (localFin3 t) s (ApplyGate (matrix word) ψ) := by
  simpa only [matrix, run_reflectionCompile] using context_program (localFin3 t) s word hw ψ

/-- Strong coherent T/T-adjoint law in every outside background. The new
AND bit is restored, while the old outer/target amplitudes are arbitrary. -/
theorem phase_context_clean {N : ℕ} (t : Fin N) (adjoint : Bool)
    (s : Reg (N + 2)) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool)) :
    ApplyGate (matrix (renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT adjoint)))
      (wireContextEmbed (localFin3 t) s (FiniteKnownControlConstants.cleanEmbed ψ)) =
      wireContextEmbed (localFin3 t) s
        (FiniteKnownControlConstants.cleanEmbed
          (ApplyGate (controlOracle (if adjoint then tGateAdj else tGate)) ψ)) := by
  rw [constant_context t s _ (FiniteKnownControlConstants.controlledT_legal adjoint)]
  have hh := FiniteKnownControlConstants.controlledT_clean_coherent adjoint ψ
  simpa only [run_reflectionCompile, FiniteKnownControlConstants.matrix, matrix] using
    congrArg (wireContextEmbed (localFin3 t) s) hh

/-- Contextual input families allow entanglement between every outside old
wire and the local outer/target pair, while each component's new work is zero. -/
theorem phase_context_clean_family {N : ℕ} (t : Fin N) (adjoint : Bool)
    (I : Type) [Fintype I] (s : I → Reg (N + 2)) (ψ : I → Qatlib.Foundations.PureStateMath.QState (Bool × Bool)) :
    ApplyGate (matrix (renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT adjoint)))
      (∑ i, wireContextEmbed (localFin3 t) (s i) (FiniteKnownControlConstants.cleanEmbed (ψ i))) =
      ∑ i, wireContextEmbed (localFin3 t) (s i)
        (FiniteKnownControlConstants.cleanEmbed
          (ApplyGate (controlOracle (if adjoint then tGateAdj else tGate)) (ψ i))) := by
  simp only [ApplyGate, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact phase_context_clean t adjoint (s i) (ψ i)

private theorem extend_read {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L) :
    wireContextExtend e s (fun i => s (e i)) = s := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact (wire_context_extend a L e s).1 _ i
  · exact (wire_context_extend a L e s).2.1 _ j hj

private theorem context_smul {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed e s (z • ψ) = z • wireContextEmbed e s ψ := by
  simp [wireContextEmbed, Finset.smul_sum, smul_smul]

/-- Concrete physical clean-AND basis action, derived from the actual local
T construction and the actual context program. Every outside old bit is kept. -/
theorem phase_clean_basis {N : ℕ} (t : Fin N) (adjoint : Bool)
    (s : Reg (N + 2)) (hs : s (work N) = false) :
    ApplyGate (matrix (renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT adjoint)))
      (Qatlib.Foundations.PureStateMath.Ket s) =
      FiniteKnownControlConstants.phaseOn adjoint (s (outer N) && s (oldWire t)) • Qatlib.Foundations.PureStateMath.Ket s := by
  let x := FinitePauliCentral.bits (s (outer N)) (s (oldWire t)) false
  have hx : x = fun i => s (localFin3 t i) := by
    funext i
    fin_cases i <;> simp [x, FinitePauliCentral.bits, hs]
  have he : wireContextExtend (localFin3 t) s x = s := by
    rw [hx]
    exact extend_read _ _
  have hh := context_program (localFin3 t) s (FiniteKnownControlConstants.controlledT adjoint)
    (FiniteKnownControlConstants.controlledT_legal adjoint) (Qatlib.Foundations.PureStateMath.Ket x)
  rw [wire_context_ket, he] at hh
  rw [show Run 1 (reflectionCompile ((FiniteKnownControlConstants.controlledT adjoint).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket x) = FiniteKnownControlConstants.phaseOn adjoint
        (s (outer N) && s (oldWire t)) • Qatlib.Foundations.PureStateMath.Ket x from
      FiniteKnownControlConstants.controlledT_clean_basis adjoint _ _] at hh
  rw [context_smul, wire_context_ket, he] at hh
  simpa only [matrix, run_reflectionCompile] using hh

noncomputable def cleanPoint (N : ℕ) (x : Reg (N + 1)) : Reg (N + 2) :=
  (regAppendEquiv (N + 1) 1).symm (x, ZeroStr 1)

theorem cleanPoint_prefix (N : ℕ) (x : Reg (N + 1)) (i : Fin (N + 1)) :
    cleanPoint N x (Fin.castAdd 1 i) = x i := by
  change (regAppendEquiv (N + 1) 1 (cleanPoint N x)).1 i = x i
  rw [cleanPoint, Equiv.apply_symm_apply]

theorem cleanPoint_work (N : ℕ) (x : Reg (N + 1)) : cleanPoint N x (work N) = false := by
  have he : work N = Fin.natAdd (N + 1) (0 : Fin 1) := by apply Fin.ext; rfl
  rw [he]
  change (regAppendEquiv (N + 1) 1 (cleanPoint N x)).2 0 = false
  rw [cleanPoint, Equiv.apply_symm_apply]
  rfl

theorem cleanFrame_ket (N : ℕ) (x : Reg (N + 1)) :
    cleanFrame N *ᵥ Qatlib.Foundations.PureStateMath.Ket x = Qatlib.Foundations.PureStateMath.Ket (cleanPoint N x) := by
  funext y
  simp [cleanFrame, TaylorQueryPrefixLift.cleanFrame, cleanPoint, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

private theorem diagonal_ket {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (x : I) : Matrix.diagonal d *ᵥ Qatlib.Foundations.PureStateMath.Ket x = d x • Qatlib.Foundations.PureStateMath.Ket x := by
  funext y
  simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, Matrix.diagonal_apply]
  by_cases hxy : y=x <;> simp [hxy]

private theorem intertwining_of_kets {H I : Type*} [Fintype H] [Fintype I]
    [DecidableEq I] (A : Matrix H H ℂ) (J : Matrix H I ℂ) (V : Matrix I I ℂ)
    (h : ∀ x, A *ᵥ (J *ᵥ Qatlib.Foundations.PureStateMath.Ket x) = J *ᵥ (V *ᵥ Qatlib.Foundations.PureStateMath.Ket x)) : A * J = J * V := by
  ext y x
  have hh := congrFun (h x) y
  simpa [Matrix.mulVec_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket] using hh

/-- Exact prefix reference for the actual clean-AND phase construction. -/
noncomputable def phaseReference {N : ℕ} (t : Fin N) (adjoint : Bool) :
    Matrix (Reg (N + 1)) (Reg (N + 1)) ℂ :=
  Matrix.diagonal (fun x => FiniteKnownControlConstants.phaseOn adjoint (x 0 && x t.succ))

/-- Actual full rectangular intertwining. It proves new-scratch restoration
for arbitrary coherent outer+old input, not just a compressed corner. -/
theorem phase_intertwining {N : ℕ} (t : Fin N) (adjoint : Bool) :
    matrix (renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT adjoint)) *
        cleanFrame N = cleanFrame N * phaseReference t adjoint := by
  apply intertwining_of_kets
  intro x
  rw [cleanFrame_ket, phaseReference, diagonal_ket, Matrix.mulVec_smul, cleanFrame_ket]
  have hh := phase_clean_basis t adjoint (cleanPoint N x) (cleanPoint_work N x)
  have ho : outer N = Fin.castAdd 1 (0 : Fin (N + 1)) := rfl
  have ht : oldWire t = Fin.castAdd 1 t.succ := by apply Fin.ext; rfl
  simpa only [ho, ht, cleanPoint_prefix, ApplyGate] using hh

/-- A finite-dimensional unitary preserving an isometric subspace induces a
unitary there. This lemma does not assert that any physical gate preserves it. -/
theorem reference_unitary_of_intertwining {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (A : Matrix H H ℂ) (J : Matrix H I ℂ)
    (V : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup H ℂ) (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J)
    (h : A * J = J * V) : V ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  calc
    Vᴴ * V = (J * V)ᴴ * (J * V) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Jᴴ J V, hJ, Matrix.one_mul]
    _ = (A * J)ᴴ * (A * J) := by rw [h]
    _ = Jᴴ * (Aᴴ * A) * J := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [show Aᴴ * A = 1 from hA.1, Matrix.mul_one, hJ]

theorem phase_reference_unitary {N : ℕ} (t : Fin N) (adjoint : Bool) :
    phaseReference t adjoint ∈ Matrix.unitaryGroup (Reg (N + 1)) ℂ :=
  reference_unitary_of_intertwining _ _ _
    (reflectionProgramMatrix_unitary _
      (renameWord_legal _ _ (FiniteKnownControlConstants.controlledT_legal adjoint)))
    (cleanFrame_isometry N) (phase_intertwining t adjoint)

/-- Exact contextual controlled-X basis law on arbitrary spectators. -/
theorem x_context_basis {N : ℕ} (t : Fin N) (b : ℕ) (s : Reg (N + 2)) (x : Reg 3) :
    ApplyGate (matrix (stepWord b (.x t)))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (localFin3 t) s x)) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (localFin3 t) s (Function.update x 1 (x 1 ^^ x 0))) := by
  simpa only [stepWord, matrix, run_reflectionCompile] using
    context_basis (localFin3 t) s FiniteKnownControlConstants.controlledX
      FiniteKnownControlConstants.controlledX_legal x _
      (FiniteKnownControlConstants.controlledX_basis x)

/-- Exact full-space contextual controlled-H, including arbitrary new work.
The semantic controlled matrix is a proof reference, absent from the producer. -/
theorem h_context_joint {N : ℕ} (t : Fin N) (b : ℕ) (s : Reg (N + 2))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (Bool × Bool))) :
    ApplyGate (matrix (stepWord b (.h t)))
      (wireContextEmbed (localFin3 t) s
        (relabelState FiniteKnownControlConstants.readEquiv.symm ψ)) =
      wireContextEmbed (localFin3 t) s
        (relabelState FiniteKnownControlConstants.readEquiv.symm
          (ApplyGate (controlOracle (TensorGate Hadamard (1 : Matrix Bool Bool ℂ))) ψ)) := by
  rw [show matrix (stepWord b (.h t)) = matrix
      (renameWord (localFin3 t) FiniteKnownControlConstants.controlledH) from rfl]
  rw [constant_context t s _ FiniteKnownControlConstants.controlledH_legal]
  have hm := congrArg (fun M => relabelGate FiniteKnownControlConstants.readEquiv.symm M)
    FiniteKnownControlConstants.controlledH_matrix
  simp only [relabelGate_relabelGate] at hm
  change wireContextEmbed (localFin3 t) s
    (ApplyGate (FiniteKnownControlConstants.matrix FiniteKnownControlConstants.controlledH)
      (relabelState FiniteKnownControlConstants.readEquiv.symm ψ)) = _
  rw [hm, applyGate_relabelGate]

/-- Actual controlled CNOT on arbitrary three old bits and arbitrary outside
background. Its local third wire is old target data, without a clean premise. -/
theorem cnot_context_basis {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (b : ℕ) (s : Reg (N + 2)) (x : Reg 3) :
    ApplyGate (matrix (stepWord b (.cnot c t)))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (localToffoli c t hct) s x)) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (localToffoli c t hct) s
        (Function.update x 2 (x 2 ^^ (x 0 && x 1)))) := by
  simpa only [stepWord, dif_pos hct, matrix, run_reflectionCompile] using
    context_basis (localToffoli c t hct) s FiniteKnownControlConstants.controlledCNOT
      FiniteKnownControlConstants.controlledCNOT_legal x _
      (FiniteKnownControlConstants.controlledCNOT_basis x)

/-- Generic composition algebra. This does not supply any missing actual
constant-to-frame action: each such law must first be proved from its word. -/
theorem compose_intertwining {H I : Type*} [Fintype H] [Fintype I]
    (A B : Matrix H H ℂ) (J : Matrix H I ℂ) (V W : Matrix I I ℂ)
    (hA : A * J = J * V) (hB : B * J = J * W) :
    (B * A) * J = J * (W * V) := by
  calc
    _ = B * (A * J) := Matrix.mul_assoc _ _ _
    _ = B * (J * V) := by rw [hA]
    _ = (B * J) * V := (Matrix.mul_assoc _ _ _).symm
    _ = (J * W) * V := by rw [hB]
    _ = _ := Matrix.mul_assoc _ _ _

/-- Strong intertwining gives the inverse law on the same clean-new-work
subspace, without requiring dirty new work to implement a controlled gate. -/
theorem adjoint_intertwining {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]
    (A : Matrix H H ℂ) (J : Matrix H I ℂ) (V : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup H ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (h : A * J = J * V) : Aᴴ * J = J * Vᴴ := by
  calc
    _ = (Aᴴ * J) * (V * Vᴴ) := by rw [show V * Vᴴ = 1 from hV.2, Matrix.mul_one]
    _ = (Aᴴ * (J * V)) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = (Aᴴ * (A * J)) * Vᴴ := by rw [← h]
    _ = _ := by rw [← Matrix.mul_assoc, show Aᴴ * A = 1 from hA.1, Matrix.one_mul]

theorem rotation_adjoint_intertwining {N : ℕ} (t : Fin N) (z : GaussianRat) (b : ℕ) :
    (matrix (stepWord b (.rotate t z)))ᴴ * cleanFrame N =
      cleanFrame N * (matrix (rotationPrefix t z b))ᴴ :=
  adjoint_intertwining _ _ _
    (reflectionProgramMatrix_unitary _ (stepWord_legal (.rotate t z) b))
    (rotation_reference_unitary t z b) (rotation_intertwining t z b)

theorem phase_adjoint_intertwining {N : ℕ} (t : Fin N) (adjoint : Bool) :
    (matrix (renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT adjoint)))ᴴ *
        cleanFrame N = cleanFrame N * (phaseReference t adjoint)ᴴ :=
  adjoint_intertwining _ _ _
    (reflectionProgramMatrix_unitary _
      (renameWord_legal _ _ (FiniteKnownControlConstants.controlledT_legal adjoint)))
    (phase_reference_unitary t adjoint) (phase_intertwining t adjoint)

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord

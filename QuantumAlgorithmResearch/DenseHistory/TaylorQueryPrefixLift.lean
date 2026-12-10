import QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift
import Qatlib.Concepts.SpectralFilter.PhaseReadout.CountedPhaseReflection
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Append spectator scratch to the old physical query register, retaining the
same finite known tags and paid forward/backward instructions. Known wires
are renamed by Fin.castAdd; no source matrix occurs in the constructor.

The source interpretation is the original paid source on its original low
wires, tensored with identity on the appended scratch. This semantic access
interpretation is explicit: it is neither a free new oracle operation nor a
construction of controlled access from an uncontrolled unknown unitary.

The full word proof reuses Frozen phaseLiftWord_evaluate after identifying
the actual finite compile with that exact generic word lift. Known one-tag
matrix semantics reuse TaylorPrefixLift.prefixWord_matrix. The whole-space
identity has no clean-scratch or source-unitarity premise; clean embedding
and unitary consumers are consequences.

No frame reflection or OAA implementation is assumed or certified here.
Matrix-level unitarity from a unitary old body alone does not certify the
physical validity of any executed nonunitary source operation.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorQueryPrefixLift

open Matrix Qatlib
open scoped Classical

/-- Finite wire placement; the original query direction remains a query tag. -/
def instruction {N : ℕ} (w : ℕ) :
    TaylorQueryInstructions.Instruction N → TaylorQueryInstructions.Instruction (N+w)
  | .known g => .known (TaylorInstructionEmbedding.rename (TaylorPrefixLift.prefixEmbedding N w) g)
  | .forward => .forward
  | .backward => .backward

def prefixWord {N : ℕ} (w : ℕ) (word : List (TaylorQueryInstructions.Instruction N)) :
    List (TaylorQueryInstructions.Instruction (N+w)) := word.map (instruction w)

theorem prefixWord_nil (N w : ℕ) :
    prefixWord w ([] : List (TaylorQueryInstructions.Instruction N)) = [] := rfl

theorem prefixWord_cons {N : ℕ} (w : ℕ) (g : TaylorQueryInstructions.Instruction N)
    (word : List (TaylorQueryInstructions.Instruction N)) :
    prefixWord w (g::word) = instruction w g :: prefixWord w word := rfl

theorem prefixWord_append {N : ℕ} (w : ℕ)
    (word tail : List (TaylorQueryInstructions.Instruction N)) :
    prefixWord w (word++tail) = prefixWord w word ++ prefixWord w tail := List.map_append

theorem prefixWord_length {N : ℕ} (w : ℕ) (word : List (TaylorQueryInstructions.Instruction N)) :
    (prefixWord w word).length = word.length := by
  simp only [prefixWord,List.length_map]

theorem instruction_adjoint {N : ℕ} (w : ℕ) (g : TaylorQueryInstructions.Instruction N) :
    instruction w (TaylorQueryInstructions.instructionAdjoint g) =
      TaylorQueryInstructions.instructionAdjoint (instruction w g) := by
  cases g with
  | known g =>
    exact congrArg TaylorQueryInstructions.Instruction.known
      (TaylorInstructionEmbedding.rename_adjoint (TaylorPrefixLift.prefixEmbedding N w) g)
  | forward => rfl
  | backward => rfl

theorem prefixWord_adjoint {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) :
    prefixWord w (TaylorQueryInstructions.wordAdjoint word) =
      TaylorQueryInstructions.wordAdjoint (prefixWord w word) := by
  simp only [prefixWord, TaylorQueryInstructions.wordAdjoint, List.map_reverse,
    List.map_map, Function.comp_def, instruction_adjoint]

theorem instruction_legal {N : ℕ} (w : ℕ) (g : TaylorQueryInstructions.Instruction N)
    (hg : TaylorQueryInstructions.LegalInstruction g) :
    TaylorQueryInstructions.LegalInstruction (instruction w g) := by
  cases g with
  | known g =>
    change reflectionGateLegal (TaylorFiniteInstructions.interpret
      (TaylorInstructionEmbedding.rename (TaylorPrefixLift.prefixEmbedding N w) g))
    rw [TaylorInstructionEmbedding.interpret_rename]
    exact knownWireGateMap_legal (TaylorPrefixLift.prefixEmbedding N w)
      (TaylorFiniteInstructions.interpret g) hg
  | forward => trivial
  | backward => trivial

theorem prefixWord_legal {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word) :
    TaylorQueryInstructions.Legal (prefixWord w word) := by
  intro g hg
  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hg
  exact instruction_legal w tag (hw tag htag)

/-- All counts are identities of the actual raw finite syntax, before any semantics. -/
theorem prefixWord_counts {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) :
    TaylorQueryInstructions.forwardCount (prefixWord w word) =
        TaylorQueryInstructions.forwardCount word ∧
      TaylorQueryInstructions.backwardCount (prefixWord w word) =
        TaylorQueryInstructions.backwardCount word ∧
      TaylorQueryInstructions.gateCount (prefixWord w word) =
        TaylorQueryInstructions.gateCount word := by
  induction word with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons g word ih =>
    cases g <;> simp [prefixWord_cons, instruction, TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount, TaylorQueryInstructions.gateCount,
      ih.1, ih.2.1, ih.2.2]

theorem compiled_resources {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) :
    adjointQueryCount (TaylorQueryInstructions.compile (prefixWord w word)) =
        adjointQueryCount (TaylorQueryInstructions.compile word) ∧
      adjointGateCount (TaylorQueryInstructions.compile (prefixWord w word)) =
        adjointGateCount (TaylorQueryInstructions.compile word) := by
  simp only [TaylorQueryInstructions.compiled_queryCount, TaylorQueryInstructions.compiled_gateCount,
    (prefixWord_counts w word).1, (prefixWord_counts w word).2.1,
    (prefixWord_counts w word).2.2, and_self]

/-- Proof coordinates for the same old physical source acting before appended
scratch. This definition is semantic and is never called by the finite producer. -/
noncomputable def matrixLift (N w : ℕ) (U : Matrix (Reg N) (Reg N) ℂ) :
    Matrix (Reg (N+w)) (Reg (N+w)) ℂ :=
  relabelGate (regAppendEquiv N w).symm
    (TensorGate U (1 : Matrix (Reg w) (Reg w) ℂ))

theorem matrixLift_one (N w : ℕ) : matrixLift N w 1 = 1 := by
  simp only [matrixLift, tensorGate_one, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]

theorem matrixLift_mul (N w : ℕ) (U V : Matrix (Reg N) (Reg N) ℂ) :
    matrixLift N w (U*V) = matrixLift N w U * matrixLift N w V := by
  simp only [matrixLift]
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, tensorGate_mul, Matrix.one_mul]

theorem matrixLift_adjoint (N w : ℕ) (U : Matrix (Reg N) (Reg N) ℂ) :
    matrixLift N w Uᴴ = (matrixLift N w U)ᴴ := by
  have h := Matrix.conjTranspose_reindex (regAppendEquiv N w).symm
    (regAppendEquiv N w).symm (TensorGate U (1 : Matrix (Reg w) (Reg w) ℂ))
  simpa only [matrixLift, relabelGate, tensorGate_conjTranspose, Matrix.conjTranspose_one] using h.symm

theorem matrixLift_unitary (N w : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ) :
    matrixLift N w U ∈ Matrix.unitaryGroup (Reg (N+w)) ℂ :=
  relabelGate_mem_unitary (tensorGate_unitary hU (Submonoid.one_mem _)) _

/-- The actual one-tag wire rename has the full matrix already proved by
the same-topic finite prefix lift; its spectator inputs are unrestricted. -/
theorem known_matrix {N : ℕ} (w : ℕ) (g : TaylorFiniteInstructions.Instruction N)
    (hg : reflectionGateLegal (TaylorFiniteInstructions.interpret g)) :
    reflectionGateMatrix (TaylorFiniteInstructions.interpret
      (TaylorInstructionEmbedding.rename (TaylorPrefixLift.prefixEmbedding N w) g)) =
      matrixLift N w (reflectionGateMatrix (TaylorFiniteInstructions.interpret g)) := by
  have hsingle : reflectionLegal ([g].map TaylorFiniteInstructions.interpret) := by
    intro t ht
    have he : t = TaylorFiniteInstructions.interpret g := by
      simpa only [List.map_cons, List.map_nil, List.mem_singleton] using ht
    subst t
    exact hg
  have h := TaylorPrefixLift.prefixWord_matrix w [g] hsingle
  simpa only [TaylorPrefixLift.prefixWord, TaylorInstructionEmbedding.renameWord,
    List.map_cons, List.map_nil, reflectionProgramMatrix, Matrix.one_mul, matrixLift] using h

theorem interpret_instruction {N : ℕ} (w : ℕ) (g : TaylorQueryInstructions.Instruction N)
    (hg : TaylorQueryInstructions.LegalInstruction g) :
    TaylorQueryInstructions.interpret (instruction w g) =
      phaseLiftStep (matrixLift N w) (TaylorQueryInstructions.interpret g) := by
  cases g with
  | known g => exact congrArg Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (known_matrix w g hg)
  | forward => rfl
  | backward => rfl

/-- Exact compiled list equality to Frozen's generic paid-word lift. A queried
matrix remains a forward/backward token, rather than a known gate macro. -/
theorem compile_prefixWord {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word) :
    TaylorQueryInstructions.compile (prefixWord w word) =
      phaseLiftWord (matrixLift N w) (TaylorQueryInstructions.compile word) := by
  unfold TaylorQueryInstructions.compile prefixWord phaseLiftWord
  rw [← List.map_reverse]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro g hg
  exact interpret_instruction w g (hw g (List.mem_reverse.mp hg))

/-- Whole-space matrix of the actual finite lifted query word, proved via
the exact Frozen fold transport. The original source U may be any matrix. -/
theorem prefixWord_matrix {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) :
    evaluate (matrixLift N w U) (TaylorQueryInstructions.compile (prefixWord w word)) =
      matrixLift N w (evaluate U (TaylorQueryInstructions.compile word)) := by
  rw [compile_prefixWord w word hw]
  exact phaseLiftWord_evaluate (matrixLift N w) (matrixLift_one N w)
    (matrixLift_mul N w) (matrixLift_adjoint N w) U (TaylorQueryInstructions.compile word)

theorem prefixWord_coordinates {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) :
    relabelGate (regAppendEquiv N w)
      (evaluate (matrixLift N w U) (TaylorQueryInstructions.compile (prefixWord w word))) =
      TensorGate (evaluate U (TaylorQueryInstructions.compile word))
        (1 : Matrix (Reg w) (Reg w) ℂ) := by
  rw [prefixWord_matrix w word hw U, matrixLift]
  exact relabelGate_relabelGate (regAppendEquiv N w).symm _

/-- An actual ambient source is interpreted as the same old-wire source with
identity spectators. This access equality is explicit and is not manufactured. -/
theorem evaluate_supplied_source {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) (Q : Matrix (Reg (N+w)) (Reg (N+w)) ℂ)
    (hsource : Q = matrixLift N w U) :
    evaluate Q (TaylorQueryInstructions.compile (prefixWord w word)) =
      matrixLift N w (evaluate U (TaylorQueryInstructions.compile word)) := by
  rw [hsource]
  exact prefixWord_matrix w word hw U

/-- Any joint old-register/spectator state receives the full tensor operator,
including entangled states and dirty or coherent scratch. -/
theorem prefixWord_joint_action {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N × Reg w)) :
    ApplyGate (evaluate (matrixLift N w U)
      (TaylorQueryInstructions.compile (prefixWord w word)))
      (relabelState (regAppendEquiv N w).symm ψ) =
      relabelState (regAppendEquiv N w).symm
        (ApplyGate (TensorGate (evaluate U (TaylorQueryInstructions.compile word))
          (1 : Matrix (Reg w) (Reg w) ℂ)) ψ) := by
  rw [prefixWord_matrix w word hw U, matrixLift, applyGate_relabelGate]

/-- State embedding that appends exactly w clean physical scratch wires. -/
noncomputable def cleanEmbed (N w : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) : Qatlib.Foundations.PureStateMath.QState (Reg (N+w)) :=
  relabelState (regAppendEquiv N w).symm (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket (ZeroStr w)))

/-- Concrete rectangular matrix of the same clean embedding J. -/
noncomputable def cleanFrame (N w : ℕ) : Matrix (Reg (N+w)) (Reg N) ℂ :=
  Matrix.of (fun z x => Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv N w).symm (x,ZeroStr w)) z)

theorem cleanFrame_mulVec (N w : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    cleanFrame N w *ᵥ ψ = cleanEmbed N w ψ := by
  let e := regAppendEquiv N w
  funext z
  have he (x : Reg N) : z = e.symm (x,ZeroStr w) ↔
      x = (e z).1 ∧ (e z).2 = ZeroStr w := by
    constructor
    · intro h
      have h' : e z = (x,ZeroStr w) := by rw [h, Equiv.apply_symm_apply]
      exact ⟨(congrArg Prod.fst h').symm, congrArg Prod.snd h'⟩
    · rintro ⟨hx,hz⟩
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext hx.symm hz
  simp only [cleanFrame, Matrix.of_apply, Matrix.mulVec, dotProduct,
    cleanEmbed, relabelState, Function.comp_apply, Equiv.symm_symm, TensorState, Qatlib.Foundations.PureStateMath.Ket]
  change (∑ x : Reg N, (if z = e.symm (x,ZeroStr w) then (1:ℂ) else 0)*ψ x) =
    ψ (e z).1 * (if (e z).2 = ZeroStr w then (1:ℂ) else 0)
  simp_rw [he]
  by_cases hz : (e z).2 = ZeroStr w <;> simp [hz]

theorem cleanFrame_isometry (N w : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (cleanFrame N w) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cleanFrame, Matrix.of_apply]
  have hs (z : Reg (N+w)) :
      star (Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv N w).symm (i,ZeroStr w)) z) =
        Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv N w).symm (i,ZeroStr w)) z := by simp [Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [hs]
  unfold Qatlib.Foundations.PureStateMath.Ket
  rw [sum_fiber_mul_left]
  by_cases hij : i=j
  · subst j
    simp
  · have hne : (regAppendEquiv N w).symm (i,ZeroStr w) ≠
        (regAppendEquiv N w).symm (j,ZeroStr w) := by
      intro h
      exact hij (congrArg Prod.fst ((regAppendEquiv N w).symm.injective h))
    simp only [hne, if_false, Matrix.one_apply_ne hij]

theorem clean_action {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ApplyGate (evaluate (matrixLift N w U)
      (TaylorQueryInstructions.compile (prefixWord w word))) (cleanEmbed N w ψ) =
      cleanEmbed N w (ApplyGate (evaluate U (TaylorQueryInstructions.compile word)) ψ) := by
  rw [prefixWord_matrix w word hw U]
  simp only [matrixLift, cleanEmbed]
  rw [applyGate_relabelGate, applyGate_tensorGate, applyGate_one]

/-- J intertwines the entire actual lifted matrix and the original body. -/
theorem clean_intertwining {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) :
    evaluate (matrixLift N w U) (TaylorQueryInstructions.compile (prefixWord w word)) *
        cleanFrame N w =
      cleanFrame N w * evaluate U (TaylorQueryInstructions.compile word) := by
  ext z x
  have h := clean_action w word hw U (Qatlib.Foundations.PureStateMath.Ket x)
  rw [← cleanFrame_mulVec, ← cleanFrame_mulVec] at h
  have hz := congrFun h z
  simpa [ApplyGate, Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket] using hz

/-- Even if the unused source is not unitary, a unitary old body remains
unitary after appending spectators. The full matrix identity was already proved. -/
theorem prefixWord_unitary_of_body {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ)
    (hbody : evaluate U (TaylorQueryInstructions.compile word) ∈ Matrix.unitaryGroup (Reg N) ℂ) :
    evaluate (matrixLift N w U) (TaylorQueryInstructions.compile (prefixWord w word)) ∈
      Matrix.unitaryGroup (Reg (N+w)) ℂ := by
  rw [prefixWord_matrix w word hw U]
  exact matrixLift_unitary N w _ hbody

theorem prefixWord_unitary {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ) :
    evaluate (matrixLift N w U) (TaylorQueryInstructions.compile (prefixWord w word)) ∈
      Matrix.unitaryGroup (Reg (N+w)) ℂ :=
  prefixWord_unitary_of_body w word hw U (TaylorQueryInstructions.evaluate_unitary word hw U hU)

end QuantumAlgorithmResearch.DenseHistory.TaylorQueryPrefixLift

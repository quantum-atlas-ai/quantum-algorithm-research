module

public import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
public import Qatlib.Concepts.SpinorSampling.FiniteExecution.MeasuredReset
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeCachedDataInput
import Lean.Elab.Tactic.Omega

/-! # Physical words for flagged preparation

The oracle slots use a single arbitrary data-register unitary and its adjoint.
The remaining instructions are addressed H, X, T, T-adjoint and CNOT letters.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open Matrix
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SpinorSampling.FiniteExecution.MeasuredReset
open Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

/-- Classify native instructions by the part of the trial that emits them. -/
inductive Role where
  | body | sourceReflection | successReflection | reset
  deriving DecidableEq

/-- One addressed native gate or one uncontrolled call to the input oracle. -/
inductive Opcode (q : ℕ) where
  | gate (role : Role) (g : NativeGate (Fin q))
  | x (role : Role) (w : Fin q)
  | inputF
  | inputB

/-- A chronological word on the same physical register throughout a trial. -/
abbrev Word (q : ℕ) := List (Opcode q)

/-- The oracle acts only on the data factor of a specified physical layout. -/
noncomputable def dataOracle {A I : Type*} [DecidableEq A] {q : ℕ}
    (layout : A × I ≃ Reg q) (U : Matrix I I ℂ) : Matrix (Reg q) (Reg q) ℂ :=
  relabelGate layout (TensorGate (1 : Matrix A A ℂ) U)

/-- The physical oracle is unitary for every completion of the data oracle. -/
theorem dataOracle_unitary {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    [DecidableEq I] {q : ℕ} (layout : A × I ≃ Reg q) (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    dataOracle layout U ∈ Matrix.unitaryGroup (Reg q) ℂ :=
  (relabelGate_mem_unitaryGroup layout _).2 (tensorGate_unitary (Submonoid.one_mem _) hU)

/-- Applying the lifted adjoint really undoes the lifted forward action. -/
theorem dataOracle_adjoint {A I : Type*} [DecidableEq A] {q : ℕ}
    (layout : A × I ≃ Reg q) (U : Matrix I I ℂ) :
    dataOracle layout Uᴴ = (dataOracle layout U)ᴴ := by
  have hk := tensorGate_conjTranspose (1 : Matrix A A ℂ) U
  rw [Matrix.conjTranspose_one] at hk
  unfold dataOracle
  rw [← hk]
  rfl

/-- The interpreter uses exactly the recorded gate or input-oracle direction. -/
noncomputable def opcodeMatrix {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) :
    Opcode q → Matrix (Reg q) (Reg q) ℂ
  | .gate _ g => reflectionGateMatrix (nativeMatrix g)
  | .x _ w => finiteCodeMatrix q (.x w.val)
  | .inputF => U
  | .inputB => Uᴴ

/-- The physical schedule in matrix form, for use with the Public circuit interpreter. -/
noncomputable def realizedCircuit {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (word : Word q) :
    Circuit (Reg q) := word.map (fun op => Step.gate (opcodeMatrix U op))

/-- Run the same chronological word on any supplied state of the physical register. -/
noncomputable def executeWord {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (word : Word q)
    (x : QState (Reg q)) : QState (Reg q) := Run 1 (realizedCircuit U word) x

/-- Concatenating instructions continues the same physical run. -/
theorem executeWord_append {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (v w : Word q)
    (x : QState (Reg q)) : executeWord U (v ++ w) x = executeWord U w (executeWord U v x) := by
  simp only [executeWord, realizedCircuit, List.map_append, run_append]

/-- A CNOT is legal exactly on distinct wires. The other native letters have one address. -/
def opcodeLegal {q : ℕ} : Opcode q → Prop
  | .gate _ (.cx a b) => a ≠ b
  | _ => True

/-- The interpretation of every legal instruction is a unitary matrix. -/
theorem opcodeMatrix_unitary {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg q) ℂ) (op : Opcode q) (h : opcodeLegal op) :
    opcodeMatrix U op ∈ Matrix.unitaryGroup (Reg q) ℂ := by
  cases op with
  | inputF => exact hU
  | inputB => exact conjTranspose_mem_unitaryGroup hU
  | x _ w => exact finiteCodeMatrix_unitary q (.x w.val) (by simp [finiteCodeLegal, w.isLt])
  | gate role g =>
    apply reflectionGateMatrix_mem_unitary
    cases g with
    | h w => exact hadamard_unitary
    | t w => exact tGate_mem_unitary
    | tdg w => exact tGateAdj_mem_unitary
    | cx a b => exact h

/-- Normalized input has total Born mass one after the actual word. -/
theorem executeWord_normalized {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg q) ℂ) (word : Word q)
    (hw : ∀ op ∈ word, opcodeLegal op) {x : QState (Reg q)} (hx : Normalized x) :
    Normalized (executeWord U word x) := by
  apply normalized_run 1 (Submonoid.one_mem _) (realizedCircuit U word) _ hx
  intro V hV
  obtain ⟨op, hop, he⟩ := List.mem_map.mp hV
  cases he
  exact opcodeMatrix_unitary U hU op (hw op hop)

/-- Distinct event counters can be read from the same word. -/
inductive QuantumCounter where
  | forward | adjoint | native | sourceReflection | successReflection | recovery
  deriving DecidableEq

/-- Count one actual dispatch for the indicated direction or kind of native gate. -/
def opcodeCharge {q : ℕ} (c : QuantumCounter) (op : Opcode q) : ℕ :=
  match c, op with
  | .forward, .inputF | .adjoint, .inputB => 1
  | .native, .gate _ _ => 1
  | .native, .x _ _ => 1
  | .sourceReflection, .gate .sourceReflection _ => 1
  | .sourceReflection, .x .sourceReflection _ => 1
  | .successReflection, .gate .successReflection _ => 1
  | .successReflection, .x .successReflection _ => 1
  | .recovery, .gate .reset _ => 1
  | .recovery, .x .reset _ => 1
  | _, _ => 0

/-- Project one count from the actual instructions, including expanded reflection gates. -/
def quantumCharge {q : ℕ} (c : QuantumCounter) (word : Word q) : ℕ :=
  (word.map (opcodeCharge c)).sum

/-- Executing two word segments adds their charges in each counter. -/
theorem quantumCharge_append {q : ℕ} (c : QuantumCounter) (v w : Word q) :
    quantumCharge c (v ++ w) = quantumCharge c v + quantumCharge c w := by
  simp [quantumCharge, List.sum_append]

/-- Each physical instruction pays either one oracle call or one native gate. -/
theorem quantumCharge_partition {q : ℕ} (word : Word q) :
    quantumCharge .forward word + quantumCharge .adjoint word + quantumCharge .native word =
      word.length := by
  induction word with
  | nil => rfl
  | cons op word ih =>
    cases op <;> simp only [quantumCharge, List.map_cons, List.sum_cons, List.length_cons,
      opcodeCharge] at ih ⊢ <;> omega

/-- A measured one is cleared by the six H/T gates of the Public reset program. -/
def recoveryWord {q : ℕ} : List (Fin q) → Reg q → Word q
  | [], _ => []
  | w :: ws, z =>
    (if z w then [.gate .reset (.h w), .gate .reset (.t w), .gate .reset (.t w),
      .gate .reset (.t w), .gate .reset (.t w), .gate .reset (.h w)] else []) ++
      recoveryWord ws (Function.update z w false)

/-- The counted recovery word is the actual Public measurement-controlled circuit. -/
theorem recoveryWord_circuit {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ)
    (ws : List (Fin q)) (z : Reg q) :
    realizedCircuit U (recoveryWord ws z) = measuredClearProgram ws z := by
  induction ws generalizing z with
  | nil => rfl
  | cons w ws ih =>
    rw [recoveryWord, measuredClearProgram]
    have ha (a b : Word q) : realizedCircuit U (a ++ b) =
        realizedCircuit U a ++ realizedCircuit U b := List.map_append
    rw [ha, ih]
    cases h : z w <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, measuredResetProgram] <;> rfl

/-- Measuring a rejected register and applying its recorded recovery word restores the source. -/
theorem recoveryWord_zero {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (z : Reg q) :
    executeWord U (recoveryWord (List.finRange q) z) (Ket z) = Ket (ZeroStr q) := by
  rw [executeWord, recoveryWord_circuit, measuredClearProgram_basis]
  congr 1
  funext w
  simp [measuredClearBits_apply, ZeroStr]

/-- The unitary actually enacted by the recorded word, with its first instruction applied first. -/
noncomputable def wordMatrix {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (word : Word q) :
    Matrix (Reg q) (Reg q) ℂ := finiteInputWordMatrix (word.map (opcodeMatrix U))

/-- The chronological word and its matrix have the same effect on every physical input. -/
theorem executeWord_matrix {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (word : Word q)
    (x : QState (Reg q)) : executeWord U word x = wordMatrix U word *ᵥ x := by
  simpa only [executeWord, realizedCircuit, wordMatrix, List.map_map, Function.comp_def] using
    finiteInputWord_run (word.map (opcodeMatrix U)) 1 x

/-- Appending a represented physical word multiplies on the left by the new segment. -/
theorem wordMatrix_append {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (v w : Word q) :
    wordMatrix U (v ++ w) = wordMatrix U w * wordMatrix U v := by
  simp only [wordMatrix, List.map_append, finiteInputWordMatrix_append]

/-- Reverse the direction of an oracle call and take the native adjoint of an addressed gate. -/
def adjointOpcode {q : ℕ} : Opcode q → Opcode q
  | .gate r (.t w) => .gate r (.tdg w)
  | .gate r (.tdg w) => .gate r (.t w)
  | .gate r g => .gate r g
  | .x r w => .x r w
  | .inputF => .inputB
  | .inputB => .inputF

/-- Reverse both chronological order and the direction of the gates and input calls. -/
def adjointWord {q : ℕ} (word : Word q) : Word q := word.reverse.map adjointOpcode

/-- A single-wire axial rotation has adjoint angle of opposite sign. -/
private theorem localRotation_adjoint (θ : ℝ) : (Rz θ)ᴴ = Rz (-θ) := by
  rw [Rz, Matrix.diagonal_conjTranspose, Rz]
  congr 1
  funext b
  cases b
  · simp
  · change star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((-θ : ℝ) * Complex.I)
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp

/-- Every legal native or oracle adjoint opcode enacts the conjugate-transpose matrix. -/
theorem adjointOpcode_matrix {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (op : Opcode q)
    (h : opcodeLegal op) : opcodeMatrix U (adjointOpcode op) = (opcodeMatrix U op)ᴴ := by
  cases op with
  | inputF => rfl
  | inputB => exact (Matrix.conjTranspose_conjTranspose U).symm
  | x r w =>
    simpa [adjointOpcode, opcodeMatrix, finiteCodeAdjoint] using
      (finiteCodeAdjoint_spec q (.x w.val) (by simp [finiteCodeLegal, w.isLt])).2
  | gate r g =>
    cases g with
    | h w => simp [adjointOpcode, opcodeMatrix, nativeMatrix, reflectionGateMatrix,
        wireGate_conjTranspose, hadamard_conjTranspose]
    | t w => simp [adjointOpcode, opcodeMatrix, nativeMatrix, reflectionGateMatrix,
        wireGate_conjTranspose, tGate, tGateAdj, localRotation_adjoint]
    | tdg w => simp [adjointOpcode, opcodeMatrix, nativeMatrix, reflectionGateMatrix,
        wireGate_conjTranspose, tGate, tGateAdj, localRotation_adjoint]
    | cx c t => exact reflectionGateAdjoint_matrix (nativeMatrix (.cx c t)) h

/-- Reversing a legal word implements its true adjoint, including the full input unitary. -/
theorem adjointWord_matrix {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (word : Word q)
    (hword : ∀ op ∈ word, opcodeLegal op) : wordMatrix U (adjointWord word) = (wordMatrix U word)ᴴ := by
  induction word with
  | nil => simp [adjointWord, wordMatrix, finiteInputWordMatrix]
  | cons op word ih =>
    have he : adjointWord (op :: word) = adjointWord word ++ [adjointOpcode op] := by
      simp [adjointWord, List.reverse_cons]
    have hw : wordMatrix U (op :: word) = wordMatrix U word * opcodeMatrix U op := by
      simp [wordMatrix, finiteInputWordMatrix, List.reverse_cons, List.prod_append]
    have hs : wordMatrix U [adjointOpcode op] = opcodeMatrix U (adjointOpcode op) := by
      simp [wordMatrix, finiteInputWordMatrix]
    rw [he, wordMatrix_append, hs, ih (fun g hg => hword g (List.mem_cons_of_mem _ hg)),
      adjointOpcode_matrix U op (hword op List.mem_cons_self), hw, Matrix.conjTranspose_mul]

/-- An amplification block marks success, undoes the prepared word, reflects about the
known source, and then reruns the same prepared word. Reflections are lists of native gates. -/
def amplificationBlock {q : ℕ} (prepare : Word q)
    (source mark : List (NativeGate (Fin q))) : Word q :=
  mark.map (.gate .successReflection) ++ adjointWord prepare ++
    source.map (.gate .sourceReflection) ++ prepare

/-- Put an actual initial preparation and the requested number of coherent iterations on the wire. -/
def amplifiedWord {q : ℕ} (prepare : Word q) (source mark : List (NativeGate (Fin q))) : ℕ → Word q
  | 0 => prepare
  | k + 1 => amplifiedWord prepare source mark k ++ amplificationBlock prepare source mark

/-- The realized block has the exact amplitude-amplification product of its native matrices. -/
theorem amplificationBlock_matrix {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) (prepare : Word q)
    (source mark : List (NativeGate (Fin q))) (hprepare : ∀ g ∈ prepare, opcodeLegal g) :
    wordMatrix U (amplificationBlock prepare source mark) =
      wordMatrix U prepare * wordMatrix U (source.map (.gate .sourceReflection)) *
        (wordMatrix U prepare)ᴴ * wordMatrix U (mark.map (.gate .successReflection)) := by
  simp only [amplificationBlock, wordMatrix_append, adjointWord_matrix U prepare hprepare, mul_assoc]

/-- Resource counters of a physical amplified word are those of its actual preparation plus
one expanded physical block per chosen iteration. -/
theorem amplifiedWord_charge {q : ℕ} (prepare : Word q) (source mark : List (NativeGate (Fin q)))
    (r : ℕ) (counter : QuantumCounter) :
    quantumCharge counter (amplifiedWord prepare source mark r) = quantumCharge counter prepare +
      r * quantumCharge counter (amplificationBlock prepare source mark) := by
  induction r with
  | zero => simp [amplifiedWord]
  | succ r ih => simp [amplifiedWord, quantumCharge_append, ih, Nat.succ_mul, Nat.add_assoc]

/-- An adjoint swaps the two input-query counters and preserves the native counters. -/
def adjointCounter : QuantumCounter → QuantumCounter
  | .forward => .adjoint
  | .adjoint => .forward
  | c => c

/-- Each actual adjoint instruction pays the original instruction with the reversed counter. -/
private theorem adjointOpcode_charge {q : ℕ} (op : Opcode q) (c : QuantumCounter) :
    opcodeCharge c (adjointOpcode op) = opcodeCharge (adjointCounter c) op := by
  cases op with
  | inputF => cases c <;> rfl
  | inputB => cases c <;> rfl
  | x r w => cases r <;> cases c <;> rfl
  | gate r g => cases r <;> cases g <;> cases c <;> rfl

/-- Actual reversal and conjugation swap the accumulated directional call counts. -/
theorem adjointWord_charge {q : ℕ} (word : Word q) (c : QuantumCounter) :
    quantumCharge c (adjointWord word) = quantumCharge (adjointCounter c) word := by
  induction word with
  | nil => rfl
  | cons op word ih =>
    have h : adjointWord (op :: word) = adjointWord word ++ [adjointOpcode op] := by
      simp [adjointWord, List.reverse_cons]
    rw [h, quantumCharge_append, ih]
    simp [quantumCharge, adjointOpcode_charge, Nat.add_comm]

/-- With one input query in the prepared word, the emitted amplified physical trace uses
exactly `r + 1` forward and `r` adjoint calls, and pays every addressed reflection gate. -/
theorem amplifiedWord_singlePreparation_counts {q : ℕ}
    (body source mark : List (NativeGate (Fin q))) (r : ℕ) :
    let prep : Word q := .inputF :: body.map (.gate .body)
    let word := amplifiedWord prep source mark r
    quantumCharge .forward word = r + 1 ∧ quantumCharge .adjoint word = r ∧
      quantumCharge .sourceReflection word = r * source.length ∧
      quantumCharge .successReflection word = r * mark.length := by
  simp only [amplifiedWord_charge, amplificationBlock, quantumCharge_append,
    adjointWord_charge, adjointCounter]
  simp [quantumCharge, opcodeCharge, List.map_map, Function.comp_def, List.map_const',
    Nat.add_comm]

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

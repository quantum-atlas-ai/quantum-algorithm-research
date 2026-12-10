module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionLCUShared
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalZeroReflection

/-! # Paid native reflections on the physical measured-controller register -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open Matrix
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open ThreeTerm

/-- The resource counter that charges a gate emitted by the designated part of a shot. -/
@[expose] def counterOfRole : Role → QuantumCounter
  | .body => .native
  | .sourceReflection => .sourceReflection
  | .successReflection => .successReflection
  | .reset => .recovery

private def setGateRole {q : ℕ} (role : Role) : Opcode q → Opcode q
  | .gate _ g => .gate role g
  | .x _ w => .x role w
  | .inputF => .inputF
  | .inputB => .inputB

/-- Setting a gate's cost role leaves its physical matrix unchanged. -/
private theorem setGateRole_matrix {q : ℕ} (role : Role)
    (B : Matrix (Reg q) (Reg q) ℂ) (op : Opcode q) :
    opcodeMatrix B (setGateRole role op) = opcodeMatrix B op := by
  cases op <;> rfl

/-- Recording the role leaves address legality unchanged. -/
private theorem setGateRole_legal {q : ℕ} (role : Role) (op : Opcode q) :
    opcodeLegal (setGateRole role op) ↔ opcodeLegal op := by
  cases op with
  | gate _ g => cases g <;> rfl
  | x | inputF | inputB => rfl

/-- Every known instruction is paid in its assigned category. -/
private theorem setGateRole_charge {q : ℕ} (role : Role) (op : Opcode q) :
    opcodeCharge (counterOfRole role) (setGateRole role op) = opcodeCharge .native op := by
  cases role <;> cases op <;> rfl

/-- A forward or adjoint query counter is unaffected by setting the gate role. -/
private theorem setGateRole_queries {q : ℕ} (role : Role) (op : Opcode q) :
    opcodeCharge .forward (setGateRole role op) = opcodeCharge .forward op ∧
      opcodeCharge .adjoint (setGateRole role op) = opcodeCharge .adjoint op := by
  cases op <;> exact ⟨rfl, rfl⟩

/-- Decode a known gate sequence directly into the physical word with its specified paid role. -/
def reflectionBody (q : ℕ) (role : Role) (codes : List FiniteGateCode) : Option (Word q) :=
  (decodeSharedBody q codes).map (List.map (setGateRole role))

/-- Role assignment preserves the original gate sequence and assigns every gate its cost. -/
theorem reflectionBody_semantics {q : ℕ} (role : Role) (codes : List FiniteGateCode)
    (h : finiteWordLegal q codes = true) :
    ∃ word, reflectionBody q role codes = some word ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      (∀ B, realizedCircuit B word = finiteCodeCircuit q codes) ∧
      quantumCharge .forward word = 0 ∧ quantumCharge .adjoint word = 0 ∧
      quantumCharge (counterOfRole role) word = codes.length := by
  obtain ⟨body, hd, hl, hc, hf, ha, hn⟩ := decodeSharedBody_legalWord codes h
  refine ⟨body.map (setGateRole role), by simp [reflectionBody, hd], ?_, ?_, ?_, ?_, ?_⟩
  · intro op hop
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hop
    exact (setGateRole_legal role g).2 (hl g hg)
  · intro B
    simpa only [realizedCircuit, List.map_map, Function.comp_def, setGateRole_matrix] using hc B
  · simpa only [quantumCharge, List.map_map, Function.comp_def,
      (setGateRole_queries role _).1] using hf
  · simpa only [quantumCharge, List.map_map, Function.comp_def,
      (setGateRole_queries role _).2] using ha
  · simpa only [quantumCharge, List.map_map, Function.comp_def, setGateRole_charge] using hn

/-- The explicit zero-pattern reflection has the same measured-controller semantics and
cost for a source pattern or a success-label pattern. Clean scratch is restored coherently. -/
theorem physicalZeroReflection {q : ℕ} (role : Role) (cs : List (Fin q))
    (flag : Fin q) (ws : List (Fin q)) (hn : (cs ++ flag :: ws).Nodup)
    (hlen : cs.length ≤ ws.length + 2) :
    ∃ word, reflectionBody q role (thermalZeroReflection cs flag ws) = some word ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      (∀ B (ψ : QState (Reg q)),
        (∀ x, (¬(x flag = false ∧ ∀ w ∈ ws, x w = false)) → ψ x = 0) →
        executeWord B word ψ = fun x =>
          (if ∀ c ∈ cs, x c = false then (-1 : ℂ) else 1) * ψ x) ∧
      quantumCharge .forward word = 0 ∧ quantumCharge .adjoint word = 0 ∧
      quantumCharge (counterOfRole role) word =
        2 * (2 * cs.length + (if cs.length ≤ 1 then 1 else 15 * (2 * cs.length - 3))) + 4 := by
  obtain ⟨word, hd, hl, hc, hf, ha, hcost⟩ := reflectionBody_semantics role _
    (thermalZeroReflection_legal cs flag ws hn hlen)
  have hlenWord := (thermalZeroReflection_cost cs flag ws hlen).1
  rw [(finiteCodeCircuit_counts q _).2] at hlenWord
  refine ⟨word, hd, hl, ?_, hf, ha, hcost.trans hlenWord⟩
  intro B ψ hψ
  simpa only [executeWord, hc B] using thermalZeroReflection_uniform cs flag ws hn hlen ψ hψ

/-- Reuse the literal adjoint of preparation between the two actual reflection words. -/
@[expose] def physicalAmplificationBlock {q : ℕ} (prepare source mark : Word q) : Word q :=
  mark ++ adjointWord prepare ++ source ++ prepare

/-- Emit a preparation and the requested number of paid amplification blocks. -/
@[expose] def amplifiedPhysicalWord {q : ℕ} (prepare source mark : Word q) : ℕ → Word q
  | 0 => prepare
  | r + 1 => amplifiedPhysicalWord prepare source mark r ++
      physicalAmplificationBlock prepare source mark

/-- The expanded physical iterate uses the actual preparation matrix and its true adjoint. -/
theorem physicalAmplificationBlock_matrix {q : ℕ} (B : Matrix (Reg q) (Reg q) ℂ)
    (prepare source mark : Word q) (h : ∀ op ∈ prepare, opcodeLegal op) :
    wordMatrix B (physicalAmplificationBlock prepare source mark) =
      wordMatrix B prepare * wordMatrix B source *
        (wordMatrix B prepare)ᴴ * wordMatrix B mark := by
  simp only [physicalAmplificationBlock, wordMatrix_append, adjointWord_matrix B prepare h, mul_assoc]

/-- Every counter comes from the same emitted word, including the two reflection costs. -/
theorem amplifiedPhysicalWord_charge {q : ℕ} (prepare source mark : Word q) (r : ℕ)
    (counter : QuantumCounter) :
    quantumCharge counter (amplifiedPhysicalWord prepare source mark r) =
      quantumCharge counter prepare +
        r * (quantumCharge counter mark + quantumCharge (adjointCounter counter) prepare +
          quantumCharge counter source + quantumCharge counter prepare) := by
  induction r with
  | zero => simp [amplifiedPhysicalWord]
  | succ r ih =>
    rw [amplifiedPhysicalWord, quantumCharge_append, ih, Nat.succ_mul]
    simp only [physicalAmplificationBlock, quantumCharge_append, adjointWord_charge, Nat.add_assoc]

/-- The measured controller executes the iterate of the expanded reflection matrices on the
original prepared state, using the same word as the resource counters. -/
theorem amplifiedPhysicalWord_run {q : ℕ} (B : Matrix (Reg q) (Reg q) ℂ)
    (prepare source mark : Word q) (h : ∀ op ∈ prepare, opcodeLegal op)
    (r : ℕ) (ψ : QState (Reg q)) :
    executeWord B (amplifiedPhysicalWord prepare source mark r) ψ =
      (wordMatrix B prepare * wordMatrix B source *
        (wordMatrix B prepare)ᴴ * wordMatrix B mark) ^ r *ᵥ executeWord B prepare ψ := by
  induction r with
  | zero => simp [amplifiedPhysicalWord]
  | succ r ih =>
    rw [amplifiedPhysicalWord, executeWord_append, ih, pow_succ',
      ← Matrix.mulVec_mulVec]
    exact (executeWord_matrix B _ _).trans
      (congrArg (fun M => M *ᵥ _) (physicalAmplificationBlock_matrix B prepare source mark h))

/-- An adjoint native or oracle instruction remains legal at the same addresses. -/
private theorem adjointOpcode_legal {q : ℕ} (op : Opcode q) (h : opcodeLegal op) :
    opcodeLegal (adjointOpcode op) := by
  cases op with
  | gate _ g => cases g <;> exact h
  | x => trivial
  | inputF => trivial
  | inputB => trivial

/-- Amplification repeats only legal reflections, preparation and its literal inverse. -/
theorem amplifiedPhysicalWord_legal {q : ℕ} (prepare source mark : Word q)
    (hp : ∀ op ∈ prepare, opcodeLegal op)
    (hs : ∀ op ∈ source, opcodeLegal op)
    (hm : ∀ op ∈ mark, opcodeLegal op) (r : ℕ) :
    ∀ op ∈ amplifiedPhysicalWord prepare source mark r, opcodeLegal op := by
  have hblock : ∀ op ∈ physicalAmplificationBlock prepare source mark, opcodeLegal op := by
    intro op h
    simp only [physicalAmplificationBlock, List.mem_append, adjointWord, List.mem_map] at h
    rcases h with ((h | ⟨g, hg, rfl⟩) | h) | h
    · exact hm op h
    · exact adjointOpcode_legal _ (hp g (List.mem_reverse.mp hg))
    · exact hs op h
    · exact hp op h
  induction r with
  | zero => exact hp
  | succ r ih =>
    intro op h
    rcases List.mem_append.mp h with h | h
    · exact ih op h
    · exact hblock op h

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionLCUNative
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionCache

/-! # Three-term LCU with the same physical instructions as the retry controller -/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

open Matrix
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

variable {q : ℕ}

/-- Translate a bounded physical address to its serializable gate code. -/
@[expose] def addressedCode : NativeGate (Fin q) → FiniteGateCode
  | .h w => .h w.val
  | .t w => .t w.val
  | .tdg w => .tdg w.val
  | .cx c t => .cx c.val t.val

private def addressAdjoint : NativeGate (Fin q) → NativeGate (Fin q)
  | .h w => .h w
  | .t w => .tdg w
  | .tdg w => .t w
  | .cx c t => .cx c t

/-- Reversing a gate before serialization gives its serializable adjoint. -/
private theorem addressedCode_adjoint (g : NativeGate (Fin q)) :
    addressedCode (addressAdjoint g) = finiteCodeAdjoint (addressedCode g) := by
  cases g <;> rfl

/-- Compose the physical PREPARE and phased SELECT gates with the literal inverse preparation. -/
def addressedBody (prep selection : List (NativeGate (Fin q))) : List (NativeGate (Fin q)) :=
  prep ++ selection ++ prep.reverse.map addressAdjoint

/-- The exact native gate list serializes to the same word used by the physical cache code. -/
theorem addressedBody_codes (prep selection : List (NativeGate (Fin q))) :
    (addressedBody prep selection).map addressedCode =
      nativeBlockWord (prep.map addressedCode) (selection.map addressedCode) := by
  simp only [addressedBody, nativeBlockWord, finiteWordAdjoint, List.map_append, List.map_map,
    ← List.map_reverse, Function.comp_def, addressedCode_adjoint]

/-- The comparator runs an uncontrolled query on the same input oracle as the main algorithm. -/
@[expose] def sharedNativeAttempt (prep selection : List (NativeGate (Fin q))) : Word q :=
  .inputF :: (addressedBody prep selection).map (.gate .body)

/-- One forward input call and the precise serializable gate count are read from the same retry
controller instructions used to run this attempt. -/
theorem sharedNativeAttempt_counts (prep selection : List (NativeGate (Fin q))) :
    quantumCharge .forward (sharedNativeAttempt prep selection) = 1 ∧
    quantumCharge .adjoint (sharedNativeAttempt prep selection) = 0 ∧
    quantumCharge .native (sharedNativeAttempt prep selection) =
      2 * prep.length + selection.length := by
  simp [sharedNativeAttempt, addressedBody, quantumCharge, opcodeCharge, List.map_map,
    Function.comp_def, List.map_const', two_mul, Nat.add_assoc,
    Nat.add_comm]

/-- Serialized address legality also licenses every opcode in the measured retry interpreter. -/
theorem sharedNativeAttempt_legal (prep selection : List (NativeGate (Fin q)))
    (hp : finiteWordLegal q (prep.map addressedCode) = true)
    (hs : finiteWordLegal q (selection.map addressedCode) = true) :
    ∀ op ∈ sharedNativeAttempt prep selection, opcodeLegal op := by
  have hlegal : finiteWordLegal q ((addressedBody prep selection).map addressedCode) = true := by
    rw [addressedBody_codes]
    exact nativeBlockWord_legal q (prep.map addressedCode) (selection.map addressedCode) hp hs
  intro op hop
  change op ∈ Opcode.inputF :: (addressedBody prep selection).map (Opcode.gate .body) at hop
  rcases List.mem_cons.mp hop with he | he
  · subst op
    trivial
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    have hgate := (List.all_eq_true.mp hlegal) _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
    cases g with
    | h w => trivial
    | t w => trivial
    | tdg w => trivial
    | cx c t =>
      have hct : c.val ≠ t.val := by
        simpa [addressedCode, finiteCodeLegal, c.isLt, t.isLt] using hgate
      exact fun heq => hct (congrArg Fin.val heq)

/-- Both physical interpreters assign exactly the same matrices to valid serialized gates. -/
private theorem addressedCode_matrix (B : Matrix (Reg q) (Reg q) ℂ) (g : NativeGate (Fin q))
    (hg : finiteCodeLegal q (addressedCode g) = true) :
    finiteCodeMatrix q (addressedCode g) = opcodeMatrix B (.gate .body g) := by
  cases g with
  | h w => simp [addressedCode, finiteCodeMatrix, opcodeMatrix, nativeMatrix, reflectionGateMatrix, w.isLt]
  | t w => simp [addressedCode, finiteCodeMatrix, opcodeMatrix, nativeMatrix, reflectionGateMatrix, w.isLt]
  | tdg w => simp [addressedCode, finiteCodeMatrix, opcodeMatrix, nativeMatrix, reflectionGateMatrix, w.isLt]
  | cx c t =>
    have hct : c.val ≠ t.val := by simpa [addressedCode, finiteCodeLegal, c.isLt, t.isLt] using hg
    simp [addressedCode, finiteCodeMatrix, opcodeMatrix, nativeMatrix, reflectionGateMatrix,
      c.isLt, t.isLt, hct]

/-- The shared physical attempt and the cache-decoded attempt act equally for every oracle
completion and every source state. -/
theorem sharedNativeAttempt_execute (B : Matrix (Reg q) (Reg q) ℂ) (source : QState (Reg q))
    (prep selection : List (NativeGate (Fin q)))
    (hp : finiteWordLegal q (prep.map addressedCode) = true)
    (hs : finiteWordLegal q (selection.map addressedCode) = true) :
    executeWord B (sharedNativeAttempt prep selection) source =
      Run B (nativeAttemptCircuit q (prep.map addressedCode) (selection.map addressedCode)) source := by
  have hlegal := nativeBlockWord_legal q (prep.map addressedCode) (selection.map addressedCode) hp hs
  have hgate (g : NativeGate (Fin q)) (hg : g ∈ addressedBody prep selection) :
      finiteCodeLegal q (addressedCode g) = true := by
    apply (List.all_eq_true.mp hlegal) _
    rw [← addressedBody_codes]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hcircuit : (addressedBody prep selection).map
      (fun g => Step.gate (opcodeMatrix B (.gate .body g))) =
      finiteCodeCircuit q (nativeBlockWord (prep.map addressedCode) (selection.map addressedCode)) := by
    rw [finiteCodeCircuit, ← addressedBody_codes, List.map_map]
    apply List.map_congr_left
    intro g hg
    change Step.gate (opcodeMatrix B (.gate .body g)) = Step.gate (finiteCodeMatrix q (addressedCode g))
    rw [addressedCode_matrix B g (hgate g hg)]
  have hInput : opcodeMatrix B (.inputF : Opcode q) = B := rfl
  simp only [executeWord, realizedCircuit, sharedNativeAttempt, List.map_cons, run_gate,
    List.map_map, Function.comp_def, nativeAttemptCircuit, run_query, hInput]
  rw [hcircuit]
  exact run_eq_of_queryCount_eq_zero 1 B _ (finiteCodeCircuit_counts q _).1 (ApplyGate B source)

/-- The single preparation call on the actual zero register uses the designated column of the
same data oracle, with no condition on its other columns. -/
theorem sharedNativeAttempt_preparedColumn {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I]
    (layout : A × I ≃ Reg q) (U : Matrix I I ℂ) (flag : A) (i₀ : I)
    (hzero : layout (flag, i₀) = ZeroStr q) :
    dataOracle layout U *ᵥ Ket (ZeroStr q) =
      relabelState layout (TensorState (Ket flag) (U *ᵥ Ket i₀)) := by
  have hket : relabelState layout (Ket (flag, i₀)) = Ket (ZeroStr q) := by
    funext x
    simp only [relabelState, Function.comp_apply, Qatlib.Foundations.PureStateMath.ket_apply,
      Equiv.symm_apply_eq, hzero]
  change ApplyGate (dataOracle layout U) (Ket (ZeroStr q)) =
    relabelState layout (TensorState (Ket flag) (ApplyGate U (Ket i₀)))
  rw [← hket, dataOracle, applyGate_relabelGate, ← tensorState_ket_ket,
    applyGate_tensorGate, applyGate_one]

private def decodeAddressedCode (q : ℕ) : FiniteGateCode → Option (Opcode q)
  | .h w => if h : w < q then some (.gate .body (.h ⟨w, h⟩)) else none
  | .t w => if h : w < q then some (.gate .body (.t ⟨w, h⟩)) else none
  | .tdg w => if h : w < q then some (.gate .body (.tdg ⟨w, h⟩)) else none
  | .cx c t => if h : c < q ∧ t < q ∧ c ≠ t then
      some (.gate .body (.cx ⟨c, h.1⟩ ⟨t, h.2.1⟩)) else none
  | .x w => if h : w < q then some (.x .body ⟨w, h⟩) else none

/-- A valid shared native instruction survives the serialization address checks. -/
private theorem decodeAddressedCode_roundtrip (g : NativeGate (Fin q))
    (hg : finiteCodeLegal q (addressedCode g) = true) :
    decodeAddressedCode q (addressedCode g) = some (.gate .body g) := by
  cases g with
  | h w => simp [addressedCode, decodeAddressedCode, w.isLt]
  | t w => simp [addressedCode, decodeAddressedCode, w.isLt]
  | tdg w => simp [addressedCode, decodeAddressedCode, w.isLt]
  | cx c t =>
    have hct : c.val ≠ t.val := by simpa [addressedCode, finiteCodeLegal, c.isLt, t.isLt] using hg
    simp [addressedCode, decodeAddressedCode, c.isLt, t.isLt, hct]

/-- Decoding the list of addressed codes preserves the legal word, including the order of its
phase gates. -/
private theorem decodeAddressedCodes_roundtrip (gates : List (NativeGate (Fin q)))
    (h : finiteWordLegal q (gates.map addressedCode) = true) :
    (gates.map addressedCode).mapM (decodeAddressedCode q) =
      some (gates.map (.gate .body)) := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    have he : finiteCodeLegal q (addressedCode g) = true ∧
        finiteWordLegal q (gates.map addressedCode) = true := by
      simpa [finiteWordLegal] using h
    simp [decodeAddressedCode_roundtrip g he.1, ih he.2]

/-- Decode the cached native body directly into the retry controller's physical instructions. -/
def decodeSharedBody (q : ℕ) (codes : List FiniteGateCode) : Option (Word q) :=
  codes.mapM (decodeAddressedCode q)

/-- Decode the cached body and prepend one ordinary preparation call. -/
def dispatchSharedAttempt (q : ℕ) (bits : Bits) : Option (Word q) := do
  let codes ← decodeNativeWord bits
  let body ← decodeSharedBody q codes
  pure (.inputF :: body)

/-- Every legal code, including a source mask, decodes to one paid physical instruction
with the original matrix for all supplied oracle completions. -/
private theorem decodeAddressedCode_semantics (code : FiniteGateCode)
    (h : finiteCodeLegal q code = true) :
    ∃ op, decodeAddressedCode q code = some op ∧ opcodeLegal op ∧
      (∀ B, opcodeMatrix B op = finiteCodeMatrix q code) ∧
      opcodeCharge .forward op = 0 ∧ opcodeCharge .adjoint op = 0 ∧
      opcodeCharge .native op = 1 := by
  have native (g : NativeGate (Fin q))
      (hg : finiteCodeLegal q (addressedCode g) = true) (hl : opcodeLegal (.gate .body g)) :
      ∃ op, decodeAddressedCode q (addressedCode g) = some op ∧ opcodeLegal op ∧
        (∀ B, opcodeMatrix B op = finiteCodeMatrix q (addressedCode g)) ∧
        opcodeCharge .forward op = 0 ∧ opcodeCharge .adjoint op = 0 ∧
        opcodeCharge .native op = 1 :=
    ⟨.gate .body g, decodeAddressedCode_roundtrip g hg, hl,
      fun B => (addressedCode_matrix B g hg).symm, rfl, rfl, rfl⟩
  cases code with
  | h w =>
    have hw : w < q := by simpa [finiteCodeLegal] using h
    exact native (.h ⟨w, hw⟩) h trivial
  | t w =>
    have hw : w < q := by simpa [finiteCodeLegal] using h
    exact native (.t ⟨w, hw⟩) h trivial
  | tdg w =>
    have hw : w < q := by simpa [finiteCodeLegal] using h
    exact native (.tdg ⟨w, hw⟩) h trivial
  | cx c t =>
    have hc : c < q ∧ t < q ∧ c ≠ t := by simpa [finiteCodeLegal] using h
    exact native (.cx ⟨c, hc.1⟩ ⟨t, hc.2.1⟩) h
      (fun he => hc.2.2 (congrArg Fin.val he))
  | x w =>
    have hw : w < q := by simpa [finiteCodeLegal] using h
    exact ⟨.x .body ⟨w, hw⟩, by simp [decodeAddressedCode, hw], trivial,
      fun _ => rfl, rfl, rfl, rfl⟩

/-- Every valid known finite gate word decodes to the same query-free physical instruction list. -/
theorem decodeSharedBody_legalWord (codes : List FiniteGateCode)
    (h : finiteWordLegal q codes = true) :
    ∃ body : Word q, decodeSharedBody q codes = some body ∧
      (∀ op ∈ body, opcodeLegal op) ∧
      (∀ B, realizedCircuit B body = finiteCodeCircuit q codes) ∧
      quantumCharge .forward body = 0 ∧ quantumCharge .adjoint body = 0 ∧
      quantumCharge .native body = codes.length := by
    unfold decodeSharedBody
    induction codes with
    | nil => exact ⟨[], rfl, by simp, fun _ => rfl, rfl, rfl, rfl⟩
    | cons code codes ih =>
      have hCons : finiteCodeLegal q code = true ∧ finiteWordLegal q codes = true := by
        simpa [finiteWordLegal] using h
      obtain ⟨op, hd, hl, hm, hf, ha, hn⟩ := decodeAddressedCode_semantics code hCons.1
      obtain ⟨body, hb, hbl, hbm, hbf, hba, hbn⟩ := ih hCons.2
      refine ⟨op :: body, by simp [hd, hb], ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [List.forall_mem_cons] using And.intro hl hbl
      · intro B
        simp only [realizedCircuit, finiteCodeCircuit, List.map_cons] at hbm ⊢
        rw [hm, hbm]
      all_goals
        simp only [quantumCharge, List.map_cons, List.sum_cons, List.length_cons] at *
        simp [hf, ha, hn, hbf, hba, hbn, Nat.add_comm]

/-- Legal serialized words enter the measured controller with unchanged circuit semantics.
The single ordinary query and all native instructions contribute to the original gate ledger. -/
theorem dispatchSharedAttempt_legalWord (codes : List FiniteGateCode)
    (h : finiteWordLegal q codes = true) :
    ∃ word, dispatchSharedAttempt q (nativeWordBits codes) = some word ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      (∀ B source, executeWord B word source = Run B (Step.query :: finiteCodeCircuit q codes) source) ∧
      quantumCharge .forward word = 1 ∧ quantumCharge .adjoint word = 0 ∧
      quantumCharge .native word = codes.length := by
  obtain ⟨body, hd, hlegal, hmatrix, hf, ha, hn⟩ := decodeSharedBody_legalWord codes h
  refine ⟨.inputF :: body, by simp [dispatchSharedAttempt, decodeNativeWord_roundtrip, hd], ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa only [List.forall_mem_cons] using And.intro (show opcodeLegal (.inputF : Opcode q) from trivial)
      hlegal
  · intro B source
    change Run 1 (Step.gate B :: realizedCircuit B body) source =
      Run B (Step.query :: finiteCodeCircuit q codes) source
    rw [hmatrix, run_gate, run_query]
    exact run_eq_of_queryCount_eq_zero 1 B _ (finiteCodeCircuit_counts q _).1 (ApplyGate B source)
  all_goals
    simp only [quantumCharge, List.map_cons, List.sum_cons] at *
    simp [opcodeCharge, hf, ha, hn]

/-- The canonical installed bytes dispatch exactly the same addressed attempt that is consumed
by measured retry. -/
theorem dispatchSharedAttempt_roundtrip (prep selection : List (NativeGate (Fin q)))
    (hp : finiteWordLegal q (prep.map addressedCode) = true)
    (hs : finiteWordLegal q (selection.map addressedCode) = true) :
    dispatchSharedAttempt q (nativeWordBits
      (nativeBlockWord (prep.map addressedCode) (selection.map addressedCode))) =
      some (sharedNativeAttempt prep selection) := by
  have hlegal : finiteWordLegal q ((addressedBody prep selection).map addressedCode) = true := by
    rw [addressedBody_codes]
    exact nativeBlockWord_legal q (prep.map addressedCode) (selection.map addressedCode) hp hs
  rw [← addressedBody_codes]
  simp [dispatchSharedAttempt, decodeSharedBody, decodeNativeWord_roundtrip,
    decodeAddressedCodes_roundtrip _ hlegal,
    sharedNativeAttempt]

/-- The deterministic zero-amplification comparator uses the same oracle and physical register
on every visit. Its shot is exactly the word dispatched from either a cold or a warm cache. -/
theorem dispatchSharedAttempt_shotState {A I : Type*} [DecidableEq A]
    (layout : A × I ≃ Reg q) (U : Matrix I I ℂ)
    (prep selection : List (NativeGate (Fin q)))
    (hp : finiteWordLegal q (prep.map addressedCode) = true)
    (hs : finiteWordLegal q (selection.map addressedCode) = true) :
    let frames : CoinRecord 0 → Bits := fun _ => nativeWordBits
      (nativeBlockWord (prep.map addressedCode) (selection.map addressedCode))
    let words : CoinRecord 0 → Word q := fun _ => sharedNativeAttempt prep selection
    ∀ (resident : Residents 0), ConsistentResidents frames resident → ∀ j : CoinRecord 0,
      ∃ d, dispatch (dispatchSharedAttempt q) (frames j) (resident j) = some d ∧
        relabelState layout.symm (executeWord (dataOracle layout U) d.word (Ket (ZeroStr q))) =
          shotState layout U words j ∧
        ConsistentResidents frames (Function.update resident j (some d.bytes)) := by
  dsimp only
  intro resident hr j
  exact dispatch_shotState layout U (dispatchSharedAttempt q) _ _
    (fun _ => dispatchSharedAttempt_roundtrip prep selection hp hs) resident hr j

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

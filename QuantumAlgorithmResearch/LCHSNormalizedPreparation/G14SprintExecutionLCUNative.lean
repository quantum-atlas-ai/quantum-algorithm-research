module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionLCU
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeTemplatePairLoad
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.SequentialCacheTape
public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription

/-! # Native realization and replay of a three-term LCU block

The executable inputs are addressed finite PREPARE and phased SELECT words. The adjoint is
generated from the addressed word. Counted cache reads recover the instruction codes which the
same circuit executes after its input oracle call. The synthesis guarantee needed to identify
the finite operator with the ideal three-term target is stated as an operator norm bound.
-/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

open Matrix Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators Matrix.Norms.L2Operator

/-- The native LCU block executes PREPARE, phased SELECT, and the literal adjoint of PREPARE. -/
@[expose] def nativeBlockWord (prep selection : List FiniteGateCode) : List FiniteGateCode :=
  prep ++ selection ++ finiteWordAdjoint prep

/-- The number of addressed instructions includes every letter of the adjoint word. -/
theorem nativeBlockWord_length (prep selection : List FiniteGateCode) :
    (nativeBlockWord prep selection).length = 2 * prep.length + selection.length := by
  simp [nativeBlockWord, finiteWordAdjoint, two_mul, Nat.add_assoc, Nat.add_comm]

/-- The full native attempt has one input preparation query followed by its addressed gates. -/
@[expose] def nativeAttemptCircuit (n : ℕ) (prep selection : List FiniteGateCode) : Circuit (Reg n) :=
  .query :: finiteCodeCircuit n (nativeBlockWord prep selection)

/-- The native attempt makes one input call and executes each addressed gate once. -/
theorem nativeAttempt_counts (n : ℕ) (prep selection : List FiniteGateCode) :
    QueryCount (nativeAttemptCircuit n prep selection) = 1 ∧
    GateCount (nativeAttemptCircuit n prep selection) = 2 * prep.length + selection.length := by
  have h := finiteCodeCircuit_counts n (nativeBlockWord prep selection)
  exact ⟨by simp [nativeAttemptCircuit, h.1], by simp [nativeAttemptCircuit, h.2, nativeBlockWord_length]⟩

/-- The interpreted product of the addressed LCU block. -/
@[expose] def nativeBlockMatrix (n : ℕ) (prep selection : List FiniteGateCode) :
    Matrix (Reg n) (Reg n) ℂ :=
  finiteInputWordMatrix ((nativeBlockWord prep selection).map (finiteCodeMatrix n))

/-- Native gate addresses remain legal after composing the block with the generated inverse. -/
theorem nativeBlockWord_legal (n : ℕ) (prep selection : List FiniteGateCode)
    (hp : finiteWordLegal n prep = true) (hs : finiteWordLegal n selection = true) :
    finiteWordLegal n (nativeBlockWord prep selection) = true := by
  have ha := (finite_gate_word_paid_adjoint_semantics n prep (Ket (ZeroStr n)) hp).1
  have hp' : prep.all (finiteCodeLegal n) = true := hp
  have hs' : selection.all (finiteCodeLegal n) = true := hs
  have ha' : (finiteWordAdjoint prep).all (finiteCodeLegal n) = true := ha
  simp [nativeBlockWord, finiteWordLegal, List.all_append, hp', hs', ha']

/-- The native count and the physical action use the same circuit and the same oracle matrix. -/
theorem nativeAttempt_run (n : ℕ) (prep selection : List FiniteGateCode)
    (B : Matrix (Reg n) (Reg n) ℂ) (source : QState (Reg n)) :
    Run B (nativeAttemptCircuit n prep selection) source =
      nativeBlockMatrix n prep selection *ᵥ (B *ᵥ source) := by
  rw [nativeAttemptCircuit, run_query]
  simpa only [finiteCodeCircuit, List.map_map, Function.comp_def, ApplyGate, nativeBlockMatrix] using
    finiteInputWord_run ((nativeBlockWord prep selection).map (finiteCodeMatrix n)) B (B *ᵥ source)

private abbrev GateRecord := ℕ × (ℕ × ℕ)

private def encodeGate : FiniteGateCode → GateRecord
  | .h w => (0, w, 0)
  | .x w => (1, w, 0)
  | .t w => (2, w, 0)
  | .tdg w => (3, w, 0)
  | .cx c t => (4, c, t)

private def decodeGate : GateRecord → Option FiniteGateCode
  | (0, w, 0) => some (.h w)
  | (1, w, 0) => some (.x w)
  | (2, w, 0) => some (.t w)
  | (3, w, 0) => some (.tdg w)
  | (4, c, t) => some (.cx c t)
  | _ => none

private def gateRecordListCodec : PrefixCodec (List GateRecord) :=
  (natCodec.prod (natCodec.prod natCodec)).list

/-- Counted prefix serialization of the addressed gate word. -/
def nativeWordBits (word : List FiniteGateCode) : Bits :=
  PrefixCodec.encode gateRecordListCodec (word.map encodeGate)

/-- Decode the entire addressed word and reject malformed tags or leftover bits. -/
def decodeNativeWord (bits : Bits) : Option (List FiniteGateCode) := do
  let (records, tail) ← PrefixCodec.parse gateRecordListCodec bits
  if tail.isEmpty then records.mapM decodeGate else none

/-- Decoding the encoded records recovers every original instruction in order. -/
private theorem decode_encoded_records (word : List FiniteGateCode) :
    (word.map encodeGate).mapM decodeGate = some word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    have hg : decodeGate (encodeGate g) = some g := by cases g <;> rfl
    simp [List.mapM_cons, ih, hg]

/-- Canonical replay data decodes to exactly the word that was serialized. -/
theorem decodeNativeWord_roundtrip (word : List FiniteGateCode) :
    decodeNativeWord (nativeWordBits word) = some word := by
  have h := PrefixCodec.complete gateRecordListCodec (word.map encodeGate) []
  rw [List.append_nil] at h
  simpa [decodeNativeWord, nativeWordBits, h] using decode_encoded_records word

/-- Decode and check the gate addresses before issuing an input call and the cached gates. -/
@[expose] def nativeCachedAttempt (n : ℕ) (bits : Bits) : Option (Circuit (Reg n)) := do
  let codes ← decodeNativeWord bits
  if finiteWordLegal n codes then some (.query :: finiteCodeCircuit n codes) else none

/-- One actual resident tape scan restores the tape and emits all bits of the native attempt.
The circuit dispatched from those observed bits is the one whose gate and oracle calls are counted. -/
theorem nativeCachedAttempt_replay (n : ℕ) (prep selection : List FiniteGateCode)
    (hp : finiteWordLegal n prep = true) (hs : finiteWordLegal n selection = true) :
    let bits := nativeWordBits (nativeBlockWord prep selection)
    let first := sequentialCacheEntry bits
    let steps := 2 * bits.length + 2
    SourceTrace sequentialCacheProgram first first steps 0 ∧
      nativeCachedAttempt n (sequentialCacheReads steps first) =
        some (nativeAttemptCircuit n prep selection) := by
  dsimp only
  let bits := nativeWordBits (nativeBlockWord prep selection)
  obtain ⟨htrace, hread, _⟩ := sequentialCache_replay bits 1
  simp only [Nat.one_mul, List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil] at htrace hread
  refine ⟨htrace, ?_⟩
  change nativeCachedAttempt n (sequentialCacheReads (2 * bits.length + 2)
    (sequentialCacheEntry bits)) = some (nativeAttemptCircuit n prep selection)
  rw [hread]
  simp [bits, nativeCachedAttempt, decodeNativeWord_roundtrip, nativeBlockWord_legal n prep selection hp hs,
    nativeAttemptCircuit]

open Turing.TM2to1

/-- Cold installation runs the physical shared-head loader on the serialized block and its
literal inverse. Its cost is computed from the same two actual staging payloads. -/
theorem nativeBlock_install (prep selection : List FiniteGateCode) (v : Option Bool)
    (first : NativeSelectInstallation.PhysicalConfig)
    (hFirst :
      let forward := nativeWordBits (nativeBlockWord prep selection)
      let backward := nativeWordBits (finiteWordAdjoint (nativeBlockWord prep selection))
      TrCfg (⟨some 0, v, NativeSelectInstallation.store forward backward [] []⟩ :
        NativeSelectInstallation.Config) first) :
    let forward := nativeWordBits (nativeBlockWord prep selection)
    let backward := nativeWordBits (finiteWordAdjoint (nativeBlockWord prep selection))
    ∃ last,
      TrCfg (⟨some 2, none, NativeSelectInstallation.store [] [] forward.reverse backward.reverse⟩ :
        NativeSelectInstallation.Config) last ∧
      SourceTrace (tr NativeSelectInstallation.program) first last
        ((forward.length * (2 * forward.length + 5) + 3) +
          (backward.length * (2 * backward.length + 5) + 3)) 0 := by
  dsimp only at hFirst ⊢
  simpa only [List.append_nil, List.length_nil, Nat.add_zero] using
    NativeSelectInstallation.load_physical (nativeWordBits (nativeBlockWord prep selection))
      (nativeWordBits (finiteWordAdjoint (nativeBlockWord prep selection))) [] [] v first hFirst

/-- The physical forward bank after installation exposes the block serialization in execution
order, including exhaustion at the end of the word. -/
theorem nativeBlock_installed_bit (prep selection : List FiniteGateCode)
    (physical : NativeSelectInstallation.PhysicalConfig)
    (hInstalled :
      let forward := nativeWordBits (nativeBlockWord prep selection)
      let backward := nativeWordBits (finiteWordAdjoint (nativeBlockWord prep selection))
      TrCfg (⟨some 2, none, NativeSelectInstallation.store [] [] forward.reverse backward.reverse⟩ :
        NativeSelectInstallation.Config) physical) (i : ℕ) :
    (((Tape.move .right)^[i] physical.Tape).head.2 (false, 1)) =
      (nativeWordBits (nativeBlockWord prep selection))[i]? := by
  let forward := nativeWordBits (nativeBlockWord prep selection)
  let backward := nativeWordBits (finiteWordAdjoint (nativeBlockWord prep selection))
  let cfg : NativeSelectInstallation.Config :=
    ⟨some 2, none, NativeSelectInstallation.store [] [] forward.reverse backward.reverse⟩
  have hBank : cfg.stk (false, 1) = forward.reverse :=
    NativeSelectInstallation.store_resident [] [] forward.reverse backward.reverse false
  exact residentCache_track_from_stack cfg physical hInstalled (false, 1) forward hBank i

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Reading the accepted component of the actual native run applies the compressed native
operator to the common input column. -/
theorem nativeAttempt_branch (n : ℕ) (prep selection : List FiniteGateCode)
    (B : Matrix (Reg n) (Reg n) ℂ) (source : QState (Reg n)) (F : Matrix (Reg n) I ℂ)
    (ψ : QState I) (hprepare : B *ᵥ source = F *ᵥ ψ) :
    Fᴴ *ᵥ Run B (nativeAttemptCircuit n prep selection) source =
      compress F (nativeBlockMatrix n prep selection) F *ᵥ ψ := by
  simp only [nativeAttempt_run, hprepare, compress, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Projecting the actual native run gives the squared norm of its compressed vector and the
embedded conditional state, including the empty result when success has zero mass. -/
theorem nativeAttempt_measurement (n : ℕ) (prep selection : List FiniteGateCode)
    (B : Matrix (Reg n) (Reg n) ℂ) (source : QState (Reg n)) (F : Matrix (Reg n) I ℂ)
    (ψ : QState I) (hF : IsIsometry F) (hprepare : B *ᵥ source = F *ᵥ ψ) :
    let W := nativeBlockMatrix n prep selection
    let output := Run B (nativeAttemptCircuit n prep selection) source
    ProjectiveBranchMass (rangeProjector F) true output =
      ‖stateVector (compress F W F *ᵥ ψ)‖ ^ 2 ∧
    ProjectiveConditionalState (rangeProjector F) true output =
      (postselectionOutput W F F ψ).map (fun φ => F *ᵥ φ) := by
  dsimp only
  rw [nativeAttempt_run, hprepare]
  exact ⟨postselectionProbability_eq_norm_sq hF _ F ψ,
    projectiveConditionalState_eq_postselection hF _ F ψ⟩

/-- An ambient synthesis error on the same finite word bounds its accepted-block error against
the ideal three-term sum. The clean tag includes any unused labels of the native register. -/
theorem nativeBlock_error (n : ℕ) (prep selection : List FiniteGateCode)
    (F : Matrix (Reg n) I ℂ) (ideal : Matrix (Reg n) (Reg n) ℂ)
    (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix I I ℂ) (δ : ℝ)
    (hF : IsIsometry F)
    (hideal : compress F ideal F = ∑ j, (c j / (coefficientMass c : ℂ)) • terms j)
    (hsynth : ‖nativeBlockMatrix n prep selection - ideal‖ ≤ δ) :
    ‖compress F (nativeBlockMatrix n prep selection) F -
        ∑ j, (c j / (coefficientMass c : ℂ)) • terms j‖ ≤ δ := by
  rw [← hideal]
  exact (compress_sub_norm_le hF hF _ _).trans hsynth

/-- A single synthesized gate word has the same accepted-block error guarantee for the baseline
with the physical common scale as for the rescaled target. -/
theorem nativeBlock_error_scale (n : ℕ) (prep selection : List FiniteGateCode)
    (F : Matrix (Reg n) I ℂ) (ideal : Matrix (Reg n) (Reg n) ℂ)
    (c : Fin 3 → ℂ) (terms : Fin 3 → Matrix I I ℂ) (δ scale : ℝ)
    (hF : IsIsometry F) (hscale : 0 < scale)
    (hideal : compress F ideal F = ∑ j, (c j / (coefficientMass c : ℂ)) • terms j)
    (hsynth : ‖nativeBlockMatrix n prep selection - ideal‖ ≤ δ) :
    ‖compress F (nativeBlockMatrix n prep selection) F -
        ∑ j, (scaleCoefficients scale c j / (coefficientMass (scaleCoefficients scale c) : ℂ)) •
          terms j‖ ≤ δ := by
  rw [normalizedSum_scale scale c terms hscale]
  exact nativeBlock_error n prep selection F ideal c terms δ hF hideal hsynth

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReadout
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerRetry
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerBoundary
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialReentry
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Exact persistent-store boundary of an actual trial. The immutable original
cap is preserved. Only the real retry decrement may change remaining; this
file never substitutes a smaller cap to reuse a first-trial theorem. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialBoundary
open Matrix Turing

open scoped Classical BigOperators

theorem operand_mem_cleanup (i : Fin 5) : Bank.operand i ∈ trialCleanup := by
  simp [trialCleanup]

theorem protected_not_operand (bank : Bank) (hb : bank ∉ trialCleanup) :
    ∀ i : Fin 5,bank≠.operand i := by
  intro i he
  apply hb
  rw [he]
  exact operand_mem_cleanup i

/-- The actual parser consumes the only live native output as its input.
All native banks therefore end empty, including its source/input stacks. -/
theorem word_post_native_empty (S : Store) (raw chronological : Bits)
    (b : NativeWordMachine.Bank) :
    WordPipeline.wordPost S raw chronological (.native b)=[] := by
  rw [WordPipeline.wordPost,Function.update_of_ne (by simp :
    Bank.native b≠Bank.chronologicalSnapshot)]
  by_cases hb : b=NativeWordMachine.outputBank
  · subst b
    change WordPipeline.parserPost
      (Function.update (WordPipeline.nativePost S raw) .rawSnapshot raw)
      chronological (parserCode .input)=[]
    rw [WordPipeline.parser_post_at]
    rfl
  · rw [WordPipeline.parser_post_outside _ _ (.native b) (by
      intro k
      cases k <;> simp [parserCode,Ne.symm hb])]
    simp [WordPipeline.nativePost,hb]

/-- Every actually selected parser bank except its output is empty. The
unused outer chronology.input bank is outside the parser frame and is kept. -/
theorem word_post_parser_bank (S : Store) (raw chronological : Bits)
    (b : NativeChronology.Parser.Bank) (hb : b≠.input) :
    WordPipeline.wordPost S raw chronological (.chronology b)=
      if b=.output then chronological.reverse else [] := by
  rw [WordPipeline.wordPost,Function.update_of_ne (by simp :
    Bank.chronology b≠Bank.chronologicalSnapshot)]
  have h := WordPipeline.parser_post_at
    (Function.update (WordPipeline.nativePost S raw) .rawSnapshot raw) chronological b
  cases b <;> first | exact False.elim (hb rfl) | simpa [parserCode] using h

theorem word_post_unused_input (S : Store) (raw chronological : Bits) :
    WordPipeline.wordPost S raw chronological (.chronology .input)=S (.chronology .input) := by
  apply TrialWord.word_post_external
  · intro b; simp
  · intro b; cases b <;> simp [parserCode]
  · simp
  · simp

/-- Full off-cleanup preservation. Native/parser scratch must be related to
the preceding actual entry frame; merely bounding their lengths is insufficient.
These freshness hypotheses remain internal to trial composition. -/
theorem word_post_protected (S : Store) (raw chronological : Bits)
    (hFresh : TrialWord.WorkFresh S) (bank : Bank) (hb : bank ∉ trialCleanup) :
    WordPipeline.wordPost S raw chronological bank=S bank := by
  by_cases hn : ∃ b,bank=Bank.native b
  · obtain ⟨b,rfl⟩ := hn
    exact (word_post_native_empty S raw chronological b).trans (hFresh.native b).symm
  by_cases hp : ∃ b,bank=Bank.chronology b
  · obtain ⟨b,rfl⟩ := hp
    by_cases hi : b=NativeChronology.Parser.Bank.input
    · subst b
      exact word_post_unused_input S raw chronological
    have ho : b≠NativeChronology.Parser.Bank.output := by
      intro he
      subst b
      exact hb (by simp [trialCleanup])
    rw [word_post_parser_bank S raw chronological b hi,if_neg ho]
    exact (hFresh.chronology b).symm
  have hNative : ∀ b,Bank.native b≠bank := by
    intro b he
    exact hn ⟨b,he.symm⟩
  have hParser : ∀ b,parserCode b≠bank := by
    intro b
    cases b <;> simp only [parserCode]
    · exact hNative _
    all_goals intro he; exact hp ⟨_,he.symm⟩
  have hRaw : bank≠.rawSnapshot := by
    intro he; subst bank; exact hb (by simp [trialCleanup])
  have hChronological : bank≠.chronologicalSnapshot := by
    intro he; subst bank; exact hb (by simp [trialCleanup])
  exact TrialWord.word_post_external S raw chronological bank hNative hParser hRaw hChronological

def readoutStore (S : Store) (raw chronological : Bits) : Store :=
  Readout.finalStore (dispatchClearedStore (WordPipeline.wordPost S raw chronological))

theorem pipeline_protected (S : Store) (raw chronological : Bits)
    (hFresh : TrialWord.WorkFresh S) (bank : Bank) (hb : bank ∉ trialCleanup) :
    readoutStore S raw chronological bank=S bank := by
  have hOperand := protected_not_operand bank hb
  rw [readoutStore,Readout.protected_store _ bank (hOperand 0),
    dispatch_cleared_outside _ bank hOperand]
  exact word_post_protected S raw chronological hFresh bank hb

theorem sampled_protected (S : Store) (bits : Bits) (active : Bool)
    (bank : Bank) (hb : bank ∉ trialCleanup) :
    TrialWord.sampledStore S bits active bank=S bank := by
  cases bank <;> simp_all [TrialWord.sampledStore,samplerSelectedStore,
    samplingAfterCoinStore,SamplerTree.finalStore,trialCleanup]

def afterTrial (S : Store) (bits : Bits) (active : Bool) (raw chronological : Bits) : Store :=
  readoutStore (TrialWord.sampledStore S bits active) raw chronological

/-- Sampling, native generation, record parsing, dispatch and BOTH labels
have changed only the actual trialCleanup ports. No terminal reset is hidden
in this boundary, and the failed physical state is not replaced. -/
theorem protected_outside (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (hFresh : TrialWord.WorkFresh S)
    (bank : Bank) (hb : bank ∉ trialCleanup) :
    afterTrial S bits active raw chronological bank=S bank := by
  exact (pipeline_protected (TrialWord.sampledStore S bits active) raw chronological
    (TrialWord.sampled_fresh S bits active hFresh) bank hb).trans
      (sampled_protected S bits active bank hb)

theorem cap_preserved (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (hFresh : TrialWord.WorkFresh S) :
    afterTrial S bits active raw chronological .cap=S .cap :=
  protected_outside S bits active raw chronological hFresh .cap (by decide)

theorem remaining_preserved (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (hFresh : TrialWord.WorkFresh S) :
    afterTrial S bits active raw chronological .remaining=S .remaining :=
  protected_outside S bits active raw chronological hFresh .remaining (by decide)

theorem metadata_preserved (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (hFresh : TrialWord.WorkFresh S)
    (hMetadata : TrialWord.Metadata A Ω T E Z n p q i₀ S) :
    TrialWord.Metadata A Ω T E Z n p q i₀ (afterTrial S bits active raw chronological) := by
  constructor
  · intro i
    exact (protected_outside S bits active raw chronological hFresh (.original i)
      (by simp [trialCleanup])).trans (hMetadata.originals i)
  · exact (protected_outside S bits active raw chronological hFresh .dimension
      (by decide)).trans hMetadata.dimension

/-- This is a description of the state reached by the existing paid retry
routine, not an operation that writes its count from the host. -/
def afterRemaining (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (left : ℕ) : Store :=
  Function.update (afterTrial S bits active raw chronological) .remaining left.bits

theorem remaining_updated (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (left : ℕ) :
    afterRemaining S bits active raw chronological left .remaining=left.bits := by
  simp only [afterRemaining,Function.update_self]

theorem cap_after_remaining (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (left : ℕ) (hFresh : TrialWord.WorkFresh S) :
    afterRemaining S bits active raw chronological left .cap=S .cap := by
  rw [afterRemaining,Function.update_of_ne (by decide : Bank.cap≠Bank.remaining)]
  exact cap_preserved S bits active raw chronological hFresh

theorem remaining_protected (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (left : ℕ) (hFresh : TrialWord.WorkFresh S)
    (bank : Bank) (hb : bank ∉ trialCleanup) (hr : bank≠.remaining) :
    afterRemaining S bits active raw chronological left bank=S bank := by
  rw [afterRemaining,Function.update_of_ne hr]
  exact protected_outside S bits active raw chronological hFresh bank hb

/-- Only the remaining component of the retry frame changes. This comparison
works for arbitrary original cap and a different current remaining count. -/
theorem dirty_trial (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (fields : Fin 5 → Bits) (w cap before left n : ℕ)
    (hFresh : TrialWord.WorkFresh S)
    (hEntry : TrialReentry.DirtyTrial S fields w cap before n) :
    TrialReentry.DirtyTrial (afterRemaining S bits active raw chronological left)
      fields w cap left n := by
  intro bank hb
  by_cases hr : bank=Bank.remaining
  · subst bank
    simp only [afterRemaining,TrialReentry.retryFrame,Function.update_self]
  · rw [remaining_protected S bits active raw chronological left hFresh bank hb hr,hEntry bank hb]
    simp only [TrialReentry.retryFrame,Function.update_of_ne hr]

theorem trim_preserved (S : Store) (bits : Bits) (active : Bool) (raw chronological : Bits) :
    afterTrial S bits active raw chronological .trim=S .trim := by
  rw [afterTrial,readoutStore,Readout.protected_store _ _ (by decide : Bank.trim≠.operand 0),
    dispatch_cleared_outside _ .trim (by intro i; simp)]
  rw [TrialWord.word_post_external _ _ _ .trim (by intro b; simp)
    (by intro b; cases b <;> simp [parserCode]) (by decide) (by decide)]
  simp [TrialWord.sampledStore,samplerSelectedStore,samplingAfterCoinStore,SamplerTree.finalStore]

/-- The existing paid decrement and normalization actually reach the store
described by afterRemaining. Canonical left.bits are their PROVED output,
not a host rewrite. The fixed cap tape is absent from every write. -/
theorem retry_decrement_source (v : Local) (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (left : ℕ) (hFresh : TrialWord.WorkFresh S)
    (hCount : S .remaining=(left+1).bits)
    (hCounter : S .counterTemporary=[]) (hTrim : S .trim=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.decrement .remaining .borrow) v
        (afterTrial S bits active raw chronological))
      (sourceConfig .remainingTest (putIO (putCounter v (true,none)) none)
        (afterRemaining S bits active raw chronological left))
      (110*(1+(left+1).bits.length)^2) := by
  apply remaining_decrement_normalize v (afterTrial S bits active raw chronological)
    (left+1).bits left
  · exact (remaining_preserved S bits active raw chronological hFresh).trans hCount
  · exact (protected_outside S bits active raw chronological hFresh .counterTemporary
      (by decide)).trans hCounter
  · exact (trim_preserved S bits active raw chronological).trans hTrim
  · exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits (left+1)

/-- The dirty next-trial relation and the retry count are consequences of the
same actual source segment. No normalized-state or future-run assumption is
used, and no assignment of left.bits to cap is made. -/
theorem retry_boundary (v : Local) (S : Store) (bits : Bits) (active : Bool)
    (raw chronological : Bits) (fields : Fin 5 → Bits) (w cap left n : ℕ)
    (hFresh : TrialWord.WorkFresh S) (hTrim : S .trim=[])
    (hEntry : TrialReentry.DirtyTrial S fields w cap (left+1) n) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.decrement .remaining .borrow) v
        (afterTrial S bits active raw chronological))
      (sourceConfig .remainingTest (putIO (putCounter v (true,none)) none)
        (afterRemaining S bits active raw chronological left))
      (110*(1+(left+1).bits.length)^2) ∧
    TrialReentry.DirtyTrial (afterRemaining S bits active raw chronological left)
      fields w cap left n ∧
    afterRemaining S bits active raw chronological left .cap=cap.bits ∧
    afterRemaining S bits active raw chronological left .remaining=left.bits := by
  have hCounter : S .counterTemporary=[] :=
    hEntry .counterTemporary (by decide)
  have hCount : S .remaining=(left+1).bits := by
    exact (hEntry .remaining (by decide)).trans
      (TrialReentry.retry_remaining fields w cap (left+1) n)
  have hCap : S .cap=cap.bits := hEntry .cap (by decide)
  exact ⟨retry_decrement_source v S bits active raw chronological left hFresh hCount hCounter hTrim,
    dirty_trial S bits active raw chronological fields w cap (left+1) left n hFresh hEntry,
    (cap_after_remaining S bits active raw chronological left hFresh).trans hCap,
    remaining_updated S bits active raw chronological left⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialBoundary

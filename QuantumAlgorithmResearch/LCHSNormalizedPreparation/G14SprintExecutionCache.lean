module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionRetry
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeTemplatePairLoad
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.SequentialCacheTape
import Lean.Elab.Tactic.Omega

/-! # Charged cold and resident dispatch for a measured retry

The first read takes the actual load transition. Later reads re-use its resident
bytes. The output of the scanner, rather than a separate supplied word, goes
to the decoder and then to the quantum interpreter.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open Matrix Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-- The input to the fixed Public forward loader, with an empty resident bank. -/
def firstInstallEntry (bytes : List Bool) : NativeSelectInstallation.Config :=
  ⟨some 0, none, NativeSelectInstallation.store bytes [] [] []⟩

/-- Execute the actual loader and extract the resulting chronological resident bytes. -/
def firstInstall (bytes : List Bool) : Option (List Bool) :=
  (stackRun NativeSelectInstallation.program (bytes.length + 1) (firstInstallEntry bytes)).map
    (fun c => (c.stk (false, 1)).reverse)

/-- Count the shared-head transitions of that loader on those same input bytes. -/
def firstInstallSteps (bytes : List Bool) : ℕ :=
  stackRunClock NativeSelectInstallation.program (bytes.length + 1) (firstInstallEntry bytes)

/-- The Public loader produces the original frame in its resident reading order and the exact clock. -/
theorem firstInstall_exact (bytes : List Bool) :
    firstInstall bytes = some bytes ∧
      firstInstallSteps bytes = bytes.length * (2 * bytes.length + 5) + 3 := by
  obtain ⟨h₁, h₂⟩ := NativeSelectInstallation.load_forward_exact bytes [] [] [] none
  refine ⟨?_, by simpa [firstInstallSteps, firstInstallEntry] using h₂⟩
  unfold firstInstall firstInstallEntry
  rw [h₁]
  simp [NativeSelectInstallation.store_resident]

/-- Compare chronological bytes, charging for every visited pair including the stopping check. -/
def compareFrames : List Bool → List Bool → Bool × ℕ
  | [], [] => (true, 1)
  | b :: bs, c :: cs =>
    if b = c then
      let r := compareFrames bs cs
      (r.1, r.2 + 1)
    else (false, 1)
  | _, _ => (false, 1)

/-- A comparison accepts only the exact same bytes, including all phase and direction bits. -/
theorem compareFrames_eq (xs ys : List Bool) : (compareFrames xs ys).1 = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareFrames]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareFrames]
    | cons y ys =>
      by_cases h : x = y
      · simp [compareFrames, h, ih]
      · simp [compareFrames, h]

/-- Reading a resident frame is the actual scan to blank and return to its entry. -/
def replayFrame (bytes : List Bool) : List Bool :=
  sequentialCacheReads (2 * bytes.length + 2) (sequentialCacheEntry bytes)

/-- The resident scan returns each original bit in order. -/
theorem replayFrame_exact (bytes : List Bool) : replayFrame bytes = bytes := by
  simpa [replayFrame] using (sequentialCache_replay bytes 1).2.1

/-- A resident dispatch records its next resident bytes, paid install/check/scan and decoded word. -/
structure Dispatch (q : ℕ) where
  bytes : List Bool
  install : ℕ
  check : ℕ
  scan : ℕ
  word : Word q

/-- The first dispatch runs the loader. A warm dispatch checks the resident frame in order.
The interpreter receives exactly the opcode list decoded from the measured scanner output. -/
def dispatch {q : ℕ} (decode : List Bool → Option (Word q)) (expected : List Bool)
    (resident : Option (List Bool)) : Option (Dispatch q) := do
  let (stored, install, check) ←
    match resident with
    | none => (firstInstall expected).map (fun bytes => (bytes, firstInstallSteps expected, 0))
    | some bytes =>
      let checked := compareFrames bytes expected
      if checked.1 then some (bytes, 0, checked.2) else none
  let word ← decode (replayFrame stored)
  pure ⟨stored, install, check, 2 * stored.length + 2, word⟩

/-- A valid cold dispatch charges the actual install and scan before returning its decoded word. -/
theorem dispatch_cold {q : ℕ} (decode : List Bool → Option (Word q)) (bytes : List Bool)
    (word : Word q) (h : decode bytes = some word) :
    dispatch decode bytes none =
      some ⟨bytes, bytes.length * (2 * bytes.length + 5) + 3, 0, 2 * bytes.length + 2, word⟩ := by
  simp [dispatch, (firstInstall_exact bytes).1, (firstInstall_exact bytes).2, replayFrame_exact, h]

/-- Replaying a frame from a matching warm entry pays the comparison and scan with no new install. -/
theorem dispatch_warm {q : ℕ} (decode : List Bool → Option (Word q)) (bytes : List Bool)
    (word : Word q) (h : decode bytes = some word) :
    dispatch decode bytes (some bytes) =
      some ⟨bytes, 0, (compareFrames bytes bytes).2, 2 * bytes.length + 2, word⟩ := by
  have he := (compareFrames_eq bytes bytes).2 rfl
  simp [dispatch, he, replayFrame_exact, h]

/-- An inconsistent cache image is intercepted before any quantum word is returned. -/
theorem dispatch_mismatch {q : ℕ} (decode : List Bool → Option (Word q))
    (expected stored : List Bool) (h : stored ≠ expected) :
    dispatch decode expected (some stored) = none := by
  have hn : (compareFrames stored expected).1 ≠ true := fun he => h ((compareFrames_eq _ _).1 he)
  simp [dispatch, hn]

/-- One optional immutable resident frame per classical trial choice. -/
abbrev Residents (bits : ℕ) := CoinRecord bits → Option (List Bool)

/-- A frame cache is consistent when each entry is absent or matches its requested byte image. -/
def ConsistentResidents {bits : ℕ} (frames : CoinRecord bits → List Bool)
    (resident : Residents bits) : Prop := ∀ j, resident j = none ∨ resident j = some (frames j)

/-- The current dispatch from a consistent cache instantiates the specified executable word.
The update preserves consistency and writes the actual produced resident bytes. -/
theorem dispatch_consistent {q bits : ℕ} (decode : List Bool → Option (Word q))
    (frames : CoinRecord bits → List Bool) (words : CoinRecord bits → Word q)
    (hwords : ∀ j, decode (frames j) = some (words j))
    (resident : Residents bits) (hresident : ConsistentResidents frames resident)
    (j : CoinRecord bits) :
    ∃ d, dispatch decode (frames j) (resident j) = some d ∧ d.word = words j ∧
      ConsistentResidents frames (Function.update resident j (some d.bytes)) := by
  have hUpdate : ConsistentResidents frames (Function.update resident j (some (frames j))) := by
    intro i
    by_cases hi : i = j
    · subst i
      exact Or.inr (Function.update_self j (some (frames j)) resident)
    · rw [Function.update_of_ne hi]
      exact hresident i
  rcases hresident j with hCold | hWarm
  · rw [hCold, dispatch_cold _ _ _ (hwords j)]
    exact ⟨_, rfl, rfl, hUpdate⟩
  · rw [hWarm, dispatch_warm _ _ _ (hwords j)]
    exact ⟨_, rfl, rfl, hUpdate⟩

/-- The replayed word acts on the actual zero register with the same oracle and is the word
that supplies the measured shot probabilities. -/
theorem dispatch_shotState {A I : Type*} [DecidableEq A]
    {q bits : ℕ} (layout : A × I ≃ Reg q) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (words : CoinRecord bits → Word q) (hwords : ∀ j, decode (frames j) = some (words j))
    (resident : Residents bits) (hresident : ConsistentResidents frames resident)
    (j : CoinRecord bits) :
    ∃ d, dispatch decode (frames j) (resident j) = some d ∧
      relabelState layout.symm (executeWord (dataOracle layout U) d.word (Ket (ZeroStr q))) =
        shotState layout U words j ∧
      ConsistentResidents frames (Function.update resident j (some d.bytes)) := by
  obtain ⟨d, hd, hw, hnext⟩ := dispatch_consistent decode frames words hwords resident hresident j
  exact ⟨d, hd, by rw [hw]; rfl, hnext⟩

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

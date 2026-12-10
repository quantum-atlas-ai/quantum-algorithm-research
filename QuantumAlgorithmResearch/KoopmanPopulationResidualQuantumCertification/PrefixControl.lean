module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.XorNative
import Mathlib.Logic.Function.Basic

/-!

A word of local reversible gates computes the enable of a controlled
operation into clean flags. Controls and flags are separate banks, so
the same prefix can be uncomputed after the payload.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PrefixControl

abbrev WireValues := ℕ → Bool

/-- An addressed control wire and the value enabling it. -/
structure Condition where
  wire : ℕ
  positive : Bool

def Condition.holds (inputs : WireValues) (c : Condition) : Bool :=
  inputs c.wire == c.positive

/-- The primitive instructions are X and one of two fixed Toffoli
    matrices, differing by the polarity of the external control. -/
inductive Gate
  | x (flag : ℕ)
  | extend (source : ℕ) (test : Condition)

def applyGate (input : WireValues) (flags : WireValues) : Gate → WireValues
  | .x i => Function.update flags i (!flags i)
  | .extend i c =>
    Function.update flags (i+1) (flags (i+1) ^^ (flags i && c.holds input))

def execute (input : WireValues) (word : List Gate) (flags : WireValues) : WireValues :=
  word.foldl (applyGate input) flags

/-- Emit the conjunction ladder and return the output index in the
    same traversal. -/
def chain (start : ℕ) : List Condition → List Gate × ℕ
  | [] => ([],start)
  | c::cs =>
    let rest := chain (start+1) cs
    (.extend start c :: rest.1,rest.2)

/-- Start the conjunction ladder with a clean flag set to true. -/
def prepare (cs : List Condition) : List Gate × ℕ :=
  let next := chain 0 cs
  (.x 0 :: next.1,next.2)

/-- Each local instruction is its own inverse on every flag state. -/
theorem gate_involutive (input : WireValues) (g : Gate) :
    Function.Involutive (fun f => applyGate input f g) := by
  intro f
  funext i
  cases g with
  | x j =>
    by_cases hh : i = j
    · subst i; simp [applyGate]
    · simp [applyGate, hh]
  | extend j c =>
    by_cases hh : i = j+1
    · rw [hh]
      simp [applyGate]
    · simp [applyGate, hh]

/-- Reversing the emitted ladder restores all flags. -/
theorem execute_reverse (input : WireValues) (word : List Gate) (f : WireValues) :
    execute input word.reverse (execute input word f) = f := by
  induction word generalizing f with
  | nil => rfl
  | cons g word ih =>
    rw [List.reverse_cons]
    change (word.reverse ++ [g]).foldl (applyGate input)
      (execute input word (applyGate input f g)) = _
    rw [List.foldl_append]
    change applyGate input (execute input word.reverse (execute input word (applyGate input f g))) g = _
    rw [ih]
    exact gate_involutive input g f

private theorem chain_ledger (i : ℕ) (cs : List Condition) :
    (chain i cs).1.length = cs.length ∧ (chain i cs).2 = i + cs.length := by
  induction cs generalizing i with
  | nil => simp [chain]
  | cons c cs ih =>
    obtain ⟨hl,hi⟩ := ih (i+1)
    change (chain (i+1) cs).1.length+1 = cs.length+1 ∧
      (chain (i+1) cs).2 = i+(cs.length+1)
    rw [hl,hi]
    omega

private theorem chain_value (input flags : WireValues) (i : ℕ)
    (cs : List Condition) (clean : ∀ j, i < j → flags j = false) :
    execute input (chain i cs).1 flags (chain i cs).2 =
      (flags i && cs.all (Condition.holds input)) := by
  induction cs generalizing i flags with
  | nil => simp [chain, execute]
  | cons c cs ih =>
    let f := applyGate input flags (.extend i c)
    have hf (j : ℕ) (hj : i+1 < j) : f j = false := by
      simp [f, applyGate, show j ≠ i+1 from by omega, clean j (by omega)]
    have hv : f (i+1) = (flags i && c.holds input) := by
      simp [f, applyGate, clean (i+1) (by omega)]
    change execute input (chain (i+1) cs).1 f (chain (i+1) cs).2 = _
    rw [ih f (i+1) hf, hv, List.all_cons, Bool.and_assoc]

/-- On a clean flag bank, the actual word computes the conjunction of
    all listed tests. -/
theorem prepared_flag (input : WireValues) (cs : List Condition) :
    execute input (prepare cs).1 (fun _ => false) (prepare cs).2 =
      cs.all (Condition.holds input) := by
  let f := applyGate input (fun _ => false) (.x 0)
  have hf (j : ℕ) (hj : 0 < j) : f j = false := by
    simp [f, applyGate, Nat.ne_of_gt hj]
  change execute input (chain 0 cs).1 f (chain 0 cs).2 = _
  rw [chain_value input f 0 cs hf]
  simp [f, applyGate]

/-- Exactly one fresh scratch bit and one compute instruction per test,
    plus the initial flag and its X. -/
theorem prepare_ledger (cs : List Condition) :
    (prepare cs).1.length = cs.length+1 ∧ (prepare cs).2 = cs.length := by
  simpa [prepare] using chain_ledger 0 cs

/-- Every flag address is bounded by the last flag advertised by the
    emitted control plan. -/
def Gate.fits (flags : ℕ) : Gate → Prop
  | .x i => i < flags
  | .extend i _ => i+1 < flags

private theorem chain_fits (i : ℕ) (cs : List Condition)
    (g : Gate) (hg : g ∈ (chain i cs).1) :
    g.fits ((chain i cs).2+1) := by
  induction cs generalizing i with
  | nil => simp [chain] at hg
  | cons c cs ih =>
    simp only [chain, List.mem_cons] at hg ⊢
    rcases hg with rfl | hm
    · unfold Gate.fits
      rw [(chain_ledger (i+1) cs).2]
      omega
    · exact ih _ hm

theorem prepare_fits (cs : List Condition) (g : Gate) (hg : g ∈ (prepare cs).1) :
    g.fits ((prepare cs).2+1) := by
  simp only [prepare, List.mem_cons] at *
  rcases hg with rfl | hm
  · simp [Gate.fits]
  · exact chain_fits 0 cs g hm

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PrefixControl

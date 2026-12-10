import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
import Mathlib.Algebra.BigOperators.Fin
set_option backward.isDefEq.respectTransparency false
/-! Finite assembly and actual paid fragment exits.
The assembled runtime has EXACTLY the existing BitStackInstruction syntax.
An onHalt entry is itself an actual primitive instruction. `paidJump` expands
to one pop of the separately reserved empty last stack. No whole-stack runtime
operation, integer arithmetic, or uncharged transfer is introduced.

The generic FragmentSpec also applies to concrete flat tables (the 89-state multiply and 106-state signed programs), without imposing this compiler's
particular state numbering. framedTapes and local/global decoders are specs only.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
open scoped BigOperators

def reservedPorts {k K : ℕ} (port : Fin k ↪ Fin K) : Fin k ↪ Fin (K+1) :=
  ⟨fun i => (port i).castSucc, (Fin.castSucc_injective K).comp port.injective⟩

def embedFragment {p S k K : ℕ} (pc : Fin p ↪ Fin S) (port : Fin k ↪ Fin K)
    (x : BitStackConfig p k) (frame : Fin K → List Bool) : BitStackConfig S (K+1) :=
  ⟨pc x.pc, Fin.snoc (framedTapes port x.tapes frame) []⟩

def paidJump {S K : ℕ} (target : Fin S) : BitStackInstruction S (K+1) :=
  .pop (Fin.last K) target target target

def FragmentSpec {p S k K : ℕ}
    (P : Fin p → BitStackInstruction p k)
    (R : Fin S → BitStackInstruction S (K+1))
    (pc : Fin p ↪ Fin S) (port : Fin k ↪ Fin K)
    (onHalt : Fin p → BitStackInstruction S (K+1)) : Prop :=
  ∀ i, R (pc i) = if P i = .halt then onHalt i
    else mapInstruction pc (reservedPorts port) (P i)

abbrev Address {blocks : ℕ} (sizes : Fin blocks → ℕ) :=
  (b : Fin blocks) × Fin (sizes b)

def addressCode {blocks : ℕ} (sizes : Fin blocks → ℕ) :
    Address sizes ≃ Fin (∑ b, sizes b) := finSigmaFinEquiv

def blockEmbedding {blocks : ℕ} (sizes : Fin blocks → ℕ) (b : Fin blocks) :
    Fin (sizes b) ↪ Fin (∑ a, sizes a) :=
  (Function.Embedding.sigmaMk b).trans (addressCode sizes).toEmbedding

/-- Finite assembly with heterogeneous local control/port counts. All address
decoding occurs in the finite code table, not in a data-dependent integer oracle. -/
def assemble {blocks K : ℕ} (sizes arities : Fin blocks → ℕ)
    (body : (b : Fin blocks) → Fin (sizes b) → BitStackInstruction (sizes b) (arities b))
    (ports : (b : Fin blocks) → Fin (arities b) ↪ Fin K)
    (onHalt : (b : Fin blocks) → Fin (sizes b) →
      BitStackInstruction (∑ a, sizes a) (K+1)) :
    Fin (∑ b, sizes b) → BitStackInstruction (∑ b, sizes b) (K+1) :=
  fun label =>
    let a := (addressCode sizes).symm label
    if body a.1 a.2 = .halt then onHalt a.1 a.2
    else mapInstruction (blockEmbedding sizes a.1)
      (reservedPorts (ports a.1)) (body a.1 a.2)

def CompilerFragments : Prop :=
  ∀ (blocks K : ℕ) (sizes arities : Fin blocks → ℕ)
    (body : (b : Fin blocks) → Fin (sizes b) → BitStackInstruction (sizes b) (arities b))
    (ports : (b : Fin blocks) → Fin (arities b) ↪ Fin K)
    (onHalt : (b : Fin blocks) → Fin (sizes b) →
      BitStackInstruction (∑ a, sizes a) (K+1)) (b : Fin blocks),
    FragmentSpec (body b) (assemble sizes arities body ports onHalt)
      (blockEmbedding sizes b) (ports b) (onHalt b)

/-- Reach a real block exit at some actual time at most the supplied budget.
No assertion that the assembled machine pauses at that exit until the budget. -/
def FragmentExit : Prop :=
  ∀ (p S k K : ℕ) (P : Fin p → BitStackInstruction p k)
    (R : Fin S → BitStackInstruction S (K+1))
    (pc : Fin p ↪ Fin S) (port : Fin k ↪ Fin K)
    (onHalt : Fin p → BitStackInstruction S (K+1)),
    FragmentSpec P R pc port onHalt →
    ∀ (x : BitStackConfig p k) (frame : Fin K → List Bool) (budget : ℕ),
      P (bitStackRun P budget x).pc = .halt →
      ∃ steps ≤ budget,
        bitStackRun R steps (embedFragment pc port x frame) =
          embedFragment pc port (bitStackRun P budget x) frame ∧
        (∀ j, j < steps → P (bitStackRun P j x).pc ≠ .halt)

/-- The actual continuation pop is charged once and retains the exact framed
data. No uniqueness-of-halt or earliest-budget assumption is needed. -/
def PaidFragmentJump : Prop :=
  ∀ (p S k K : ℕ) (P : Fin p → BitStackInstruction p k)
    (R : Fin S → BitStackInstruction S (K+1))
    (pc : Fin p ↪ Fin S) (port : Fin k ↪ Fin K)
    (onHalt : Fin p → BitStackInstruction S (K+1)),
    FragmentSpec P R pc port onHalt →
    ∀ (x : BitStackConfig p k) (frame : Fin K → List Bool) (budget : ℕ) (target : Fin S),
      P (bitStackRun P budget x).pc = .halt →
      onHalt (bitStackRun P budget x).pc = paidJump target →
      ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
        bitStackRun R steps (embedFragment pc port x frame) =
          ⟨target, Fin.snoc (framedTapes port (bitStackRun P budget x).tapes frame) []⟩

/-- A controller really pops its branch bit; an empty tape is a separate branch. -/
def ActualBranchStep : Prop :=
  ∀ (S K : ℕ) (R : Fin S → BitStackInstruction S (K+1))
    (pc empty zero one : Fin S) (i : Fin K) (frame : Fin K → List Bool),
    R pc = .pop i.castSucc empty zero one →
    bitStackRun R 1 ⟨pc,Fin.snoc frame []⟩ =
      match frame i with
      | [] => ⟨empty,Fin.snoc frame []⟩
      | b :: tail => ⟨if b then one else zero,Fin.snoc (Function.update frame i tail) []⟩

/-- Optional general invariant for complete looping programs: primitive exits
may pop the empty connector, but must never push data onto it. -/
def NoPushFresh {S K : ℕ} (R : Fin S → BitStackInstruction S (K+1)) : Prop :=
  ∀ pc i b next, R pc = .push i b next → i ≠ Fin.last K

def FreshAndSpace : Prop :=
  ∀ (S K : ℕ) (R : Fin S → BitStackInstruction S (K+1)), NoPushFresh R →
    ∀ (x : BitStackConfig S (K+1)), x.tapes (Fin.last K) = [] →
      ∀ steps : ℕ,
        (bitStackRun R steps x).tapes (Fin.last K) = [] ∧
        bitStackStoredBits (bitStackRun R steps x) ≤ bitStackStoredBits x + steps

def AssemblyContract : Prop :=
  CompilerFragments ∧ FragmentExit ∧ PaidFragmentJump ∧ ActualBranchStep ∧ FreshAndSpace

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly

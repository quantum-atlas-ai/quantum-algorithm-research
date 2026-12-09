import Qatlib.Concepts.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
An actual finite AE descriptor producer, before native physical lowering.
The producer reads only h and finite natural threshold indices.  It never
reads aeAccessWord, a matrix, a .fixed macro, or an oracle interpreter.
The retained chronology is initialization, Fourier, increasing threshold
blocks, inverse Fourier.  Each block is exactly threshold/mark/A-adjoint/
seed-reflection/A/threshold, matching Frozen's expanded query chronology.

Only reference interprets descriptors into the Frozen matrix/access model.
The list equality below fixes that reference to the existing aeAccessWord;
it does not turn any reference macro into an actual finite gate.  The
native common-frame program, real descriptor lowering, accumulated physical
error and its gate ledger remain separate subsequent obligations.

The descriptor counts are not native elementary-gate counts.  h=0 is total
and has no threshold blocks; subsequent BHMT consumers require h>=1.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEWordPlan

open Matrix Qatlib
open scoped Classical BigOperators

inductive Step where
  | init
  | fourier
  | threshold (t : ℕ)
  | mark
  | backward
  | seedReflection
  | forward
  | inverseFourier
  deriving DecidableEq, Repr

/-- The two threshold occurrences represent the same exact involution. -/
def block (t : ℕ) : List Step :=
  [.threshold t,.mark,.backward,.seedReflection,.forward,.threshold t]

/-- Chronological finite flattening, without growing-prefix append recursion. -/
def loop (n : ℕ) : List Step := (List.range n).flatMap block

def steps (h : ℕ) : List Step :=
  ([.init,.fourier]++loop (2^h-1))++[.inverseFourier]

theorem block_length (t : ℕ) : (block t).length=6 := rfl

theorem loop_zero : loop 0=[] := rfl

theorem loop_succ (n : ℕ) : loop (n+1)=loop n++block n := by
  simp only [loop,List.range_succ,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem loop_length (n : ℕ) : (loop n).length=6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop_succ,List.length_append,ih,block_length]
    omega

theorem steps_length (h : ℕ) : (steps h).length=6*(2^h-1)+3 := by
  simp only [steps,List.length_append,List.length_cons,List.length_nil,loop_length]
  omega

theorem steps_zero : steps 0=[.init,.fourier,.inverseFourier] := rfl

theorem threshold_mem_loop_iff (n t : ℕ) : Step.threshold t∈loop n ↔ t<n := by
  constructor
  · intro ht
    obtain ⟨u,hu,hb⟩ := List.mem_flatMap.mp ht
    have he : t=u := by simpa [block] using hb
    subst t
    exact List.mem_range.mp hu
  · intro ht
    exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,by simp [block]⟩

/-- Every emitted threshold is genuinely one of the M-1 increasing indices. -/
theorem threshold_index_bound (h t : ℕ) (ht : Step.threshold t∈steps h) : t<2^h-1 := by
  have hl : Step.threshold t∈loop (2^h-1) := by simpa [steps] using ht
  exact (threshold_mem_loop_iff _ _).mp hl

section Reference

variable {I : Type} [DecidableEq I]

/-- Proof-side macros only.  This interpreter is never called by steps or loop. -/
noncomputable def reference (M : ℕ) : Step → AEAccessStep (Fin M × (Bool × I))
  | .init => .initialize
  | .fourier => .fixed (TensorGate (QFTMatrix M) (1 : Matrix (Bool × I) (Bool × I) ℂ))
  | .threshold t => .fixed (permMatrix (phaseThresholdFlip (I:=I) M t))
  | .mark => .mark
  | .backward => .prepareBackward
  | .seedReflection => .sourceReflection
  | .forward => .prepareForward
  | .inverseFourier =>
    .fixed (TensorGate (QFTMatrix M)ᴴ (1 : Matrix (Bool × I) (Bool × I) ℂ))

/-- Frozen expands query in exactly mark/backward/reflection/forward order. -/
theorem block_reference (M t : ℕ) :
    (block t).map (reference (I:=I) M)=
      (phaseThresholdBlock (I:=I) M t).flatMap expandAEAccess := rfl

theorem loop_reference (M n : ℕ) :
    (loop n).map (reference (I:=I) M)=
      (phaseThresholdLoop (I:=I) M n).flatMap expandAEAccess := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop_succ,List.map_append,phaseThresholdLoop,List.flatMap_append,ih,block_reference]

/-- Literal equality of the interpreted descriptors with the retained Frozen
access word, including all threshold and both Fourier reference macros. -/
theorem steps_reference (h : ℕ) :
    (steps h).map (reference (I:=I) (2^h))=aeAccessWord (I:=I) (2^h) := by
  rw [steps,List.map_append,List.map_append,loop_reference,aeAccessWord_split]
  simp only [List.map_cons,List.map_nil,reference,aeFlagAccessWord,
    List.cons_append,List.nil_append]

/-- Consequently interpreting the same descriptors with the existing A,j
access interpreter gives the actual Frozen counted circuit, not a new law. -/
theorem steps_counted_reference (h : ℕ) (A : Matrix I I ℂ) (j : I) :
    ((steps h).map (reference (I:=I) (2^h))).map (aeAccessInstruction (2^h) A j)=
      countedAECircuit (2^h) A j := by
  simp only [steps_reference,countedAECircuit]

end Reference

/-- Kinds erase only the finite threshold payload, so the two flips are counted. -/
inductive Kind where
  | init
  | fourier
  | threshold
  | mark
  | backward
  | seedReflection
  | forward
  | inverseFourier
  deriving DecidableEq, Repr

def Step.kind : Step → Kind
  | .init => .init
  | .fourier => .fourier
  | .threshold _ => .threshold
  | .mark => .mark
  | .backward => .backward
  | .seedReflection => .seedReflection
  | .forward => .forward
  | .inverseFourier => .inverseFourier

def count (k : Kind) (ss : List Step) : ℕ :=
  (ss.map (fun s => if s.kind=k then 1 else 0)).sum

theorem count_append (k : Kind) (u v : List Step) :
    count k (u++v)=count k u+count k v := by
  simp only [count,List.map_append,List.sum_append]

private theorem block_count_independent (k : Kind) (t : ℕ) :
    count k (block t)=count k (block 0) := by
  cases k <;> simp [count,block,Step.kind]

theorem count_loop (k : Kind) (n : ℕ) :
    count k (loop n)=n*count k (block 0) := by
  induction n with
  | zero => simp [loop,count]
  | succ n ih =>
    rw [loop_succ,count_append,ih,block_count_independent k n]
    rw [Nat.succ_mul]

theorem count_steps (k : Kind) (h : ℕ) :
    count k (steps h)=count k [.init,.fourier]+(2^h-1)*count k (block 0)+
      count k [.inverseFourier] := by
  rw [steps,count_append,count_append,count_loop]

/-- Counts from the actual finite descriptor list, not supplied access numbers. -/
theorem descriptor_counts (h : ℕ) :
    count .init (steps h)=1 ∧
    count .forward (steps h)=2^h-1 ∧
    count .backward (steps h)=2^h-1 ∧
    count .seedReflection (steps h)=2^h-1 ∧
    count .mark (steps h)=2^h-1 ∧
    count .threshold (steps h)=2*(2^h-1) ∧
    count .fourier (steps h)=1 ∧
    count .inverseFourier (steps h)=1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [count_steps]
  all_goals simp [count,block,Step.kind,Nat.mul_comm]

/-- The two Fourier labels and all forward preparation calls stay explicit. -/
theorem aggregate_counts (h : ℕ) :
    count .fourier (steps h)+count .inverseFourier (steps h)=2 ∧
    count .init (steps h)+count .forward (steps h)=2^h := by
  obtain ⟨hi,hf,_,_,_,_,hq,hqi⟩ := descriptor_counts h
  have hm : 0<2^h := Nat.pow_pos (by norm_num : 0<2)
  constructor
  · rw [hq,hqi]
  · rw [hi,hf]
    omega

end QuantumAlgorithmResearch.DenseHistory.PaidAEWordPlan

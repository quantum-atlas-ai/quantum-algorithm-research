import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanNative
import Mathlib.Data.List.FinRange
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-!
Explicit finite-data native-emitter entrypoint.
The payload has no output-selector or physical-address function fields.
`List.get` is an explicit finite-list lookup, with no constant-time RAM claim.

The compatibility constructors `reify` and `fromValues` evaluate the original
callbacks or finite output-address lists through `List.ofFn`. Their construction
and address-table storage must be charged apart from native/code emission.
The equalities below prove exact emitted words; they do not establish a uniform
cost for arbitrary callbacks, a host/bit clock, or the complete source/controller
generation pipeline.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandBooleanFiniteData
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

/-- Typed finite payload. Outputs may repeat; only the physical wire table
must be injective. Length and `Nodup` fields express representation validity,
not correctness of a supplied quantum output or emitted-word certificate. -/
structure Data (m n o L : ℕ) where
  graph : BooleanDAG m n
  outputs : List (Fin (m+n))
  outputs_length : outputs.length = o
  physical : List (Fin L)
  physical_length : physical.length = m+n+o
  physical_nodup : physical.Nodup

variable {m n o L : ℕ}

def Data.out (d : Data m n o L) (i : Fin o) : Fin (m+n) :=
  d.outputs.get ⟨i.val, by rw [d.outputs_length]; exact i.isLt⟩

abbrev out (d : Data m n o L) (i : Fin o) : Fin (m+n) := d.out i

def Data.embedding (d : Data m n o L) : Fin (m+n+o) ↪ Fin L where
  toFun i := d.physical.get ⟨i.val, by rw [d.physical_length]; exact i.isLt⟩
  inj' := by
    intro i j h
    have hij := d.physical_nodup.injective_get h
    exact Fin.ext (congrArg (fun a : Fin d.physical.length => a.val) hij)

abbrev embedding (d : Data m n o L) : Fin (m+n+o) ↪ Fin L := d.embedding

/-- This is the original native emitter interpreted on the finite payload. -/
def Data.native (d : Data m n o L) : List (NativeGate L) :=
  grandBooleanNative d.graph d.out d.embedding

abbrev native (d : Data m n o L) : List (NativeGate L) := d.native

/-- This is the original positive finite-gate lowering, with no new program. -/
def Data.code (d : Data m n o L) : List FiniteGateCode :=
  grandBooleanCode d.graph d.out d.embedding

abbrev code (d : Data m n o L) : List FiniteGateCode := d.code

theorem code_eq_nativeLower (d : Data m n o L) : d.code = nativeLower d.native := rfl

/-- Pointwise output-table agreement identifies the finite-data output selector
with an external selector function. -/
theorem out_eq (d : Data m n o L) (f : Fin o → Fin (m+n))
    (hout : ∀ i : Fin o, d.outputs.get ⟨i.val, by rw [d.outputs_length]; exact i.isLt⟩ = f i) :
    d.out = f := by
  funext i
  exact hout i

/-- Pointwise physical-table agreement identifies the finite-data wire injection
with an external embedding. -/
theorem embedding_eq (d : Data m n o L) (e : Fin (m+n+o) ↪ Fin L)
    (hphys : ∀ i : Fin (m+n+o), d.physical.get ⟨i.val, by rw [d.physical_length]; exact i.isLt⟩ = e i) :
    d.embedding = e := by
  apply Function.Embedding.ext
  intro i
  exact hphys i

/-- Extensionality bridge for the complete emitted native gate word. -/
theorem native_eq_grandBooleanNative (d : Data m n o L) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L)
    (hout : ∀ i : Fin o, d.outputs.get ⟨i.val, by rw [d.outputs_length]; exact i.isLt⟩ = f i)
    (hphys : ∀ i : Fin (m+n+o), d.physical.get ⟨i.val, by rw [d.physical_length]; exact i.isLt⟩ = e i) :
    d.native = grandBooleanNative d.graph f e := by
  change grandBooleanNative d.graph d.out d.embedding = _
  rw [out_eq d f hout, embedding_eq d e hphys]

/-- Extensionality bridge for the complete lowered finite-gate word. -/
theorem code_eq_grandBooleanCode (d : Data m n o L) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L)
    (hout : ∀ i : Fin o, d.outputs.get ⟨i.val, by rw [d.outputs_length]; exact i.isLt⟩ = f i)
    (hphys : ∀ i : Fin (m+n+o), d.physical.get ⟨i.val, by rw [d.physical_length]; exact i.isLt⟩ = e i) :
    d.code = grandBooleanCode d.graph f e := by
  change grandBooleanCode d.graph d.out d.embedding = _
  rw [out_eq d f hout, embedding_eq d e hphys]

/-- Paid compatibility entrance: enumerate every old output and physical
address. Neither callback remains in the resulting runtime payload. -/
def Data.reify (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) : Data m n o L where
  graph := g
  outputs := List.ofFn f
  outputs_length := List.length_ofFn
  physical := List.ofFn (fun i => e i)
  physical_length := List.length_ofFn
  physical_nodup := List.nodup_ofFn_ofInjective e.injective

abbrev reify (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) : Data m n o L := Data.reify g f e

theorem reify_outputs (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) : (reify g f e).outputs = List.ofFn f := rfl

theorem reify_physical (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) :
    (reify g f e).physical = List.ofFn (fun i => e i) := rfl

theorem out_reify (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) : (reify g f e).out = f := by
  funext i
  change (List.ofFn f).get ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩ = f i
  rw [List.get_ofFn]
  exact congrArg f (Fin.ext rfl)

theorem embedding_reify (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) : (reify g f e).embedding = e := by
  apply Function.Embedding.ext
  intro i
  change (List.ofFn (fun j => e j)).get
    ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩ = e i
  rw [List.get_ofFn]
  exact congrArg e (Fin.ext rfl)

/-- Complete native-word equality, including every repeated output copy,
the actual NOT/XOR/conjunction cases, and the original positive reverse. -/
theorem native_reify (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) : (reify g f e).native = grandBooleanNative g f e := by
  change grandBooleanNative g (reify g f e).out (reify g f e).embedding = _
  rw [out_reify, embedding_reify]

/-- Literal lowered-word equality, rather than matrix or clean-input equality. -/
theorem code_reify (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) : (reify g f e).code = grandBooleanCode g f e := by
  change grandBooleanCode g (reify g f e).out (reify g f e).embedding = _
  rw [out_reify, embedding_reify]

/-- Range and length are representation validity only. The caller pays for
constructing `values` and the physical table; no correct-output certificate is
an input to this finite-data constructor. Typed conversion uses finite-list
lookup and its cost is not a constant-time RAM assumption. -/
def Data.fromValues (g : BooleanDAG m n) (values : List ℕ)
    (hlen : values.length = o) (hbound : ∀ a ∈ values, a < m+n)
    (e : Fin (m+n+o) ↪ Fin L) : Data m n o L where
  graph := g
  outputs := List.ofFn fun i : Fin o =>
    ⟨values.get ⟨i.val, by rw [hlen]; exact i.isLt⟩,
      hbound _ (List.get_mem ..)⟩
  outputs_length := List.length_ofFn
  physical := List.ofFn fun i => e i
  physical_length := List.length_ofFn
  physical_nodup := List.nodup_ofFn_ofInjective e.injective

abbrev fromValues (g : BooleanDAG m n) (values : List ℕ)
    (hlen : values.length = o) (hbound : ∀ a ∈ values, a < m+n)
    (e : Fin (m+n+o) ↪ Fin L) : Data m n o L := Data.fromValues g values hlen hbound e

theorem out_fromValues (g : BooleanDAG m n) (values : List ℕ)
    (hlen : values.length = o) (hbound : ∀ a ∈ values, a < m+n)
    (e : Fin (m+n+o) ↪ Fin L) (i : Fin o) :
    (fromValues g values hlen hbound e).out i =
      ⟨values.get ⟨i.val, by rw [hlen]; exact i.isLt⟩,
        hbound _ (List.get_mem ..)⟩ := by
  apply Fin.ext
  simp [Data.out, Data.fromValues]

theorem embedding_fromValues (g : BooleanDAG m n) (values : List ℕ)
    (hlen : values.length = o) (hbound : ∀ a ∈ values, a < m+n)
    (e : Fin (m+n+o) ↪ Fin L) :
    (fromValues g values hlen hbound e).embedding = e := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  simp [Data.embedding, Data.fromValues]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandBooleanFiniteData

module

public import QuantumAlgorithmResearch.MultivarNorm.JointPackingData

@[expose] public section

open Qatlib.Concepts.BlockEncoding.EncodingCore

/-! # Explicit memory layout for a single original identity channel

The memory label is untouched by the raw query. Work uses one label;
saved state coordinates use separate labels and the original external port.
No additional identity block or controlled oracle is supplied as input.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- Attach a numerical memory label and choose a column of the original frame. -/
noncomputable def packingMemoryFrame {M Aux I K : Type} [DecidableEq M]
    (R : Matrix Aux I ℂ) (tag : K → M) (port : K → I) :
    Matrix (M × Aux) K ℂ :=
  fun p k => if p.1 = tag k then R p.2 (port k) else 0

/-- One work label and one label for each saved state coordinate. -/
abbrev PackingMemoryAux (Aux X : Type) := (Unit ⊕ X) × Aux

/-- The original selected frame, placed wholly in the work label. -/
noncomputable def packingMemoryWork (X : Type) {Aux I : Type} [DecidableEq X]
    (R : Matrix Aux I ℂ) : Matrix (PackingMemoryAux Aux X) I ℂ :=
  packingMemoryFrame R (fun _ => Sum.inl ()) id

/-- Reuse the single external identity port in distinct saved memory labels. -/
noncomputable def packingMemorySaved (X : Type) {Aux I : Type} [DecidableEq X]
    (R : Matrix Aux (I ⊕ Unit) ℂ) : Matrix (PackingMemoryAux Aux X) X ℂ :=
  packingMemoryFrame R Sum.inr (fun _ => Sum.inr ())

/-- An unconditional original query with untouched memory, only reassociated. -/
def packingMemoryRaw (M : Type) [DecidableEq M] {Aux S : Type}
    (U : Matrix (Aux × S) (Aux × S) ℂ) :
    Matrix ((M × Aux) × S) ((M × Aux) × S) ℂ :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.independentLiftRight (J := M) U

end QuantumAlgorithmResearch.MultivarNorm

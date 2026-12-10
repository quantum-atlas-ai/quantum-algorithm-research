module

public import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData
public import QuantumAlgorithmResearch.MultivarNorm.OneQuerySignalData
public import Mathlib.Data.Matrix.Block
/-! # Numerical transfer blocks and raw joint-access coordinates

These definitions expose the supplied raw block. They do not assume the
four target corners of a constructed macro or the final polynomial output.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- Complete known numerical contraction, including injection and collection. -/
noncomputable def packingTransfer {X Y : Type} (a : Matrix X Y ℂ)
    (b : EuclideanSpace ℂ X) (c : Y → ℂ) (d : ℂ) :
    Matrix (X ⊕ Unit) (Y ⊕ Unit) ℂ :=
  Matrix.fromBlocks a (fun x (_ : Unit) => b x)
    (fun (_ : Unit) y => c y) (fun (_ _ : Unit) => d)

/-- Source letter transitions, fixed independently of the signal tuple. -/
noncomputable def packingTransition {X Y J : Type} [Fintype Y]
    (a : Matrix X Y ℂ) (F : J → Matrix Y X ℂ) : J → Matrix X X ℂ :=
  fun j => a * F j

/-- Complex-linear collection rows, without a conjugation of source coefficients. -/
noncomputable def packingCollection {X Y J : Type} [Fintype Y]
    (c : Y → ℂ) (F : J → Matrix Y X ℂ) : J → X → ℂ :=
  fun j x => ∑ y, c y * F j y x

/-- The prescribed joint block plus its external identity channel. -/
noncomputable def packingJointBlock {X Y J S : Type} [Fintype J] [DecidableEq S]
    (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) :
    Matrix ((Y ⊕ Unit) × S) ((X ⊕ Unit) × S) ℂ :=
  fun p q => match p.1, q.1 with
    | Sum.inl y, Sum.inl x => ∑ j, F j y x * A j p.2 q.2
    | Sum.inr _, Sum.inr _ => (1 : Matrix S S ℂ) p.2 q.2
    | _, _ => 0

/-- State columns of the common clean selected frame. -/
def packingStateIndex {X S : Type} (p : X × S) : (X ⊕ Unit) × S :=
  (Sum.inl p.1, p.2)

/-- External signal columns of that same selected frame. -/
def packingExternalIndex {X S : Type} (s : S) : (X ⊕ Unit) × S :=
  (Sum.inr (), s)

/-- Numerical state subframe; its source is the entire selected numerical frame. -/
def packingStateFrame {Aux X : Type} (J : Matrix Aux (X ⊕ Unit) ℂ) : Matrix Aux X ℂ :=
  J.submatrix id Sum.inl

/-- External frame selected from the same full clean frame as the state. -/
noncomputable def packingExternalFrame {Aux X S : Type}
    [_unusedFintypeAux : Fintype Aux] [_unusedDecidableEqAux : DecidableEq Aux] [_unusedFintypeS : Fintype S] [DecidableEq S]
    (J : Matrix Aux (X ⊕ Unit) ℂ) : Matrix ((Aux ⊕ Aux) × S) S ℂ :=
  (oneQuerySignalFrame (S := S) J).submatrix id packingExternalIndex

end QuantumAlgorithmResearch.MultivarNorm

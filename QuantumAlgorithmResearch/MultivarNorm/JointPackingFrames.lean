module

public import QuantumAlgorithmResearch.MultivarNorm.JointPacking
public import QuantumAlgorithmResearch.MultivarNorm.OneQueryConstructed

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # State and external ports belong to one common clean selected frame -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- Subframe Gram is a literal corner of the original Gram. -/
theorem packing_subframe_gram {H R I O : Type} [Fintype H]
    (Z : Matrix H R ℂ) (f : I → R) (g : O → R) :
    (Z.submatrix id f)ᴴ * Z.submatrix id g = (Zᴴ * Z).submatrix f g := by
  ext i j
  rfl

/-- A compressed subframe is extracted from the same complete selected block. -/
theorem packing_subframe_compress {H R I O : Type} [Fintype H]
    (Z : Matrix H R ℂ) (W : Matrix H H ℂ) (f : O → R) (g : I → R) :
    compress (Z.submatrix id f) W (Z.submatrix id g) =
      (compress Z W Z).submatrix f g := by
  ext i j
  rfl

/-- Taking the state columns before or after the signal lift is identical. -/
theorem packing_state_signal {Aux X S : Type} [_unusedFintypeAux : Fintype Aux] [_unusedDecidableEqAux : DecidableEq Aux]
    [_unusedFintypeS : Fintype S] [DecidableEq S] (Jnum : Matrix Aux (X ⊕ Unit) ℂ) :
    oneQuerySignalFrame (S := S) (packingStateFrame Jnum) =
      (oneQuerySignalFrame (S := S) Jnum).submatrix id packingStateIndex := by
  ext ⟨a,s⟩ ⟨x,t⟩
  cases a <;> rfl

/-- The numerical state subframe is already isometric before signal choice. -/
theorem packing_state_isometry {Aux X : Type} [Fintype Aux] [_unusedDecidableEqAux : DecidableEq Aux]
    [_unusedFintypeX : Fintype X] [DecidableEq X] (Jnum : Matrix Aux (X ⊕ Unit) ℂ)
    (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jnum) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingStateFrame Jnum) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry packingStateFrame
  rw [packing_subframe_gram, show Jnumᴴ * Jnum = 1 from hJ]
  ext x y
  simp [Matrix.one_apply]

/-- State and saved numerical frames stay orthogonal in the clean copy. -/
theorem packing_state_saved_orthogonal {Aux X : Type}
    [Fintype Aux] [_unusedDecidableEqAux : DecidableEq Aux] [_unusedFintypeX : Fintype X] [_unusedDecidableEqX : DecidableEq X]
    (Jnum : Matrix Aux (X ⊕ Unit) ℂ) (Sc : Matrix Aux X ℂ)
    (horth : Jnumᴴ * Sc = 0) :
    (oneQueryClean (packingStateFrame Jnum))ᴴ * oneQueryClean Sc = 0 := by
  rw [one_query_clean_gram]
  have h : (packingStateFrame Jnum)ᴴ * Sc = (Jnumᴴ * Sc).submatrix Sum.inl id := by
    ext i j
    rfl
  rw [h, horth]
  rfl

/-- The same whole selected frame certifies the external isometry and cross Gram. -/
theorem packing_external_geometry {Aux X S : Type}
    [Fintype Aux] [DecidableEq Aux] [_unusedFintypeX : Fintype X] [DecidableEq X]
    [Fintype S] [DecidableEq S] (Jnum : Matrix Aux (X ⊕ Unit) ℂ)
    (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jnum) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingExternalFrame (S := S) Jnum) ∧
      (oneQuerySignalFrame (S := S) (packingStateFrame Jnum))ᴴ *
        packingExternalFrame (S := S) Jnum = 0 := by
  have hZ := oneQuerySignalFrame_isometry (S := S) hJ
  constructor
  · unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry packingExternalFrame
    rw [packing_subframe_gram, show
      (oneQuerySignalFrame (S := S) Jnum)ᴴ * oneQuerySignalFrame (S := S) Jnum = 1 from hZ]
    ext s t
    simp [packingExternalIndex, Matrix.one_apply]
  · rw [packing_state_signal]
    unfold packingExternalFrame
    rw [packing_subframe_gram, show
      (oneQuerySignalFrame (S := S) Jnum)ᴴ * oneQuerySignalFrame (S := S) Jnum = 1 from hZ]
    ext p t
    simp [Matrix.one_apply, packingStateIndex, packingExternalIndex]

end QuantumAlgorithmResearch.MultivarNorm

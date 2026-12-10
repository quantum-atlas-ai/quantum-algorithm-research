module

public import QuantumAlgorithmResearch.MultivarNorm.TailGradeData
public import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! # Known numerical frames for the polynomial response grades -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

variable {X J : Type} [Fintype X]

/-- The rank of a grade is selected from known coefficient data. -/
noncomputable def responseGradeRank (H : List J → EuclideanSpace ℂ X) (s : ℕ) : ℕ :=
  Module.finrank ℂ (responseGrade H s)

/-- A numerical orthonormal basis of each grade, independent of the oracle tuple. -/
noncomputable def responseGradeFrame (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    Matrix X (Fin (responseGradeRank H s)) ℂ :=
  fun x i => ((stdOrthonormalBasis ℂ (responseGrade H s)) i).val x

end QuantumAlgorithmResearch.MultivarNorm

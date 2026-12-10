module

public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticData
public import QuantumAlgorithmResearch.MultivarNorm.TailGradeFrameData
/-! # Explicit coordinate data for the two binomial feedback grades -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The two nonzero-length possibilities of the full response. -/
noncomputable def binomialGradeVector (t : ℝ) (u : ℂ) (s : Fin 2) :
    EuclideanSpace ℂ (Fin 3) :=
  if s = 0 then reenteredQuadraticH t u [] else reenteredQuadraticH t u [true]

/-- A fixed coordinate projector, with no basis choice. -/
def binomialCoordinateProjector (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (Pi.single i 1)

/-- Vanishing grades are represented by the zero matrix, not by a spurious port. -/
noncomputable def binomialGradeProjector (t : ℝ) (u : ℂ) (s : Fin 2) :
    Matrix (Fin 3) (Fin 3) ℂ := by
  classical
  exact if s = 0 then
    if t = 0 then 0 else binomialCoordinateProjector 1
  else if (t : ℂ)*u = 0 then 0 else binomialCoordinateProjector 0

end QuantumAlgorithmResearch.MultivarNorm

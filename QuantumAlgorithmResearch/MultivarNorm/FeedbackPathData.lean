module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackLayersData
/-! # Full-space internal projector and finite feedback path sum -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Sum of known active-port range projectors; ranks may differ or vanish. -/
noncomputable def feedbackActiveProjector (ps : List (FeedbackPort H)) : Matrix H H ℂ :=
  (ps.map (fun p => p.active * p.activeᴴ)).sum

/-- Finite internal path sum; the surrounding projector restricts its zeroth term. -/
noncomputable def feedbackPathSum (U : Matrix H H ℂ) (ps : List (FeedbackPort H)) :
    Matrix H H ℂ :=
  ∑ t ∈ Finset.range ps.length, (feedbackActiveProjector ps * U * feedbackActiveProjector ps) ^ t

end QuantumAlgorithmResearch.MultivarNorm

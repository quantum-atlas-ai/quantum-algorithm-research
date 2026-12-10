module

import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedObstruction
import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticFilter

/-! Checks public theorem names and reduction of data imported transitively. -/

#check QuantumAlgorithmResearch.MultivarNorm.quadratic_weighted_uniform_iff
#check QuantumAlgorithmResearch.MultivarNorm.reentered_quadratic_filter

example : QuantumAlgorithmResearch.MultivarNorm.quadraticF false =
    !![0, 0, 1; 1, 0, 0; 0, 0, 0] := rfl

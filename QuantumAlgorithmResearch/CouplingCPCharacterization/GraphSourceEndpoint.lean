import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphWeights
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
set_option backward.isDefEq.respectTransparency false
/-! # Original graph source Gram positivity, trace and qsample consumers

These concern the unchanged source formula and the derived original Gibbs law.
Physical identification is supplied by the downstream OriginalPhysical module.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder

/-- Original input-output reshuffling, without a context-dependent environment tag. -/
theorem originalGraph_reshuffled_posSemidef {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) : (General.reshuffled (originalGraphSource G site)).PosSemidef := by
  let B : Matrix (Fin 8) (ColouredConfig G × ColouredConfig G) ℂ :=
    fun r ax => (originalGraphGram G site ax.1 ax.2 r : ℂ)
  have he : General.reshuffled (originalGraphSource G site) = B.conjTranspose * B := by
    ext ax by'
    simp only [General.reshuffled, originalGraphSource, Matrix.mul_apply, Matrix.conjTranspose_apply, B,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (originalGraphCoupling_gram G site _ _ _ _)
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self B

theorem original_graph_lift_trace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (A : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    Matrix.trace (General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site) A) =
      Matrix.trace A := General.weightedLift_trace (originalGraphStationaryLaw G site) A

theorem original_graph_lift_target {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) :
    General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site)
      (General.sourceTarget (originalGraphStationaryLaw G site)) =
        General.sourceTarget (originalGraphStationaryLaw G site) :=
  General.weightedLift_target (originalGraphStationaryLaw G site)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

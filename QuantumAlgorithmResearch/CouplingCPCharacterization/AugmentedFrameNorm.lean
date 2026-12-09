import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphFreshFrame
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.RandCompile.ChannelBudget

/-! # Derived norm transport for the original augmented physical input frame -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

noncomputable def augmentedGraphNumberedBasis {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) : Fin (Fintype.card (AugmentedConfig G)) → Reg (compilerQubits n q degree) := fun s =>
  let a := (Fintype.equivFin (AugmentedConfig G)).symm s
  graphEncode n q degree a.1.val (graphSiteLabel q a.2)

noncomputable def augmentedGraphNumberedReference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    Matrix (Fin (Fintype.card (AugmentedConfig G)) × Fin r) (Fin (Fintype.card (AugmentedConfig G)) × Fin r) ℂ :=
  Matrix.reindex ((Fintype.equivFin (AugmentedConfig G)).prodCongr (Equiv.refl (Fin r)))
    ((Fintype.equivFin (AugmentedConfig G)).prodCongr (Equiv.refl (Fin r))) X

theorem augmentedGraphNumberedBasis_injective {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hq : n ≤ 2 ^ q) : Function.Injective (augmentedGraphNumberedBasis G q degree) := by
  intro s t h
  let e := Fintype.equivFin (AugmentedConfig G)
  have hp : (((e.symm s).1.val, graphSiteLabel q (e.symm s).2) : SpinConfig n × (Fin q → Bool)) =
      ((e.symm t).1.val, graphSiteLabel q (e.symm t).2) := graphEncode_injective n q degree h
  apply e.symm.injective
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst hp)
  · apply oldLabelPattern_site_injective n q degree hq
    exact congrArg (oldLabelPattern q) (congrArg Prod.snd hp)

theorem augmentedGraphRawFrame_numbered {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    augmentedGraphRawFrame G q degree X =
      labelRawFrame (augmentedGraphNumberedBasis G q degree) (augmentedGraphNumberedReference G X) := by
  unfold augmentedGraphRawFrame augmentedGraphEncodedOperator labelRawFrame
  simp_rw [← Equiv.sum_comp (Fintype.equivFin (AugmentedConfig G)).symm]
  rfl

theorem augmentedGraphRawFrame_traceNorm {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hq : n ≤ 2 ^ q)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    Matrix.traceNorm (augmentedGraphRawFrame G q degree X) = Matrix.traceNorm X := by
  rw [augmentedGraphRawFrame_numbered,
    labelRawFrame_traceNorm _ (augmentedGraphNumberedBasis_injective G q degree hq)]
  exact diamond_traceNorm_reindex _ X

/-- The whole actual pre-refresh CPTP output, rather than a sum of separately
bounded conditional branches. The factor two is the existing raw complex bound. -/
theorem preRefreshGraphReference_traceNorm_le_two {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    Matrix.traceNorm (preRefreshGraphReference G X) ≤ 2 * Matrix.traceNorm X := by
  have h := ContextualSource.channel_reference_raw_le_two
    (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree) r (augmentedGraphRawFrame G q degree X)
  rw [compiler_preRefresh_reference G q degree hn hq rows hrows hmem hdegree,
    graphRawFrame_traceNorm, augmentedGraphRawFrame_traceNorm G q degree hq] at h
  exact h

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

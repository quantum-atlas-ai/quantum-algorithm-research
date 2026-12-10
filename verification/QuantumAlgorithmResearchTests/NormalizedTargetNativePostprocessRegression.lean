module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetNativePostprocess
import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetAdaptiveJumpCore
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureDefs
import Qatlib.Concepts.HspRecovery.SieveLaw.MixedSelectivePerturbation

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetNativePostprocessRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder

private def highCoordinates (l m : ℕ) : Fin m ↪ Fin (l + m) where
  toFun j := finSumFinEquiv (Sum.inr j)
  inj' _ _ h := Sum.inr.inj (finSumFinEquiv.injective h)

private noncomputable def highPostprocess (l m : ℕ) (hm : 2 ≤ m) :
    QuantumChannel (l + m) (l + m) :=
  embeddedNativeTracelessChannel (nativeCoordinateEmbedding (highCoordinates l m))
    (native_coordinate_embedding_isometry (highCoordinates l m)) hm

/-- Postprocessing the actual FiniteMultiplicity success flag by the
embedded signed-pair and jump channel preserves its Born mass and
transports preparation and implementation error on the supplied reference. -/
theorem finite_multiplicity_native_postprocess_precision
    (l m r : ℕ) (hm : 2 ≤ m) (κ μ C e c : ℝ)
    (hκ : 0 < κ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : μ * C ≤ κ ^ 2)
    (M : Operator (l + m))
    (X Y : Matrix (Fin r × Fin (l + m)) (Fin r × Fin (l + m)) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hX1 : Matrix.trace X = 1) (hY1 : Matrix.trace Y = 1)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let I := liftInstrument l m κ μ C e c hκ hμ hμ1 he hc htni
    let T := highPostprocess l m hm
    let J := postprocessFlags I (fun b => if b then T else QuantumChannel.id (l + m))
    let A := ChannelAmplification (J.branch true) r X
    let B := ChannelAmplification (T.map.comp (conjBranch M)) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace (ChannelAmplification (conjBranch M) r Y)).re
    let f : Fin l ⊕ Fin m ≃ Fin (l + m) := finSumFinEquiv
    Matrix.traceNorm (ChannelAmplification (I.branch true) r Y -
      ChannelAmplification (conjBranch M) r Y) ≤ ε →
    Matrix.trace A = ((μ * C / κ ^ 2 : ℝ) : ℂ) * (∑ a : Fin r, ∑ i : Fin l,
      X (a, f (Sum.inl i)) (a, f (Sum.inl i))) +
      (μ : ℂ) * (∑ a : Fin r, ∑ j : Fin m, X (a, f (Sum.inr j)) (a, f (Sum.inr j))) ∧
    p ≤ 1 ∧ |p - q| ≤ η / 2 + ε ∧
    (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
    (η / 2 + ε < q → q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
      Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
        (η / 2 + ε) / max p q) := by
  intro I T J A B p q f hraw
  have hBranch : J.branch true = T.map.comp (I.branch true) := rfl
  have hMass : Matrix.trace A = Matrix.trace (ChannelAmplification (I.branch true) r X) := by
    change Matrix.trace (ChannelAmplification (J.branch true) r X) = _
    rw [hBranch]
    exact (postprocess_amplified_flag_comparison (I.branch true) (conjBranch M)
      (I.cp true) (completelyPositive_conjBranch M) T X Y hX hY).1
  have hTargetMass : (Matrix.trace B).re = q := by
    exact congrArg Complex.re (postprocess_amplified_flag_comparison
      (I.branch true) (conjBranch M) (I.cp true) (completelyPositive_conjBranch M)
      T X Y hX hY).2.1
  have hBudget : Matrix.traceNorm (ChannelAmplification (J.branch true) r Y - B) ≤ ε := by
    rw [hBranch]
    exact (postprocess_amplified_flag_comparison (I.branch true) (conjBranch M)
      (I.cp true) (completelyPositive_conjBranch M) T Y Y hY hY).2.2.trans hraw
  refine ⟨hMass.trans (finite_multiplicity_amplified_mass_eq_populations
    l m r κ μ C e c hκ hμ hμ1 he hc htni X), ?_⟩
  have hTr : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [hX1, hY1]
  have hPrec := normalized_target_precision (J.branch true) (T.map.comp (conjBranch M))
    (J.cp true) (J.tni true) (T.completelyPositive.comp (completelyPositive_conjBranch M))
    X Y hX hY hTr η ε hprep hBudget
  change p ≤ (Matrix.trace X).re ∧ |p - (Matrix.trace B).re| ≤ η / 2 + ε ∧
    ((Matrix.trace B).re = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
    (η / 2 + ε < (Matrix.trace B).re → (Matrix.trace B).re - (η / 2 + ε) ≤ p ∧ 0 < p ∧
      Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
        (η / 2 + ε) / max p (Matrix.trace B).re) at hPrec
  rw [hTargetMass, hX1, Complex.one_re] at hPrec
  exact hPrec

end Qatlib.Tests.NormalizedTargetNativePostprocessRegression

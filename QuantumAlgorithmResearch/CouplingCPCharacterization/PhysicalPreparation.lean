import QuantumAlgorithmResearch.CouplingCPCharacterization.PhysicalHybrid
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalMixingPrecision
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive

/-! # Actual physical repeat prepares the original qsample to requested precision

Input is any density in the actual clean legal encoding. The full bounded
retry-failure output is included at every iteration. This theorem counts no
free D_pi/partition/ratio/ranking input and does not assert controller costs.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder
open General

/-- The output is a physical density, from actual encoding positivity and
isometry plus genuine repeated-program CPTP. -/
theorem compiler_repeated_density {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    IsDensityOperator ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
      (augmentedGraphEncodedOperator G q degree A)) := by
  have hp := augmentedGraphEncodedOperator_posSemidef G q degree A hA
  have hnA : Matrix.traceNorm A = 1 := by
    simpa using congrArg Complex.re (hA.traceNorm_eq_trace.trans htr)
  have ht : Matrix.trace (augmentedGraphEncodedOperator G q degree A) = 1 := by
    have h := hp.traceNorm_eq_trace
    rw [augmentedGraphEncodedOperator_traceNorm G q degree hq A, hnA] at h
    exact h.symm
  let T := compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m
  exact ⟨T.completelyPositive.positive hp, (T.tracePreserving _).trans ht⟩

/-- End-to-end quantum error for the SAME actual step repeated by the actual
outer controller count. The compact controller's classical bill and input
initialization remain separate, explicitly unpaid obligations. -/
theorem compiler_physical_qsample_precision {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    let m := compilerMixingSteps n K
    Matrix.traceNorm
      ((compilerRepeatedChannel G (labelBits n) degree hn rows hrows hmem hdegree (labelRetryCount m K) m).map
        (augmentedGraphEncodedOperator G (labelBits n) degree A) -
        augmentedGraphEncodedOperator G (labelBits n) degree
          (sourceTarget (augmentedGraphStationaryLaw G hn))) / 2 ≤ (1 / 2 : ℝ) ^ K := by
  let m := compilerMixingSteps n K
  let Enc := augmentedGraphEncodingMap G (labelBits n) degree
  let T := compilerRepeatedChannel G (labelBits n) degree hn rows hrows hmem hdegree (labelRetryCount m K) m
  let Q := sourceTarget (augmentedGraphStationaryLaw G hn)
  let B := originalLiftIterate G hn m A
  have hm := compilerMixingSteps_pos n K hn
  have hh := compiler_repeated_precision_error G degree m K hn hm rows hrows hmem hdegree A hA htr
  have hi := original_density_mixing_precision_from_rows G degree hn rows hrows hmem hdegree hmax K A hA htr
  have hnorm : Matrix.traceNorm (Enc B - Enc Q) = Matrix.traceNorm (B - Q) := by
    rw [← map_sub]
    exact augmentedGraphEncodedOperator_traceNorm G (labelBits n) degree (labelBits_bounds n hn).1 (B - Q)
  have hs : T.map (Enc A) - Enc Q = (T.map (Enc A) - Enc B) + (Enc B - Enc Q) := by abel
  change Matrix.traceNorm (T.map (Enc A) - Enc Q) / 2 ≤ (1 / 2 : ℝ) ^ K
  rw [hs]
  have h := Matrix.traceNorm_add_le (T.map (Enc A) - Enc B) (Enc B - Enc Q)
  rw [hnorm] at h
  have he : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  change Matrix.traceNorm (T.map (Enc A) - Enc B) / 2 ≤ (1 / 2 : ℝ) ^ K / 4 at hh
  change Matrix.traceNorm (B - Q) / 2 ≤ (1 / 2 : ℝ) ^ K / 2 at hi
  linarith

/-- One consumer binds unconditional physical density, requested error and
every quantum path bill to the SAME actual repeated program and retry count.
This is still not a compact-controller classical/initialization cost theorem. -/
theorem compiler_physical_preparation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    let q := labelBits n
    let m := compilerMixingSteps n K
    let k := labelRetryCount m K
    IsDensityOperator ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
      (augmentedGraphEncodedOperator G q degree A)) ∧
    Matrix.traceNorm
      ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
        (augmentedGraphEncodedOperator G q degree A) -
        augmentedGraphEncodedOperator G q degree (sourceTarget (augmentedGraphStationaryLaw G hn))) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
    ∀ ψ t, t ∈ observedTraces 1 (compilerRepeatedProgram n q degree hn rows k m) ψ →
      t.queries = 0 ∧
      t.gates ≤ m * (1720 + q + (if n = 2 ^ q then q else
        k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1))) ∧
      t.measurements ≤ m * (q + 3 + (if n = 2 ^ q then 0 else k * (q + 1))) := by
  exact ⟨compiler_repeated_density G (labelBits n) degree hn (labelBits_bounds n hn).1
      rows hrows hmem hdegree _ _ A hA htr,
    compiler_physical_qsample_precision G degree hn rows hrows hmem hdegree hmax K A hA htr,
    compiler_repeated_paths n (labelBits n) degree hn rows hdegree hmax _ _⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

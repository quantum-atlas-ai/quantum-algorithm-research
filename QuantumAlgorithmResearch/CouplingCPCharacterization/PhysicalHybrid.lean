import QuantumAlgorithmResearch.CouplingCPCharacterization.PhysicalOperatorBounds
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalDensityDomination
import Qatlib.Concepts.ReferenceError.DensityToRaw.ChannelTraceContraction
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.ReferenceError.DensityToRaw

/-! # Hybrid error of the actual physical repeat against the original lift

Actual and ideal encoded outputs are positive. Their difference is Hermitian,
so the pinned CPTP contraction theorem applies with constant one. Every final
retry failure remains in the genuine repeated channel; no abort is inserted.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder
open General

/-- Arbitrary legal-density input, the actual repeated physical program, and
the SAME original ideal power. The finite retry failure is retained at every
step. The one-step approximation is paid m times, without factors 2^m. -/
theorem compiler_repeated_hybrid_error {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
      ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
        (augmentedGraphEncodedOperator G q degree A) -
        augmentedGraphEncodedOperator G q degree (originalLiftIterate G hn m A)) / 2 ≤
      2 * (m : ℝ) * (((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) ^ k := by
  let Enc := augmentedGraphEncodingMap G q degree
  let T := compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k
  let R (j : ℕ) := compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k j
  let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
  have hp (j : ℕ) : (originalLiftIterate G hn j A).PosSemidef := originalLiftIterate_posSemidef G hn j A hA
  have hnorm (j : ℕ) : Matrix.traceNorm (originalLiftIterate G hn j A) = 1 := by
    have h := (hp j).traceNorm_eq_trace.trans ((originalLiftIterate_trace G hn j A).trans htr)
    simpa using congrArg Complex.re h
  change Matrix.traceNorm ((R m).map (Enc A) - Enc (originalLiftIterate G hn m A)) / 2 ≤ 2 * m * f ^ k
  induction m with
  | zero => simp [R, compilerRepeatedChannel_zero, originalLiftIterate]
  | succ m ih =>
    let B := originalLiftIterate G hn m A
    have he : ((R m).map (Enc A) - Enc B).IsHermitian :=
      ((R m).completelyPositive.positive (augmentedGraphEncodedOperator_posSemidef G q degree A hA)).1.sub
        (augmentedGraphEncodedOperator_posSemidef G q degree B (hp m)).1
    have hc := channel_hermitian_trace_contraction T he
    have hl := compiler_graph_step_operator_error G q degree hn hq rows hrows hmem hdegree k hk B
    rw [hnorm m, mul_one] at hl
    have hs : (R (m + 1)).map (Enc A) - Enc (originalLiftIterate G hn (m + 1) A) =
        T.map ((R m).map (Enc A) - Enc B) +
          (T.map (Enc B) - Enc (weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) B)) := by
      rw [map_sub, sub_add_sub_cancel]
      exact congrArg (fun X => X - Enc (originalLiftIterate G hn (m + 1) A))
        (compilerRepeatedChannel_succ G q degree hn rows hrows hmem hdegree k m (Enc A))
    rw [hs]
    have ht := Matrix.traceNorm_add_le (T.map ((R m).map (Enc A) - Enc B))
      (T.map (Enc B) - Enc (weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) B))
    have hi : Matrix.traceNorm ((R m).map (Enc A) - Enc B) / 2 ≤ 2 * (m : ℝ) * f ^ k := ih
    have hb : Matrix.traceNorm (T.map (Enc B) -
        Enc (weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) B)) / 2 ≤ 2 * f ^ k := hl
    push_cast
    nlinarith

/-- Actual labelBits/retry schedule: the entire m-fold physical approximation
uses at most one quarter of the requested half trace error. -/
theorem compiler_repeated_precision_error {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree m K : ℕ) (hn : 0 < n) (hm : 0 < m) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
      ((compilerRepeatedChannel G (labelBits n) degree hn rows hrows hmem hdegree (labelRetryCount m K) m).map
        (augmentedGraphEncodedOperator G (labelBits n) degree A) -
        augmentedGraphEncodedOperator G (labelBits n) degree (originalLiftIterate G hn m A)) / 2 ≤
      (1 / 2 : ℝ) ^ K / 4 := by
  have hk : 0 < labelRetryCount m K := by unfold labelRetryCount; omega
  have h := compiler_repeated_hybrid_error G (labelBits n) degree hn (labelBits_bounds n hn).1
    rows hrows hmem hdegree (labelRetryCount m K) hk m A hA htr
  have hf := (labelRetry_failure_lt_half n hn).2.le
  have hfn := (labelRetry_failure_lt_half n hn).1
  have hp := pow_le_pow_left₀ hfn hf (labelRetryCount m K)
  have hb := labelRetryCount_budget m K hm
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (m : ℝ) by positivity)])

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

import QuantumAlgorithmResearch.CouplingCPCharacterization.FreshStepError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict consumers of the SAME whole program versus the ORIGINAL augmented lift. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPFreshStep
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open scoped BigOperators Classical

-- Actual old-read/site/reset followed by actual bounded retry is CPTP on all
-- physical inputs, including padded labels, with no clean-input premise.
noncomputable example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) :
    QuantumChannel (2 ^ compilerQubits n q degree) (2 ^ compilerQubits n q degree) :=
  compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
        (augmentedGraphEncodedOperator G q degree A) =
      (1 - f ^ k) • augmentedGraphEncodedOperator G q degree
        (General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A) +
      f ^ k • graphEncodedOperator G q degree (fun _ => false) (fun _ => false) (preRefreshGraphMap G A) :=
  compiler_graph_step_original_operator G q degree hn hq rows hrows hmem hdegree k hk A

-- Complete shared-history raw/reference identity: all final failures remain.
example {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    tensorLeft (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
        (augmentedGraphRawFrame G q degree X) =
      (1 - f ^ k) • augmentedGraphRawFrame G q degree (augmentedOriginalReference G hn X) +
        f ^ k • graphRawFrame G q degree (fun _ => false) (fun _ => false) (preRefreshGraphReference G X) :=
  compiler_graph_step_original_reference G q degree hn hq rows hrows hmem hdegree k hk X

-- The input norm is derived from actual coordinates, not an isometry certificate.
example {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q degree : ℕ) (hq : n ≤ 2 ^ q)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    Matrix.traceNorm (augmentedGraphRawFrame G q degree X) = Matrix.traceNorm X :=
  augmentedGraphRawFrame_traceNorm G q degree hq X

example {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
    (1 / 2 : ℝ) * Matrix.traceNorm
      (tensorLeft (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
          (augmentedGraphRawFrame G q degree X) -
        augmentedGraphRawFrame G q degree (augmentedOriginalReference G hn X)) ≤
      2 * f ^ k * Matrix.traceNorm X :=
  compiler_graph_step_original_error G q degree hn hq rows hrows hmem hdegree k hk X

-- Real emitted q,k schedule, still only m times a one-step bound.
example {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree m K : ℕ) (hn : 0 < n) (hm : 0 < m) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    (m : ℝ) * ((1 / 2 : ℝ) * Matrix.traceNorm
      (tensorLeft (compilerGraphStepChannel G (labelBits n) degree hn rows hrows hmem hdegree (labelRetryCount m K)).map
          (augmentedGraphRawFrame G (labelBits n) degree X) -
        augmentedGraphRawFrame G (labelBits n) degree (augmentedOriginalReference G hn X))) ≤
      ((1 / 2 : ℝ) ^ K / 4) * Matrix.traceNorm X :=
  compiler_graph_step_precision_budget G degree m K hn hm rows hrows hmem hdegree X

-- Actual whole-program costs, including every retry/fallback branch.
example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (k : ℕ) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerGraphStepProgram n q degree hn rows k) ψ →
      t.queries = 0 ∧
      t.gates ≤ 1720 + q + (if n = 2 ^ q then q else k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1)) ∧
      t.measurements ≤ q + 3 + (if n = 2 ^ q then 0 else k * (q + 1)) :=
  compiler_graph_step_paths n q degree hn rows hdegree hmax k

#print axioms compiler_graph_step_comp
#print axioms compiler_graph_step_original_operator
#print axioms compiler_graph_step_original_reference
#print axioms augmentedGraphRawFrame_traceNorm
#print axioms compiler_graph_step_original_error
#print axioms compiler_graph_step_precision_budget
#print axioms compiler_graph_step_paths
end Tests.CouplingCPFreshStep

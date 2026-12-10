import QuantumAlgorithmResearch.CouplingCPCharacterization.FreshStepSemantics
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Actual whole-step error against the same original augmented source

Both input norm transport and the true retry position are proved. The factor
two comes from the existing general complex-input CPTP bound, not an assumed
sum of branch norms or an unproved sharp contraction theorem.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Classical

theorem graphRetry_reference_error {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (k : ℕ) (hk : 0 < k)
    (Y : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
    (1 / 2 : ℝ) * Matrix.traceNorm
      (tensorLeft (labelQuantumMap (labelRetryProgram (compilerLabelWire n q degree) (compilerFlag n q degree)
          (compilerWork n q degree) n k)) (graphRawFrame G q degree (fun _ => false) (fun _ => false) Y) -
        graphUniformRawFrame G q degree Y) ≤ f ^ k * Matrix.traceNorm Y := by
  obtain ⟨hd, hw⟩ := compiler_label_layout n q degree
  obtain ⟨hl, hf, hc⟩ := graphNumberedBasis_clean G q degree
  have h := labelRetryProgram_reference_error _ (compilerGraphLabel_injective n q degree) _ _ hd hw n hn hq k hk
    (graphNumberedBasis G q degree (fun _ => false)) (graphNumberedBasis_injective G q degree _) hl hf hc
    (graphNumberedReference G Y)
  rw [labelRetryChannel_map, ← graphRawFrame_numbered, ← graphUniformRawFrame_numbered G q degree hq,
    graphNumberedReference_traceNorm] at h
  exact h

/-- Half trace-norm error of the SAME actual full emitted step, on arbitrary
complex augmented/reference input, compared with the ORIGINAL weighted lift. -/
theorem compiler_graph_step_original_error {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
    (1 / 2 : ℝ) * Matrix.traceNorm
      (tensorLeft (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
          (augmentedGraphRawFrame G q degree X) -
        augmentedGraphRawFrame G q degree (augmentedOriginalReference G hn X)) ≤
      2 * f ^ k * Matrix.traceNorm X := by
  rw [compiler_graph_step_reference_comp, compiler_preRefresh_reference G q degree hn hq rows hrows hmem hdegree,
    ← graphUniform_original_reference]
  have he := graphRetry_reference_error G q degree hn hq k hk (preRefreshGraphReference G X)
  have hy := preRefreshGraphReference_traceNorm_le_two G q degree hn hq rows hrows hmem hdegree X
  have hδ : 0 ≤ ((((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) ^ k) := by positivity
  exact he.trans (by nlinarith)

/-- The actual emitted precision schedule now bounds m times the whole-step
error at the real retry position. This is still a scalar budget, NOT a theorem
about executing m steps or converging to the qsample. -/
theorem compiler_graph_step_precision_budget {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree m K : ℕ) (hn : 0 < n) (hm : 0 < m) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    (m : ℝ) * ((1 / 2 : ℝ) * Matrix.traceNorm
      (tensorLeft (compilerGraphStepChannel G (labelBits n) degree hn rows hrows hmem hdegree (labelRetryCount m K)).map
          (augmentedGraphRawFrame G (labelBits n) degree X) -
        augmentedGraphRawFrame G (labelBits n) degree (augmentedOriginalReference G hn X))) ≤
      ((1 / 2 : ℝ) ^ K / 4) * Matrix.traceNorm X := by
  let q := labelBits n
  obtain ⟨hl, hf, hc⟩ := graphNumberedBasis_clean G q degree
  have hq := (labelBits_bounds n hn).1
  have he := compiler_label_precision_error n degree m K hn hm
    (graphNumberedBasis G q degree (fun _ => false)) (graphNumberedBasis_injective G q degree _) hl hf hc
    (graphNumberedReference G (preRefreshGraphReference G X))
  rw [← graphRawFrame_numbered, ← graphUniformRawFrame_numbered G q degree hq,
    graphNumberedReference_traceNorm] at he
  rw [compiler_graph_step_reference_comp, compiler_preRefresh_reference G (labelBits n) degree hn hq rows hrows hmem hdegree,
    ← graphUniform_original_reference]
  have hy := preRefreshGraphReference_traceNorm_le_two G q degree hn hq rows hrows hmem hdegree X
  have hb := mul_le_mul_of_nonneg_left hy (show 0 ≤ (1 / 2 : ℝ) ^ K / 8 by positivity)
  exact he.trans (by nlinarith)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

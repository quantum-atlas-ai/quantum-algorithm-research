import QuantumAlgorithmResearch.CouplingCPCharacterization.AugmentedFrameNorm
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Same emitted full step: original augmented source plus exact retry failure -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

theorem compilerGraphLabel_injective (n q degree : ℕ) : Function.Injective (compilerLabelWire n q degree) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [compilerLabelWire] at hv
  omega

/-- Original augmented weighted lift, applied to each raw reference block. -/
noncomputable def augmentedOriginalReference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ :=
  fun a b => General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn)
    (fun x y => X (x,a.2) (y,b.2)) a.1 b.1

theorem graphUniform_original_reference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    graphUniformRawFrame G q degree (preRefreshGraphReference G X) =
      augmentedGraphRawFrame G q degree (augmentedOriginalReference G hn X) := by
  ext a b
  exact congrArg (fun A : Operator (2 ^ compilerQubits n q degree) => A a.1 b.1)
    (graphUniform_original_operator G q degree hn (fun x y => X (x,a.2) (y,b.2)))

theorem graphRetry_reference_output {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (k : ℕ) (hk : 0 < k)
    (Y : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    tensorLeft (labelQuantumMap (labelRetryProgram (compilerLabelWire n q degree) (compilerFlag n q degree)
        (compilerWork n q degree) n k)) (graphRawFrame G q degree (fun _ => false) (fun _ => false) Y) =
      (1 - f ^ k) • graphUniformRawFrame G q degree Y +
        f ^ k • graphRawFrame G q degree (fun _ => false) (fun _ => false) Y := by
  obtain ⟨hd, hw⟩ := compiler_label_layout n q degree
  obtain ⟨hl, hf, hc⟩ := graphNumberedBasis_clean G q degree
  rw [graphRawFrame_numbered, graphUniformRawFrame_numbered G q degree hq]
  exact labelRetryProgram_raw_reference _ (compilerGraphLabel_injective n q degree) _ _ hd hw n hn hq k hk
    _ hl hf hc (graphNumberedReference G Y)

/-- Actual whole-step composition also on arbitrary complex finite references. -/
theorem compiler_graph_step_reference_comp {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ)
    (X : Matrix (Fin (2 ^ compilerQubits n q degree) × Fin r) (Fin (2 ^ compilerQubits n q degree) × Fin r) ℂ) :
    tensorLeft (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map X =
      tensorLeft (labelQuantumMap (labelRetryProgram (compilerLabelWire n q degree) (compilerFlag n q degree)
        (compilerWork n q degree) n k))
        (tensorLeft (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map X) := by
  ext a b
  exact congrArg (fun A : Operator (2 ^ compilerQubits n q degree) => A a.1 b.1)
    (compiler_graph_step_comp G q degree hn rows hrows hmem hdegree k (fun x y => X (x,a.2) (y,b.2)))

/-- The SAME actual whole step equals the ORIGINAL augmented source except for
the exact remaining failure mixture. All final fallback branches are retained. -/
theorem compiler_graph_step_original_reference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    tensorLeft (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
        (augmentedGraphRawFrame G q degree X) =
      (1 - f ^ k) • augmentedGraphRawFrame G q degree (augmentedOriginalReference G hn X) +
        f ^ k • graphRawFrame G q degree (fun _ => false) (fun _ => false) (preRefreshGraphReference G X) := by
  rw [compiler_graph_step_reference_comp, compiler_preRefresh_reference G q degree hn hq rows hrows hmem hdegree,
    graphRetry_reference_output G q degree hn hq k hk, graphUniform_original_reference]

/-- The same original-source/failure identity directly on every complex
augmented operator, without introducing a reference in the statement. -/
theorem compiler_graph_step_original_operator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
        (augmentedGraphEncodedOperator G q degree A) =
      (1 - f ^ k) • augmentedGraphEncodedOperator G q degree
        (General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A) +
      f ^ k • graphEncodedOperator G q degree (fun _ => false) (fun _ => false) (preRefreshGraphMap G A) := by
  let X : Matrix (AugmentedConfig G × Fin 1) (AugmentedConfig G × Fin 1) ℂ := fun a b => A a.1 b.1
  have h := compiler_graph_step_original_reference G q degree hn hq rows hrows hmem hdegree k hk X
  ext a b
  exact congrArg (fun Z : Matrix (Fin (2 ^ compilerQubits n q degree) × Fin 1)
      (Fin (2 ^ compilerQubits n q degree) × Fin 1) ℂ => Z (a,0) (b,0)) h

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

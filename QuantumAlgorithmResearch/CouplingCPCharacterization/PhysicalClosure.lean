import QuantumAlgorithmResearch.CouplingCPCharacterization.PhysicalRepeat
import QuantumAlgorithmResearch.CouplingCPCharacterization.FreshStepSemantics
set_option backward.isDefEq.respectTransparency false
/-! # Exact clean legal closure of every actual physical repetition

The auxiliary faulty logical map is derived from the real full-step failure
mixture, never substituted for the original ideal source. Final failure has
the real legal zero-label frame. Every iterate therefore retains clean work.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical
open General

noncomputable def zeroLabelGraphOperator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (Y : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ :=
  fun a b => if a.2 = ⟨0, hn⟩ ∧ b.2 = ⟨0, hn⟩ then Y a.1 b.1 else 0

theorem zeroLabelGraphOperator_encoded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (Y : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    augmentedGraphEncodedOperator G q degree (zeroLabelGraphOperator G hn Y) =
      graphEncodedOperator G q degree (fun _ => false) (fun _ => false) Y := by
  unfold augmentedGraphEncodedOperator zeroLabelGraphOperator
  simp only [Fintype.sum_prod_type, ite_and, ite_smul, zero_smul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hz : graphSiteLabel q (⟨0, hn⟩ : Fin n) = fun _ => false := by
    funext i
    exact Nat.zero_testBit i.val
  rw [hz]
  rfl

/-- Exact logical representation of the actual finite-retry step. It retains
the independently given original ideal lift AND its real final-failure frame. -/
noncomputable def compilerFaultyLogicalStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (hn : 0 < n) (k : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ :=
  let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
  (1 - f ^ k) • weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A +
    f ^ k • zeroLabelGraphOperator G hn (preRefreshGraphMap G A)

noncomputable def compilerFaultyLogicalIterate {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (hn : 0 < n) (k : ℕ) : ℕ → Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ →
      Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ
  | 0, A => A
  | m + 1, A => compilerFaultyLogicalStep G q hn k (compilerFaultyLogicalIterate G q hn k m A)

theorem compiler_graph_step_clean_closure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
      (augmentedGraphEncodedOperator G q degree A) =
        augmentedGraphEncodedOperator G q degree (compilerFaultyLogicalStep G q hn k A) := by
  rw [compiler_graph_step_original_operator G q degree hn hq rows hrows hmem hdegree k hk]
  change _ = augmentedGraphEncodingMap G q degree _
  rw [compilerFaultyLogicalStep, map_add, map_smul, map_smul]
  rw [show augmentedGraphEncodingMap G q degree (zeroLabelGraphOperator G hn (preRefreshGraphMap G A)) =
    graphEncodedOperator G q degree (fun _ => false) (fun _ => false) (preRefreshGraphMap G A) from
      zeroLabelGraphOperator_encoded G q degree hn _]
  rfl

/-- Every actual repeated output remains in the actual clean legal encoding,
on all complex inputs. The full fallback is included at EACH time. -/
theorem compiler_repeated_clean_closure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    (compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
      (augmentedGraphEncodedOperator G q degree A) =
        augmentedGraphEncodedOperator G q degree (compilerFaultyLogicalIterate G q hn k m A) := by
  induction m with
  | zero => exact compilerRepeatedChannel_zero G q degree hn rows hrows hmem hdegree k _
  | succ m ih =>
    rw [compilerRepeatedChannel_succ, ih, compiler_graph_step_clean_closure G q degree hn hq rows hrows hmem hdegree k hk]
    rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

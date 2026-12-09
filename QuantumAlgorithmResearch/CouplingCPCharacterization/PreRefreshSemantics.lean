import QuantumAlgorithmResearch.CouplingCPCharacterization.PreRefreshProgram
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Arbitrary complex augmented inputs reach the actual pre-retry clean frame -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

noncomputable def augmentedGraphEncodedOperator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Operator (2 ^ compilerQubits n q degree) :=
  ∑ a, ∑ b, A a b • Matrix.single
    (bitVecEquiv _ (graphEncode n q degree a.1.val (graphSiteLabel q a.2)))
    (bitVecEquiv _ (graphEncode n q degree b.1.val (graphSiteLabel q b.2))) 1

noncomputable def augmentedGraphEncodingMap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ →ₗ[ℂ]
      Operator (2 ^ compilerQubits n q degree) where
  toFun := augmentedGraphEncodedOperator G q degree
  map_add' := by intro A B; simp [augmentedGraphEncodedOperator, add_smul, Finset.sum_add_distrib]
  map_smul' := by intro c A; simp [augmentedGraphEncodedOperator, Finset.smul_sum, mul_smul]

theorem augmentedGraphEncodedOperator_single {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (a b : AugmentedConfig G) :
    augmentedGraphEncodedOperator G q degree (Matrix.single a b 1) =
      Matrix.single (bitVecEquiv _ (graphEncode n q degree a.1.val (graphSiteLabel q a.2)))
        (bitVecEquiv _ (graphEncode n q degree b.1.val (graphSiteLabel q b.2))) 1 := by
  simp [augmentedGraphEncodedOperator, Matrix.single_apply, ite_and, ite_smul]

/-- Mathematical graph output before the fresh label is prepared: the sum of
the original per-site lifts on the diagonal OLD-label blocks, with no 1/n. -/
noncomputable def preRefreshGraphMap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ →ₗ[ℂ] Matrix (ColouredConfig G) (ColouredConfig G) ℂ where
  toFun A := ∑ site : Fin n, General.weightedMap (originalGraphSource G site)
    (originalGraphStationaryLaw G site) (fun a b => A (a, site) (b, site))
  map_add' := by
    intro A B
    change (∑ site : Fin n, General.weightedMap (originalGraphSource G site)
      (originalGraphStationaryLaw G site) ((fun a b => A (a,site) (b,site)) +
        (fun a b => B (a,site) (b,site)))) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro site _
    exact (General.weightedMap (originalGraphSource G site) (originalGraphStationaryLaw G site)).map_add _ _
  map_smul' := by
    intro c A
    change (∑ site : Fin n, General.weightedMap (originalGraphSource G site)
      (originalGraphStationaryLaw G site) (c • (fun a b => A (a,site) (b,site)))) = _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro site _
    exact (General.weightedMap (originalGraphSource G site) (originalGraphStationaryLaw G site)).map_smul c _

/-- This pre-refresh output is exactly the graph factor of the original
augmented lift, whose fresh label entries are all 1/n. -/
theorem preRefreshGraphMap_original {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (x y : ColouredConfig G) (l k : Fin n) :
    General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A (x,l) (y,k) =
      preRefreshGraphMap G A x y / n := by
  rw [augmented_weightedLift_eq_blocks]
  simp [preRefreshGraphMap, Matrix.sum_apply, General.weightedMap]

theorem preRefreshGraphMap_single {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a b : ColouredConfig G) (i j : Fin n) :
    preRefreshGraphMap G (Matrix.single (a,i) (b,j) 1) =
      if i = j then General.weightedLift (originalGraphSource G i)
        (originalGraphStationaryLaw G i) (Matrix.single a b 1) else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  ext x y
  have hu := augmented_weightedLift_matrixUnit G hn a b x y i j i i
  rw [preRefreshGraphMap_original] at hu
  have hm := congrArg (fun z : ℂ => z * n) hu
  by_cases hij : i = j <;> simpa [hij, hn'] using hm

/-- Same physical CPTP prefix on EVERY complex augmented operator. The result
has a zero label, clean environment/flag/work and only legal graph outputs. -/
theorem compiler_preRefresh_operator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map
      (augmentedGraphEncodedOperator G q degree A) =
      graphEncodedOperator G q degree (fun _ => false) (fun _ => false) (preRefreshGraphMap G A) := by
  have hA : A = ∑ a, ∑ b, A a b • Matrix.single a b 1 := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  change (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map
      (augmentedGraphEncodingMap G q degree A) =
      graphEncodingMap G q degree (fun _ => false) (fun _ => false) (preRefreshGraphMap G A)
  rw [hA]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  change _ = graphEncodedOperator G q degree (fun _ => false) (fun _ => false) _
  rw [show augmentedGraphEncodingMap G q degree (Matrix.single a b 1) = _ from
    augmentedGraphEncodedOperator_single G q degree a b, preRefreshGraphMap_single G hn]
  by_cases hij : a.2 = b.2
  · rw [if_pos hij]
    exact (compiler_preRefresh_matrixUnit G q degree hn hq rows hrows hmem hdegree a.1 b.1 a.2 b.2).trans
      (by rw [if_pos hij])
  · rw [if_neg hij]
    simpa [graphEncodedOperator, hij] using
      compiler_preRefresh_matrixUnit G q degree hn hq rows hrows hmem hdegree a.1 b.1 a.2 b.2

/-- Arbitrary complex augmented/reference coefficients in actual physical coordinates. -/
noncomputable def augmentedGraphRawFrame {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    Matrix (Fin (2 ^ compilerQubits n q degree) × Fin r) (Fin (2 ^ compilerQubits n q degree) × Fin r) ℂ :=
  fun a b => augmentedGraphEncodedOperator G q degree (fun x y => X (x,a.2) (y,b.2)) a.1 b.1

noncomputable def preRefreshGraphReference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ :=
  fun a b => preRefreshGraphMap G (fun x y => X (x,a.2) (y,b.2)) a.1 b.1

theorem compiler_preRefresh_reference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (X : Matrix (AugmentedConfig G × Fin r) (AugmentedConfig G × Fin r) ℂ) :
    tensorLeft (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map
      (augmentedGraphRawFrame G q degree X) =
      graphRawFrame G q degree (fun _ => false) (fun _ => false) (preRefreshGraphReference G X) := by
  ext a b
  exact congrArg (fun A : Operator (2 ^ compilerQubits n q degree) => A a.1 b.1)
    (compiler_preRefresh_operator G q degree hn hq rows hrows hmem hdegree (fun x y => X (x,a.2) (y,b.2)))

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

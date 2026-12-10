import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveApproximateMatching
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open EndToEndQuantumApproximation BipartiteBirkhoffAndRoundingPerturbation
open ConservativeMatchingRounding ActualGaussianProjection ActualProjectionIntervals RationalGramFactor
open SimpleGraphProjectorGeometry IndependentMatchingBridge GeneralGraphStateRounding
open BoundedMatchingSearch MatchingConflictGraph RegularizedConflictCycles ConflictCyclePositions
open FiniteWindowCharging ConflictWindowProjection ConstructiveMatchingRatio

-- Literal copy-zero/tag condition; ghost color alone is not enough.
example {m : ℕ} (M N : Finset (Fin m)) (S : Finset (Vertex M N)) (f : Fin m) :
    f ∈ project S ↔ ∃ hf : f ∈ N, (Sum.inr ⟨f, hf⟩, (0 : Fin 4)) ∈ S := mem_project S f
example {m : ℕ} (M N : Finset (Fin m)) (S : Finset (Vertex M N)) :
    project S ⊆ N ∧ (project S).card ≤ S.card := ⟨project_subset S, project_card_le S⟩

-- Full actual computed component cover, with zero cross-component contribution.
-- No cycle, true anchor, parity, degree, projection, or coverage certificate input.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (w : Fin m → ℕ) (k : ℕ) (j : GraphMatchingIndex src dst)
    (c : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).ConnectedComponent) :
    ∃ r : ℕ, ∃ C : Fin r → Finset (Fin m),
      (∀ i, IndependentEdges src dst (C i) ∧ (C i).card ≤ k) ∧
      (∀ f : {f // f ∈ j.val}, multiplicity C f.val =
        if (Sum.inr f, (0 : Fin 4)) ∈ c.supp then k else 0) ∧
      (∀ e : {e // e ∈ solve src dst w k},
        multiplicity (fun i => removed src dst (solve src dst w k) (C i)) e.val ≤
          if (Sum.inl e, (0 : Fin 4)) ∈ c.supp then k + 1 else 0) :=
  component_cover src dst (solve_correct src dst w k).1 j.property k c

-- Entire unconditional quality type of the actual algorithm: only a legal
-- comparator is input. k=0 and empty edge types remain in scope.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (w : Fin m → ℕ) (k : ℕ) (N : Finset (Fin m)) (hN : IndependentEdges src dst N) :
    k * (∑ e ∈ N, w e) ≤ (k + 1) * (∑ e ∈ solve src dst w k, w e) :=
  solve_ratio src dst w k N hN

example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (upper : Fin m → ℚ) (omega : ℚ) (k : ℕ) (j : GraphMatchingIndex src dst) :
    k * (∑ e ∈ j.val, ConservativeMatchingRounding.conservativeGainWeight (upper e) omega) ≤
      (k + 1) * (∑ e ∈ (solveConservative src dst upper omega k).val,
        ConservativeMatchingRounding.conservativeGainWeight (upper e) omega) :=
  conservative_ratio src dst upper omega k j

private def one : Finset (Fin 1) := Finset.univ
private def realNew : Vertex one one := (Sum.inr ⟨0, by decide⟩, 0)
private def ghostNew : Vertex one one := (Sum.inr ⟨0, by decide⟩, 2)
private def ghostOld : Vertex one one := (Sum.inl ⟨0, by decide⟩, 1)

-- A true-colored ghost old vertex must be discarded. So must a comparison
-- tag in an even nonzero copy, despite its true color and identical edge index.
example : paddedColor (matchingColor one one) ghostOld = true ∧
    paddedColor (matchingColor one one) ghostNew = true := by decide +kernel
example : project ({ghostOld, ghostNew} : Finset (Vertex one one)) = ∅ := by decide +kernel
example : project ({realNew, ghostOld, ghostNew} : Finset (Vertex one one)) = {0} := by decide +kernel
example : project (∅ : Finset (Vertex (∅ : Finset (Fin 0)) ∅)) = ∅ := rfl

private def pathSrc : Fin 3 → Fin 4 := ![0, 1, 2]
private def pathDst : Fin 3 → Fin 4 := ![1, 2, 3]
private def pathWeight : Fin 3 → ℕ := ![11, 15, 11]

-- A genuinely non-optimal computed result is still certified by the theorem.
example : score pathWeight (solve pathSrc pathDst pathWeight 1) <
    score pathWeight ({0, 2} : Finset (Fin 3)) ∧
    score pathWeight ({0, 2} : Finset (Fin 3)) ≤
      2 * score pathWeight (solve pathSrc pathDst pathWeight 1) := by
  constructor
  · decide +kernel
  · exact solve_ratio pathSrc pathDst pathWeight 1 {0, 2} (by decide +kernel)

example (k : ℕ) :
    k * score (fun _ : Fin 0 => 0) (∅ : Finset (Fin 0)) ≤
      (k + 1) * score (fun _ => 0) (solve (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 (fun _ => 0) k) :=
  solve_ratio Fin.elim0 Fin.elim0 (fun _ => 0) k ∅ (by intro e; exact Fin.elim0 e)

-- Full executed projection/UPM/hybrid consumer: no supplied matching or ratio.
example {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (beta kappa : ℚ) (L k : ℕ)
    (hn : 2 ≤ n) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ)))
    (T rho xi : ℚ) (hT : 0 < T) (hrho : 0 < rho) (hxi : 0 < xi)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) (bits : Reg (3 * n * b)) (s : ℕ)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ xi * rho / 8)
    (hfallback : fallbackNeeded T N K hN b (rationalFactor Cq L k) bits rho = false)
    {m : ℕ}
    (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (omega : ℚ) (ell : ℕ) (homega : 0 < omega) :
    let vBloch := projectedBloch T N K hN b (rationalFactor Cq L k) bits
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let jExact := selectMaxBlochMatchingIndex (fun _ : Fin m => 1) src dst cand j₀ vBloch
    let jSing := selectMaxSingletIndex (fun _ : Fin m => 1) src dst cand j₀
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2
    let jSolver := solveConservative src dst upper omega ell
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rhoExact := globalHybridDensity vBloch (cand jExact) (cand jSing)
    let rhoSelected := globalHybridDensity vBloch (cand jSelected) (cand jSing)
    (rhoExact.PosSemidef ∧ Matrix.trace rhoExact = 1) ∧
      (rhoSelected.PosSemidef ∧ Matrix.trace rhoSelected = 1) ∧
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * rhoExact)).re -
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * rhoSelected)).re ≤
      (22 / 25 : ℝ) * (((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)) +
        (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) * Fintype.card (Fin m) :=
  ConstructiveApproximateMatching.rationalFactor_computedMatching_hybrid_energy_bound Cq beta kappa L k hn hbeta hbeta1
    hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi N K hN b bits s
    hprecision hfallback src dst hne hsimple omega ell homega


-- The 1/2 factor is attained by the actual deterministic program, not just
-- by an externally supplied locally optimal matching.
private def cycleSrc : Fin 4 → Fin 4 := ![0, 2, 1, 3]
private def cycleDst : Fin 4 → Fin 4 := ![1, 3, 2, 0]
private def cycleWeight : Fin 4 → ℕ := ![1, 1, 2, 2]
example : solve cycleSrc cycleDst cycleWeight 1 = ({0, 1} : Finset (Fin 4)) ∧
    score cycleWeight ({2, 3} : Finset (Fin 4)) =
      2 * score cycleWeight (solve cycleSrc cycleDst cycleWeight 1) := by decide +kernel

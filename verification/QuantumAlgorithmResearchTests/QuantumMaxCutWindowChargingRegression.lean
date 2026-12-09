import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteWindowCharging
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open BoundedMatchingSearch FiniteWindowCharging

-- Arbitrary path lengths and window parameters, not a bounded experiment.
example (t k j : ℕ) (hj : j < t) : (pathHits t k j).card = k := pathHits_card t k j hj
example (t k i : ℕ) : (pathWindow t k i).card ≤ k := pathWindow_card_le t k i
example (t k j : ℕ) : (pathGapHits t k j).card ≤ k + 1 := pathGapHits_card_le t k j
example (t k : ℕ) (i : Fin (t + k - 1)) : (indexedPathWindow t k i).card ≤ k :=
  indexedPathWindow_card_le t k i
example (t k : ℕ) (j : Fin t) : multiplicity (indexedPathWindow t k) j = k :=
  indexedPath_multiplicity t k j

-- All cyclic positions, including the gap across the last/first edge and k=t.
example {t k : ℕ} [NeZero t] (hk : k ≤ t) (j : Fin t) :
    (cycleHits hk j).card = k ∧ (cycleGapHits hk j).card ≤ k + 1 :=
  ⟨cycleHits_card hk j, cycleGapHits_card_le hk j⟩
example {t k : ℕ} [NeZero t] (hk : k ≤ t) (j : Fin t) :
    multiplicity (cycleWindow hk) j = k := cycle_multiplicity hk j

-- Literal finite sum identity for the actual integer score definition.
example {m : ℕ} {I : Type*} [Fintype I] (w : Fin m → ℕ) (C : I → Finset (Fin m)) :
    (∑ i, score w (C i)) = ∑ e, w e * multiplicity C e := sum_scores w C

-- Actual computed solver ratio from structural windows. No ratio, optimum,
-- local-optimality or termination premise is smuggled into this consumer.
-- A general-graph construction of these structural windows is still missing.
example {m : ℕ} {I V : Type*} [Fintype I] [DecidableEq V]
    (src dst : Fin m → V) (w : Fin m → ℕ) (k : ℕ) (N : Finset (Fin m))
    (C : I → Finset (Fin m))
    (hvalid : ∀ i, IndependentEdges src dst (C i)) (hsize : ∀ i, (C i).card ≤ k)
    (hcover : ∀ e ∈ N, k ≤ multiplicity C e)
    (hremove : ∀ e ∈ solve src dst w k,
      multiplicity (fun i => removed src dst (solve src dst w k) (C i)) e ≤ k + 1) :
    k * score w N ≤ (k + 1) * score w (solve src dst w k) :=
  solve_ratio_of_cover src dst w k N C hvalid hsize hcover hremove

-- Same statement for the actual conservative natural weights and computed
-- GraphMatchingIndex, in the literal type required by the ratio energy API.
example {m : ℕ} {I V : Type*} [Fintype I] [DecidableEq V]
    (src dst : Fin m → V) (upper : Fin m → ℚ) (omega : ℚ) (k : ℕ)
    (N : Finset (Fin m)) (C : I → Finset (Fin m))
    (hvalid : ∀ i, IndependentEdges src dst (C i)) (hsize : ∀ i, (C i).card ≤ k)
    (hcover : ∀ e ∈ N, k ≤ multiplicity C e)
    (hremove : ∀ e ∈ (solveConservative src dst upper omega k).val,
      multiplicity (fun i => removed src dst (solveConservative src dst upper omega k).val (C i)) e ≤ k + 1) :
    k * (∑ e ∈ N, conservativeGainWeight (upper e) omega) ≤
      (k + 1) * (∑ e ∈ (solveConservative src dst upper omega k).val,
        conservativeGainWeight (upper e) omega) :=
  conservative_ratio_of_cover src dst upper omega k N C hvalid hsize hcover hremove

-- Actual padded ends, short paths, zero parameters and cyclic wraparound.
example : pathHits 3 2 0 = {0, 1} ∧ pathHits 3 2 2 = {2, 3} := by decide +kernel
example : pathGapHits 3 2 1 = {1, 2, 3} := by decide +kernel
example : pathWindow 1 4 0 = {0} ∧ (pathHits 1 4 0).card = 4 := by decide +kernel
example : pathWindow 0 3 1 = ∅ ∧ pathHits 3 0 1 = ∅ := by decide +kernel
example : (cycleGapHits (t := 4) (k := 2) (by decide) 3).card = 3 := by decide +kernel
example : (cycleGapHits (t := 3) (k := 3) (by decide) 2).card = 3 := by decide +kernel
example : cycleWindow (t := 1) (k := 0) (by decide) 0 = ∅ := by decide +kernel

private def pathSrc : Fin 3 → Fin 4 := ![0, 1, 2]
private def pathDst : Fin 3 → Fin 4 := ![1, 2, 3]
private def pathWeight : Fin 3 → ℕ := ![11, 15, 11]
private def cover : Fin 2 → Finset (Fin 3) := ![{0}, {2}]

-- A complete concrete cover is certified structurally, then the theorem
-- derives the actual solver comparison. The conclusion is not an assumption.
example :
    1 * score pathWeight ({0, 2} : Finset (Fin 3)) ≤
      (1 + 1) * score pathWeight (solve pathSrc pathDst pathWeight 1) := by
  exact solve_ratio_of_cover pathSrc pathDst pathWeight 1 {0, 2} cover
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- The central old edge is really charged twice: a bound of k would be false.
example : multiplicity (fun i => removed pathSrc pathDst
    (solve pathSrc pathDst pathWeight 1) (cover i)) 1 = 2 := by
  decide +kernel


-- Short cycle/common-edge components use whole-component repetitions.
example (t k : ℕ) (hsmall : t ≤ k) (i : Fin k) (j : Fin t) :
    (fullWindows t k i).card ≤ k ∧ multiplicity (fullWindows t k) j = k :=
  ⟨fullWindows_card_le t k hsmall i, fullWindows_multiplicity t k j⟩
example : multiplicity (fullWindows 2 5) 1 = 5 := by decide +kernel

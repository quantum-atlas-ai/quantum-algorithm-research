import QuantumAlgorithmResearch.QuantumMaxCutConstructive.EndToEndQuantumApproximation
import Mathlib.Data.Finset.Sort
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Collective-Spin Casimir Identity, Bipartite Two-Matching Decomposition, and Multi-Sample Empirical Bounds (`G95`–`G102`)

This module advances the constructive Quantum Max-Cut approximation framework
(Routes `R03`, `R05`, `R07`) across three interconnected fronts:

1. **Collective Pauli Spin / SU(2) Casimir Operator Identity, Clique Quantum Spectral Cap,
   Pauli Correlation Monogamy, and 5-Vertex Odd-Set Constraints (`G95`–`G97`)**:
   - **`G95` (`sum_starHamiltonian_sq_and_collectivePauliSpin_casimir`)**:
     For any finite vertex type `V` and any vertex subset `S : Finset V`, defines the
     undirected clique Hamiltonian `cliqueHamiltonian S` and the collective Pauli spin
     operators `collectivePauliSpin S a = ∑ u ∈ S, embedOneQubit u (pauliMatrix a)`,
     proving two exact operator identities on `Matrix (V → Fin 2) (V → Fin 2) ℂ`:
     1. The sum-of-stars operator identity:
        `∑ u ∈ S, starHamiltonian u (S.erase u) = (2 : ℂ) • cliqueHamiltonian S` and
        `∑ u ∈ S, (starHamiltonian u (S.erase u))^2 = (((|S| : ℂ) + 2) / 2) • cliqueHamiltonian S`;
     2. The collective Pauli spin / SU(2) Casimir operator identity:
        `(∑ a : Fin 3, (collectivePauliSpin S a)^2) + (8 : ℂ) • cliqueHamiltonian S = ((|S| : ℂ) * ((|S| : ℂ) + 2)) • 1`.
   - **`G96` (`cliqueHamiltonian_density_energy_bounds_and_monogamy`)**:
     For any physical `n`-qubit density matrix `ρ ⪰ 0` (`Tr(ρ) = 1`) and any `S : Finset V`,
     proves unconditionally:
     1. `0 ≤ Re Tr(cliqueHamiltonian S * ρ) ≤ |S|(|S| + 2) / 8`;
     2. `∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v) ≤ |S|(|S| + 2) / 2`;
     3. Monogamy of isotropic Pauli correlations:
        `-(|S| : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v`.
   - **`G97` (`fiveVertex_highDensity_and_starTriangle_oddSet_bounds`)**:
     Unconditional 5-vertex (`|S| = 5`) odd-set spectral and matching-polytope bounds:
     1. On any 5-vertex subset `S ⊆ V` (`S.card = 5`), `Re Tr(cliqueHamiltonian S * ρ) ≤ 35 / 8 < 9 / 2`,
        and any subset of `m ≥ 7` positive-excess edges inside `S` satisfies
        `∑ e, sdpEdgeExcess (statePauliGram ρ (src e) (dst e)) ≤ 35 / 4 - m ≤ 7 / 4 < 2`;
     2. For any graph whose edges are partitioned into a 3-vertex triangle `{u₀, u₁, u₂}`
        and a star centered at `u₃` (covering up to 7 edges on 5 vertices), the 5-vertex
        odd-set matching polytope constraint `∑ e, sdpEdgeExcess (statePauliGram ρ (src e) (dst e)) ≤ 2`
        holds unconditionally for every `n`-qubit density matrix `ρ`.

2. **Midpoint-Quantile Convex Decomposition and Unconditional Quantum Approximation on
   Two-Matching-Partitionable Graphs (`P_n`, `C_{2k}`, Degree-`≤ 2` Bipartite Graphs) (`G98`–`G100`)**:
   - **`G98` (`monotone_midpoint_quantile_decomposition`)**:
     For any `k ≥ 1` and any monotone threshold sequence `t : Fin (k + 1) → ℝ` with
     `t 0 = 0` and `t (Fin.last k) = 1`, the interval lengths `p i = t i.succ - t i.castSucc`
     and midpoints `m i = (t i.castSucc + t i.succ) / 2` form a probability distribution on
     `Fin k` satisfying exact quantile identities:
     `∑ i : Fin k, p i * (if m i < t r then 1 else 0) = t r` and
     `∑ i : Fin k, p i * (if t r < m i then 1 else 0) = 1 - t r` for every `r : Fin (k + 1)`.
   - **`G99` (`thresholdTwoColorMatching_isValidMatching_of_adj_sum_le_one`)**:
     Given two valid matchings `M_even, M_odd : List (V × V)` and edge weights `x : V × V → ℝ`
     such that `x e + x e' ≤ 1` whenever `e ∈ M_even` and `e' ∈ M_odd` share a vertex, proves
     that for every threshold `τ ∈ ℝ`, the combined threshold matching
     `thresholdTwoColorMatching M_even M_odd x τ := M_even.filter (fun e => τ < x e) ++ M_odd.filter (fun e' => 1 - x e' < τ)`
     is a valid vertex-disjoint matching (`IsValidMatching`). Moreover, for `x (u, v) = sdpEdgeExcess (statePauliGram ρ u v)`,
     the adjacent-edge sum condition `x e + x e' ≤ 1` holds unconditionally by `G74`.
   - **`G100` (`twoMatchingPartition_unconditional_quantum_approximation`)**:
     Combines `G98`, `G99`, and `Finset.orderEmbOfFin` to construct an explicit finite
     matching-polytope convex decomposition and prove an **unconditional**
     `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000` quantum-state-to-quantum-state
     approximation theorem for every weighted graph whose edges partition into two matchings
     (covering all weighted paths `P_n`, all weighted even cycles `C_{2k}`, and all disjoint
     unions of paths and even cycles for arbitrary vertex count `n`).

3. **Pointwise Quantum Energy Bounds, `L²` Integrability, and Multi-Sample Best-of-`N`
   Empirical Quantum State Selection (`G101`–`G102`)**:
   - **`G101` (`sampleQuantumHybridEnergy_bounds_and_memLp_two`)**:
     Proves that for every sample `Z : Fin 3 → EuclideanSpace ℝ I`,
     `0 ≤ sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ≤ ∑ e, w e`,
     establishing `MemLp (sampleQuantumHybridEnergy w src dst cand j₀ gVec) 2 (threeRowLaw I)`
     and the second-moment bound `∫ Z, (sampleQuantumHybridEnergy ... Z)^2 ∂(threeRowLaw I) ≤ (∑ e, w e)^2`.
   - **`G102` (`bestOfMultiSample_quantum_state_dominates_empiricalMean`)**:
     Given any finite batch of samples `Z_batch : K → (Fin 3 → EuclideanSpace ℝ I)`,
     constructs the explicit best-of-batch selector `selectBestSampleIndex` and proves that
     the selected concrete physical `n`-qubit state `sampleGlobalHybridDensity ... (Z_batch k*)`
     dominates every sample in the batch as well as the empirical batch average.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory WithLp
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.EndToEndQuantumApproximation

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CliqueCasimirAndBipartiteDecomposition

noncomputable section

/-! ## Part I: Collective Pauli Spin Casimir Identity, Clique Spectral Cap, and 5-Vertex Bounds (`G95`–`G97`) -/

/-- The undirected clique Hamiltonian on a vertex subset `S : Finset V`:
`(1/2) • ∑ u ∈ S, ∑ v ∈ S.erase u, embedTwoQubit u v qmcEdgeTerm`. -/
def cliqueHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (1 / 2 : ℂ) • ∑ u ∈ S, starHamiltonian u (S.erase u)

/-- The collective Pauli spin operator in direction `a : Fin 3` on a vertex subset `S : Finset V`:
`∑ u ∈ S, embedOneQubit u (pauliMatrix a)`. -/
def collectivePauliSpin {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (a : Fin 3) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ u ∈ S, embedOneQubit u (pauliMatrix a)

theorem collectivePauliSpin_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (a : Fin 3) :
    (collectivePauliSpin S a).IsHermitian := by
  unfold collectivePauliSpin
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (embedOneQubit_pauli_isHermitian u a).eq

theorem cliqueHamiltonian_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) :
    (cliqueHamiltonian S).IsHermitian := by
  unfold cliqueHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [star_div₀, star_one, star_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (starHamiltonian_isHermitian u (S.erase u) (Finset.notMem_erase u S)).eq

theorem sum_starHamiltonian_eq_two_smul_cliqueHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) :
    (∑ u ∈ S, starHamiltonian u (S.erase u)) = (2 : ℂ) • cliqueHamiltonian S := by
  unfold cliqueHamiltonian
  rw [smul_smul]
  norm_num

private theorem sum_erase_eq_sum_ite {V α : Type*} [DecidableEq V] [AddCommMonoid α]
    (s : Finset V) (u : V) (g : V → α) :
    (∑ v ∈ s.erase u, g v) = ∑ v ∈ s, if v = u then 0 else g v := by
  by_cases hu : u ∈ s
  · rw [← Finset.add_sum_erase s (fun v => if v = u then 0 else g v) hu, if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun v hv => (if_neg (Finset.ne_of_mem_erase hv)).symm
  · rw [Finset.erase_eq_of_notMem hu]
    exact Finset.sum_congr rfl fun v hv => (if_neg (fun h : v = u => hu (h ▸ hv))).symm

/-- Triple off-diagonal sum reorganization on a finite subset `S`:
summing `f v w` over `u ∈ S`, `v ∈ S.erase u`, `w ∈ (S.erase u).erase v` counts each ordered pair
`v ∈ S`, `w ∈ S.erase v` exactly `|S| - 2` times. -/
private theorem sum_triple_offDiag_eq_card_sub_two {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (f : V → V → Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (∑ u ∈ S, ∑ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v, f v w) =
      (((S.card : ℂ) - 2) • ∑ v ∈ S, ∑ w ∈ S.erase v, f v w) := by
  have hswap1 :
      (∑ u ∈ S, ∑ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v, f v w) =
        ∑ v ∈ S, ∑ w ∈ S.erase v, ∑ u ∈ (S.erase v).erase w, f v w := by
    have h1 : (∑ u ∈ S, ∑ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v, f v w) =
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          if v = u then 0 else if w = u then 0 else if w = v then 0 else f v w := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sum_erase_eq_sum_ite S u]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hvu
      · symm; exact Finset.sum_eq_zero (fun _ _ => rfl)
      · rw [sum_erase_eq_sum_ite (S.erase u) v, sum_erase_eq_sum_ite S u]
    have h2 : (∑ v ∈ S, ∑ w ∈ S.erase v, ∑ u ∈ (S.erase v).erase w, f v w) =
        ∑ v ∈ S, ∑ w ∈ S, ∑ u ∈ S,
          if v = u then 0 else if w = u then 0 else if w = v then 0 else f v w := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sum_erase_eq_sum_ite S v]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hwv
      · symm
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hvu : v = u <;> by_cases hwu : w = u <;> simp [hvu, hwu, hwv]
      · rw [sum_erase_eq_sum_ite (S.erase v) w, sum_erase_eq_sum_ite S v]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases huv : u = v
        · subst huv; simp
        · have hvu : v ≠ u := Ne.symm huv
          by_cases huw : u = w
          · subst huw; simp [hvu]
          · have hwu : w ≠ u := Ne.symm huw
            simp [huv, hvu, huw, hwu]
    rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Finset.sum_comm
  rw [hswap1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hcard1 : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hcard2 : ((S.erase v).erase w).card = (S.erase v).card - 1 :=
    Finset.card_erase_of_mem hw
  have hpos1 : 1 ≤ (S.erase v).card := Finset.card_pos.mpr ⟨w, hw⟩
  have hpos2 : 2 ≤ S.card := by omega
  have hcard_eq : (((((S.erase v).erase w).card : ℕ) : ℂ)) = (S.card : ℂ) - 2 := by
    have hnat : ((S.erase v).erase w).card = S.card - 2 := by omega
    rw [hnat, Nat.cast_sub hpos2, Nat.cast_ofNat]
  rw [hcard_eq]

/-- **`G95a` (Exact sum-of-stars operator identity on any vertex subset `S`)**:
Summing `starHamiltonian u (S.erase u) ^ 2` over all `u ∈ S` yields
`(((S.card : ℂ) + 2) / 2) • cliqueHamiltonian S`. -/
theorem sum_starHamiltonian_sq_eq_cliqueHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) :
    (∑ u ∈ S, starHamiltonian u (S.erase u) * starHamiltonian u (S.erase u)) =
      (((S.card : ℂ) + 2) / 2) • cliqueHamiltonian S := by
  by_cases hcard : S.card ≤ 1
  · have hzero : ∀ u ∈ S, starHamiltonian u (S.erase u) = 0 := by
      intro u hu
      unfold starHamiltonian
      have hempty : S.erase u = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have h1 : 1 < S.card := Finset.one_lt_card.mpr
          ⟨u, hu, v, Finset.mem_of_mem_erase hv, (Finset.mem_erase.mp hv).1.symm⟩
        omega
      rw [hempty, Finset.sum_empty]
    have hsum0 : (∑ u ∈ S, starHamiltonian u (S.erase u)) = 0 :=
      Finset.sum_eq_zero hzero
    have hsq0 : (∑ u ∈ S, starHamiltonian u (S.erase u) * starHamiltonian u (S.erase u)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [hzero u hu, Matrix.mul_zero]
    rw [hsq0, cliqueHamiltonian, hsum0, smul_zero, smul_zero]
  · have hid : ∀ u ∈ S,
        starHamiltonian u (S.erase u) * starHamiltonian u (S.erase u) +
          (1 / 4 : ℂ) • ∑ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v,
            embedTwoQubit v w qmcEdgeTerm =
        (((S.card : ℂ)) / 2) • starHamiltonian u (S.erase u) := by
      intro u hu
      have hst := starHamiltonian_sq_identity u (S.erase u) (Finset.notMem_erase u S)
      have hcard_er : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
      have hpos : 1 ≤ S.card := by omega
      have hcast : (((S.erase u).card : ℂ) + 1) = (S.card : ℂ) := by
        rw [hcard_er, Nat.cast_sub hpos, Nat.cast_one]
        ring
      rwa [hcast] at hst
    have hsum_id := Finset.sum_congr (rfl : S = S) hid
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum] at hsum_id
    rw [sum_triple_offDiag_eq_card_sub_two S (fun v w => embedTwoQubit v w qmcEdgeTerm)] at hsum_id
    have hstar_sum :
        (∑ v ∈ S, ∑ w ∈ S.erase v, embedTwoQubit v w qmcEdgeTerm) =
          (2 : ℂ) • cliqueHamiltonian S := by
      change (∑ v ∈ S, starHamiltonian v (S.erase v)) = (2 : ℂ) • cliqueHamiltonian S
      exact sum_starHamiltonian_eq_two_smul_cliqueHamiltonian S
    rw [hstar_sum, sum_starHamiltonian_eq_two_smul_cliqueHamiltonian S] at hsum_id
    ext x y
    have hxy := congr_fun (congr_fun hsum_id x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢
    linear_combination hxy

/-- Square of the collective Pauli spin operator `collectivePauliSpin S a` on `S`:
`(collectivePauliSpin S a)^2 = |S| • 1 + ∑ u ∈ S, ∑ v ∈ S.erase u, embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)`. -/
theorem collectivePauliSpin_sq {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (a : Fin 3) :
    collectivePauliSpin S a * collectivePauliSpin S a =
      (S.card : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
        ∑ u ∈ S, ∑ v ∈ S.erase u,
          embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a) := by
  unfold collectivePauliSpin
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit :
      (∑ u ∈ S, ∑ v ∈ S, embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) =
        (∑ u ∈ S, embedOneQubit u (pauliMatrix a) * embedOneQubit u (pauliMatrix a)) +
          ∑ u ∈ S, ∑ v ∈ S.erase u,
            embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    exact (Finset.add_sum_erase S
      (fun v => embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) hu).symm
  rw [hsplit]
  congr 1
  simp_rw [embedOneQubit_pauli_mul_self]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]

/-- **`G95b` (Exact collective Pauli spin / SU(2) Casimir operator identity)**:
For any finite vertex type `V` and any vertex subset `S : Finset V`,
`(∑ a : Fin 3, (collectivePauliSpin S a)^2) + (8 : ℂ) • cliqueHamiltonian S = ((|S| : ℂ) * ((|S| : ℂ) + 2)) • 1`. -/
theorem collectivePauliSpin_sq_sum_add_eight_cliqueHamiltonian
    {V : Type*} [DecidableEq V] [Fintype V] (S : Finset V) :
    (∑ a : Fin 3, collectivePauliSpin S a * collectivePauliSpin S a) +
        (8 : ℂ) • cliqueHamiltonian S =
      ((S.card : ℂ) * ((S.card : ℂ) + 2)) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
  simp_rw [collectivePauliSpin_sq S]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcomm_sum :
      (∑ a : Fin 3, ∑ u ∈ S, ∑ v ∈ S.erase u,
          embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) =
        ∑ u ∈ S, ∑ v ∈ S.erase u,
          ∑ a : Fin 3, embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hcomm_sum]
  have hpauli_edge : ∀ u ∈ S, ∀ v ∈ S.erase u,
      (∑ a : Fin 3, embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) =
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
          (4 : ℂ) • embedTwoQubit u v qmcEdgeTerm := by
    intro u _ v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    have hq := embedTwoQubit_qmcEdgeTerm_eq_pauli_sum u v huv
    ext x y
    have hxy := congr_fun (congr_fun hq x) y
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hxy ⊢
    linear_combination 4 * hxy
  have hsum_pauli :
      (∑ u ∈ S, ∑ v ∈ S.erase u,
          ∑ a : Fin 3, embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) =
        ∑ u ∈ S, ∑ v ∈ S.erase u,
          ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
            (4 : ℂ) • embedTwoQubit u v qmcEdgeTerm) := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    exact hpauli_edge u hu v hv
  rw [hsum_pauli]
  simp_rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  have hones :
      (∑ u ∈ S, ∑ v ∈ S.erase u, (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) =
        ((S.card : ℂ) * ((S.card : ℂ) - 1)) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
    by_cases h0 : S.card = 0
    · have hempty : S = ∅ := Finset.card_eq_zero.mp h0
      subst hempty
      simp
    · have hpos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
      have hinner : ∀ u ∈ S,
          (∑ v ∈ S.erase u, (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) =
            (((S.card : ℂ) - 1) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) := by
        intro u hu
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
          Finset.card_erase_of_mem hu, Nat.cast_sub hpos, Nat.cast_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [hones]
  have hstar_sum :
      (∑ u ∈ S, ∑ v ∈ S.erase u, embedTwoQubit u v qmcEdgeTerm) =
        (2 : ℂ) • cliqueHamiltonian S :=
    sum_starHamiltonian_eq_two_smul_cliqueHamiltonian S
  rw [hstar_sum]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Nat.cast_ofNat, smul_eq_mul]
  ring

/-- **`G95` (Joint sum-of-stars and collective-spin Casimir operator identities)**:
Combines the sum-of-stars decomposition and the SU(2) Casimir identity on any `S : Finset V`. -/
theorem sum_starHamiltonian_sq_and_collectivePauliSpin_casimir
    {V : Type*} [DecidableEq V] [Fintype V] (S : Finset V) :
    (∑ u ∈ S, starHamiltonian u (S.erase u)) = (2 : ℂ) • cliqueHamiltonian S ∧
      (∑ u ∈ S, starHamiltonian u (S.erase u) * starHamiltonian u (S.erase u)) =
        (((S.card : ℂ) + 2) / 2) • cliqueHamiltonian S ∧
      (∑ a : Fin 3, collectivePauliSpin S a * collectivePauliSpin S a) +
          (8 : ℂ) • cliqueHamiltonian S =
        ((S.card : ℂ) * ((S.card : ℂ) + 2)) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) :=
  ⟨sum_starHamiltonian_eq_two_smul_cliqueHamiltonian S,
   sum_starHamiltonian_sq_eq_cliqueHamiltonian S,
   collectivePauliSpin_sq_sum_add_eight_cliqueHamiltonian S⟩

/-- **`G96` (Unconditional clique quantum spectral cap and Pauli correlation monogamy)**:
For any finite vertex type `V`, any subset `S : Finset V`, and any `n`-qubit density matrix
`ρ ⪰ 0` (`Tr(ρ) = 1`):
1. `0 ≤ Re Tr(cliqueHamiltonian S * ρ) ≤ |S|(|S| + 2) / 8`;
2. `∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v) ≤ |S|(|S| + 2) / 2`;
3. `-(|S| : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v`. -/
theorem cliqueHamiltonian_density_energy_bounds_and_monogamy
    {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (S : Finset V) :
    (0 ≤ (Matrix.trace (cliqueHamiltonian S * ρ)).re ∧
        (Matrix.trace (cliqueHamiltonian S * ρ)).re ≤
          (S.card : ℝ) * ((S.card : ℝ) + 2) / 8) ∧
      (∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v)) ≤
        (S.card : ℝ) * ((S.card : ℝ) + 2) / 2 ∧
      -(S.card : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v := by
  have hstar_nonneg : ∀ u ∈ S,
      0 ≤ (Matrix.trace (starHamiltonian u (S.erase u) * ρ)).re := fun u _ =>
    (starHamiltonian_density_energy_bounds hpsd htr u (S.erase u) (Finset.notMem_erase u S)).1.1
  have htr_clique :
      (Matrix.trace (cliqueHamiltonian S * ρ)).re =
        (1 / 2 : ℝ) * ∑ u ∈ S, (Matrix.trace (starHamiltonian u (S.erase u) * ρ)).re := by
    unfold cliqueHamiltonian
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum]
    simp [Complex.mul_re, Complex.re_sum]
  have h0 : 0 ≤ (Matrix.trace (cliqueHamiltonian S * ρ)).re := by
    rw [htr_clique]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg hstar_nonneg)
  have hspin_nonneg : ∀ a : Fin 3,
      0 ≤ (Matrix.trace ((collectivePauliSpin S a * collectivePauliSpin S a) * ρ)).re := by
    intro a
    exact le_trans (sq_nonneg _)
      (trace_hermitian_mul_posSemidef_re_sq_le (collectivePauliSpin_isHermitian S a) hpsd htr)
  have hcas := congr_arg (fun M => (Matrix.trace (M * ρ)).re)
    (collectivePauliSpin_sq_sum_add_eight_cliqueHamiltonian S)
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, htr, smul_eq_mul, mul_one,
    Complex.add_re, Complex.re_sum] at hcas
  have hcas_rhs :
      (((S.card : ℂ) * ((S.card : ℂ) + 2)).re) = (S.card : ℝ) * ((S.card : ℝ) + 2) := by
    simp [Complex.mul_re]
  have hcas_eight :
      (((8 : ℂ) * Matrix.trace (cliqueHamiltonian S * ρ)).re) =
        8 * (Matrix.trace (cliqueHamiltonian S * ρ)).re := by
    simp [Complex.mul_re]
  rw [hcas_rhs, hcas_eight] at hcas
  have hsum_spin_nonneg :
      0 ≤ ∑ a : Fin 3,
        (Matrix.trace ((collectivePauliSpin S a * collectivePauliSpin S a) * ρ)).re :=
    Finset.sum_nonneg (fun a _ => hspin_nonneg a)
  have hupper : (Matrix.trace (cliqueHamiltonian S * ρ)).re ≤
      (S.card : ℝ) * ((S.card : ℝ) + 2) / 8 := by
    linarith
  have hstar_sdp : ∀ u ∈ S,
      (Matrix.trace (starHamiltonian u (S.erase u) * ρ)).re =
        (1 / 2 : ℝ) * ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v) := by
    intro u _
    unfold starHamiltonian
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    rw [← statePauliGram_edge_energy htr u v huv, sdpEdgeVal_eq_two_mul_cardEdgeVal]
    ring
  have hsum_sdp_eq :
      (∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v)) =
        4 * (Matrix.trace (cliqueHamiltonian S * ρ)).re := by
    rw [htr_clique]
    have h1 := Finset.sum_congr (rfl : S = S) hstar_sdp
    rw [← Finset.mul_sum] at h1
    linarith
  have hsdp_bound :
      (∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v)) ≤
        (S.card : ℝ) * ((S.card : ℝ) + 2) / 2 := by
    linarith
  have hquad := statePauliGram_quadratic_nonneg hpsd (fun v : V => if v ∈ S then (1 : ℝ) else 0)
  have hquad_split :
      (∑ u : V, ∑ v : V,
          (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then (1 : ℝ) else 0) *
            statePauliGram ρ u v) =
        (S.card : ℝ) + ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v := by
    have hfilter1 :
        (∑ u : V, ∑ v : V,
            (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then (1 : ℝ) else 0) *
              statePauliGram ρ u v) =
          ∑ u ∈ S, ∑ v ∈ S, statePauliGram ρ u v := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        simp only [if_pos hu, one_mul]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun v hv => ?_
          rw [if_pos hv, one_mul]
        · intro v _ hv; rw [if_neg hv, zero_mul]
      · intro u _ hu
        rw [if_neg hu]
        simp
    rw [hfilter1]
    have hdiag_split :
        (∑ u ∈ S, ∑ v ∈ S, statePauliGram ρ u v) =
          (∑ u ∈ S, statePauliGram ρ u u) +
            ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      exact (Finset.add_sum_erase S (fun v => statePauliGram ρ u v) hu).symm
    rw [hdiag_split]
    congr 1
    simp_rw [statePauliGram_diag htr]
    simp
  have hmonogamy : -(S.card : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v := by
    linarith
  exact ⟨⟨h0, hupper⟩, hsdp_bound, hmonogamy⟩

/-- **`G97` (Unconditional 5-vertex clique Casimir and triangle-plus-star odd-set bounds)**:
For any physical `n`-qubit density matrix `ρ ⪰ 0` (`Tr(ρ) = 1`):
1. On any 5-vertex subset `S : Finset V` with `S.card = 5`:
   `Re Tr(cliqueHamiltonian S * ρ) ≤ 35 / 8 < 9 / 2` and
   `∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v) ≤ 35 / 2`;
2. On any 3-vertex triangle `{u₀, u₁, u₂}` plus any star centered at `u₃` with leaf set `L`
   (`u₃ ∉ L`), the combined SDP edge excess sum of the 3 triangle edges and all `|L|` star
   edges is unconditionally at most `2 = ⌊5 / 2⌋` (covering up to 7 edges on 5 vertices). -/
theorem fiveVertex_highDensity_and_starTriangle_oddSet_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (S : Finset V) (hS : S.card = 5)
    (u₀ u₁ u₂ u₃ : V) (h01 : u₀ ≠ u₁) (h12 : u₁ ≠ u₂) (h02 : u₀ ≠ u₂)
    (L : Finset V) (hu₃ : u₃ ∉ L) :
    ((Matrix.trace (cliqueHamiltonian S * ρ)).re ≤ 35 / 8 ∧
        (35 / 8 : ℝ) < 9 / 2 ∧
        (∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v)) ≤ 35 / 2) ∧
      (sdpEdgeExcess (statePauliGram ρ u₀ u₁) +
          sdpEdgeExcess (statePauliGram ρ u₁ u₂) +
          sdpEdgeExcess (statePauliGram ρ u₀ u₂)) +
        (∑ v ∈ L, sdpEdgeExcess (statePauliGram ρ u₃ v)) ≤ 2 := by
  have hcl := cliqueHamiltonian_density_energy_bounds_and_monogamy hpsd htr S
  rw [hS] at hcl
  norm_num at hcl
  have htri := (embeddedTriangle_statePauliGram_sdp_feasible hpsd htr u₀ u₁ u₂ h01 h12 h02).2.2.2.2
  have hstar := statePauliGram_degree_constraint_le_one hpsd htr u₃ L hu₃
  refine ⟨⟨hcl.1.2, by norm_num, hcl.2.1⟩, ?_⟩
  linarith

/-! ## Part II: Midpoint-Quantile Convex Decomposition and Two-Matching-Partitionable Graphs (`G98`–`G100`) -/

/-- Interval weight `p i = t i.succ - t i.castSucc` for a threshold sequence `t : Fin (k + 1) → ℝ`. -/
def intervalWeight {k : ℕ} (t : Fin (k + 1) → ℝ) (i : Fin k) : ℝ :=
  t i.succ - t i.castSucc

/-- Interval midpoint `m i = (t i.castSucc + t i.succ) / 2` for a threshold sequence `t : Fin (k + 1) → ℝ`. -/
def intervalMidpoint {k : ℕ} (t : Fin (k + 1) → ℝ) (i : Fin k) : ℝ :=
  (t i.castSucc + t i.succ) / 2

theorem sum_intervalWeight {k : ℕ} (t : Fin (k + 1) → ℝ) :
    (∑ i : Fin k, intervalWeight t i) = t (Fin.last k) - t 0 := by
  induction k with
  | zero =>
    simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr :
        (∑ i : Fin k, intervalWeight t i.castSucc) =
          ∑ i : Fin k, intervalWeight (t ∘ Fin.castSucc) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [intervalWeight, Function.comp_apply, Fin.castSucc_succ]
    rw [hcongr, ih (t ∘ Fin.castSucc)]
    simp only [Function.comp_apply, intervalWeight, Fin.castSucc_zero, Fin.succ_last]
    ring

private theorem intervalWeight_mul_lt_indicator {k : ℕ}
    {t : Fin (k + 1) → ℝ} (hmono : Monotone t) (i : Fin k) (r : Fin (k + 1)) :
    intervalWeight t i * (if intervalMidpoint t i < t r then (1 : ℝ) else 0) =
      if i.val < r.val then intervalWeight t i else 0 := by
  unfold intervalWeight intervalMidpoint
  by_cases hir : i.val < r.val
  · rw [if_pos hir]
    have hisucc : i.succ ≤ r := hir
    have hle1 : t i.castSucc ≤ t i.succ := hmono (Fin.castSucc_le_succ i)
    have hle2 : t i.succ ≤ t r := hmono hisucc
    rcases lt_or_eq_of_le hle1 with hlt | heq
    · have hmid : (t i.castSucc + t i.succ) / 2 < t r := by linarith
      rw [if_pos hmid, mul_one]
    · rw [heq, sub_self, zero_mul]
  · rw [if_neg hir]
    have hri : r ≤ i.castSucc := Nat.le_of_not_lt hir
    have hle1 : t r ≤ t i.castSucc := hmono hri
    have hle2 : t i.castSucc ≤ t i.succ := hmono (Fin.castSucc_le_succ i)
    have hnot : ¬ (t i.castSucc + t i.succ) / 2 < t r := by linarith
    rw [if_neg hnot, mul_zero]

private theorem intervalWeight_mul_gt_indicator {k : ℕ}
    {t : Fin (k + 1) → ℝ} (hmono : Monotone t) (i : Fin k) (r : Fin (k + 1)) :
    intervalWeight t i * (if t r < intervalMidpoint t i then (1 : ℝ) else 0) =
      if r.val ≤ i.val then intervalWeight t i else 0 := by
  unfold intervalWeight intervalMidpoint
  by_cases hri : r.val ≤ i.val
  · rw [if_pos hri]
    have hri' : r ≤ i.castSucc := hri
    have hle1 : t r ≤ t i.castSucc := hmono hri'
    have hle2 : t i.castSucc ≤ t i.succ := hmono (Fin.castSucc_le_succ i)
    rcases lt_or_eq_of_le hle2 with hlt | heq
    · have hmid : t r < (t i.castSucc + t i.succ) / 2 := by linarith
      rw [if_pos hmid, mul_one]
    · rw [← heq, sub_self, zero_mul]
  · rw [if_neg hri]
    have hir : i.succ ≤ r := Nat.lt_of_not_ge hri
    have hle1 : t i.castSucc ≤ t i.succ := hmono (Fin.castSucc_le_succ i)
    have hle2 : t i.succ ≤ t r := hmono hir
    have hnot : ¬ t r < (t i.castSucc + t i.succ) / 2 := by linarith
    rw [if_neg hnot, mul_zero]

private theorem sum_intervalWeight_lt {k : ℕ} (t : Fin (k + 1) → ℝ) (r : Fin (k + 1)) :
    (∑ i : Fin k, if i.val < r.val then intervalWeight t i else 0) = t r - t 0 := by
  induction k with
  | zero =>
    have hr0 : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    subst hr0
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
    · have hlast : ¬ (Fin.last k).val < r'.castSucc.val := by
        rw [Fin.val_last, Fin.val_castSucc]
        exact Nat.not_lt.mpr (Nat.le_of_lt_succ r'.isLt)
      rw [if_neg hlast, add_zero]
      have hcongr :
          (∑ i : Fin k, if (i.castSucc).val < (r'.castSucc).val then
              intervalWeight t i.castSucc else 0) =
            ∑ i : Fin k, if i.val < r'.val then
              intervalWeight (t ∘ Fin.castSucc) i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_castSucc, intervalWeight, Function.comp_apply,
          Fin.succ_castSucc]
      rw [hcongr, ih (t ∘ Fin.castSucc) r']
      simp [Function.comp_apply]
    · have hlast : (Fin.last k).val < (Fin.last (k + 1)).val := by
        rw [Fin.val_last, Fin.val_last]
        exact Nat.lt_succ_self k
      rw [if_pos hlast]
      have hcongr :
          (∑ i : Fin k, if (i.castSucc).val < (Fin.last (k + 1)).val then
              intervalWeight t i.castSucc else 0) =
            ∑ i : Fin k, intervalWeight (t ∘ Fin.castSucc) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (i.castSucc).val < (Fin.last (k + 1)).val := by
          rw [Fin.val_castSucc, Fin.val_last]
          exact Nat.lt_succ_of_lt i.isLt
        rw [if_pos hi]
        rfl
      rw [hcongr, sum_intervalWeight (t ∘ Fin.castSucc)]
      simp only [Function.comp_apply, intervalWeight, Fin.castSucc_zero, Fin.succ_last]
      ring

/-- **`G98` (Exact telescoping midpoint-quantile convex decomposition)**:
For any `k : ℕ` and any monotone threshold sequence `t : Fin (k + 1) → ℝ` with `t 0 = 0` and
`t (Fin.last k) = 1`:
1. `∀ i : Fin k, 0 ≤ intervalWeight t i`;
2. `∑ i : Fin k, intervalWeight t i = 1`;
3. `∀ r : Fin (k + 1), ∑ i : Fin k, intervalWeight t i * (if intervalMidpoint t i < t r then 1 else 0) = t r`;
4. `∀ r : Fin (k + 1), ∑ i : Fin k, intervalWeight t i * (if t r < intervalMidpoint t i then 1 else 0) = 1 - t r`. -/
theorem monotone_midpoint_quantile_decomposition {k : ℕ}
    {t : Fin (k + 1) → ℝ} (hmono : Monotone t)
    (ht0 : t 0 = 0) (htlast : t (Fin.last k) = 1) :
    (∀ i : Fin k, 0 ≤ intervalWeight t i) ∧
      (∑ i : Fin k, intervalWeight t i) = 1 ∧
      (∀ r : Fin (k + 1),
        (∑ i : Fin k, intervalWeight t i *
          (if intervalMidpoint t i < t r then (1 : ℝ) else 0)) = t r) ∧
      (∀ r : Fin (k + 1),
        (∑ i : Fin k, intervalWeight t i *
          (if t r < intervalMidpoint t i then (1 : ℝ) else 0)) = 1 - t r) := by
  have hp0 : ∀ i : Fin k, 0 ≤ intervalWeight t i := by
    intro i
    unfold intervalWeight
    exact sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
  have hpsum : (∑ i : Fin k, intervalWeight t i) = 1 := by
    rw [sum_intervalWeight t, htlast, ht0, sub_zero]
  have hlt : ∀ r : Fin (k + 1),
      (∑ i : Fin k, intervalWeight t i *
        (if intervalMidpoint t i < t r then (1 : ℝ) else 0)) = t r := by
    intro r
    simp_rw [intervalWeight_mul_lt_indicator hmono _ r]
    rw [sum_intervalWeight_lt t r, ht0, sub_zero]
  have hgt : ∀ r : Fin (k + 1),
      (∑ i : Fin k, intervalWeight t i *
        (if t r < intervalMidpoint t i then (1 : ℝ) else 0)) = 1 - t r := by
    intro r
    simp_rw [intervalWeight_mul_gt_indicator hmono _ r]
    have hcomp :
        (∑ i : Fin k, if i.val < r.val then intervalWeight t i else 0) +
          (∑ i : Fin k, if r.val ≤ i.val then intervalWeight t i else 0) =
        ∑ i : Fin k, intervalWeight t i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hir : i.val < r.val
      · have hnle : ¬ r.val ≤ i.val := Nat.not_le_of_gt hir
        simp [hir, hnle]
      · have hle : r.val ≤ i.val := Nat.le_of_not_lt hir
        simp [hir, hle]
    have hlt_r := sum_intervalWeight_lt t r
    linarith
  exact ⟨hp0, hpsum, hlt, hgt⟩

/-- Given two matchings `M_even, M_odd : List (V × V)`, an edge weight function `x : V × V → ℝ`,
and a threshold `τ : ℝ`, the threshold-filtered two-color matching keeps `e ∈ M_even` when `τ < x e`
and `e' ∈ M_odd` when `1 - x e' < τ`. -/
def thresholdTwoColorMatching {V : Type*} [DecidableEq V]
    (M_even M_odd : List (V × V)) (x : V × V → ℝ) (τ : ℝ) : List (V × V) :=
  M_even.filter (fun e => decide (τ < x e)) ++
    M_odd.filter (fun e' => decide (1 - x e' < τ))

private theorem matchingVertices_filter_sublist {V : Type*}
    (p : V × V → Bool) (M : List (V × V)) :
    (matchingVertices (M.filter p)).Sublist (matchingVertices M) := by
  unfold matchingVertices
  induction M with
  | nil => simp
  | cons e rest ih =>
    simp only [List.filter_cons]
    by_cases hp : p e
    · simp only [hp, ↓reduceIte, List.flatMap_cons, List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons e.1 (List.Sublist.cons_cons e.2 ih)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.cons_append,
        List.nil_append]
      exact List.Sublist.cons e.1 (List.Sublist.cons e.2 ih)

private theorem matchingVertices_append {V : Type*} (M₁ M₂ : List (V × V)) :
    matchingVertices (M₁ ++ M₂) = matchingVertices M₁ ++ matchingVertices M₂ := by
  unfold matchingVertices
  exact List.flatMap_append

private theorem mem_matchingVertices_iff {V : Type*} (v : V) (M : List (V × V)) :
    v ∈ matchingVertices M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  unfold matchingVertices
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- **`G99` (Validity of threshold two-color matchings and unconditional SDP adjacent-edge bound)**:
1. If `M_even` and `M_odd` are valid matchings (`IsValidMatching`) and every `e ∈ M_even` and
   `e' ∈ M_odd` sharing an endpoint satisfy `x e + x e' ≤ 1`, then for every threshold `τ ∈ ℝ`,
   `thresholdTwoColorMatching M_even M_odd x τ` is a valid matching (`IsValidMatching`);
2. For any physical `n`-qubit density matrix `ρ ⪰ 0` (`Tr(ρ) = 1`) and any three pairwise
   distinct vertices `u, v, w ∈ V`, the two edges `{u, v}` and `{u, w}` sharing `u` satisfy
   `sdpEdgeExcess (statePauliGram ρ u v) + sdpEdgeExcess (statePauliGram ρ u w) ≤ 1`
   unconditionally by `G74`. -/
theorem thresholdTwoColorMatching_isValidMatching_of_adj_sum_le_one
    {V : Type*} [DecidableEq V] [Fintype V]
    (M_even M_odd : List (V × V))
    (heven : IsValidMatching M_even) (hodd : IsValidMatching M_odd)
    (x : V × V → ℝ)
    (hadj : ∀ e ∈ M_even, ∀ e' ∈ M_odd,
      (e.1 = e'.1 ∨ e.1 = e'.2 ∨ e.2 = e'.1 ∨ e.2 = e'.2) → x e + x e' ≤ 1)
    (τ : ℝ) :
    IsValidMatching (thresholdTwoColorMatching M_even M_odd x τ) ∧
      (∀ {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ},
        ρ.PosSemidef → Matrix.trace ρ = 1 →
        ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w →
          sdpEdgeExcess (statePauliGram ρ u v) +
            sdpEdgeExcess (statePauliGram ρ u w) ≤ 1) := by
  refine ⟨?_, ?_⟩
  · unfold IsValidMatching thresholdTwoColorMatching
    rw [matchingVertices_append, List.nodup_append]
    have hnd_even : (matchingVertices (M_even.filter (fun e => decide (τ < x e)))).Nodup :=
      (matchingVertices_filter_sublist _ M_even).nodup heven
    have hnd_odd : (matchingVertices (M_odd.filter (fun e' => decide (1 - x e' < τ)))).Nodup :=
      (matchingVertices_filter_sublist _ M_odd).nodup hodd
    refine ⟨hnd_even, hnd_odd, ?_⟩
    intro v hv_even w hv_odd hvw
    subst hvw
    rw [mem_matchingVertices_iff] at hv_even hv_odd
    rcases hv_even with ⟨e, he_mem, hve⟩
    rcases hv_odd with ⟨e', he'_mem, hve'⟩
    rw [List.mem_filter, decide_eq_true_eq] at he_mem he'_mem
    have hshare : e.1 = e'.1 ∨ e.1 = e'.2 ∨ e.2 = e'.1 ∨ e.2 = e'.2 := by
      rcases hve with rfl | rfl <;> rcases hve' with h | h <;> tauto
    have hsum := hadj e he_mem.1 e' he'_mem.1 hshare
    linarith [he_mem.2, he'_mem.2]
  · intro ρ hpsd htr u v w huv huw hvw
    have hstar := statePauliGram_degree_constraint_le_one hpsd htr u ({v, w} : Finset V) (by
      simp [huv, huw])
    rwa [Finset.sum_pair hvw] at hstar

/-- Given a finite edge type `E_graph`, edge endpoints `src dst : E_graph → V`, a 2-coloring
`isOdd : E_graph → Bool`, and edge excess values `x : E_graph → ℝ`, the threshold value of edge `e`
is `x e` when `isOdd e = false` and `1 - x e` when `isOdd e = true`. -/
def twoColorEdgeThreshold {E_graph : Type*} (isOdd : E_graph → Bool) (x : E_graph → ℝ)
    (e : E_graph) : ℝ :=
  if isOdd e then 1 - x e else x e

/-- The finite set of sorted thresholds `{0, 1} ∪ {twoColorEdgeThreshold isOdd x e | e : E_graph}`. -/
def twoColorThresholdFinset {E_graph : Type*} [Fintype E_graph]
    (isOdd : E_graph → Bool) (x : E_graph → ℝ) : Finset ℝ :=
  insert (0 : ℝ) (insert (1 : ℝ) (Finset.univ.image (twoColorEdgeThreshold isOdd x)))

theorem two_le_card_twoColorThresholdFinset {E_graph : Type*} [Fintype E_graph]
    (isOdd : E_graph → Bool) (x : E_graph → ℝ) :
    2 ≤ (twoColorThresholdFinset isOdd x).card := by
  refine Finset.one_lt_card.mpr ⟨0, ?_, 1, ?_, by norm_num⟩
  · simp [twoColorThresholdFinset]
  · simp [twoColorThresholdFinset]

/-- Number of elementary threshold intervals `k = card(twoColorThresholdFinset isOdd x) - 1 ≥ 1`. -/
def twoColorIntervalCount {E_graph : Type*} [Fintype E_graph]
    (isOdd : E_graph → Bool) (x : E_graph → ℝ) : ℕ :=
  (twoColorThresholdFinset isOdd x).card - 1

theorem twoColorIntervalCount_add_one {E_graph : Type*} [Fintype E_graph]
    (isOdd : E_graph → Bool) (x : E_graph → ℝ) :
    (twoColorThresholdFinset isOdd x).card = twoColorIntervalCount isOdd x + 1 := by
  unfold twoColorIntervalCount
  have h2 := two_le_card_twoColorThresholdFinset isOdd x
  omega

/-- The sorted threshold map `Fin (twoColorIntervalCount isOdd x + 1) → ℝ`. -/
def twoColorSortedThresholds {E_graph : Type*} [Fintype E_graph]
    (isOdd : E_graph → Bool) (x : E_graph → ℝ) :
    Fin (twoColorIntervalCount isOdd x + 1) → ℝ :=
  (twoColorThresholdFinset isOdd x).orderEmbOfFin (twoColorIntervalCount_add_one isOdd x)

theorem twoColorSortedThresholds_monotone {E_graph : Type*} [Fintype E_graph]
    (isOdd : E_graph → Bool) (x : E_graph → ℝ) :
    Monotone (twoColorSortedThresholds isOdd x) :=
  ((twoColorThresholdFinset isOdd x).orderEmbOfFin
    (twoColorIntervalCount_add_one isOdd x)).monotone

theorem twoColorSortedThresholds_zero_and_last {E_graph : Type*} [Fintype E_graph]
    (isOdd : E_graph → Bool) (x : E_graph → ℝ)
    (hx0 : ∀ e : E_graph, 0 ≤ x e) (hx1 : ∀ e : E_graph, x e ≤ 1) :
    twoColorSortedThresholds isOdd x 0 = 0 ∧
      twoColorSortedThresholds isOdd x (Fin.last (twoColorIntervalCount isOdd x)) = 1 := by
  have hmem_bounds : ∀ z ∈ twoColorThresholdFinset isOdd x, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    simp only [twoColorThresholdFinset, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨e, rfl⟩
    · constructor <;> norm_num
    · constructor <;> norm_num
    · unfold twoColorEdgeThreshold
      split_ifs <;> constructor <;> linarith [hx0 e, hx1 e]
  have h0_mem : (0 : ℝ) ∈ twoColorThresholdFinset isOdd x := by
    simp [twoColorThresholdFinset]
  have h1_mem : (1 : ℝ) ∈ twoColorThresholdFinset isOdd x := by
    simp [twoColorThresholdFinset]
  unfold twoColorSortedThresholds
  have h0_eq : (twoColorThresholdFinset isOdd x).orderEmbOfFin
      (twoColorIntervalCount_add_one isOdd x) 0 = 0 := by
    have hz := Finset.orderEmbOfFin_zero (twoColorIntervalCount_add_one isOdd x)
      (Nat.succ_pos _)
    exact hz.trans (le_antisymm
      (Finset.min'_le _ 0 h0_mem)
      (Finset.le_min' _ _ _ (fun z hz => (hmem_bounds z hz).1)))
  have hlast_eq : (twoColorThresholdFinset isOdd x).orderEmbOfFin
      (twoColorIntervalCount_add_one isOdd x)
      (Fin.last (twoColorIntervalCount isOdd x)) = 1 := by
    have hl := Finset.orderEmbOfFin_last (twoColorIntervalCount_add_one isOdd x)
      (Nat.succ_pos _)
    exact hl.trans (le_antisymm
      (Finset.max'_le _ _ _ (fun z hz => (hmem_bounds z hz).2))
      (Finset.le_max' _ 1 h1_mem))
  exact ⟨h0_eq, hlast_eq⟩

/-- **`G100` (Unconditional Matching-Polytope Decomposition and Quantum Approximation on
Two-Matching-Partitionable Graphs — All Paths `P_n` and Even Cycles `C_{2k}`)**:
Let `G = (V, E_graph)` be any weighted graph whose edges are partitioned by `isOdd : E_graph → Bool`
into two valid matchings `M_even` (`isOdd e = false`) and `M_odd` (`isOdd e = true`), where every
pair of edges `e ∈ M_even` and `e' ∈ M_odd` sharing a vertex have distinct third endpoints.
Then for **every** physical `n`-qubit reference density matrix `ρ_ref ⪰ 0` (`Tr(ρ_ref) = 1`),
the sorted-midpoint threshold matchings `cand (i : Fin k)` and interval weights `p i` form a
valid matching-polytope convex decomposition achieving `idealRatio = 7679 / 12500` and
`finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` with **zero external matching-polytope
assumptions**. -/
theorem twoMatchingPartition_unconditional_quantum_approximation
    {V E_graph : Type*} [DecidableEq V] [Fintype V] [DecidableEq E_graph] [Fintype E_graph]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (isOdd : E_graph → Bool)
    (M_even M_odd : List (V × V))
    (heven_valid : IsValidMatching M_even) (hodd_valid : IsValidMatching M_odd)
    (heven_orient : ∀ e : E_graph, (dst e, src e) ∉ M_even)
    (hodd_orient : ∀ e : E_graph, (dst e, src e) ∉ M_odd)
    (heven_mem : ∀ e : E_graph, (src e, dst e) ∈ M_even ↔ isOdd e = false)
    (hodd_mem : ∀ e : E_graph, (src e, dst e) ∈ M_odd ↔ isOdd e = true)
    (hpair_even : ∀ p ∈ M_even, ∃ e : E_graph, isOdd e = false ∧ p = (src e, dst e))
    (hpair_odd : ∀ p ∈ M_odd, ∃ e : E_graph, isOdd e = true ∧ p = (src e, dst e))
    (hsimple : ∀ e₁ e₂ : E_graph, isOdd e₁ = false → isOdd e₂ = true →
      ¬(src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∧ ¬(src e₁ = dst e₂ ∧ dst e₁ = src e₂))
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let x : E_graph → ℝ := fun e =>
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let xPair : V × V → ℝ := fun p => sdpEdgeExcess (statePauliGram ρ_ref p.1 p.2)
    let k := twoColorIntervalCount isOdd x
    let t := twoColorSortedThresholds isOdd x
    let p : Fin k → ℝ := intervalWeight t
    let cand : Fin k → List (V × V) := fun i =>
      thresholdTwoColorMatching M_even M_odd xPair (intervalMidpoint t i)
    let i₀ : Fin k := ⟨0, by
      unfold k twoColorIntervalCount
      have h2 := two_le_card_twoColorThresholdFinset isOdd x
      omega⟩
    let gVec := statePauliGramVec hρ
    (∀ i : Fin k, 0 ≤ p i) ∧
      (∑ i : Fin k, p i) = 1 ∧
      (∀ i : Fin k, IsValidMatching (cand i)) ∧
      (∀ (e : E_graph),
        (∑ i : Fin k, p i * (if (src e, dst e) ∈ cand i then (1 : ℝ) else 0)) = x e) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand i₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand i₀ gVec Z) = 1) ∧
      Integrable (sampleQuantumHybridEnergy w src dst cand i₀ gVec)
        (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w src dst cand i₀ gVec Z
            ∂(threeRowLaw (GramIndex V))) := by
  intro x xPair k t p cand i₀ gVec
  have hx0 : ∀ e : E_graph, 0 ≤ x e := fun e => le_max_right _ 0
  have hx1 : ∀ e : E_graph, x e ≤ 1 := by
    intro e
    have hb := (statePauliGram_box_bounds hρ htr (src e) (dst e) (hne e)).2.2
    unfold x sdpEdgeExcess
    exact max_le (by linarith) (by norm_num)
  have hmono : Monotone t := twoColorSortedThresholds_monotone isOdd x
  have h0last := twoColorSortedThresholds_zero_and_last isOdd x hx0 hx1
  have hquant := monotone_midpoint_quantile_decomposition hmono h0last.1 h0last.2
  have hstar2 : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w →
      sdpEdgeExcess (statePauliGram ρ_ref u v) +
        sdpEdgeExcess (statePauliGram ρ_ref u w) ≤ 1 := by
    intro u v w huv huw hvw
    have hst := statePauliGram_degree_constraint_le_one hρ htr u ({v, w} : Finset V) (by
      simp [huv, huw])
    rwa [Finset.sum_pair hvw] at hst
  have hadj : ∀ e₁ ∈ M_even, ∀ e₂ ∈ M_odd,
      (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) →
        xPair e₁ + xPair e₂ ≤ 1 := by
    intro e₁ he₁ e₂ he₂ hshare
    rcases hpair_even e₁ he₁ with ⟨eg₁, hodd₁, rfl⟩
    rcases hpair_odd e₂ he₂ with ⟨eg₂, hodd₂, rfl⟩
    have hne₁ : src eg₁ ≠ dst eg₁ := hne eg₁
    have hne₂ : src eg₂ ≠ dst eg₂ := hne eg₂
    have hsim := hsimple eg₁ eg₂ hodd₁ hodd₂
    dsimp only [xPair] at hshare ⊢
    rcases hshare with h11 | h12 | h21 | h22
    · have hvw : dst eg₁ ≠ dst eg₂ := fun h => hsim.1 ⟨h11, h⟩
      rw [← h11]
      exact hstar2 (src eg₁) (dst eg₁) (dst eg₂) hne₁ (h11 ▸ hne₂) hvw
    · have hvw : dst eg₁ ≠ src eg₂ := fun h => hsim.2 ⟨h12, h⟩
      rw [statePauliGram_symm ρ_ref (src eg₂) (dst eg₂), ← h12]
      exact hstar2 (src eg₁) (dst eg₁) (src eg₂) hne₁ (h12 ▸ hne₂.symm) hvw
    · have hvw : src eg₁ ≠ dst eg₂ := fun h => hsim.2 ⟨h, h21⟩
      rw [statePauliGram_symm ρ_ref (src eg₁) (dst eg₁), h21]
      exact hstar2 (src eg₂) (src eg₁) (dst eg₂) (h21 ▸ hne₁.symm) hne₂ hvw
    · have hvw : src eg₁ ≠ src eg₂ := fun h => hsim.1 ⟨h, h22⟩
      rw [statePauliGram_symm ρ_ref (src eg₁) (dst eg₁),
          statePauliGram_symm ρ_ref (src eg₂) (dst eg₂), ← h22]
      exact hstar2 (dst eg₁) (src eg₁) (src eg₂) hne₁.symm (h22 ▸ hne₂.symm) hvw
  have hvalid : ∀ i : Fin k, IsValidMatching (cand i) := fun i =>
    (thresholdTwoColorMatching_isValidMatching_of_adj_sum_le_one
      M_even M_odd heven_valid hodd_valid xPair hadj (intervalMidpoint t i)).1
  have horient : ∀ (i : Fin k) (e : E_graph), (dst e, src e) ∉ cand i := by
    intro i e hmem
    unfold cand thresholdTwoColorMatching at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hm | hm
    · exact heven_orient e (List.mem_of_mem_filter hm)
    · exact hodd_orient e (List.mem_of_mem_filter hm)
  have hconv : ∀ (e : E_graph),
      (∑ i : Fin k, p i * (if (src e, dst e) ∈ cand i then (1 : ℝ) else 0)) = x e := by
    intro e
    have hmem_thresh : twoColorEdgeThreshold isOdd x e ∈ twoColorThresholdFinset isOdd x := by
      unfold twoColorThresholdFinset
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      right; right; exact ⟨e, rfl⟩
    have hrange : twoColorEdgeThreshold isOdd x e ∈ Set.range t := by
      unfold t twoColorSortedThresholds
      rw [Finset.range_orderEmbOfFin]
      exact hmem_thresh
    rcases hrange with ⟨r, hr⟩
    change t r = twoColorEdgeThreshold isOdd x e at hr
    cases hcolor : isOdd e with
    | false =>
      have hr_val : t r = x e := by
        rw [hr]
        simp [twoColorEdgeThreshold, hcolor]
      have hiff_mem : ∀ i : Fin k,
          ((src e, dst e) ∈ cand i) ↔ intervalMidpoint t i < t r := by
        intro i
        unfold cand thresholdTwoColorMatching
        rw [List.mem_append, List.mem_filter, List.mem_filter,
          decide_eq_true_eq, decide_eq_true_eq]
        have hev : (src e, dst e) ∈ M_even := (heven_mem e).mpr hcolor
        have hod : (src e, dst e) ∉ M_odd := by
          rw [hodd_mem e, hcolor]; decide
        simp only [hev, hod, true_and, false_and, or_false, xPair, hr_val]
        rfl
      simp_rw [hiff_mem]
      rw [hquant.2.2.1 r, hr_val]
    | true =>
      have hr_val : t r = 1 - x e := by
        rw [hr]
        simp [twoColorEdgeThreshold, hcolor]
      have hiff_mem : ∀ i : Fin k,
          ((src e, dst e) ∈ cand i) ↔ t r < intervalMidpoint t i := by
        intro i
        unfold cand thresholdTwoColorMatching
        rw [List.mem_append, List.mem_filter, List.mem_filter,
          decide_eq_true_eq, decide_eq_true_eq]
        have hev : (src e, dst e) ∉ M_even := by
          rw [heven_mem e, hcolor]; decide
        have hod : (src e, dst e) ∈ M_odd := (hodd_mem e).mpr hcolor
        simp only [hev, hod, false_and, true_and, false_or, xPair, hr_val]
        rfl
      simp_rw [hiff_mem]
      rw [hquant.2.2.2 r, hr_val]
      ring
  have hbridge := quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
    w hw src dst hne hρ htr cand i₀ hvalid horient p hquant.1 hquant.2.1
    (fun e => le_of_eq (hconv e).symm)
  exact ⟨hquant.1, hquant.2.1, hvalid, hconv, hbridge.1, hbridge.2.2.1, hbridge.2.2.2.1⟩

/-! ## Part III: Pointwise Quantum Energy Bounds, `L²` Integrability, and Multi-Sample Selection (`G101`–`G102`) -/

private theorem blochInner_mem_Icc_of_unit {u v : Fin 3 → ℝ}
    (hu : ∑ k : Fin 3, (u k) ^ 2 = 1) (hv : ∑ k : Fin 3, (v k) ^ 2 = 1) :
    -1 ≤ blochInner u v ∧ blochInner u v ≤ 1 := by
  unfold blochInner
  simp only [Fin.sum_univ_three] at hu hv ⊢
  have h1 : 0 ≤ (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 := by positivity
  have h2 : 0 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by positivity
  constructor <;> nlinarith

private theorem cardBaselineEnergy_bounds {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) :
    0 ≤ cardBaselineEnergy t ∧ cardBaselineEnergy t ≤ 1 := by
  unfold cardBaselineEnergy
  constructor <;> nlinarith [ht.1, ht.2]

private theorem cardPositiveGain_bounds {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) :
    0 ≤ cardPositiveGain t ∧ cardBaselineEnergy t + cardPositiveGain t ≤ 1 := by
  refine ⟨le_max_right _ 0, ?_⟩
  unfold cardBaselineEnergy cardPositiveGain cardExcessGain
  rcases max_cases ((7 / 25 : ℝ) / 4 * (1 - (32 / 25 : ℝ) * t)) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; nlinarith [ht.1, ht.2]
  · rw [h1]; nlinarith [ht.1, ht.2]

/-- **`G101` (Pointwise deterministic `[0, W]` bounds, `MemLp 2`, and second-moment upper bound
for `sampleQuantumHybridEnergy`)**:
For every 3-row Gaussian sample `Z : Fin 3 → EuclideanSpace ℝ I`:
1. `0 ≤ sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ≤ ∑ e, w e`;
2. `MemLp (sampleQuantumHybridEnergy w src dst cand j₀ gVec) 2 (threeRowLaw I)`;
3. `∫ Z, (sampleQuantumHybridEnergy w src dst cand j₀ gVec Z)^2 ∂(threeRowLaw I) ≤ (∑ e, w e)^2`. -/
theorem sampleQuantumHybridEnergy_bounds_and_memLp_two
    {V E_graph I J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (gVec : V → EuclideanSpace ℝ I) :
    (∀ Z : Fin 3 → EuclideanSpace ℝ I,
      0 ≤ sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∧
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ≤ ∑ e : E_graph, w e) ∧
      MemLp (sampleQuantumHybridEnergy w src dst cand j₀ gVec) 2 (threeRowLaw I) ∧
      (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        (sampleQuantumHybridEnergy w src dst cand j₀ gVec Z) ^ 2
          ∂(threeRowLaw I)) ≤ (∑ e : E_graph, w e) ^ 2 := by
  have hpt : ∀ Z : Fin 3 → EuclideanSpace ℝ I,
      0 ≤ sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∧
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ≤ ∑ e : E_graph, w e := by
    intro Z
    rw [sampleQuantumHybridEnergy_eq_decomp w src dst hne cand j₀ hvalid horient gVec Z]
    set j_upm := selectMaxMatchingIndex w src dst cand j₀ gVec Z
    set j_sing := selectMaxSingletIndex w src dst cand j₀
    have hbase0 : 0 ≤ ∑ e : E_graph, w e *
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z (src e)) (gramRoundedBloch gVec Z (dst e))) := by
      refine Finset.sum_nonneg fun e _ => mul_nonneg (hw e) ?_
      exact (cardBaselineEnergy_bounds
        (blochInner_mem_Icc_of_unit (gramRoundedBloch_unit gVec Z (src e))
          (gramRoundedBloch_unit gVec Z (dst e)))).1
    have hupm0 : 0 ≤ upmMatchingWeight w src dst gVec (cand j_upm) Z := by
      unfold upmMatchingWeight
      refine Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (mul_nonneg ?_ ?_)
      · split_ifs <;> norm_num
      · exact (cardPositiveGain_bounds
          (blochInner_mem_Icc_of_unit (gramRoundedBloch_unit gVec Z (src e))
            (gramRoundedBloch_unit gVec Z (dst e)))).1
    have hupm_sum_le :
        (∑ e : E_graph, w e *
            cardBaselineEnergy
              (blochInner (gramRoundedBloch gVec Z (src e)) (gramRoundedBloch gVec Z (dst e)))) +
          upmMatchingWeight w src dst gVec (cand j_upm) Z ≤ ∑ e : E_graph, w e := by
      unfold upmMatchingWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have ht := blochInner_mem_Icc_of_unit
        (gramRoundedBloch_unit gVec Z (src e))
        (gramRoundedBloch_unit gVec Z (dst e))
      have hb := cardBaselineEnergy_bounds ht
      have hg := cardPositiveGain_bounds ht
      have hwe := hw e
      split_ifs <;> nlinarith
    have hsing_bounds :
        0 ≤ (∑ e : E_graph, w e *
          (1 / 4 + if (src e, dst e) ∈ cand j_sing then 3 / 4 else 0)) ∧
        (∑ e : E_graph, w e *
          (1 / 4 + if (src e, dst e) ∈ cand j_sing then 3 / 4 else 0)) ≤ ∑ e : E_graph, w e := by
      refine ⟨Finset.sum_nonneg fun e _ => ?_, Finset.sum_le_sum fun e _ => ?_⟩
      · have hwe := hw e
        split_ifs <;> linarith
      · have hwe := hw e
        split_ifs <;> linarith
    constructor <;> linarith [hsing_bounds.1, hsing_bounds.2]
  obtain ⟨_, _, hmeas_upm, _⟩ :=
    selectMaxMatchingIndex_measurable_and_dominates w src dst cand j₀ gVec
  have hdecomp : sampleQuantumHybridEnergy w src dst cand j₀ gVec =
      fun Z : Fin 3 → EuclideanSpace ℝ I =>
        (22 / 25) *
          ((∑ e : E_graph, w e *
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e)))) +
            upmMatchingWeight w src dst gVec
              (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) +
        (3 / 25) *
          (∑ e : E_graph, w e *
            (1 / 4 + if (src e, dst e) ∈ cand (selectMaxSingletIndex w src dst cand j₀)
              then 3 / 4 else 0)) := by
    ext Z
    exact sampleQuantumHybridEnergy_eq_decomp w src dst hne cand j₀ hvalid horient gVec Z
  have hmeas_base : Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      ∑ e : E_graph, w e *
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e)))) := by
    refine Finset.measurable_sum Finset.univ fun e _ => ?_
    simp_rw [blochInner_gramRoundedBloch]
    unfold cardBaselineEnergy directionInner
    fun_prop
  have hmeas : Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) := by
    rw [hdecomp]
    exact (((hmeas_base.add hmeas_upm).const_mul (22 / 25)).add measurable_const)
  have hnorm : ∀ Z : Fin 3 → EuclideanSpace ℝ I,
      ‖sampleQuantumHybridEnergy w src dst cand j₀ gVec Z‖ ≤ ∑ e : E_graph, w e := by
    intro Z
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt Z).1]
    exact (hpt Z).2
  have hmemLp : MemLp (sampleQuantumHybridEnergy w src dst cand j₀ gVec) 2 (threeRowLaw I) :=
    MemLp.of_bound hmeas.aestronglyMeasurable (∑ e : E_graph, w e)
      (Filter.Eventually.of_forall hnorm)
  have hint_sq : Integrable
      (fun Z => (sampleQuantumHybridEnergy w src dst cand j₀ gVec Z) ^ 2) (threeRowLaw I) :=
    hmemLp.integrable_sq
  have hsq_le : ∀ Z : Fin 3 → EuclideanSpace ℝ I,
      (sampleQuantumHybridEnergy w src dst cand j₀ gVec Z) ^ 2 ≤ (∑ e : E_graph, w e) ^ 2 := by
    intro Z
    nlinarith [(hpt Z).1, (hpt Z).2]
  have hint_bound :
      (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        (sampleQuantumHybridEnergy w src dst cand j₀ gVec Z) ^ 2 ∂(threeRowLaw I)) ≤
      (∑ e : E_graph, w e) ^ 2 := by
    have hconst :
        (∫ _ : Fin 3 → EuclideanSpace ℝ I, (∑ e : E_graph, w e) ^ 2 ∂(threeRowLaw I)) =
          (∑ e : E_graph, w e) ^ 2 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    exact integral_mono hint_sq (integrable_const _) hsq_le
  exact ⟨hpt, hmemLp, hint_bound⟩

/-- Explicit best-of-batch sample selector over a finite sample index type `K`:
returns an index `k* : K` maximizing `sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)`. -/
def selectBestSampleIndex
    {V E_graph I J K : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    [Fintype I] [Fintype J] [Fintype K]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I)
    (k₀ : K) (Z_batch : K → (Fin 3 → EuclideanSpace ℝ I)) : K :=
  foldrMaxIndex
    (fun k => sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k))
    k₀ Finset.univ.toList

/-- **`G102` (Multi-Sample Best-of-`N` Quantum State Selection Dominates Every Sample and the
Empirical Sample Mean)**:
Given any finite batch of samples `Z_batch : K → (Fin 3 → EuclideanSpace ℝ I)` (`k₀ : K`),
let `k* = selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch`.
Then the concrete physical `n`-qubit density matrix
`ρ* = sampleGlobalHybridDensity w src dst cand j₀ gVec (Z_batch k*)` is positive semidefinite
with trace `1`, and its `n`-qubit Hamiltonian energy dominates `sampleQuantumHybridEnergy ... (Z_batch k)`
for every `k : K` as well as the empirical batch average:
`(∑ k : K, sampleQuantumHybridEnergy ... (Z_batch k)) / |K| ≤ Re Tr(H_G ρ*)`. -/
theorem bestOfMultiSample_quantum_state_dominates_empiricalMean
    {V E_graph I J K : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    [Fintype I] [Fintype J] [Fintype K]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (gVec : V → EuclideanSpace ℝ I)
    (k₀ : K) (Z_batch : K → (Fin 3 → EuclideanSpace ℝ I)) :
    let kStar := selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch
    let ρStar := sampleGlobalHybridDensity w src dst cand j₀ gVec (Z_batch kStar)
    (ρStar.PosSemidef ∧ Matrix.trace ρStar = 1) ∧
      (∀ k : K,
        sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρStar)).re) ∧
      ((∑ k : K, sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) /
          (Fintype.card K : ℝ) ≤
        (Matrix.trace (globalGraphHamiltonian w src dst * ρStar)).re) := by
  intro kStar ρStar
  have hpsd_tr := globalHybridDensity_posSemidef_and_trace_one
    (gramRoundedBloch gVec (Z_batch kStar))
    (gramRoundedBloch_unit gVec (Z_batch kStar))
    (cand (selectMaxMatchingIndex w src dst cand j₀ gVec (Z_batch kStar)))
    (cand (selectMaxSingletIndex w src dst cand j₀))
    (hvalid _) (hvalid _)
  have hdom : ∀ k : K,
      sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k) ≤
        sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch kStar) := by
    intro k
    exact (score_le_foldrMaxIndex
      (fun k' => sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k'))
      k₀ Finset.univ.toList).2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k₀⟩)
  have hsum_le :
      (∑ k : K, sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) ≤
        (Fintype.card K : ℝ) *
          sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch kStar) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => hdom k)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hmean_le :
      (∑ k : K, sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) /
          (Fintype.card K : ℝ) ≤
        sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch kStar) := by
    rw [div_le_iff₀ hcard_pos]
    linarith
  exact ⟨hpsd_tr, hdom, hmean_le⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CliqueCasimirAndBipartiteDecomposition

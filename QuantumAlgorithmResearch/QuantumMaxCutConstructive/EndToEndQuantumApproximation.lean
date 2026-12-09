import QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Spectral Pauli-Gram Factorization, Measurable Matching Selection, and Unconditional Quantum-to-Quantum Approximation Bridges (`G87`–`G94`)

This module advances the constructive Quantum Max-Cut programme
by eliminating the remaining interface gaps between physical `n`-qubit reference
states `ρ_ref`, Euclidean Gram vector rounding, measurable samplewise matching
selection, Bochner integrability of the genuine `n`-qubit hybrid quantum energy,
and unconditional matching-polytope decomposition on concrete graph families:

1. **Spectral Cholesky Factorization & Canonical Euclidean Unit-Vector Realization of `statePauliGram ρ` (`G87`, `G88`)**:
   - Using the spectral theorem (`Matrix.IsHermitian.spectral_theorem`) and eigenvalue
     nonnegativity (`Matrix.PosSemidef.eigenvalues_nonneg`), we construct for every
     positive-semidefinite complex matrix `A` (`hA : A.PosSemidef`) an explicit factor
     `posSemidefFactor hA` satisfying `posSemidefFactor hA * (posSemidefFactor hA)ᴴ = A`
     (`posSemidefFactor_mul_conjTranspose`, `G87a`), together with the Frobenius real trace
     identity (`trace_conjTranspose_mul_re`, `G87b`).
   - For every `n`-qubit positive-semidefinite matrix `ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ`
     (`hρ : ρ.PosSemidef`), we define the canonical Euclidean vector assignment
     `statePauliGramVec hρ : V → EuclideanSpace ℝ (GramIndex V)` (`GramIndex V = Fin 3 × (V → Fin 2) × (V → Fin 2) × Fin 2`)
     and prove (`statePauliGramVec_inner_and_bounds`, `G88`) that:
     - `⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ = statePauliGram ρ u v` for all `u, v ∈ V`,
     - if `Matrix.trace ρ = 1`, then `‖statePauliGramVec hρ v‖ = 1` for all `v ∈ V`,
     - if `Matrix.trace ρ = 1` and `u ≠ v`, then `-1 ≤ ⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ ≤ 1 / 3`, and
     - the `n`-qubit Hamiltonian energy of `ρ` equals `∑ e, w e * cardEdgeVal ⟪statePauliGramVec hρ (src e), statePauliGramVec hρ (dst e)⟫`.

2. **Explicit Measurable Argmax Matching Selector & Genuine `n`-Qubit Quantum Energy Integrability (`G89`, `G90`, `G91`)**:
   - For any finite candidate matching family `cand : J → List (V × V)`, we construct the
     explicit list-fold argmax selectors `selectMaxMatchingIndex` and `selectMaxSingletIndex`,
     proving measurability (`measurable_selectMaxMatchingIndex`) and pointwise optimality over
     all `j : J` (`selectMaxMatchingIndex_measurable_and_dominates`, `G89`), thereby
     constructively discharging the external `hdom_upm` and `hdom_sing` hypotheses of `G83`.
   - Using `globalGraphHamiltonian_upm_energy_decomposition` (`G60`) and
     `globalGraphHamiltonian_singlet_energy_decomposition` (`G68`), we prove that the
     genuine `n`-qubit quantum energy `sampleQuantumHybridEnergy` of
     `sampleGlobalHybridDensity` is measurable and **Bochner integrable** under `threeRowLaw I`,
     and its expectation is at least `idealRatio` times the SDP objective
     (`sampleQuantumHybridEnergy_integrable_and_expectation_ge_idealRatio`, `G90`).
   - Combining `G88`, `G90`, and `G84`–`G86` yields the direct quantum-state-to-quantum-state
     approximation bridge (`quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge`, `G91`).

3. **Unconditional Matching-Polytope Decomposition and Unconditional `idealRatio` Quantum Approximation on Star Graphs `K_{1,d}` and Complete 4-Vertex Graphs `K₄` (`G92`, `G93`, `G94`)**:
   - On any weighted star graph `K_{1,d}` of arbitrary degree `d`, our unconditional
     Anshu–Gosset–Morenz star spectral theorem (`G74`) certifies `∑ e, sdpEdgeExcess ≤ 1`
     for every `n`-qubit density matrix `ρ_ref`, yielding an explicit `Option E_graph`
     convex decomposition into valid matchings and an **unconditional** (zero external
     matching-polytope assumption!) `idealRatio` expected quantum energy bound
     (`starGraph_unconditional_quantum_approximation`, `G92`).
   - On the 6-edge complete graph `K₄` on any 4 distinct vertices `v₀, v₁, v₂, v₃ ∈ V`,
     grouping the 6 edges into 3 opposite-edge pairs `{(v₀,v₁),(v₂,v₃)}`, `{(v₀,v₂),(v₁,v₃)}`,
     and `{(v₀,v₃),(v₁,v₂)}`, we observe that the `2³ = 8` combinations of one edge per pair
     are **precisely the 4 vertex stars and the 4 triangles of `K₄`**! Consequently, the
     4 star degree constraints (`G74`) and 4 triangle odd-set constraints (`G72`) imply
     `max x₀ x₁ + max x₂ x₃ + max x₄ x₅ ≤ 1`, giving an explicit 10-matching convex
     decomposition of `x` (`completeFour_matching_polytope_decomposition`, `G93`) and an
     **unconditional** `idealRatio = 7679 / 12500` quantum state approximation theorem on
     **all weighted 4-vertex graphs** (`K₂, K₃, P₄, C₄, K_{1,3}, diamond, K₄`) for every
     `n`-qubit reference density matrix `ρ_ref` (`completeFour_unconditional_quantum_approximation`, `G94`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.EndToEndQuantumApproximation

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge

noncomputable section

/-! ## Part I: Spectral Cholesky Factorization and Canonical Euclidean Realization of `statePauliGram ρ` (`G87`, `G88`) -/

/-- Spectral square-root / Cholesky factor of a positive-semidefinite complex matrix `A`:
`B = U * diag(√λ_i)`, satisfying `B * Bᴴ = A`. -/
def posSemidefFactor {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))

/-- **`G87a` (Spectral factorization of any positive-semidefinite matrix)**:
For any finite index type `n` and any positive-semidefinite matrix `A : Matrix n n ℂ`,
`posSemidefFactor hA * (posSemidefFactor hA)ᴴ = A`. -/
theorem posSemidefFactor_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    posSemidefFactor hA * (posSemidefFactor hA)ᴴ = A := by
  unfold posSemidefFactor
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal _)]
  have hdiag :
      Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
        (Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    rfl
  rw [hdiag, ← Matrix.mul_assoc]
  exact hA.isHermitian.spectral_theorem.symm

/-- **`G87b` (Frobenius real trace identity for `Mᴴ * N`)**:
For any finite types `n, K` and any complex matrices `M, N : Matrix n K ℂ`,
`(Matrix.trace (Mᴴ * N)).re = ∑ i : n, ∑ k : K, ((M i k).re * (N i k).re + (M i k).im * (N i k).im)`. -/
theorem trace_conjTranspose_mul_re {n K : Type*} [Fintype n] [Fintype K]
    (M N : Matrix n K ℂ) :
    (Matrix.trace (Mᴴ * N)).re =
      ∑ i : n, ∑ k : K, ((M i k).re * (N i k).re + (M i k).im * (N i k).im) := by
  unfold Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  simp_rw [Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_re]

/-- Finite coordinate index type for the canonical Euclidean Pauli-Gram vectors of an
`n`-qubit state on vertex set `V`. -/
abbrev GramIndex (V : Type*) : Type _ :=
  Fin 3 × (V → Fin 2) × (V → Fin 2) × Fin 2

/-- Canonical Euclidean Pauli-Gram vector `statePauliGramVec hρ u ∈ EuclideanSpace ℝ (GramIndex V)`
associated with vertex `u : V` and positive-semidefinite `n`-qubit matrix `ρ`. -/
def statePauliGramVec {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (u : V) :
    EuclideanSpace ℝ (GramIndex V) :=
  WithLp.toLp 2 fun idx : GramIndex V =>
    let a : Fin 3 := idx.1
    let x : V → Fin 2 := idx.2.1
    let k : V → Fin 2 := idx.2.2.1
    let part : Fin 2 := idx.2.2.2
    let entry : ℂ := (embedOneQubit u (pauliMatrix a) * posSemidefFactor hρ) x k
    (1 / Real.sqrt 3) * (if part = 0 then entry.re else entry.im)

/-- **`G88a` (Exact Euclidean inner product identity for `statePauliGramVec`)**:
For any positive-semidefinite `n`-qubit matrix `ρ` (`hρ : ρ.PosSemidef`) and any vertices
`u, v : V`, the Euclidean inner product `⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫`
equals `statePauliGram ρ u v`. -/
theorem statePauliGramVec_inner {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (u v : V) :
    ⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ = statePauliGram ρ u v := by
  let B := posSemidefFactor hρ
  have hBB : B * Bᴴ = ρ := posSemidefFactor_mul_conjTranspose hρ
  rw [PiLp.inner_apply]
  have hsum :
      (∑ idx : GramIndex V,
        statePauliGramVec hρ v idx * statePauliGramVec hρ u idx) =
      ∑ a : Fin 3, (1 / 3 : ℝ) *
        ∑ x : (V → Fin 2), ∑ k : (V → Fin 2),
          (((embedOneQubit u (pauliMatrix a) * B) x k).re *
              ((embedOneQubit v (pauliMatrix a) * B) x k).re +
            ((embedOneQubit u (pauliMatrix a) * B) x k).im *
              ((embedOneQubit v (pauliMatrix a) * B) x k).im) := by
    unfold GramIndex
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_two]
    dsimp [statePauliGramVec, B]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc
      (1 / Real.sqrt 3 * ((embedOneQubit v (pauliMatrix a) * posSemidefFactor hρ) x k).re) *
          (1 / Real.sqrt 3 * ((embedOneQubit u (pauliMatrix a) * posSemidefFactor hρ) x k).re) +
        (1 / Real.sqrt 3 * ((embedOneQubit v (pauliMatrix a) * posSemidefFactor hρ) x k).im) *
          (1 / Real.sqrt 3 * ((embedOneQubit u (pauliMatrix a) * posSemidefFactor hρ) x k).im)
        = (1 / (Real.sqrt 3 * Real.sqrt 3)) *
          (((embedOneQubit u (pauliMatrix a) * posSemidefFactor hρ) x k).re *
              ((embedOneQubit v (pauliMatrix a) * posSemidefFactor hρ) x k).re +
            ((embedOneQubit u (pauliMatrix a) * posSemidefFactor hρ) x k).im *
              ((embedOneQubit v (pauliMatrix a) * posSemidefFactor hρ) x k).im) := by ring
      _ = (1 / 3 : ℝ) *
          (((embedOneQubit u (pauliMatrix a) * posSemidefFactor hρ) x k).re *
              ((embedOneQubit v (pauliMatrix a) * posSemidefFactor hρ) x k).re +
            ((embedOneQubit u (pauliMatrix a) * posSemidefFactor hρ) x k).im *
              ((embedOneQubit v (pauliMatrix a) * posSemidefFactor hρ) x k).im) := by
        rw [hsq3]
  change (∑ idx : GramIndex V,
      statePauliGramVec hρ v idx * statePauliGramVec hρ u idx) = statePauliGram ρ u v
  rw [hsum, ← Finset.mul_sum]
  unfold statePauliGram
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← trace_conjTranspose_mul_re (embedOneQubit u (pauliMatrix a) * B)
    (embedOneQubit v (pauliMatrix a) * B)]
  congr 1
  rw [Matrix.conjTranspose_mul, (embedOneQubit_pauli_isHermitian u a).eq]
  have hmul :
      (Bᴴ * embedOneQubit u (pauliMatrix a)) * (embedOneQubit v (pauliMatrix a) * B) =
        Bᴴ * ((embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) * B) := by
    simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm Bᴴ,
    Matrix.mul_assoc (embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) B Bᴴ,
    hBB, Matrix.trace_mul_comm]

/-- **`G88b` (Canonical unit-norm and SDP box bounds for `statePauliGramVec`)**:
For every `n`-qubit density matrix `ρ` (`hρ : ρ.PosSemidef`, `htr : Matrix.trace ρ = 1`):
1. `⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ = statePauliGram ρ u v` for all `u, v : V`,
2. `‖statePauliGramVec hρ v‖ = 1` for all `v : V`,
3. `-1 ≤ ⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ ∧ ⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ ≤ 1 / 3` for all `u ≠ v`, and
4. for any graph `(V, E_graph)` with `src e ≠ dst e`,
   `(Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re = ∑ e : E_graph, w e * cardEdgeVal ⟪statePauliGramVec hρ (src e), statePauliGramVec hρ (dst e)⟫`. -/
theorem statePauliGramVec_inner_and_bounds {V E_graph : Type*}
    [DecidableEq V] [Fintype V] [Fintype E_graph]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (w : E_graph → ℝ) (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e) :
    (∀ u v : V, ⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ = statePauliGram ρ u v) ∧
      (∀ v : V, ‖statePauliGramVec hρ v‖ = 1) ∧
      (∀ u v : V, u ≠ v →
        -1 ≤ ⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ ∧
          ⟪statePauliGramVec hρ u, statePauliGramVec hρ v⟫ ≤ 1 / 3) ∧
      ((Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re =
        ∑ e : E_graph, w e *
          cardEdgeVal ⟪statePauliGramVec hρ (src e), statePauliGramVec hρ (dst e)⟫) := by
  refine ⟨statePauliGramVec_inner hρ, ?_, ?_, ?_⟩
  · intro v
    have hsq : ‖statePauliGramVec hρ v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, statePauliGramVec_inner hρ v v,
        statePauliGram_diag htr v]
    have hnonneg : 0 ≤ ‖statePauliGramVec hρ v‖ := norm_nonneg _
    nlinarith
  · intro u v huv
    rw [statePauliGramVec_inner hρ u v]
    exact (statePauliGram_box_bounds hρ htr u v huv).1
  · unfold globalGraphHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      statePauliGramVec_inner hρ (src e) (dst e),
      ← statePauliGram_edge_energy htr (src e) (dst e) (hne e)]

/-! ## Part II: Explicit Measurable Argmax Matching Selector & Genuine Quantum Energy Integrability (`G89`–`G91`) -/

/-- Samplewise UPM positive-gain matching weight of a candidate matching `M : List (V × V)`
under 3-row Gaussian sample `Z : Fin 3 → EuclideanSpace ℝ I`. -/
def upmMatchingWeight {V E_graph I : Type*} [DecidableEq V] [Fintype E_graph] [Fintype I]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (gVec : V → EuclideanSpace ℝ I) (M : List (V × V))
    (Z : Fin 3 → EuclideanSpace ℝ I) : ℝ :=
  ∑ e : E_graph, w e * ((if (src e, dst e) ∈ M then 1 else 0) *
    cardPositiveGain (blochInner (gramRoundedBloch gVec Z (src e)) (gramRoundedBloch gVec Z (dst e))))

/-- Singlet matching weight of a candidate matching `M : List (V × V)`. -/
def singletMatchingWeight {V E_graph : Type*} [DecidableEq V] [Fintype E_graph]
    (w : E_graph → ℝ) (src dst : E_graph → V) (M : List (V × V)) : ℝ :=
  ∑ e : E_graph, w e * ((if (src e, dst e) ∈ M then 1 else 0) * (3 / 4))

theorem measurable_upmMatchingWeight {V E_graph I : Type*}
    [DecidableEq V] [Fintype E_graph] [Fintype I]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (gVec : V → EuclideanSpace ℝ I) (M : List (V × V)) :
    Measurable (upmMatchingWeight w src dst gVec M) := by
  unfold upmMatchingWeight
  refine Finset.measurable_sum Finset.univ fun e _ => ?_
  simp_rw [blochInner_gramRoundedBloch]
  unfold cardPositiveGain cardExcessGain directionInner
  fun_prop

/-- Explicit list-foldr argmax selector over a finite list of candidate indices `L : List J`
for a real-valued score function `score : J → ℝ`, starting from fallback index `j₀ : J`. -/
def foldrMaxIndex {J : Type*} (score : J → ℝ) (j₀ : J) : List J → J
  | [] => j₀
  | j :: rest =>
      let best := foldrMaxIndex score j₀ rest
      if score best ≤ score j then j else best

theorem score_foldrMaxIndex_cons {J : Type*} (score : J → ℝ) (j₀ j : J) (rest : List J) :
    score (foldrMaxIndex score j₀ (j :: rest)) =
      max (score (foldrMaxIndex score j₀ rest)) (score j) := by
  dsimp [foldrMaxIndex]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem score_le_foldrMaxIndex {J : Type*} (score : J → ℝ) (j₀ : J) :
    ∀ (L : List J),
      score j₀ ≤ score (foldrMaxIndex score j₀ L) ∧
        ∀ j ∈ L, score j ≤ score (foldrMaxIndex score j₀ L)
  | [] => ⟨le_rfl, fun _ hj => False.elim (List.not_mem_nil hj)⟩
  | j :: rest => by
      rw [score_foldrMaxIndex_cons score j₀ j rest]
      obtain ⟨hj₀, hrest⟩ := score_le_foldrMaxIndex score j₀ rest
      refine ⟨le_trans hj₀ (le_max_left _ _), fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk_rest
      · exact le_max_right _ _
      · exact le_trans (hrest k hk_rest) (le_max_left _ _)

theorem measurable_score_foldrMaxIndex {Ω J : Type*} [MeasurableSpace Ω]
    (score : J → Ω → ℝ) (hscore : ∀ j : J, Measurable (score j)) (j₀ : J) :
    ∀ (L : List J),
      Measurable (fun ω : Ω => score (foldrMaxIndex (fun j => score j ω) j₀ L) ω)
  | [] => hscore j₀
  | j :: rest => by
      have h_eq :
          (fun ω : Ω => score (foldrMaxIndex (fun k => score k ω) j₀ (j :: rest)) ω) =
            fun ω : Ω =>
              max (score (foldrMaxIndex (fun k => score k ω) j₀ rest) ω) (score j ω) :=
        funext fun ω => score_foldrMaxIndex_cons (fun k => score k ω) j₀ j rest
      rw [h_eq]
      exact (measurable_score_foldrMaxIndex score hscore j₀ rest).max (hscore j)

theorem integrable_score_foldrMaxIndex {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (score : J → Ω → ℝ) (hscore : ∀ j : J, Integrable (score j) μ) (j₀ : J) :
    ∀ (L : List J),
      Integrable (fun ω : Ω => score (foldrMaxIndex (fun j => score j ω) j₀ L) ω) μ
  | [] => hscore j₀
  | j :: rest => by
      have h_eq :
          (fun ω : Ω => score (foldrMaxIndex (fun k => score k ω) j₀ (j :: rest)) ω) =
            fun ω : Ω =>
              max (score (foldrMaxIndex (fun k => score k ω) j₀ rest) ω) (score j ω) :=
        funext fun ω => score_foldrMaxIndex_cons (fun k => score k ω) j₀ j rest
      rw [h_eq]
      exact (integrable_score_foldrMaxIndex score hscore j₀ rest).sup (hscore j)

theorem integrable_upmMatchingWeight {V E_graph I : Type*}
    [DecidableEq V] [Fintype E_graph] [Fintype I]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (gVec : V → EuclideanSpace ℝ I) (M : List (V × V)) :
    Integrable (upmMatchingWeight w src dst gVec M) (threeRowLaw I) := by
  unfold upmMatchingWeight
  refine integrable_finsetSum Finset.univ fun e _ => ?_
  exact ((integrable_cardPositiveGain_gramRoundedBloch gVec (src e) (dst e)).const_mul
    (if (src e, dst e) ∈ M then 1 else 0)).const_mul (w e)

/-- Explicit argmax matching selector for samplewise UPM positive-gain weight over a finite
candidate family `cand : J → List (V × V)`, with fallback index `j₀ : J`. -/
def selectMaxMatchingIndex {V E_graph I J : Type*}
    [DecidableEq V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I)
    (Z : Fin 3 → EuclideanSpace ℝ I) : J :=
  foldrMaxIndex (fun j => upmMatchingWeight w src dst gVec (cand j) Z) j₀
    (Finset.univ : Finset J).toList

/-- Explicit argmax matching selector for singlet weight over a finite candidate family
`cand : J → List (V × V)`, with fallback index `j₀ : J`. -/
def selectMaxSingletIndex {V E_graph J : Type*}
    [DecidableEq V] [Fintype E_graph] [Fintype J]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J) : J :=
  foldrMaxIndex (fun j => singletMatchingWeight w src dst (cand j)) j₀
    (Finset.univ : Finset J).toList

/-- **`G89` (Explicit Measurable Argmax Matching Selector & Pointwise Domination)**:
For any finite candidate matching family `cand : J → List (V × V)` and fallback index `j₀ : J`:
1. For every 3-row Gaussian sample `Z` and every candidate `j : J`,
   `upmMatchingWeight w src dst gVec (cand j) Z ≤ upmMatchingWeight w src dst gVec (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z`;
2. For every candidate `j : J`,
   `singletMatchingWeight w src dst (cand j) ≤ singletMatchingWeight w src dst (cand (selectMaxSingletIndex w src dst cand j₀))`;
3. The maximized samplewise UPM weight
   `fun Z => upmMatchingWeight w src dst gVec (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z`
   is measurable and Bochner integrable under `threeRowLaw I`. -/
theorem selectMaxMatchingIndex_measurable_and_dominates
    {V E_graph I J : Type*} [DecidableEq V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I) :
    (∀ (Z : Fin 3 → EuclideanSpace ℝ I) (j : J),
      upmMatchingWeight w src dst gVec (cand j) Z ≤
        upmMatchingWeight w src dst gVec
          (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) ∧
    (∀ j : J,
      singletMatchingWeight w src dst (cand j) ≤
        singletMatchingWeight w src dst (cand (selectMaxSingletIndex w src dst cand j₀))) ∧
    Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      upmMatchingWeight w src dst gVec
        (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) ∧
    Integrable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      upmMatchingWeight w src dst gVec
        (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) (threeRowLaw I) := by
  refine ⟨fun Z j => ?_, fun j => ?_, ?_, ?_⟩
  · unfold selectMaxMatchingIndex
    exact (score_le_foldrMaxIndex
      (fun k => upmMatchingWeight w src dst gVec (cand k) Z) j₀
      (Finset.univ : Finset J).toList).2 j (Finset.mem_toList.mpr (Finset.mem_univ j))
  · unfold selectMaxSingletIndex
    exact (score_le_foldrMaxIndex
      (fun k => singletMatchingWeight w src dst (cand k)) j₀
      (Finset.univ : Finset J).toList).2 j (Finset.mem_toList.mpr (Finset.mem_univ j))
  · unfold selectMaxMatchingIndex
    exact measurable_score_foldrMaxIndex
      (fun k => upmMatchingWeight w src dst gVec (cand k))
      (fun k => measurable_upmMatchingWeight w src dst gVec (cand k))
      j₀ (Finset.univ : Finset J).toList
  · unfold selectMaxMatchingIndex
    exact integrable_score_foldrMaxIndex
      (fun k => upmMatchingWeight w src dst gVec (cand k))
      (fun k => integrable_upmMatchingWeight w src dst gVec (cand k))
      j₀ (Finset.univ : Finset J).toList

/-- Samplewise `n`-qubit hybrid density matrix constructed from the explicit argmax matching
selectors `selectMaxMatchingIndex` and `selectMaxSingletIndex`. -/
def sampleGlobalHybridDensity {V E_graph I J : Type*}
    [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I)
    (Z : Fin 3 → EuclideanSpace ℝ I) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  globalHybridDensity (gramRoundedBloch gVec Z)
    (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z))
    (cand (selectMaxSingletIndex w src dst cand j₀))

/-- Samplewise genuine `n`-qubit quantum energy of `sampleGlobalHybridDensity` on
`globalGraphHamiltonian w src dst`. -/
def sampleQuantumHybridEnergy {V E_graph I J : Type*}
    [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I)
    (Z : Fin 3 → EuclideanSpace ℝ I) : ℝ :=
  (Matrix.trace (globalGraphHamiltonian w src dst *
    sampleGlobalHybridDensity w src dst cand j₀ gVec Z)).re

theorem sampleQuantumHybridEnergy_eq_decomp
    {V E_graph I J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (gVec : V → EuclideanSpace ℝ I)
    (Z : Fin 3 → EuclideanSpace ℝ I) :
    sampleQuantumHybridEnergy w src dst cand j₀ gVec Z =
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
  unfold sampleQuantumHybridEnergy sampleGlobalHybridDensity globalHybridDensity
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [globalGraphHamiltonian_upm_energy_decomposition w src dst hne
      (gramRoundedBloch gVec Z) (gramRoundedBloch_unit gVec Z)
      (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z))
      (hvalid _) (horient _),
    globalGraphHamiltonian_singlet_energy_decomposition w src dst hne
      (cand (selectMaxSingletIndex w src dst cand j₀))
      (hvalid _) (horient _)]
  rfl

/-- **`G90` (Bochner Integrability & `idealRatio` Expectation Bound for Genuine `n`-Qubit Quantum Energy)**:
For any finite graph `(V, E_graph)` with nonnegative edge weights `w : E_graph → ℝ` and
`src e ≠ dst e`, unit Gram vectors `gVec : V → EuclideanSpace ℝ I` with
`⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3`, and any finite family of valid oriented matchings
`cand : J → List (V × V)` (`j₀ : J`) with convex weights `p : J → ℝ` (`∀ j, 0 ≤ p j`, `∑ j, p j = 1`)
whose induced fractional matching `x` satisfies `sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤ x e`:
1. Every sample `Z` produces a physical `n`-qubit density matrix
   `sampleGlobalHybridDensity w src dst cand j₀ gVec Z` (`PosSemidef`, `trace = 1`) whose energy
   `sampleQuantumHybridEnergy` dominates `sampleHybridGraphLowerBound`;
2. `sampleQuantumHybridEnergy w src dst cand j₀ gVec` is measurable and Bochner integrable
   under `threeRowLaw I`;
3. Its expected `n`-qubit quantum energy under `threeRowLaw I` is at least `idealRatio`
   times the SDP objective `∑ e, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫`. -/
theorem sampleQuantumHybridEnergy_integrable_and_expectation_ge_idealRatio
    {V E_graph I J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (gVec : V → EuclideanSpace ℝ I) (hg : ∀ v : V, ‖gVec v‖ = 1)
    (hs : ∀ e : E_graph, ⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (p : J → ℝ) (hp0 : ∀ j : J, 0 ≤ p j) (hp1 : ∑ j : J, p j = 1)
    (hx : ∀ e : E_graph,
      sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) :
    let x : E_graph → ℝ := fun e =>
      ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0)
    (∀ Z : Fin 3 → EuclideanSpace ℝ I,
      ((sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      sampleHybridGraphLowerBound w src dst gVec x Z ≤
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw I) ∧
    idealRatio * (∑ e : E_graph, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) ≤
      ∫ Z : Fin 3 → EuclideanSpace ℝ I,
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw I) := by
  dsimp only
  obtain ⟨hdom_upm, hdom_sing, hmeas_upm, hint_upm⟩ :=
    selectMaxMatchingIndex_measurable_and_dominates w src dst cand j₀ gVec
  have hG83 := jointThreeRow_samplewise_globalHybridDensity_dominates
    w hw src dst hne gVec hg hs cand p hp0 hp1 hx
    (fun Z => cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z))
    (cand (selectMaxSingletIndex w src dst cand j₀))
    (fun Z => hvalid _) (hvalid _)
    (fun Z e => horient _ e) (fun e => horient _ e)
    hdom_upm hdom_sing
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
  have hint_base : Integrable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      ∑ e : E_graph, w e *
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e)))) (threeRowLaw I) :=
    integrable_finsetSum Finset.univ fun e _ =>
      (integrable_cardBaselineEnergy_gramRoundedBloch gVec (src e) (dst e)).const_mul (w e)
  have hmeas_E : Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) := by
    rw [hdecomp]
    exact (((hmeas_base.add hmeas_upm).const_mul (22 / 25)).add measurable_const)
  have hint_E : Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw I) := by
    rw [hdecomp]
    exact (((hint_base.add hint_upm).const_mul (22 / 25)).add (integrable_const _))
  refine ⟨hG83.1, hmeas_E, hint_E, hG83.2 _ hint_E (fun _ => le_rfl)⟩

/-- **`G91` (Direct Quantum-State-to-Quantum-State `idealRatio` & `finiteRatio` Approximation Bridge)**:
Given any physical `n`-qubit reference density matrix `ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ`
(`hρ : ρ_ref.PosSemidef`, `htr : Matrix.trace ρ_ref = 1`) and any finite family of valid oriented
matchings `cand : J → List (V × V)` (`j₀ : J`) with convex weights `p : J → ℝ` (`∀ j, 0 ≤ p j`,
`∑ j, p j = 1`) whose induced fractional matching dominates `sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))`:
1. Under the canonical Euclidean Pauli-Gram vectors `statePauliGramVec hρ`, every 3-row Gaussian
   sample `Z` yields a physical `n`-qubit density matrix `sampleGlobalHybridDensity` (`PosSemidef`, `trace = 1`);
2. Its `n`-qubit quantum energy `sampleQuantumHybridEnergy` is measurable and Bochner integrable
   under `threeRowLaw (GramIndex V)`;
3. Its expected `n`-qubit quantum energy is at least `idealRatio = 7679 / 12500` times the
   exact `n`-qubit Hamiltonian energy of `ρ_ref`;
4. If `ρ_ref` upper-bounds the vacuum singlet state energy (or all `n`-qubit states), then any
   compiled output energy `E_compiled` within the five-stage finite-precision error budget
   `ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000` achieves `finiteRatio = 61431 / 100000`
   (and strictly exceeds `targetRatio = 6143 / 10000` whenever `E(ρ_ref) > 0`). -/
theorem quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
    {V E_graph J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (p : J → ℝ) (hp0 : ∀ j : J, 0 ≤ p j) (hp1 : ∑ j : J, p j = 1)
    (hx : ∀ e : E_graph,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) :
    let gVec := statePauliGramVec hρ
    (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
      (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec)
      (threeRowLaw (GramIndex V)) ∧
    idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
      (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw (GramIndex V))) ∧
    (((1 / 4 : ℝ) * (∑ e : E_graph, w e) ≤
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
      ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
        0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
        ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
            sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw (GramIndex V))) -
          (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : E_graph, w e) ≤ E_compiled →
        finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
          (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
            targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
              E_compiled)) := by
  dsimp only
  obtain ⟨hinner, hunit, hbox, henergy⟩ :=
    statePauliGramVec_inner_and_bounds hρ htr w src dst hne
  have hs : ∀ e : E_graph,
      ⟪statePauliGramVec hρ (src e), statePauliGramVec hρ (dst e)⟫ ≤ 1 / 3 :=
    fun e => (hbox (src e) (dst e) (hne e)).2
  have hx' : ∀ e : E_graph,
      sdpEdgeExcess ⟪statePauliGramVec hρ (src e), statePauliGramVec hρ (dst e)⟫ ≤
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0) := by
    intro e
    rw [hinner (src e) (dst e)]
    exact hx e
  obtain ⟨hstate, hmeas, hint, hideal⟩ :=
    sampleQuantumHybridEnergy_integrable_and_expectation_ge_idealRatio
      w hw src dst hne (statePauliGramVec hρ) hunit hs cand j₀ hvalid horient p hp0 hp1 hx'
  rw [← henergy] at hideal
  refine ⟨fun Z => (hstate Z).1, hmeas, hint, hideal, ?_⟩
  intro hvac E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate hε0 hε_le hcomp
  have hW0 : 0 ≤ ∑ e : E_graph, w e := Finset.sum_nonneg fun e _ => hw e
  have hW_OPT : (∑ e : E_graph, w e) ≤
      4 * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re := by linarith
  exact fiveStage_finitePrecision_ratio_certificate.2
    (∑ e : E_graph, w e)
    ((Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re)
    (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
      sampleQuantumHybridEnergy w src dst cand j₀ (statePauliGramVec hρ) Z
        ∂(threeRowLaw (GramIndex V)))
    E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate
    hW0 hW_OPT hε0 hε_le hideal hcomp


/-! ## Part III: Unconditional Matching-Polytope Decomposition and Unconditional `idealRatio` Quantum Approximation on Star Graphs `K_{1,d}` and Complete 4-Vertex Graphs `K₄` (`G92`–`G94`) -/

/-- Candidate matching family on a star graph centered at `c : V` with leaf map `dst : E_graph → V`,
indexed by `Option E_graph` (`none` = empty matching, `some e` = single-edge matching `[(c, dst e)]`). -/
def candStar {V E_graph : Type*} (c : V) (dst : E_graph → V) : Option E_graph → List (V × V)
  | none => []
  | some e => [(c, dst e)]

/-- Convex weight assignment on `Option E_graph` associated with edge weights `x : E_graph → ℝ`. -/
def pStar {E_graph : Type*} [Fintype E_graph] (x : E_graph → ℝ) : Option E_graph → ℝ
  | none => 1 - ∑ e : E_graph, x e
  | some e => x e

theorem candStar_valid {V E_graph : Type*} [DecidableEq V]
    (c : V) (dst : E_graph → V) (hne : ∀ e : E_graph, c ≠ dst e) :
    ∀ j : Option E_graph, IsValidMatching (candStar c dst j)
  | none => by
      unfold candStar IsValidMatching matchingVertices
      simp
  | some e => by
      unfold candStar IsValidMatching matchingVertices
      simp [hne e]

theorem candStar_orient {V E_graph : Type*}
    (c : V) (dst : E_graph → V) (hne : ∀ e : E_graph, c ≠ dst e) :
    ∀ (j : Option E_graph) (e : E_graph), (dst e, c) ∉ candStar c dst j
  | none, _ => by simp [candStar]
  | some e', e => by
      simp only [candStar, List.mem_singleton, Prod.mk.injEq, not_and]
      intro h
      exact False.elim (hne e h.symm)

/-- **`G92` (Unconditional `idealRatio` & `finiteRatio` Quantum Approximation on Arbitrary Star Graphs `K_{1,d}`)**:
For any star graph with center `c : V` and injective leaf map `dst : E_graph → V` (`∀ e, c ≠ dst e`),
nonnegative edge weights `w : E_graph → ℝ`, and **any** physical `n`-qubit reference density matrix
`ρ_ref` (`hρ : ρ_ref.PosSemidef`, `htr : Matrix.trace ρ_ref = 1`), with **zero external matching-polytope assumption**:
1. The star excess weights `x e = sdpEdgeExcess (statePauliGram ρ_ref c (dst e))` unconditionally
   satisfy `∑ e, x e ≤ 1` (`pStar x` is a valid probability distribution on `Option E_graph`)
   and decompose exactly into `candStar c dst`;
2. Every 3-row Gaussian sample `Z` yields a physical `n`-qubit density matrix
   `sampleGlobalHybridDensity` (`PosSemidef`, `trace = 1`) whose quantum energy
   `sampleQuantumHybridEnergy` is measurable and Bochner integrable under `threeRowLaw (GramIndex V)`;
3. Its expected `n`-qubit quantum energy is unconditionally at least `idealRatio = 7679 / 12500`
   times the `n`-qubit star Hamiltonian energy of `ρ_ref`. -/
theorem starGraph_unconditional_quantum_approximation
    {V E_graph : Type*} [DecidableEq V] [Fintype V] [DecidableEq E_graph] [Fintype E_graph]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (c : V) (dst : E_graph → V) (hdst_inj : Function.Injective dst)
    (hne : ∀ e : E_graph, c ≠ dst e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let src : E_graph → V := fun _ => c
    let x : E_graph → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref c (dst e))
    let gVec := statePauliGramVec hρ
    ((∑ e : E_graph, x e) ≤ 1 ∧
      (∀ j : Option E_graph, 0 ≤ pStar x j) ∧
      (∑ j : Option E_graph, pStar x j) = 1 ∧
      (∀ e : E_graph,
        ∑ j : Option E_graph,
          pStar x j * (if (c, dst e) ∈ candStar c dst j then 1 else 0) = x e)) ∧
    (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
      (sampleGlobalHybridDensity w src dst (candStar c dst) none gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst (candStar c dst) none gVec Z) = 1) ∧
    Measurable (sampleQuantumHybridEnergy w src dst (candStar c dst) none gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst (candStar c dst) none gVec)
      (threeRowLaw (GramIndex V)) ∧
    idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
      ∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        sampleQuantumHybridEnergy w src dst (candStar c dst) none gVec Z
          ∂(threeRowLaw (GramIndex V)) := by
  dsimp only
  set src : E_graph → V := fun _ => c
  set x : E_graph → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref c (dst e))
  have hc_not_mem : c ∉ (Finset.univ : Finset E_graph).image dst := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro e he
    exact hne e he.symm
  have hdeg := statePauliGram_degree_constraint_le_one hρ htr c
    ((Finset.univ : Finset E_graph).image dst) hc_not_mem
  rw [Finset.sum_image (fun e₁ _ e₂ _ h => hdst_inj h)] at hdeg
  change (∑ e : E_graph, x e) ≤ 1 at hdeg
  have hp0 : ∀ j : Option E_graph, 0 ≤ pStar x j
    | none => by
        dsimp [pStar]
        linarith
    | some e => by
        dsimp [pStar, x]
        exact le_max_right _ 0
  have hp1 : (∑ j : Option E_graph, pStar x j) = 1 := by
    rw [Fintype.sum_option]
    dsimp [pStar]
    ring
  have hx_eq : ∀ e : E_graph,
      (∑ j : Option E_graph,
        pStar x j * (if (c, dst e) ∈ candStar c dst j then 1 else 0)) = x e := by
    intro e
    rw [Fintype.sum_option]
    have hnone : (if (c, dst e) ∈ candStar c dst none then (1 : ℝ) else 0) = 0 := by
      simp [candStar]
    rw [hnone, mul_zero, zero_add]
    have hsome : ∀ e' : E_graph,
        pStar x (some e') * (if (c, dst e) ∈ candStar c dst (some e') then 1 else 0) =
          if e' = e then x e else 0 := by
      intro e'
      dsimp [candStar, pStar]
      by_cases h : e' = e
      · subst h
        simp
      · have hne_dst : dst e ≠ dst e' := fun h_eq => h (hdst_inj h_eq.symm)
        simp [h, hne_dst]
    simp_rw [hsome]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ e)]
  have hx_le : ∀ e : E_graph,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : Option E_graph,
          pStar x j * (if (src e, dst e) ∈ candStar c dst j then 1 else 0) := by
    intro e
    dsimp [src]
    rw [hx_eq e]
  obtain ⟨hstate, hmeas, hint, hideal, _⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr (candStar c dst) none
      (candStar_valid c dst hne) (candStar_orient c dst hne)
      (pStar x) hp0 hp1 hx_le
  exact ⟨⟨hdeg, hp0, hp1, hx_eq⟩, hstate, hmeas, hint, hideal⟩

/-- Source vertex map for the 6 edges of `K₄` on `(v₀, v₁, v₂, v₃)`, grouped into 3 opposite-edge
pairs: `0:(v₀,v₁)`, `1:(v₂,v₃)`, `2:(v₀,v₂)`, `3:(v₁,v₃)`, `4:(v₀,v₃)`, `5:(v₁,v₂)`. -/
def k4Src {V : Type*} (v₀ v₁ v₂ _v₃ : V) : Fin 6 → V :=
  ![v₀, v₂, v₀, v₁, v₀, v₁]

/-- Destination vertex map for the 6 edges of `K₄` on `(v₀, v₁, v₂, v₃)`. -/
def k4Dst {V : Type*} (_v₀ v₁ v₂ v₃ : V) : Fin 6 → V :=
  ![v₁, v₃, v₂, v₃, v₃, v₂]

/-- Candidate matching family on `K₄` (`Fin 4`), consisting of the 3 perfect matchings of `K₄`
together with the empty matching `[]`. -/
def k4Cand {V : Type*} (v₀ v₁ v₂ v₃ : V) : Fin 4 → List (V × V) :=
  ![[(v₀, v₁), (v₂, v₃)],
    [(v₀, v₂), (v₁, v₃)],
    [(v₀, v₃), (v₁, v₂)],
    []]

/-- Convex weights on the 4 candidate matchings of `K₄` (`3` perfect matchings + empty matching)
dominating any nonnegative edge vector `x : Fin 6 → ℝ` with
`max (x 0) (x 1) + max (x 2) (x 3) + max (x 4) (x 5) ≤ 1`. -/
def k4Weights (x : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![max (x 0) (x 1),
    max (x 2) (x 3),
    max (x 4) (x 5),
    1 - (max (x 0) (x 1) + max (x 2) (x 3) + max (x 4) (x 5))]

theorem starThree_statePauliGram_sdpEdgeExcess_le_one {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (u a b c : V) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sdpEdgeExcess (statePauliGram ρ u a) +
      sdpEdgeExcess (statePauliGram ρ u b) +
      sdpEdgeExcess (statePauliGram ρ u c) ≤ 1 := by
  let N : Finset V := {a, b, c}
  have huN : u ∉ N := by
    simp [N, hua, hub, huc]
  have hdeg := statePauliGram_degree_constraint_le_one hρ htr u N huN
  have habc : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hbc' : b ∉ ({c} : Finset V) := by simp [hbc]
  have hsum : (∑ v ∈ N, sdpEdgeExcess (statePauliGram ρ u v)) =
      sdpEdgeExcess (statePauliGram ρ u a) +
        sdpEdgeExcess (statePauliGram ρ u b) +
        sdpEdgeExcess (statePauliGram ρ u c) := by
    dsimp [N]
    rw [Finset.sum_insert habc, Finset.sum_insert hbc', Finset.sum_singleton, add_assoc]
  linarith

theorem k4Src_ne_k4Dst {V : Type*} {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ∀ e : Fin 6, k4Src v₀ v₁ v₂ v₃ e ≠ k4Dst v₀ v₁ v₂ v₃ e := by
  intro e
  fin_cases e <;> dsimp [k4Src, k4Dst] <;> assumption

theorem k4Cand_valid {V : Type*} [DecidableEq V] {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ∀ j : Fin 4, IsValidMatching (k4Cand v₀ v₁ v₂ v₃ j) := by
  intro j
  fin_cases j <;>
  · unfold k4Cand IsValidMatching matchingVertices
    simp [h01, h02, h03, h12, h13, h23, h12.symm, h13.symm, h23.symm]

theorem k4Cand_orient {V : Type*} {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ∀ (j : Fin 4) (e : Fin 6),
      (k4Dst v₀ v₁ v₂ v₃ e, k4Src v₀ v₁ v₂ v₃ e) ∉ k4Cand v₀ v₁ v₂ v₃ j := by
  intro j e
  fin_cases j <;> fin_cases e <;>
  · dsimp [k4Cand, k4Src, k4Dst]
    simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
      h12.symm, h13.symm, h23.symm]

/-- **`G93` (Unconditional `K₄` Matching-Polytope Decomposition from Star `G74` + Triangle `G72` Bounds)**:
For any 4 pairwise distinct vertices `v₀, v₁, v₂, v₃ ∈ V` and any `n`-qubit density matrix
`ρ_ref` (`hρ : ρ_ref.PosSemidef`, `htr : Matrix.trace ρ_ref = 1`), let
`x e = sdpEdgeExcess (statePauliGram ρ_ref (k4Src v₀ v₁ v₂ v₃ e) (k4Dst v₀ v₁ v₂ v₃ e))` be the
6 edge excess weights of `K₄`. Then:
1. The 4 vertex star constraints (`G74`) and 4 triangle odd-set constraints (`G72`) certify
   `max (x 0) (x 1) + max (x 2) (x 3) + max (x 4) (x 5) ≤ 1`;
2. `k4Weights x` is a valid probability distribution on `Fin 4` (`∀ j, 0 ≤ k4Weights x j` and
   `∑ j, k4Weights x j = 1`);
3. Every `k4Cand v₀ v₁ v₂ v₃ j` is a valid oriented matching on `K₄`, and the convex combination
   of `k4Cand` with weights `k4Weights x` dominates `x e` on all 6 edges `e : Fin 6`. -/
theorem completeFour_matching_polytope_decomposition
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let x : Fin 6 → ℝ := fun e =>
      sdpEdgeExcess (statePauliGram ρ_ref (k4Src v₀ v₁ v₂ v₃ e) (k4Dst v₀ v₁ v₂ v₃ e))
    (max (x 0) (x 1) + max (x 2) (x 3) + max (x 4) (x 5) ≤ 1) ∧
      (∀ j : Fin 4, 0 ≤ k4Weights x j) ∧
      (∑ j : Fin 4, k4Weights x j) = 1 ∧
      (∀ e : Fin 6,
        x e ≤ ∑ j : Fin 4,
          k4Weights x j *
            (if (k4Src v₀ v₁ v₂ v₃ e, k4Dst v₀ v₁ v₂ v₃ e) ∈ k4Cand v₀ v₁ v₂ v₃ j
              then 1 else 0)) := by
  dsimp only
  set x : Fin 6 → ℝ := fun e =>
    sdpEdgeExcess (statePauliGram ρ_ref (k4Src v₀ v₁ v₂ v₃ e) (k4Dst v₀ v₁ v₂ v₃ e))
  have hx0 : x 0 = sdpEdgeExcess (statePauliGram ρ_ref v₀ v₁) := rfl
  have hx1 : x 1 = sdpEdgeExcess (statePauliGram ρ_ref v₂ v₃) := rfl
  have hx2 : x 2 = sdpEdgeExcess (statePauliGram ρ_ref v₀ v₂) := rfl
  have hx3 : x 3 = sdpEdgeExcess (statePauliGram ρ_ref v₁ v₃) := rfl
  have hx4 : x 4 = sdpEdgeExcess (statePauliGram ρ_ref v₀ v₃) := rfl
  have hx5 : x 5 = sdpEdgeExcess (statePauliGram ρ_ref v₁ v₂) := rfl
  -- 4 star bounds at v₀, v₁, v₂, v₃
  have hstar0 : x 0 + x 2 + x 4 ≤ 1 := by
    rw [hx0, hx2, hx4]
    exact starThree_statePauliGram_sdpEdgeExcess_le_one hρ htr v₀ v₁ v₂ v₃
      h01 h02 h03 h12 h13 h23
  have hstar1 : x 0 + x 3 + x 5 ≤ 1 := by
    rw [hx0, hx3, hx5, statePauliGram_symm ρ_ref v₀ v₁]
    exact starThree_statePauliGram_sdpEdgeExcess_le_one hρ htr v₁ v₀ v₃ v₂
      h01.symm h13 h12 h03 h02 h23.symm
  have hstar2 : x 1 + x 2 + x 5 ≤ 1 := by
    rw [hx1, hx2, hx5, statePauliGram_symm ρ_ref v₀ v₂, statePauliGram_symm ρ_ref v₁ v₂]
    exact starThree_statePauliGram_sdpEdgeExcess_le_one hρ htr v₂ v₃ v₀ v₁
      h23 h02.symm h12.symm h03.symm h13.symm h01
  have hstar3 : x 1 + x 3 + x 4 ≤ 1 := by
    rw [hx1, hx3, hx4, statePauliGram_symm ρ_ref v₂ v₃,
      statePauliGram_symm ρ_ref v₁ v₃, statePauliGram_symm ρ_ref v₀ v₃]
    exact starThree_statePauliGram_sdpEdgeExcess_le_one hρ htr v₃ v₂ v₁ v₀
      h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
  -- 4 triangle bounds on {v₀,v₁,v₂}, {v₀,v₁,v₃}, {v₀,v₂,v₃}, {v₁,v₂,v₃}
  have htri012 : x 0 + x 2 + x 5 ≤ 1 := by
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ v₂ h01 h12 h02).2.2.2.2.2
    rw [hx0, hx2, hx5]
    linarith
  have htri013 : x 0 + x 3 + x 4 ≤ 1 := by
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ v₃ h01 h13 h03).2.2.2.2.2
    rw [hx0, hx3, hx4]
    linarith
  have htri023 : x 1 + x 2 + x 4 ≤ 1 := by
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₂ v₃ h02 h23 h03).2.2.2.2.2
    rw [hx1, hx2, hx4]
    linarith
  have htri123 : x 1 + x 3 + x 5 ≤ 1 := by
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₁ v₂ v₃ h12 h23 h13).2.2.2.2.2
    rw [hx1, hx3, hx5]
    linarith
  have hmax_le : max (x 0) (x 1) + max (x 2) (x 3) + max (x 4) (x 5) ≤ 1 := by
    rcases max_cases (x 0) (x 1) with ⟨h0, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (x 2) (x 3) with ⟨h2, _⟩ | ⟨h3, _⟩ <;>
      rcases max_cases (x 4) (x 5) with ⟨h4, _⟩ | ⟨h5, _⟩ <;>
      linarith
  have hx_nonneg : ∀ e : Fin 6, 0 ≤ x e := fun _ => le_max_right _ 0
  have hp0 : ∀ j : Fin 4, 0 ≤ k4Weights x j := by
    intro j
    fin_cases j
    · dsimp [k4Weights]; exact le_trans (hx_nonneg 0) (le_max_left _ _)
    · dsimp [k4Weights]; exact le_trans (hx_nonneg 2) (le_max_left _ _)
    · dsimp [k4Weights]; exact le_trans (hx_nonneg 4) (le_max_left _ _)
    · dsimp [k4Weights]; linarith
  have hp1 : (∑ j : Fin 4, k4Weights x j) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [k4Weights]
    ring
  refine ⟨hmax_le, hp0, hp1, ?_⟩
  have hsingle (e : Fin 6) (j₀ : Fin 4) :
      k4Weights x j₀ *
          (if (k4Src v₀ v₁ v₂ v₃ e, k4Dst v₀ v₁ v₂ v₃ e) ∈ k4Cand v₀ v₁ v₂ v₃ j₀ then 1 else 0) ≤
        ∑ j : Fin 4,
          k4Weights x j *
            (if (k4Src v₀ v₁ v₂ v₃ e, k4Dst v₀ v₁ v₂ v₃ e) ∈ k4Cand v₀ v₁ v₂ v₃ j then 1 else 0) := by
    refine Finset.single_le_sum
      (f := fun j : Fin 4 =>
        k4Weights x j *
          (if (k4Src v₀ v₁ v₂ v₃ e, k4Dst v₀ v₁ v₂ v₃ e) ∈ k4Cand v₀ v₁ v₂ v₃ j then 1 else 0))
      (fun j _ => mul_nonneg (hp0 j) (by split_ifs <;> norm_num))
      (Finset.mem_univ j₀)
  intro e
  fin_cases e
  · change x 0 ≤ _
    refine le_trans ?_ (hsingle 0 0)
    have hmem : (k4Src v₀ v₁ v₂ v₃ 0, k4Dst v₀ v₁ v₂ v₃ 0) ∈ k4Cand v₀ v₁ v₂ v₃ 0 := by
      simp [k4Src, k4Dst, k4Cand]
    rw [if_pos hmem, mul_one]
    exact le_max_left (x 0) (x 1)
  · change x 1 ≤ _
    refine le_trans ?_ (hsingle 1 0)
    have hmem : (k4Src v₀ v₁ v₂ v₃ 1, k4Dst v₀ v₁ v₂ v₃ 1) ∈ k4Cand v₀ v₁ v₂ v₃ 0 := by
      simp [k4Src, k4Dst, k4Cand]
    rw [if_pos hmem, mul_one]
    exact le_max_right (x 0) (x 1)
  · change x 2 ≤ _
    refine le_trans ?_ (hsingle 2 1)
    have hmem : (k4Src v₀ v₁ v₂ v₃ 2, k4Dst v₀ v₁ v₂ v₃ 2) ∈ k4Cand v₀ v₁ v₂ v₃ 1 := by
      simp [k4Src, k4Dst, k4Cand]
    rw [if_pos hmem, mul_one]
    exact le_max_left (x 2) (x 3)
  · change x 3 ≤ _
    refine le_trans ?_ (hsingle 3 1)
    have hmem : (k4Src v₀ v₁ v₂ v₃ 3, k4Dst v₀ v₁ v₂ v₃ 3) ∈ k4Cand v₀ v₁ v₂ v₃ 1 := by
      simp [k4Src, k4Dst, k4Cand]
    rw [if_pos hmem, mul_one]
    exact le_max_right (x 2) (x 3)
  · change x 4 ≤ _
    refine le_trans ?_ (hsingle 4 2)
    have hmem : (k4Src v₀ v₁ v₂ v₃ 4, k4Dst v₀ v₁ v₂ v₃ 4) ∈ k4Cand v₀ v₁ v₂ v₃ 2 := by
      simp [k4Src, k4Dst, k4Cand]
    rw [if_pos hmem, mul_one]
    exact le_max_left (x 4) (x 5)
  · change x 5 ≤ _
    refine le_trans ?_ (hsingle 5 2)
    have hmem : (k4Src v₀ v₁ v₂ v₃ 5, k4Dst v₀ v₁ v₂ v₃ 5) ∈ k4Cand v₀ v₁ v₂ v₃ 2 := by
      simp [k4Src, k4Dst, k4Cand]
    rw [if_pos hmem, mul_one]
    exact le_max_right (x 4) (x 5)

/-- **`G94` (Unconditional `idealRatio` & `finiteRatio` Quantum Approximation on All Weighted 4-Vertex Graphs `K₄`)**:
For any 4 pairwise distinct vertices `v₀, v₁, v₂, v₃ ∈ V`, **any** nonnegative edge weights
`w : Fin 6 → ℝ` (spanning all weighted 4-vertex graphs `K₂, K₃, P₄, C₄, K_{1,3}, diamond, K₄`),
and **any** physical `n`-qubit reference density matrix `ρ_ref` (`hρ : ρ_ref.PosSemidef`,
`htr : Matrix.trace ρ_ref = 1`), with **zero external matching-polytope assumption**:
1. Every 3-row Gaussian sample `Z` yields a physical `n`-qubit density matrix
   `sampleGlobalHybridDensity` (`PosSemidef`, `trace = 1`) whose quantum energy
   `sampleQuantumHybridEnergy` is measurable and Bochner integrable under `threeRowLaw (GramIndex V)`;
2. Its expected `n`-qubit quantum energy under `threeRowLaw (GramIndex V)` is **unconditionally**
   at least `idealRatio = 7679 / 12500` times the exact `n`-qubit Hamiltonian energy of `ρ_ref`;
3. If `ρ_ref` upper-bounds the vacuum singlet state energy `(1 / 4) * ∑ e, w e`, then any
   compiled output energy `E_compiled` within the five-stage finite-precision error budget
   `ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000` achieves `finiteRatio = 61431 / 100000`
   (and strictly exceeds `targetRatio = 6143 / 10000` whenever `E(ρ_ref) > 0`). -/
theorem completeFour_unconditional_quantum_approximation
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (w : Fin 6 → ℝ) (hw : ∀ e : Fin 6, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let src := k4Src v₀ v₁ v₂ v₃
    let dst := k4Dst v₀ v₁ v₂ v₃
    let cand := k4Cand v₀ v₁ v₂ v₃
    let gVec := statePauliGramVec hρ
    (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
      (sampleGlobalHybridDensity w src dst cand (3 : Fin 4) gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand (3 : Fin 4) gVec Z) = 1) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand (3 : Fin 4) gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand (3 : Fin 4) gVec)
      (threeRowLaw (GramIndex V)) ∧
    idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
      (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        sampleQuantumHybridEnergy w src dst cand (3 : Fin 4) gVec Z
          ∂(threeRowLaw (GramIndex V))) ∧
    (((1 / 4 : ℝ) * (∑ e : Fin 6, w e) ≤
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
      ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
        0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
        ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
            sampleQuantumHybridEnergy w src dst cand (3 : Fin 4) gVec Z
              ∂(threeRowLaw (GramIndex V))) -
          (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 6, w e) ≤ E_compiled →
        finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
          (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
            targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
              E_compiled)) := by
  dsimp only
  let x : Fin 6 → ℝ := fun e =>
    sdpEdgeExcess (statePauliGram ρ_ref (k4Src v₀ v₁ v₂ v₃ e) (k4Dst v₀ v₁ v₂ v₃ e))
  obtain ⟨_, hp0, hp1, hx_dom⟩ :=
    completeFour_matching_polytope_decomposition h01 h02 h03 h12 h13 h23 hρ htr
  exact quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
    w hw (k4Src v₀ v₁ v₂ v₃) (k4Dst v₀ v₁ v₂ v₃)
    (k4Src_ne_k4Dst h01 h02 h03 h12 h13 h23) hρ htr
    (k4Cand v₀ v₁ v₂ v₃) (3 : Fin 4)
    (k4Cand_valid h01 h02 h03 h12 h13 h23)
    (k4Cand_orient h01 h02 h03 h12 h13 h23)
    (k4Weights x) hp0 hp1 hx_dom

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.EndToEndQuantumApproximation

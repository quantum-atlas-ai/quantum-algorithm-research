import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OddCycleAndBatchConcentration
set_option backward.isDefEq.respectTransparency false
/-!
# Unconditional 5-Cycle Spectral Cap, Triangle Zero-Excess Property, General Odd-Cycle Subpath Bounds, and Multi-Sample Best-of-Batch Approximation (`G111`–`G118`)

This module advances the constructive Quantum Max-Cut research program (Round 10)
by discharging the remaining spectral and odd-set hypotheses on 5-cycles `C_5` and extending the
structural, precision-repair, and multi-sample guarantees:

1. **Coupled 2-Leaf Star / Triangle Operator Identities, Unconditional 5-Cycle Spectral Cap
   `E_cycle ≤ 113 / 33 < 7 / 2`, and Unconditional `C_5` Quantum Approximation (`G111`–`G113`, `R03.4`)**:
   - For any three distinct vertices `u, a, b ∈ V`, we prove the exact 2-leaf star operator
     identity `(P_{ua} + P_{ub})^2 + (1 / 2) • P_{ab} = (3 / 2) • (P_{ua} + P_{ub})` and its
     quadratic density energy inequality `(E_{ua} + E_{ub})^2 + (1 / 2) * E_{ab} ≤ (3 / 2) * (E_{ua} + E_{ub})`,
     and sum these with the 5 cycle-chord and 5 chord-cycle triangles on `v₀, v₁, v₂, v₃, v₄`
     (`twoLeafStar_and_fiveCycle_coupled_operator_identities`, `G111`).
   - Combining `(4 / 5) * E_chord^2 + (1 / 2) * E_cycle ≤ 3 * E_chord`,
     `2 * E_cycle + E_chord ≤ 15 / 2`, and `(E_chord - 1)^2 ≥ 0` yields the **unconditional**
     rational spectral cap `E_cycle ≤ 113 / 33 < 45 / 13 < 7 / 2` (and symmetrically
     `E_chord ≤ 113 / 33 < 7 / 2`). Together with the subpath bound `∑ i, x i ≤ 2 + x k` (`G107`),
     this proves the 5-cycle and 5-chord odd-set inequalities `∑ i : Fin 5, x i ≤ 2` and
     `∑ i : Fin 5, y i ≤ 2` **unconditionally** for every physical `n`-qubit density matrix `ρ`
     (`fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds`, `G112`).
   - Consequently, the 11-matching family `c5Cand` (`G108`–`G110`) achieves the
     `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
     quantum-state-to-quantum-state approximation guarantee on **all weighted 5-cycles `C_5`**
     with **zero extra spectral or SDP hypotheses**
     (`fiveCycle_unconditional_quantum_approximation`, `G113`).

2. **Triangle Zero-Excess Theorem, House-Graph Unconditional Odd-Set Bound, and General
   `(2m + 1)`-Cycle Subpath Excess Decomposition (`G114`–`G115`, `R03.3`–`R03.4`)**:
   - For any three distinct vertices `u, v, w ∈ V` and any physical `n`-qubit density matrix `ρ`,
     we prove that at least one edge of the triangle `{u, v, w}` has **zero** SDP excess:
     `sdpEdgeExcess s_{uv} = 0 ∨ sdpEdgeExcess s_{vw} = 0 ∨ sdpEdgeExcess s_{uw} = 0`, showing
     that the positive-excess support subgraph `F⁺(ρ) = {e ∈ E(G) : x_e > 0}` is always
     **triangle-free**. Applying this to the 6-edge house graph (`C_5` plus roof chord `(v₄, v₁)`)
     alongside the 3-leaf star degree bounds at `v₁` and `v₄` (`G74`) and the 5-cycle bound (`G112`)
     proves the unconditional 6-edge house-graph odd-set inequality
     `(∑ i : Fin 5, x i) + x_chord ≤ 2` (`triangle_exists_zero_sdpEdgeExcess_and_houseGraph_oddSet`,
     `G114`).
   - For any `m : ℕ` and any `(2m + 1)`-periodic edge sequence `x : ℕ → ℝ` satisfying adjacent
     degree constraints `∀ i, x i + x (i + 1) ≤ 1`, we prove that every `2m`-edge subpath has sum
     `≤ m` and that `∑ i ∈ Finset.range (2m + 1), x i ≤ m + x k` for every `k`, so any odd cycle
     `C_{2m+1}` with at least one zero-excess edge satisfies the odd-cycle inequality `≤ m`
     (`oddCycle_subpath_excess_and_zeroEdge_oddSet_bound`, `G115`).

3. **End-to-End Interior-Center Rational SDP Repair Bridge and Multi-Sample Best-of-Batch
   Concentration & Approximation (`G116`–`G118`, `R03.8`, `R05`)**:
   - We integrate the interior-center rational SDP repair `sdpRepairPoint` (`G67`) directly with
     the five-stage finite-precision error budget (`G86`) and quantum-state rounding (`G91`)
     (`sdpRepair_endToEnd_quantum_approximation_bridge`, `G116`).
   - Under the `N`-sample joint product measure `batchThreeRowLaw K I`, we prove deterministic
     `[0, W]` bounds, `MemLp 2` integrability, second-moment bound `≤ W^2`, and reverse-Markov
     high-probability tail lower bounds for `bestOfBatchQuantumEnergy`
     (`batchThreeRowLaw_bestOfBatch_tail_and_secondMoment_bounds`, `G117`), culminating in the
     end-to-end multi-sample best-of-`N` quantum-state-to-quantum-state `idealRatio` and
     `finiteRatio` approximation theorem (`batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge`,
     `G118`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveCycleUnconditionalAndSubcubic

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.EndToEndQuantumApproximation
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.CliqueCasimirAndBipartiteDecomposition
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.OddCycleAndBatchConcentration

noncomputable section

/-! ## Part I: Coupled 2-Leaf Star / Triangle Operator Identities, Unconditional 5-Cycle Spectral Cap, and Unconditional `C_5` Quantum Approximation (`G111`–`G113`) -/

/-- Exact operator identity for any 2-leaf star `P_{ua} + P_{ub}` centered at `u ∈ V` with
distinct leaves `a, b ∈ V`:
`(P_{ua} + P_{ub})^2 + (1 / 2) • P_{ab} = (3 / 2) • (P_{ua} + P_{ub})`. -/
theorem twoLeafStar_sq_add_half_leafEdge {V : Type*} [DecidableEq V] [Fintype V]
    (u a b : V) (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) :
    (embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm) *
        (embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm) +
      (1 / 2 : ℂ) • embedTwoQubit a b qmcEdgeTerm =
      (3 / 2 : ℂ) • (embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm) := by
  have hidem_ua := embedTwoQubit_qmcEdgeTerm_idem u a hua
  have hidem_ub := embedTwoQubit_qmcEdgeTerm_idem u b hub
  have hanticomm := embedTwoQubit_qmcEdgeTerm_anticomm u a b hua hab hub
  ext x y
  have h1 := congr_fun (congr_fun hidem_ua x) y
  have h2 := congr_fun (congr_fun hidem_ub x) y
  have h3 := congr_fun (congr_fun hanticomm x) y
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  linear_combination h1 + h2 + h3

/-- Quadratic density-matrix energy inequality for any 2-leaf star `(u, a), (u, b)` and
opposite leaf-leaf edge `(a, b)`:
`(E_{ua} + E_{ub})^2 + (1 / 2) * E_{ab} ≤ (3 / 2) * (E_{ua} + E_{ub})`. -/
theorem twoLeafStar_energy_sq_add_half_leaf_le {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (u a b : V) (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) :
    ((Matrix.trace (embedTwoQubit u a qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit u b qmcEdgeTerm * ρ)).re) ^ 2 +
      (1 / 2 : ℝ) * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re ≤
      (3 / 2 : ℝ) *
        ((Matrix.trace (embedTwoQubit u a qmcEdgeTerm * ρ)).re +
          (Matrix.trace (embedTwoQubit u b qmcEdgeTerm * ρ)).re) := by
  let S := embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm
  have hS_herm : S.IsHermitian :=
    (embedTwoQubit_qmcEdgeTerm_isHermitian u a hua).add
      (embedTwoQubit_qmcEdgeTerm_isHermitian u b hub)
  have hcs := trace_hermitian_mul_posSemidef_re_sq_le hS_herm hρ htr
  have htr_S :
      (Matrix.trace (S * ρ)).re =
        (Matrix.trace (embedTwoQubit u a qmcEdgeTerm * ρ)).re +
          (Matrix.trace (embedTwoQubit u b qmcEdgeTerm * ρ)).re := by
    dsimp [S]
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hop := twoLeafStar_sq_add_half_leafEdge u a b hua hub hab
  have htr_op :
      (Matrix.trace ((S * S) * ρ)).re +
        (1 / 2 : ℝ) * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re =
      (3 / 2 : ℝ) * (Matrix.trace (S * ρ)).re := by
    have hmul := congr_arg (fun M => (Matrix.trace (M * ρ)).re) hop
    dsimp [S] at hmul ⊢
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul] at hmul
    have hre1 :
        (((1 / 2 : ℂ) * Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re) =
          (1 / 2 : ℝ) * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re := by
      simp [Complex.mul_re]
    have hre2 :
        (((3 / 2 : ℂ) *
            Matrix.trace ((embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm) * ρ)).re) =
          (3 / 2 : ℝ) *
            (Matrix.trace ((embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm) * ρ)).re := by
      simp [Complex.mul_re]
    linarith
  rw [← htr_S]
  linarith

/-- Center vertex of the `i`-th 2-leaf star on the 5-cycle `C_5`: `c5Dst v₀ v₁ v₂ v₃ v₄ i`. -/
def c5CycleStar {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ : V) (i : Fin 5) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedTwoQubit (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i) qmcEdgeTerm +
    embedTwoQubit (c5Src v₀ v₁ v₂ v₃ v₄ (i + 1)) (c5Dst v₀ v₁ v₂ v₃ v₄ (i + 1)) qmcEdgeTerm

/-- The `i`-th 2-leaf chord star on the complementary pentagram. -/
def c5ChordStar {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ : V) (i : Fin 5) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedTwoQubit (c5ChordSrc v₀ v₁ v₂ v₃ v₄ i) (c5ChordDst v₀ v₁ v₂ v₃ v₄ i) qmcEdgeTerm +
    embedTwoQubit (c5ChordSrc v₀ v₁ v₂ v₃ v₄ (i + 2)) (c5ChordDst v₀ v₁ v₂ v₃ v₄ (i + 2)) qmcEdgeTerm

/-- **`G111` (Coupled 2-Leaf Star and Triangle Operator Identities on the 5-Cycle and Pentagram)**:
For any 5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ ∈ V`:
1. Every 2-leaf star `P_{ua} + P_{ub}` satisfies
   `(P_{ua} + P_{ub})^2 + (1 / 2) • P_{ab} = (3 / 2) • (P_{ua} + P_{ub})`;
2. Summing the 5 cycle-chord triangles `(c5Src i, c5Dst i, c5Dst (i + 1))` gives
   `2 • fiveCycleHamiltonian + fiveChordHamiltonian`;
3. Summing thesquares of the 5 cycle 2-stars `c5CycleStar i` plus `(1 / 2) • fiveChordHamiltonian`
   gives `(3 : ℂ) • fiveCycleHamiltonian`;
4. Summing the squares of the 5 chord 2-stars `c5ChordStar i` plus `(1 / 2) • fiveCycleHamiltonian`
   gives `(3 : ℂ) • fiveChordHamiltonian`. -/
theorem twoLeafStar_and_fiveCycle_coupled_operator_identities
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    (∀ u a b : V, u ≠ a → u ≠ b → a ≠ b →
      (embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm) *
          (embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm) +
        (1 / 2 : ℂ) • embedTwoQubit a b qmcEdgeTerm =
        (3 / 2 : ℂ) • (embedTwoQubit u a qmcEdgeTerm + embedTwoQubit u b qmcEdgeTerm)) ∧
    (∑ i : Fin 5,
        embeddedTriangleHamiltonian
          (c5Src v₀ v₁ v₂ v₃ v₄ i)
          (c5Dst v₀ v₁ v₂ v₃ v₄ i)
          (c5Dst v₀ v₁ v₂ v₃ v₄ (i + 1))) =
      (2 : ℂ) • fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ +
        fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ ∧
    (∑ i : Fin 5,
        c5CycleStar v₀ v₁ v₂ v₃ v₄ i * c5CycleStar v₀ v₁ v₂ v₃ v₄ i) +
      (1 / 2 : ℂ) • fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ =
      (3 : ℂ) • fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ ∧
    (∑ i : Fin 5,
        c5ChordStar v₀ v₁ v₂ v₃ v₄ i * c5ChordStar v₀ v₁ v₂ v₃ v₄ i) +
      (1 / 2 : ℂ) • fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ =
      (3 : ℂ) • fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  have htri :
      (∑ i : Fin 5,
          embeddedTriangleHamiltonian
            (c5Src v₀ v₁ v₂ v₃ v₄ i)
            (c5Dst v₀ v₁ v₂ v₃ v₄ i)
            (c5Dst v₀ v₁ v₂ v₃ v₄ (i + 1))) =
        (2 : ℂ) • fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ +
          fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ := by
    unfold fiveCycleHamiltonian fiveChordHamiltonian embeddedTriangleHamiltonian
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp [c5Src, c5Dst, c5ChordSrc, c5ChordDst]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcycle_stars :
      (∑ i : Fin 5,
          c5CycleStar v₀ v₁ v₂ v₃ v₄ i * c5CycleStar v₀ v₁ v₂ v₃ v₄ i) +
        (1 / 2 : ℂ) • fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ =
        (3 : ℂ) • fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ := by
    have hs0 := twoLeafStar_sq_add_half_leafEdge v₁ v₀ v₂ h10 h12 h02
    have hs1 := twoLeafStar_sq_add_half_leafEdge v₂ v₁ v₃ h21 h23 h13
    have hs2 := twoLeafStar_sq_add_half_leafEdge v₃ v₂ v₄ h32 h34 h24
    have hs3 := twoLeafStar_sq_add_half_leafEdge v₄ v₃ v₀ h43 h40 h30
    have hs4 := twoLeafStar_sq_add_half_leafEdge v₀ v₄ v₁ h04 h01 h41
    rw [embedTwoQubit_qmcEdgeTerm_symm v₀ v₁ h01] at hs0
    rw [embedTwoQubit_qmcEdgeTerm_symm v₁ v₂ h12] at hs1
    rw [embedTwoQubit_qmcEdgeTerm_symm v₂ v₃ h23] at hs2
    rw [embedTwoQubit_qmcEdgeTerm_symm v₃ v₄ h34] at hs3
    rw [embedTwoQubit_qmcEdgeTerm_symm v₄ v₀ h40] at hs4
    unfold c5CycleStar fiveCycleHamiltonian fiveChordHamiltonian
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp [c5Src, c5Dst, c5ChordSrc, c5ChordDst]
    ext x y
    have h0 := congr_fun (congr_fun hs0 x) y
    have h1 := congr_fun (congr_fun hs1 x) y
    have h2 := congr_fun (congr_fun hs2 x) y
    have h3 := congr_fun (congr_fun hs3 x) y
    have h4 := congr_fun (congr_fun hs4 x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4 ⊢
    linear_combination h0 + h1 + h2 + h3 + h4
  have hchord_stars :
      (∑ i : Fin 5,
          c5ChordStar v₀ v₁ v₂ v₃ v₄ i * c5ChordStar v₀ v₁ v₂ v₃ v₄ i) +
        (1 / 2 : ℂ) • fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ =
        (3 : ℂ) • fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ := by
    have hc0 := twoLeafStar_sq_add_half_leafEdge v₁ v₄ v₃ h14 h13 h43
    have hc1 := twoLeafStar_sq_add_half_leafEdge v₂ v₀ v₄ h20 h24 h04
    have hc2 := twoLeafStar_sq_add_half_leafEdge v₃ v₁ v₀ h31 h30 h10
    have hc3 := twoLeafStar_sq_add_half_leafEdge v₄ v₂ v₁ h42 h41 h21
    have hc4 := twoLeafStar_sq_add_half_leafEdge v₀ v₃ v₂ h03 h02 h32
    rw [embedTwoQubit_qmcEdgeTerm_symm v₄ v₁ h41,
      embedTwoQubit_qmcEdgeTerm_symm v₃ v₄ h34] at hc0
    rw [embedTwoQubit_qmcEdgeTerm_symm v₀ v₂ h02,
      embedTwoQubit_qmcEdgeTerm_symm v₄ v₀ h40] at hc1
    rw [embedTwoQubit_qmcEdgeTerm_symm v₁ v₃ h13,
      embedTwoQubit_qmcEdgeTerm_symm v₀ v₁ h01] at hc2
    rw [embedTwoQubit_qmcEdgeTerm_symm v₂ v₄ h24,
      embedTwoQubit_qmcEdgeTerm_symm v₁ v₂ h12] at hc3
    rw [embedTwoQubit_qmcEdgeTerm_symm v₃ v₀ h30,
      embedTwoQubit_qmcEdgeTerm_symm v₂ v₃ h23] at hc4
    unfold c5ChordStar fiveCycleHamiltonian fiveChordHamiltonian
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp [c5Src, c5Dst, c5ChordSrc, c5ChordDst]
    ext x y
    have h0 := congr_fun (congr_fun hc0 x) y
    have h1 := congr_fun (congr_fun hc1 x) y
    have h2 := congr_fun (congr_fun hc2 x) y
    have h3 := congr_fun (congr_fun hc3 x) y
    have h4 := congr_fun (congr_fun hc4 x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4 ⊢
    linear_combination h0 + h1 + h2 + h3 + h4
  exact ⟨twoLeafStar_sq_add_half_leafEdge, htri, hcycle_stars, hchord_stars⟩

private theorem max_zero_eq_self_of_ne_zero {a : ℝ} (h : max a 0 ≠ 0) : max a 0 = a := by
  rcases max_cases a 0 with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact hm
  · exact (h hm).elim

private theorem fiveCycle_real_oddSet_of_adj_and_sum
    (e0 e1 e2 e3 e4 x0 x1 x2 x3 x4 : ℝ)
    (hx0_def : x0 = max (2 * e0 - 1) 0)
    (hx1_def : x1 = max (2 * e1 - 1) 0)
    (hx2_def : x2 = max (2 * e2 - 1) 0)
    (hx3_def : x3 = max (2 * e3 - 1) 0)
    (hx4_def : x4 = max (2 * e4 - 1) 0)
    (hd0 : x0 + x1 ≤ 1) (hd1 : x1 + x2 ≤ 1) (hd2 : x2 + x3 ≤ 1)
    (hd3 : x3 + x4 ≤ 1) (hd4 : x4 + x0 ≤ 1)
    (hsum : e0 + e1 + e2 + e3 + e4 ≤ 113 / 33) :
    x0 + x1 + x2 + x3 + x4 ≤ 2 := by
  by_cases h0 : x0 = 0
  · linarith
  · by_cases h1 : x1 = 0
    · linarith
    · by_cases h2 : x2 = 0
      · linarith
      · by_cases h3 : x3 = 0
        · linarith
        · by_cases h4 : x4 = 0
          · linarith
          · rw [hx0_def] at h0; have he0 := max_zero_eq_self_of_ne_zero h0
            rw [hx1_def] at h1; have he1 := max_zero_eq_self_of_ne_zero h1
            rw [hx2_def] at h2; have he2 := max_zero_eq_self_of_ne_zero h2
            rw [hx3_def] at h3; have he3 := max_zero_eq_self_of_ne_zero h3
            rw [hx4_def] at h4; have he4 := max_zero_eq_self_of_ne_zero h4
            linarith

private theorem fiveCycle_real_coupled_spectral_bounds
    (e0 e1 e2 e3 e4 c0 c1 c2 c3 c4 : ℝ)
    (ht0 : e4 + e0 + c0 ≤ 3 / 2)
    (ht1 : e0 + e1 + c1 ≤ 3 / 2)
    (ht2 : e1 + e2 + c2 ≤ 3 / 2)
    (ht3 : e2 + e3 + c3 ≤ 3 / 2)
    (ht4 : e3 + e4 + c4 ≤ 3 / 2)
    (htc0 : c0 + c2 + e3 ≤ 3 / 2)
    (htc1 : c1 + c3 + e4 ≤ 3 / 2)
    (htc2 : c2 + c4 + e0 ≤ 3 / 2)
    (htc3 : c3 + c0 + e1 ≤ 3 / 2)
    (htc4 : c4 + c1 + e2 ≤ 3 / 2)
    (hs0 : (e0 + e1) ^ 2 + (1 / 2 : ℝ) * c1 ≤ (3 / 2 : ℝ) * (e0 + e1))
    (hs1 : (e1 + e2) ^ 2 + (1 / 2 : ℝ) * c2 ≤ (3 / 2 : ℝ) * (e1 + e2))
    (hs2 : (e2 + e3) ^ 2 + (1 / 2 : ℝ) * c3 ≤ (3 / 2 : ℝ) * (e2 + e3))
    (hs3 : (e3 + e4) ^ 2 + (1 / 2 : ℝ) * c4 ≤ (3 / 2 : ℝ) * (e3 + e4))
    (hs4 : (e4 + e0) ^ 2 + (1 / 2 : ℝ) * c0 ≤ (3 / 2 : ℝ) * (e4 + e0))
    (hc0 : (c0 + c2) ^ 2 + (1 / 2 : ℝ) * e3 ≤ (3 / 2 : ℝ) * (c0 + c2))
    (hc1 : (c1 + c3) ^ 2 + (1 / 2 : ℝ) * e4 ≤ (3 / 2 : ℝ) * (c1 + c3))
    (hc2 : (c2 + c4) ^ 2 + (1 / 2 : ℝ) * e0 ≤ (3 / 2 : ℝ) * (c2 + c4))
    (hc3 : (c3 + c0) ^ 2 + (1 / 2 : ℝ) * e1 ≤ (3 / 2 : ℝ) * (c3 + c0))
    (hc4 : (c4 + c1) ^ 2 + (1 / 2 : ℝ) * e2 ≤ (3 / 2 : ℝ) * (c4 + c1)) :
    let E_cycle := e0 + e1 + e2 + e3 + e4
    let E_chord := c0 + c1 + c2 + c3 + c4
    (2 * E_cycle + E_chord ≤ 15 / 2 ∧ 2 * E_chord + E_cycle ≤ 15 / 2) ∧
      ((4 / 5 : ℝ) * E_cycle ^ 2 + (1 / 2 : ℝ) * E_chord ≤ 3 * E_cycle ∧
        (4 / 5 : ℝ) * E_chord ^ 2 + (1 / 2 : ℝ) * E_cycle ≤ 3 * E_chord) ∧
      (E_cycle ≤ 113 / 33 ∧ E_cycle < 7 / 2 ∧ E_chord ≤ 113 / 33 ∧ E_chord < 7 / 2) := by
  intro E_cycle E_chord
  have h2cycle_chord : 2 * E_cycle + E_chord ≤ 15 / 2 := by
    dsimp [E_cycle, E_chord]; linarith
  have h2chord_cycle : 2 * E_chord + E_cycle ≤ 15 / 2 := by
    dsimp [E_cycle, E_chord]; linarith
  have hcs_cycle :
      (4 / 5 : ℝ) * E_cycle ^ 2 ≤
        (e0 + e1) ^ 2 + (e1 + e2) ^ 2 + (e2 + e3) ^ 2 + (e3 + e4) ^ 2 + (e4 + e0) ^ 2 := by
    dsimp [E_cycle]
    have hident :
        ((e0 + e1) ^ 2 + (e1 + e2) ^ 2 + (e2 + e3) ^ 2 + (e3 + e4) ^ 2 + (e4 + e0) ^ 2) -
          (4 / 5 : ℝ) * (e0 + e1 + e2 + e3 + e4) ^ 2 =
        (1 / 5 : ℝ) *
          (((e0 + e1) - (e1 + e2)) ^ 2 + ((e0 + e1) - (e2 + e3)) ^ 2 +
            ((e0 + e1) - (e3 + e4)) ^ 2 + ((e0 + e1) - (e4 + e0)) ^ 2 +
            ((e1 + e2) - (e2 + e3)) ^ 2 + ((e1 + e2) - (e3 + e4)) ^ 2 +
            ((e1 + e2) - (e4 + e0)) ^ 2 + ((e2 + e3) - (e3 + e4)) ^ 2 +
            ((e2 + e3) - (e4 + e0)) ^ 2 + ((e3 + e4) - (e4 + e0)) ^ 2) := by ring
    have hpos :
        0 ≤ (1 / 5 : ℝ) *
          (((e0 + e1) - (e1 + e2)) ^ 2 + ((e0 + e1) - (e2 + e3)) ^ 2 +
            ((e0 + e1) - (e3 + e4)) ^ 2 + ((e0 + e1) - (e4 + e0)) ^ 2 +
            ((e1 + e2) - (e2 + e3)) ^ 2 + ((e1 + e2) - (e3 + e4)) ^ 2 +
            ((e1 + e2) - (e4 + e0)) ^ 2 + ((e2 + e3) - (e3 + e4)) ^ 2 +
            ((e2 + e3) - (e4 + e0)) ^ 2 + ((e3 + e4) - (e4 + e0)) ^ 2) := by positivity
    linarith
  have hquad_cycle : (4 / 5 : ℝ) * E_cycle ^ 2 + (1 / 2 : ℝ) * E_chord ≤ 3 * E_cycle := by
    have hsum_stars :
        (e0 + e1) ^ 2 + (e1 + e2) ^ 2 + (e2 + e3) ^ 2 + (e3 + e4) ^ 2 + (e4 + e0) ^ 2 +
          (1 / 2 : ℝ) * E_chord ≤ 3 * E_cycle := by
      dsimp [E_cycle, E_chord]; linarith
    linarith
  have hcs_chord :
      (4 / 5 : ℝ) * E_chord ^ 2 ≤
        (c0 + c2) ^ 2 + (c1 + c3) ^ 2 + (c2 + c4) ^ 2 + (c3 + c0) ^ 2 + (c4 + c1) ^ 2 := by
    dsimp [E_chord]
    have hident :
        ((c0 + c2) ^ 2 + (c1 + c3) ^ 2 + (c2 + c4) ^ 2 + (c3 + c0) ^ 2 + (c4 + c1) ^ 2) -
          (4 / 5 : ℝ) * (c0 + c1 + c2 + c3 + c4) ^ 2 =
        (1 / 5 : ℝ) *
          (((c0 + c2) - (c1 + c3)) ^ 2 + ((c0 + c2) - (c2 + c4)) ^ 2 +
            ((c0 + c2) - (c3 + c0)) ^ 2 + ((c0 + c2) - (c4 + c1)) ^ 2 +
            ((c1 + c3) - (c2 + c4)) ^ 2 + ((c1 + c3) - (c3 + c0)) ^ 2 +
            ((c1 + c3) - (c4 + c1)) ^ 2 + ((c2 + c4) - (c3 + c0)) ^ 2 +
            ((c2 + c4) - (c4 + c1)) ^ 2 + ((c3 + c0) - (c4 + c1)) ^ 2) := by ring
    have hpos :
        0 ≤ (1 / 5 : ℝ) *
          (((c0 + c2) - (c1 + c3)) ^ 2 + ((c0 + c2) - (c2 + c4)) ^ 2 +
            ((c0 + c2) - (c3 + c0)) ^ 2 + ((c0 + c2) - (c4 + c1)) ^ 2 +
            ((c1 + c3) - (c2 + c4)) ^ 2 + ((c1 + c3) - (c3 + c0)) ^ 2 +
            ((c1 + c3) - (c4 + c1)) ^ 2 + ((c2 + c4) - (c3 + c0)) ^ 2 +
            ((c2 + c4) - (c4 + c1)) ^ 2 + ((c3 + c0) - (c4 + c1)) ^ 2) := by positivity
    linarith
  have hquad_chord : (4 / 5 : ℝ) * E_chord ^ 2 + (1 / 2 : ℝ) * E_cycle ≤ 3 * E_chord := by
    have hsum_stars :
        (c0 + c2) ^ 2 + (c1 + c3) ^ 2 + (c2 + c4) ^ 2 + (c3 + c0) ^ 2 + (c4 + c1) ^ 2 +
          (1 / 2 : ℝ) * E_cycle ≤ 3 * E_chord := by
      dsimp [E_cycle, E_chord]; linarith
    linarith
  have hsq_chord : 2 * E_chord - 1 ≤ E_chord ^ 2 := by
    have h0 : 0 ≤ (E_chord - 1) ^ 2 := sq_nonneg (E_chord - 1)
    linarith [show (E_chord - 1) ^ 2 = E_chord ^ 2 - 2 * E_chord + 1 by ring]
  have hsq_cycle : 2 * E_cycle - 1 ≤ E_cycle ^ 2 := by
    have h0 : 0 ≤ (E_cycle - 1) ^ 2 := sq_nonneg (E_cycle - 1)
    linarith [show (E_cycle - 1) ^ 2 = E_cycle ^ 2 - 2 * E_cycle + 1 by ring]
  have hE_cycle_cap : E_cycle ≤ 113 / 33 := by
    linarith [h2cycle_chord, hquad_chord, hsq_chord]
  have hE_chord_cap : E_chord ≤ 113 / 33 := by
    linarith [h2chord_cycle, hquad_cycle, hsq_cycle]
  exact ⟨⟨h2cycle_chord, h2chord_cycle⟩, ⟨hquad_cycle, hquad_chord⟩,
    ⟨hE_cycle_cap, by linarith, hE_chord_cap, by linarith⟩⟩

/-- **`G112` (Unconditional Coupled 5-Cycle / Pentagram Spectral Cap `≤ 113 / 33 < 7 / 2`
and Unconditional 5-Cycle Odd-Set Inequality `∑ i : Fin 5, x i ≤ 2`)**:
For any 5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ ∈ V` and any physical `n`-qubit
density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_cycle := (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re`,
`E_chord := (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re`,
`x i := sdpEdgeExcess (statePauliGram ρ (c5Src ... i) (c5Dst ... i))`, and
`y i := sdpEdgeExcess (statePauliGram ρ (c5ChordSrc ... i) (c5ChordDst ... i))`.
Then unconditionally:
1. Coupled triangle bounds: `2 * E_cycle + E_chord ≤ 15 / 2` and `2 * E_chord + E_cycle ≤ 15 / 2`;
2. Coupled quadratic star bounds: `(4 / 5) * E_cycle ^ 2 + (1 / 2) * E_chord ≤ 3 * E_cycle`
   and `(4 / 5) * E_chord ^ 2 + (1 / 2) * E_cycle ≤ 3 * E_chord`;
3. Unconditional spectral caps: `E_cycle ≤ 113 / 33`, `E_cycle < 7 / 2`,
   `E_chord ≤ 113 / 33`, and `E_chord < 7 / 2`;
4. Unconditional 5-cycle and 5-chord odd-set inequalities:
   `(∑ i : Fin 5, x i) ≤ 2` and `(∑ i : Fin 5, y i) ≤ 2`. -/
theorem fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_cycle := (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re
    let E_chord := (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re
    let x : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))
    let y : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (c5ChordSrc v₀ v₁ v₂ v₃ v₄ i) (c5ChordDst v₀ v₁ v₂ v₃ v₄ i))
    (2 * E_cycle + E_chord ≤ 15 / 2 ∧ 2 * E_chord + E_cycle ≤ 15 / 2) ∧
      ((4 / 5 : ℝ) * E_cycle ^ 2 + (1 / 2 : ℝ) * E_chord ≤ 3 * E_cycle ∧
        (4 / 5 : ℝ) * E_chord ^ 2 + (1 / 2 : ℝ) * E_cycle ≤ 3 * E_chord) ∧
      (E_cycle ≤ 113 / 33 ∧ E_cycle < 7 / 2 ∧ E_chord ≤ 113 / 33 ∧ E_chord < 7 / 2) ∧
      (∑ i : Fin 5, x i) ≤ 2 ∧
      (∑ i : Fin 5, y i) ≤ 2 := by
  intro E_cycle E_chord x y
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  have hsymm_edge : ∀ a b : V, a ≠ b →
      (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re =
        (Matrix.trace (embedTwoQubit b a qmcEdgeTerm * ρ)).re := by
    intro a b hab
    rw [← statePauliGram_edge_energy htr a b hab,
      ← statePauliGram_edge_energy htr b a hab.symm,
      statePauliGram_symm ρ a b]
  let e0 := (Matrix.trace (embedTwoQubit v₀ v₁ qmcEdgeTerm * ρ)).re
  let e1 := (Matrix.trace (embedTwoQubit v₁ v₂ qmcEdgeTerm * ρ)).re
  let e2 := (Matrix.trace (embedTwoQubit v₂ v₃ qmcEdgeTerm * ρ)).re
  let e3 := (Matrix.trace (embedTwoQubit v₃ v₄ qmcEdgeTerm * ρ)).re
  let e4 := (Matrix.trace (embedTwoQubit v₄ v₀ qmcEdgeTerm * ρ)).re
  let c0 := (Matrix.trace (embedTwoQubit v₄ v₁ qmcEdgeTerm * ρ)).re
  let c1 := (Matrix.trace (embedTwoQubit v₀ v₂ qmcEdgeTerm * ρ)).re
  let c2 := (Matrix.trace (embedTwoQubit v₁ v₃ qmcEdgeTerm * ρ)).re
  let c3 := (Matrix.trace (embedTwoQubit v₂ v₄ qmcEdgeTerm * ρ)).re
  let c4 := (Matrix.trace (embedTwoQubit v₃ v₀ qmcEdgeTerm * ρ)).re
  have hE_cycle_eq : E_cycle = e0 + e1 + e2 + e3 + e4 := by
    dsimp [E_cycle, e0, e1, e2, e3, e4]
    unfold fiveCycleHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Fin.sum_univ_five]
    rfl
  have hE_chord_eq : E_chord = c0 + c1 + c2 + c3 + c4 := by
    dsimp [E_chord, c0, c1, c2, c3, c4]
    unfold fiveChordHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Fin.sum_univ_five]
    rfl
  have htri_energy : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit b c qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit a c qmcEdgeTerm * ρ)).re ≤ 3 / 2 := by
    intro a b c hab hbc hac
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b c hab hbc hac).1.2
    unfold embeddedTriangleHamiltonian at ht
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re] at ht
    exact ht
  have ht0 : e4 + e0 + c0 ≤ 3 / 2 := htri_energy v₄ v₀ v₁ h40 h01 h41
  have ht1 : e0 + e1 + c1 ≤ 3 / 2 := htri_energy v₀ v₁ v₂ h01 h12 h02
  have ht2 : e1 + e2 + c2 ≤ 3 / 2 := htri_energy v₁ v₂ v₃ h12 h23 h13
  have ht3 : e2 + e3 + c3 ≤ 3 / 2 := htri_energy v₂ v₃ v₄ h23 h34 h24
  have ht4 : e3 + e4 + c4 ≤ 3 / 2 := htri_energy v₃ v₄ v₀ h34 h40 h30
  have htc0 : c0 + c2 + e3 ≤ 3 / 2 := by
    have h := htri_energy v₄ v₁ v₃ h41 h13 h43
    rw [hsymm_edge v₄ v₃ h43] at h; exact h
  have htc1 : c1 + c3 + e4 ≤ 3 / 2 := by
    have h := htri_energy v₀ v₂ v₄ h02 h24 h04
    rw [hsymm_edge v₀ v₄ h04] at h; exact h
  have htc2 : c2 + c4 + e0 ≤ 3 / 2 := by
    have h := htri_energy v₁ v₃ v₀ h13 h30 h10
    rw [hsymm_edge v₁ v₀ h10] at h; exact h
  have htc3 : c3 + c0 + e1 ≤ 3 / 2 := by
    have h := htri_energy v₂ v₄ v₁ h24 h41 h21
    rw [hsymm_edge v₂ v₁ h21] at h; exact h
  have htc4 : c4 + c1 + e2 ≤ 3 / 2 := by
    have h := htri_energy v₃ v₀ v₂ h30 h02 h32
    rw [hsymm_edge v₃ v₂ h32] at h; exact h
  have hs0 : (e0 + e1) ^ 2 + (1 / 2 : ℝ) * c1 ≤ (3 / 2 : ℝ) * (e0 + e1) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₁ v₀ v₂ h10 h12 h02
    rw [hsymm_edge v₁ v₀ h10] at h; exact h
  have hs1 : (e1 + e2) ^ 2 + (1 / 2 : ℝ) * c2 ≤ (3 / 2 : ℝ) * (e1 + e2) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₂ v₁ v₃ h21 h23 h13
    rw [hsymm_edge v₂ v₁ h21] at h; exact h
  have hs2 : (e2 + e3) ^ 2 + (1 / 2 : ℝ) * c3 ≤ (3 / 2 : ℝ) * (e2 + e3) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₃ v₂ v₄ h32 h34 h24
    rw [hsymm_edge v₃ v₂ h32] at h; exact h
  have hs3 : (e3 + e4) ^ 2 + (1 / 2 : ℝ) * c4 ≤ (3 / 2 : ℝ) * (e3 + e4) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₄ v₃ v₀ h43 h40 h30
    rw [hsymm_edge v₄ v₃ h43] at h; exact h
  have hs4 : (e4 + e0) ^ 2 + (1 / 2 : ℝ) * c0 ≤ (3 / 2 : ℝ) * (e4 + e0) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₀ v₄ v₁ h04 h01 h41
    rw [hsymm_edge v₀ v₄ h04] at h; exact h
  have hc0 : (c0 + c2) ^ 2 + (1 / 2 : ℝ) * e3 ≤ (3 / 2 : ℝ) * (c0 + c2) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₁ v₄ v₃ h14 h13 h43
    rw [hsymm_edge v₁ v₄ h14, hsymm_edge v₄ v₃ h43] at h; exact h
  have hc1 : (c1 + c3) ^ 2 + (1 / 2 : ℝ) * e4 ≤ (3 / 2 : ℝ) * (c1 + c3) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₂ v₀ v₄ h20 h24 h04
    rw [hsymm_edge v₂ v₀ h20, hsymm_edge v₀ v₄ h04] at h; exact h
  have hc2 : (c2 + c4) ^ 2 + (1 / 2 : ℝ) * e0 ≤ (3 / 2 : ℝ) * (c2 + c4) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₃ v₁ v₀ h31 h30 h10
    rw [hsymm_edge v₃ v₁ h31, hsymm_edge v₁ v₀ h10] at h; exact h
  have hc3 : (c3 + c0) ^ 2 + (1 / 2 : ℝ) * e1 ≤ (3 / 2 : ℝ) * (c3 + c0) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₄ v₂ v₁ h42 h41 h21
    rw [hsymm_edge v₄ v₂ h42, hsymm_edge v₂ v₁ h21] at h; exact h
  have hc4 : (c4 + c1) ^ 2 + (1 / 2 : ℝ) * e2 ≤ (3 / 2 : ℝ) * (c4 + c1) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₀ v₃ v₂ h03 h02 h32
    rw [hsymm_edge v₀ v₃ h03, hsymm_edge v₃ v₂ h32] at h; exact h
  obtain ⟨htri_pair, hquad_pair, hcap_pair⟩ :=
    fiveCycle_real_coupled_spectral_bounds e0 e1 e2 e3 e4 c0 c1 c2 c3 c4
      ht0 ht1 ht2 ht3 ht4 htc0 htc1 htc2 htc3 htc4
      hs0 hs1 hs2 hs3 hs4 hc0 hc1 hc2 hc3 hc4
  rw [← hE_cycle_eq, ← hE_chord_eq] at htri_pair hquad_pair hcap_pair
  have hex_eq : ∀ a b : V, a ≠ b →
      sdpEdgeExcess (statePauliGram ρ a b) =
        max (2 * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re - 1) 0 := by
    intro a b hab
    unfold sdpEdgeExcess
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, statePauliGram_edge_energy htr a b hab]
  have hx0_def : x 0 = max (2 * e0 - 1) 0 := hex_eq v₀ v₁ h01
  have hx1_def : x 1 = max (2 * e1 - 1) 0 := hex_eq v₁ v₂ h12
  have hx2_def : x 2 = max (2 * e2 - 1) 0 := hex_eq v₂ v₃ h23
  have hx3_def : x 3 = max (2 * e3 - 1) 0 := hex_eq v₃ v₄ h34
  have hx4_def : x 4 = max (2 * e4 - 1) 0 := hex_eq v₄ v₀ h40
  have hy0_def : y 0 = max (2 * c0 - 1) 0 := hex_eq v₄ v₁ h41
  have hy1_def : y 1 = max (2 * c1 - 1) 0 := hex_eq v₀ v₂ h02
  have hy2_def : y 2 = max (2 * c2 - 1) 0 := hex_eq v₁ v₃ h13
  have hy3_def : y 3 = max (2 * c3 - 1) 0 := hex_eq v₂ v₄ h24
  have hy4_def : y 4 = max (2 * c4 - 1) 0 := hex_eq v₃ v₀ h30
  have hstar2 : ∀ u a b : V, u ≠ a → u ≠ b → a ≠ b →
      sdpEdgeExcess (statePauliGram ρ a u) + sdpEdgeExcess (statePauliGram ρ u b) ≤ 1 := by
    intro u a b hua hub hab
    have hmem : u ∉ ({a, b} : Finset V) := by simp [hua, hub]
    have hst := statePauliGram_degree_constraint_le_one hρ htr u ({a, b} : Finset V) hmem
    rw [Finset.sum_pair hab, statePauliGram_symm ρ u a] at hst
    exact hst
  have hodd_x : (∑ i : Fin 5, x i) ≤ 2 := by
    rw [Fin.sum_univ_five]
    refine fiveCycle_real_oddSet_of_adj_and_sum e0 e1 e2 e3 e4 (x 0) (x 1) (x 2) (x 3) (x 4)
      hx0_def hx1_def hx2_def hx3_def hx4_def
      (hstar2 v₁ v₀ v₂ h10 h12 h02)
      (hstar2 v₂ v₁ v₃ h21 h23 h13)
      (hstar2 v₃ v₂ v₄ h32 h34 h24)
      (hstar2 v₄ v₃ v₀ h43 h40 h30)
      (hstar2 v₀ v₄ v₁ h04 h01 h41) ?_
    rw [← hE_cycle_eq]
    exact hcap_pair.1
  have hodd_y : (∑ i : Fin 5, y i) ≤ 2 := by
    rw [Fin.sum_univ_five]
    have hperm : y 0 + y 1 + y 2 + y 3 + y 4 = y 0 + y 2 + y 4 + y 1 + y 3 := by ring
    rw [hperm]
    refine fiveCycle_real_oddSet_of_adj_and_sum c0 c2 c4 c1 c3 (y 0) (y 2) (y 4) (y 1) (y 3)
      hy0_def hy2_def hy4_def hy1_def hy3_def
      (hstar2 v₁ v₄ v₃ h14 h13 h43)
      (hstar2 v₃ v₁ v₀ h31 h30 h10)
      (hstar2 v₀ v₃ v₂ h03 h02 h32)
      (hstar2 v₂ v₀ v₄ h20 h24 h04)
      (hstar2 v₄ v₂ v₁ h42 h41 h21) ?_
    have hc_perm : c0 + c2 + c4 + c1 + c3 = E_chord := by
      rw [hE_chord_eq]; ring
    rw [hc_perm]
    exact hcap_pair.2.2.1
  exact ⟨htri_pair, hquad_pair, hcap_pair, hodd_x, hodd_y⟩


/-- **`G113` (Unconditional Quantum-State-to-Quantum-State Approximation on Weighted 5-Cycles `C_5`)**:
For any 5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ ∈ V`, any non-negative edge weights
`w : Fin 5 → ℝ` (`0 ≤ w e`) on `C_5`, and **any** physical `n`-qubit reference density matrix
`ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`) — with **zero** extra spectral or SDP
hypotheses — the 11-matching family `c5Cand v₀ v₁ v₂ v₃ v₄` and closed-form weights
`c5PolytopeWeights x` (`x e = sdpEdgeExcess (statePauliGram ρ_ref (c5Src ... e) (c5Dst ... e))`)
satisfy:
1. `(∑ i : Fin 5, x i) ≤ 2`, `∀ j, IsValidMatching (c5Cand ... j)`, `∀ j, 0 ≤ c5PolytopeWeights x j`,
   `(∑ j, c5PolytopeWeights x j) = 1`, and exact edge coverage on all 5 cycle edges;
2. Every rounded sample `Z` produces a physical `n`-qubit density matrix
   `sampleGlobalHybridDensity` (`PosSemidef`, `trace = 1`);
3. `sampleQuantumHybridEnergy` is measurable and Bochner integrable under `threeRowLaw (GramIndex V)`;
4. `idealRatio * Re Tr(H_w ρ_ref) ≤ ∫ Z, sampleQuantumHybridEnergy ... Z ∂(threeRowLaw (GramIndex V))`;
5. Under the five-stage finite-precision error budget `∑ ε_stage ≤ 1 / 400000`, achieves
   `finiteRatio * Re Tr(H_w ρ_ref) ≤ E_compiled` and strict `targetRatio = 6143 / 10000` dominance. -/
theorem fiveCycle_unconditional_quantum_approximation
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w : Fin 5 → ℝ) (hw : ∀ e : Fin 5, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let src := c5Src v₀ v₁ v₂ v₃ v₄
    let dst := c5Dst v₀ v₁ v₂ v₃ v₄
    let x : Fin 5 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let cand := c5Cand v₀ v₁ v₂ v₃ v₄
    let p := c5PolytopeWeights x
    let j₀ : Fin 5 ⊕ Option (Fin 5) := Sum.inr none
    let gVec := statePauliGramVec hρ
    (∑ i : Fin 5, x i) ≤ 2 ∧
      (∀ j : Fin 5 ⊕ Option (Fin 5), IsValidMatching (cand j)) ∧
      (∀ j : Fin 5 ⊕ Option (Fin 5), 0 ≤ p j) ∧
      (∑ j : Fin 5 ⊕ Option (Fin 5), p j) = 1 ∧
      (∀ e : Fin 5,
        (∑ j : Fin 5 ⊕ Option (Fin 5),
          p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x e) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
      Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec)
        (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
            ∂(threeRowLaw (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 5, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
              sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
                ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 5, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst x cand p j₀ gVec
  obtain ⟨_, _, _, hodd, _⟩ :=
    fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  obtain ⟨_, _, hdeg, _⟩ :=
    fiveCycle_coupled_star_energy_and_excess_subpath_bounds
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  have hx0 : ∀ i : Fin 5, 0 ≤ x i := fun _ => le_max_right _ 0
  obtain ⟨_, _, _, hp0, hpsum⟩ :=
    fiveCycle_closedForm_matching_polytope_weights x hx0 hdeg hodd
  obtain ⟨hvalid, _, hcover_eq⟩ :=
    fiveCycleCand_isValidMatching_and_exact_decomposition
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  obtain ⟨_, hbridge⟩ :=
    fiveCycle_quantum_approximation_of_oddSet_or_zeroEdge
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 w hw hρ htr
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ := hbridge hodd
  exact ⟨hodd, hvalid, hp0, hpsum, hcover_eq x, hpsd_tr, hmeas, hint, hexp, hfin⟩

/-! ## Part II: Triangle Zero-Excess Theorem, House-Graph Unconditional Odd-Set Bound, and General `(2m + 1)`-Cycle Subpath Decomposition (`G114`–`G115`) -/

/-- **`G114` (Triangle Zero-Excess Theorem and Unconditional 6-Edge House-Graph Odd-Set Bound)**:
1. For any 3 pairwise distinct vertices `u, v, w ∈ V` and any physical `n`-qubit density matrix `ρ`
   (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), at least one edge of the triangle `{u, v, w}` has
   **zero** SDP excess:
   `sdpEdgeExcess (statePauliGram ρ u v) = 0 ∨ sdpEdgeExcess (statePauliGram ρ v w) = 0 ∨
    sdpEdgeExcess (statePauliGram ρ u w) = 0`.
   Consequently, the positive-excess support subgraph `F⁺(ρ) = {e ∈ E(G) : x_e > 0}` of any
   quantum state `ρ` on any graph `G` is **triangle-free**.
2. On the 6-edge House Graph formed by the 5-cycle `C_5` on `v₀, v₁, v₂, v₃, v₄` together with
   the roof chord `(v₄, v₁)`, let `x i := sdpEdgeExcess (statePauliGram ρ (c5Src ... i) (c5Dst ... i))`
   and `x_chord := sdpEdgeExcess (statePauliGram ρ v₄ v₁)`. Then unconditionally:
   - the 3-leaf star degree constraints at `v₁` and `v₄` hold:
     `x 0 + x 1 + x_chord ≤ 1` and `x 3 + x 4 + x_chord ≤ 1`,
   - at least one of the roof triangle edges vanishes: `x 4 = 0 ∨ x 0 = 0 ∨ x_chord = 0`, and
   - the 6-edge house-graph 5-vertex odd-set inequality holds unconditionally:
     `(∑ i : Fin 5, x i) + x_chord ≤ 2`. -/
theorem triangle_exists_zero_sdpEdgeExcess_and_houseGraph_oddSet
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let x : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))
    let x_chord : ℝ := sdpEdgeExcess (statePauliGram ρ v₄ v₁)
    (∀ u v w : V, u ≠ v → v ≠ w → u ≠ w →
      sdpEdgeExcess (statePauliGram ρ u v) = 0 ∨
        sdpEdgeExcess (statePauliGram ρ v w) = 0 ∨
        sdpEdgeExcess (statePauliGram ρ u w) = 0) ∧
    (x 0 + x 1 + x_chord ≤ 1 ∧ x 3 + x 4 + x_chord ≤ 1) ∧
    (x 4 = 0 ∨ x 0 = 0 ∨ x_chord = 0) ∧
    (∑ i : Fin 5, x i) + x_chord ≤ 2 := by
  intro x x_chord
  have htri_zero : ∀ u v w : V, u ≠ v → v ≠ w → u ≠ w →
      sdpEdgeExcess (statePauliGram ρ u v) = 0 ∨
        sdpEdgeExcess (statePauliGram ρ v w) = 0 ∨
        sdpEdgeExcess (statePauliGram ρ u w) = 0 := by
    intro u v w huv hvw huw
    have hsum3 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u v w huv hvw huw).2.1
    set guv := sdpEdgeVal (statePauliGram ρ u v)
    set gvw := sdpEdgeVal (statePauliGram ρ v w)
    set guw := sdpEdgeVal (statePauliGram ρ u w)
    unfold sdpEdgeExcess
    by_cases huv0 : guv - 1 ≤ 0
    · left; exact max_eq_right huv0
    · by_cases hvw0 : gvw - 1 ≤ 0
      · right; left; exact max_eq_right hvw0
      · right; right
        exact max_eq_right (by linarith)
  have hstar3 : ∀ u a b c : V, u ≠ a → u ≠ b → u ≠ c → a ≠ b → a ≠ c → b ≠ c →
      sdpEdgeExcess (statePauliGram ρ u a) +
        sdpEdgeExcess (statePauliGram ρ u b) +
        sdpEdgeExcess (statePauliGram ρ u c) ≤ 1 := by
    intro u a b c hua hub huc hab hac hbc
    have hmem : u ∉ ({a, b, c} : Finset V) := by simp [hua, hub, huc]
    have hst := statePauliGram_degree_constraint_le_one hρ htr u ({a, b, c} : Finset V) hmem
    have ha_not : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbc, ← add_assoc] at hst
    exact hst
  have hdeg_v1 : x 0 + x 1 + x_chord ≤ 1 := by
    have h := hstar3 v₁ v₀ v₂ v₄ h01.symm h12 h14 h02 h04 h24
    dsimp [x, x_chord, c5Src, c5Dst]
    rw [statePauliGram_symm ρ v₀ v₁, statePauliGram_symm ρ v₄ v₁]
    exact h
  have hdeg_v4 : x 3 + x 4 + x_chord ≤ 1 := by
    have h := hstar3 v₄ v₃ v₀ v₁ h34.symm h04.symm h14.symm h03.symm h13.symm h01
    dsimp [x, x_chord, c5Src, c5Dst]
    rw [statePauliGram_symm ρ v₃ v₄]
    exact h
  have hroof_zero : x 4 = 0 ∨ x 0 = 0 ∨ x_chord = 0 :=
    htri_zero v₄ v₀ v₁ h04.symm h01 h14.symm
  obtain ⟨_, _, hdeg_c5, _⟩ :=
    fiveCycle_coupled_star_energy_and_excess_subpath_bounds
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  obtain ⟨_, _, _, hodd_c5, _⟩ :=
    fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  have hd1 := hdeg_c5 1; change x 1 + x 2 ≤ 1 at hd1
  have hd2 := hdeg_c5 2; change x 2 + x 3 ≤ 1 at hd2
  have hhouse_odd : (∑ i : Fin 5, x i) + x_chord ≤ 2 := by
    rcases hroof_zero with hx4 | hx0 | hxc
    · rw [Fin.sum_univ_five]
      linarith [hdeg_v1, hd2, hx4]
    · rw [Fin.sum_univ_five]
      linarith [hd1, hdeg_v4, hx0]
    · linarith [hodd_c5, hxc]
  exact ⟨htri_zero, ⟨hdeg_v1, hdeg_v4⟩, hroof_zero, hhouse_odd⟩

/-- Sum of `2 * m` consecutive terms of a sequence `x : ℕ → ℝ` satisfying `x i + x (i + 1) ≤ 1`
is at most `m`. -/
theorem sum_range_two_mul_le_of_adj_le_one
    (x : ℕ → ℝ) (hdeg : ∀ i : ℕ, x i + x (i + 1) ≤ 1) (a : ℕ) :
    ∀ m : ℕ, (∑ i ∈ Finset.range (2 * m), x (a + i)) ≤ (m : ℝ)
  | 0 => by simp
  | m + 1 => by
      have ih := sum_range_two_mul_le_of_adj_le_one x hdeg a m
      have hpair := hdeg (a + 2 * m)
      have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have heq : a + (2 * m + 1) = a + 2 * m + 1 := by omega
      rw [heq]
      linarith

/-- Shift invariance of `∑ i ∈ Finset.range n, x (a + i)` for an `n`-periodic sequence `x : ℕ → ℝ`. -/
theorem sum_range_shift_of_periodic
    (x : ℕ → ℝ) (n : ℕ) (hper : ∀ i : ℕ, x (i + n) = x i) :
    ∀ a : ℕ, (∑ i ∈ Finset.range n, x (a + i)) = ∑ i ∈ Finset.range n, x i
  | 0 => by simp
  | a + 1 => by
      have ih := sum_range_shift_of_periodic x n hper a
      have h1 := Finset.sum_range_succ (fun i => x (a + i)) n
      have h2 := Finset.sum_range_succ' (fun i => x (a + i)) n
      dsimp at h1 h2
      have h3 : (∑ k ∈ Finset.range n, x (a + (k + 1))) =
          ∑ k ∈ Finset.range n, x (a + 1 + k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        ring_nf
      rw [hper a] at h1
      rw [h3] at h2
      linarith

/-- **`G115` (General `(2m + 1)`-Cycle Subpath Excess Bound and Zero-Edge Odd-Cycle Reduction)**:
For any `m : ℕ` and any `(2 * m + 1)`-periodic edge excess sequence `x : ℕ → ℝ`
(`∀ i, x (i + (2 * m + 1)) = x i`) satisfying adjacent vertex degree constraints
`∀ i, x i + x (i + 1) ≤ 1`:
1. Every `2m`-edge subpath sum satisfies `(∑ i ∈ Finset.range (2 * m), x (a + i)) ≤ m`;
2. Every cyclic shift preserves the full `(2m + 1)`-cycle sum:
   `(∑ i ∈ Finset.range (2 * m + 1), x (a + i)) = ∑ i ∈ Finset.range (2 * m + 1), x i`;
3. For every edge index `k : ℕ`,
   `(∑ i ∈ Finset.range (2 * m + 1), x i) ≤ (m : ℝ) + x k`;
4. Consequently, if at least one edge on the `(2m + 1)`-cycle has zero excess (`∃ k, x k = 0`),
   the odd-cycle inequality `(∑ i ∈ Finset.range (2 * m + 1), x i) ≤ m` holds unconditionally. -/
theorem oddCycle_subpath_excess_and_zeroEdge_oddSet_bound
    (m : ℕ) (x : ℕ → ℝ)
    (hper : ∀ i : ℕ, x (i + (2 * m + 1)) = x i)
    (hdeg : ∀ i : ℕ, x i + x (i + 1) ≤ 1) :
    (∀ a : ℕ, (∑ i ∈ Finset.range (2 * m), x (a + i)) ≤ (m : ℝ)) ∧
      (∀ a : ℕ,
        (∑ i ∈ Finset.range (2 * m + 1), x (a + i)) =
          ∑ i ∈ Finset.range (2 * m + 1), x i) ∧
      (∀ k : ℕ, (∑ i ∈ Finset.range (2 * m + 1), x i) ≤ (m : ℝ) + x k) ∧
      ((∃ k : ℕ, x k = 0) → (∑ i ∈ Finset.range (2 * m + 1), x i) ≤ (m : ℝ)) := by
  have hsub : ∀ a : ℕ, (∑ i ∈ Finset.range (2 * m), x (a + i)) ≤ (m : ℝ) :=
    fun a => sum_range_two_mul_le_of_adj_le_one x hdeg a m
  have hshift : ∀ a : ℕ,
      (∑ i ∈ Finset.range (2 * m + 1), x (a + i)) =
        ∑ i ∈ Finset.range (2 * m + 1), x i :=
    sum_range_shift_of_periodic x (2 * m + 1) hper
  have hk_bound : ∀ k : ℕ, (∑ i ∈ Finset.range (2 * m + 1), x i) ≤ (m : ℝ) + x k := by
    intro k
    have hsplit := Finset.sum_range_succ' (fun i => x (k + i)) (2 * m)
    dsimp at hsplit
    have heq : (∑ i ∈ Finset.range (2 * m), x (k + (i + 1))) =
        ∑ i ∈ Finset.range (2 * m), x (k + 1 + i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring_nf
    rw [heq] at hsplit
    linarith [hshift k, hsplit, hsub (k + 1)]
  have hzero : (∃ k : ℕ, x k = 0) → (∑ i ∈ Finset.range (2 * m + 1), x i) ≤ (m : ℝ) := by
    rintro ⟨k, hk⟩
    linarith [hk_bound k]
  exact ⟨hsub, hshift, hk_bound, hzero⟩

/-! ## Part III: End-to-End Interior-Center SDP Repair Bridge and Multi-Sample Best-of-Batch Concentration & Approximation (`G116`–`G118`) -/

/-- **`G116` (End-to-End Interior-Center Rational SDP Repair and Finite-Precision Quantum Approximation Bridge)**:
Combines the interior-center rational SDP repair `sdpRepairPoint` (`G67`, `R03.8`) with the
five-stage finite-precision error budget (`G86`) and quantum-state rounding (`G91`):
for `1 ≤ n`, `W := ∑ e : E_graph, w e`, `0 ≤ η ≤ 1`, and `12 * n * η ≤ ε_sdp`:
1. The interior slack `τ := sdpCenterSlack n = 1 / (4 * n)` satisfies `0 < τ ≤ 1 / 4`;
2. Any approximate linear constraint `gx ≥ -η` with center slack `gx₀ ≥ τ` and approximate
   quadratic form `qx ≥ -η * nsq` (`0 ≤ nsq`) are restored to exact non-negativity
   `0 ≤ sdpRepairPoint η τ gx gx₀` and `0 ≤ sdpRepairPoint η τ qx nsq`, with objective loss
   `G - sdpRepairPoint η τ G ((1 / 2) * W) ≤ 12 * n * W * η ≤ ε_sdp * W`;
3. Combined with any valid matching-polytope decomposition `(cand, p)` covering `ρ_ref` and
   remaining stage errors `ε_gram, ε_gauss, ε_match, ε_gate` with
   `0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000`, the compiled output energy
   achieves `finiteRatio = 61431 / 100000` and strict `targetRatio = 6143 / 10000` dominance. -/
theorem sdpRepair_endToEnd_quantum_approximation_bridge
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
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0))
    (n η gx gx₀ qx nsq G ε_sdp : ℝ)
    (hn : 1 ≤ n) (hη : 0 ≤ η) (hη_le : η ≤ 1)
    (hgx : -η ≤ gx) (hgx₀ : sdpCenterSlack n ≤ gx₀)
    (hnsq : 0 ≤ nsq) (hqx : -η * nsq ≤ qx)
    (hG : G ≤ (2 + η) * (∑ e : E_graph, w e))
    (hε_sdp : 12 * n * η ≤ ε_sdp) :
    let W := ∑ e : E_graph, w e
    let τ := sdpCenterSlack n
    let gVec := statePauliGramVec hρ
    (0 < τ ∧ τ ≤ 1 / 4) ∧
      0 ≤ sdpRepairPoint η τ gx gx₀ ∧
      0 ≤ sdpRepairPoint η τ qx nsq ∧
      G - sdpRepairPoint η τ G ((1 / 2) * W) ≤ 12 * n * W * η ∧
      G - sdpRepairPoint η τ G ((1 / 2) * W) ≤ ε_sdp * W ∧
      (((1 / 4 : ℝ) * W ≤ (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
              sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
                ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * W ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro W τ gVec
  have hW : 0 ≤ W := Finset.sum_nonneg fun e _ => hw e
  have hτ_pos : 0 < τ := by
    unfold τ sdpCenterSlack
    exact div_pos one_pos (by linarith)
  have hτ_le_quarter : τ ≤ 1 / 4 := by
    unfold τ sdpCenterSlack
    have h4 : (4 : ℝ) ≤ 4 * n := by linarith
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
  have hτ_le_one : τ ≤ 1 := by linarith
  obtain ⟨hlin, hpsd, hloss⟩ :=
    sdpRepair_feasibility_and_objective_loss
      η τ gx gx₀ qx nsq n W G hη hη_le hτ_pos hτ_le_one hgx hgx₀ hnsq hqx hn hW hG
  have hloss_ε : G - sdpRepairPoint η τ G ((1 / 2) * W) ≤ ε_sdp * W := by
    have hmul : (12 * n * η) * W ≤ ε_sdp * W :=
      mul_le_mul_of_nonneg_right hε_sdp hW
    linarith [hloss, show 12 * n * W * η = (12 * n * η) * W by ring]
  obtain ⟨_, _, _, _, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hp1 hx
  refine ⟨⟨hτ_pos, hτ_le_quarter⟩, hlin, hpsd, hloss, hloss_ε, ?_⟩
  intro hvac E_compiled ε_gram ε_gauss ε_match ε_gate hε0 hε_max hcomp
  exact hfin hvac E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate hε0 hε_max hcomp

/-- **`G117` (Best-of-Batch `L²` Integrability, Second-Moment Bound, and Reverse-Markov
Tail Probability Lower Bound under `batchThreeRowLaw`)**:
For any finite sample index type `K` (`k₀ : K`), let
`E := sampleQuantumHybridEnergy w src dst cand j₀ gVec`,
`E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀`, and
`W := ∑ e : E_graph, w e`.
Then under `batchThreeRowLaw K I`:
1. Pointwise bounds: `∀ Z_batch, 0 ≤ E_best Z_batch ∧ E_best Z_batch ≤ W`;
2. `MemLp E_best 2 (batchThreeRowLaw K I)` and second-moment bound
   `∫ Z_batch, (E_best Z_batch) ^ 2 ∂(batchThreeRowLaw K I) ≤ W ^ 2`;
3. For any threshold `θ ≤ W`,
   `(∫ Z_batch, E_best Z_batch ∂(batchThreeRowLaw K I)) - θ ≤ (W - θ) * (batchThreeRowLaw K I).real {Z_batch | θ ≤ E_best Z_batch}`
   and
   `(∫ Z, E Z ∂(threeRowLaw I)) - θ ≤ (W - θ) * (batchThreeRowLaw K I).real {Z_batch | θ ≤ E_best Z_batch}`. -/
theorem batchThreeRowLaw_bestOfBatch_tail_and_secondMoment_bounds
    {V E_graph I J K : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    [Fintype I] [Fintype J] [Fintype K]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (gVec : V → EuclideanSpace ℝ I) (k₀ : K) :
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let W := ∑ e : E_graph, w e
    (∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
      0 ≤ E_best Z_batch ∧ E_best Z_batch ≤ W) ∧
      MemLp E_best 2 (batchThreeRowLaw K I) ∧
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
        (E_best Z_batch) ^ 2 ∂(batchThreeRowLaw K I)) ≤ W ^ 2 ∧
      (∀ (θ : ℝ), θ ≤ W →
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
            E_best Z_batch ∂(batchThreeRowLaw K I)) - θ ≤
          (W - θ) * (batchThreeRowLaw K I).real {Z_batch | θ ≤ E_best Z_batch} ∧
        (∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I)) - θ ≤
          (W - θ) * (batchThreeRowLaw K I).real {Z_batch | θ ≤ E_best Z_batch}) := by
  intro E E_best W
  obtain ⟨hpt_single, _, _⟩ :=
    sampleQuantumHybridEnergy_bounds_and_memLp_two w hw src dst hne cand j₀ hvalid horient gVec
  obtain ⟨_, _, hmeas_best, hint_best, _, hexp_dom, _⟩ :=
    batchThreeRowLaw_empiricalMean_and_bestOfBatch_expectation
      w hw src dst hne cand j₀ hvalid horient gVec k₀
  have hpt_best : ∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
      0 ≤ E_best Z_batch ∧ E_best Z_batch ≤ W :=
    fun Z_batch => hpt_single (Z_batch (selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch))
  have hnorm : ∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
      ‖E_best Z_batch‖ ≤ W := by
    intro Z_batch
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt_best Z_batch).1]
    exact (hpt_best Z_batch).2
  have hmemLp : MemLp E_best 2 (batchThreeRowLaw K I) :=
    MemLp.of_bound hmeas_best.aestronglyMeasurable W (Filter.Eventually.of_forall hnorm)
  have hint_sq : Integrable (fun Z_batch => (E_best Z_batch) ^ 2) (batchThreeRowLaw K I) :=
    hmemLp.integrable_sq
  have hsq_le : ∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
      (E_best Z_batch) ^ 2 ≤ W ^ 2 := by
    intro Z_batch
    nlinarith [(hpt_best Z_batch).1, (hpt_best Z_batch).2]
  have hsq_int_le :
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
        (E_best Z_batch) ^ 2 ∂(batchThreeRowLaw K I)) ≤ W ^ 2 := by
    have hconst :
        (∫ _ : K → (Fin 3 → EuclideanSpace ℝ I), W ^ 2 ∂(batchThreeRowLaw K I)) = W ^ 2 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    exact integral_mono hint_sq (integrable_const _) hsq_le
  have htail : ∀ (θ : ℝ), θ ≤ W →
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
          E_best Z_batch ∂(batchThreeRowLaw K I)) - θ ≤
        (W - θ) * (batchThreeRowLaw K I).real {Z_batch | θ ≤ E_best Z_batch} ∧
      (∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I)) - θ ≤
        (W - θ) * (batchThreeRowLaw K I).real {Z_batch | θ ≤ E_best Z_batch} := by
    intro θ hθ
    set S : Set (K → (Fin 3 → EuclideanSpace ℝ I)) := {Z_batch | θ ≤ E_best Z_batch}
    have hS_meas : MeasurableSet S := measurableSet_Ici.preimage hmeas_best
    have hpt_θ : ∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
        E_best Z_batch ≤ θ + (W - θ) * Set.indicator S (fun _ => (1 : ℝ)) Z_batch := by
      intro Z_batch
      by_cases hZ : θ ≤ E_best Z_batch
      · have hmem : Z_batch ∈ S := hZ
        rw [Set.indicator_of_mem hmem]
        linarith [(hpt_best Z_batch).2]
      · have hnmem : Z_batch ∉ S := hZ
        rw [Set.indicator_of_notMem hnmem]
        linarith
    have hind_int : Integrable (Set.indicator S (fun _ => (1 : ℝ))) (batchThreeRowLaw K I) :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hrhs_int : Integrable
        (fun Z_batch => θ + (W - θ) * Set.indicator S (fun _ => (1 : ℝ)) Z_batch)
        (batchThreeRowLaw K I) :=
      (integrable_const θ).add (hind_int.const_mul (W - θ))
    have hmono := integral_mono hint_best hrhs_int hpt_θ
    have hrhs_eq :
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
          (θ + (W - θ) * Set.indicator S (fun _ => (1 : ℝ)) Z_batch)
          ∂(batchThreeRowLaw K I)) =
          θ + (W - θ) * (batchThreeRowLaw K I).real S := by
      rw [integral_add (integrable_const θ) (hind_int.const_mul (W - θ)),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    constructor <;> linarith
  exact ⟨hpt_best, hmemLp, hsq_int_le, htail⟩

/-- **`G118` (End-to-End Multi-Sample Best-of-`N` Quantum-State-to-Quantum-State Approximation Bridge)**:
For any finite sample index type `K` (`k₀ : K`), any weighted simple graph `(V, E_graph, w, src, dst)`,
any physical `n`-qubit reference density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`),
and any valid matching-polytope convex decomposition `(cand, p)` covering
`sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))`:
1. Every batch `Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V))` yields an explicit
   best-of-batch physical `n`-qubit density matrix
   `ρ*(Z_batch) = sampleGlobalHybridDensity w src dst cand j₀ gVec (Z_batch (selectBestSampleIndex ... Z_batch))`
   (`PosSemidef`, `trace = 1`) whose quantum energy `bestOfBatchQuantumEnergy` dominates every
   sample in the batch and `empiricalBatchQuantumEnergy`;
2. `bestOfBatchQuantumEnergy` is measurable and Bochner integrable under `batchThreeRowLaw K (GramIndex V)`,
   and its expected quantum energy satisfies
   `idealRatio * Re Tr(H_w ρ_ref) ≤ ∫ Z_batch, bestOfBatchQuantumEnergy ... Z_batch ∂(batchThreeRowLaw K (GramIndex V))`;
3. Under the five-stage finite-precision error budget `∑ ε_stage ≤ 1 / 400000`, any compiled
   output energy `E_compiled` within `(∑ ε_stage) * W` of the best-of-batch expectation achieves
   `finiteRatio = 61431 / 100000` and strict `targetRatio = 6143 / 10000` dominance. -/
theorem batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
    {V E_graph J K : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    [Fintype J] [Fintype K]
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
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0))
    (k₀ : K) :
    let gVec := statePauliGramVec hρ
    let E_emp := empiricalBatchQuantumEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
      let kStar := selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch
      let ρStar := sampleGlobalHybridDensity w src dst cand j₀ gVec (Z_batch kStar)
      (ρStar.PosSemidef ∧ Matrix.trace ρStar = 1) ∧
        E_emp Z_batch ≤ E_best Z_batch ∧
        E_best Z_batch = (Matrix.trace (globalGraphHamiltonian w src dst * ρStar)).re) ∧
    Measurable E_best ∧
    Integrable E_best (batchThreeRowLaw K (GramIndex V)) ∧
    idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
        E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
    (((1 / 4 : ℝ) * (∑ e : E_graph, w e) ≤
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
      ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
        0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
        ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
            E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) -
          (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : E_graph, w e) ≤ E_compiled →
        finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
          (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
            targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
              E_compiled)) := by
  intro gVec E_emp E_best
  obtain ⟨_, _, _, hexp_single, hfin_single⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hp1 hx
  obtain ⟨_, _, hmeas_best, hint_best, _, hexp_dom, _⟩ :=
    batchThreeRowLaw_empiricalMean_and_bestOfBatch_expectation
      w hw src dst hne cand j₀ hvalid horient gVec k₀
  have hbatch_pt : ∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
      let kStar := selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch
      let ρStar := sampleGlobalHybridDensity w src dst cand j₀ gVec (Z_batch kStar)
      (ρStar.PosSemidef ∧ Matrix.trace ρStar = 1) ∧
        E_emp Z_batch ≤ E_best Z_batch ∧
        E_best Z_batch = (Matrix.trace (globalGraphHamiltonian w src dst * ρStar)).re := by
    intro Z_batch
    obtain ⟨hpsd_tr, _, hmean⟩ :=
      bestOfMultiSample_quantum_state_dominates_empiricalMean
        w src dst cand j₀ hvalid gVec k₀ Z_batch
    exact ⟨hpsd_tr, hmean, rfl⟩
  have hexp_best :
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        ∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V)) :=
    le_trans hexp_single hexp_dom
  refine ⟨hbatch_pt, hmeas_best, hint_best, hexp_best, ?_⟩
  intro hvac E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate hε0 hε_max hcomp
  refine hfin_single hvac E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate hε0 hε_max ?_
  linarith [hexp_dom]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveCycleUnconditionalAndSubcubic

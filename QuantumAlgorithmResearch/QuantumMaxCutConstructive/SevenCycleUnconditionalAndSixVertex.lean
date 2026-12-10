import QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangularPrismAndOddCycleChords
set_option backward.isDefEq.respectTransparency false
/-!
# Parametric Triangle Jordan Idempotents, Unconditional 7-Cycle Spectral & Matching Polytope Approximation, Complete 6-Vertex Edmonds Constraints, and 4-Page Book / `K_{2,4}` Decomposition (`G143`–`G150`)

This module advances the constructive Quantum Max-Cut hierarchy with
Round 14 (`G143`–`G150`), eliminating the remaining conditional hypothesis on 7-cycles `C_7` and
extending unconditional matching-polytope feasibility and closed-form convex decompositions across
6-vertex and 7-vertex graph families:

1. **Parametric Triangle Jordan Idempotent Identity and Singlet Metric Envelope (`G143`)**:
   - For any three pairwise distinct vertices `u, v, w ∈ V` and any real parameters `s, t ∈ ℝ`, the
     Hermitian operator
     `triangleJordanOp s t u v w = s(s+t) P_{uv} + t(s+t) P_{vw} - s t P_{uw}`
     satisfies the exact operator polynomial identity
     `(triangleJordanOp s t u v w)^2 = (s^2 + s*t + t^2) • triangleJordanOp s t u v w`
     on the full `2^n`-dimensional Hilbert space;
   - Consequently, for every physical `n`-qubit density matrix `ρ`,
     `0 ≤ s(s+t) e_{uv} + t(s+t) e_{vw} - s t e_{uw} ≤ s^2 + s*t + t^2`,
     yielding the concrete singlet metric inequalities `e_{uw} ≤ 2 e_{uv} + 2 e_{vw}`,
     `2 e_{uw} ≤ 6 e_{uv} + 3 e_{vw}`, and `k e_{uw} ≤ k(k+1) e_{uv} + (k+1) e_{vw}`.
2. **Quadratic Chord-Step Scaling Law and Universal Odd-Cycle Spectral Bound (`G144`)**:
   - Any sequence `E : ℕ → ℝ` satisfying the `(k, 1)` triangle Jordan recurrence
     `(k : ℝ) * E (k + 1) ≤ (k : ℝ) * ((k : ℝ) + 1) * E k + ((k : ℝ) + 1) * E 1`
     satisfies `E k ≤ (k : ℝ)^2 * E 1` for all `k ≥ 1`;
   - Combining `E_cycle ≤ (m : ℝ)^2 * E_chord2` with `2 * E_cycle + E_chord2 ≤ 3 * (2m + 1) / 2`
     yields the universal odd-cycle spectral bound
     `E_cycle ≤ 3 * m^2 * (2m + 1) / (2 * (2m^2 + 1))`, evaluating to `3 / 2` on `C_3`,
     `10 / 3 < 113 / 33 < 7 / 2` on `C_5` (sharpening `G112`), and `189 / 38 < 5` on `C_7`.
3. **Unconditional 7-Cycle and Heptagram Spectral Bounds `≤ 189/38 < 5` and Odd-Set Bounds `≤ 3` (`G145`)**:
   - On any 7 distinct vertices `v₀, ..., v₆ ∈ V` and any physical `n`-qubit density matrix `ρ`,
     proves `E_chord3 ≤ 4 * E_chord2`, `2 * E_cycle ≤ 6 * E_chord2 + 3 * E_chord3`,
     `E_cycle ≤ 9 * E_chord2`, the unconditional spectral bounds
     `0 ≤ E_cycle ≤ 189 / 38 < 5`, `0 ≤ E_chord2 ≤ 189 / 38 < 5`, `0 ≤ E_chord3 ≤ 189 / 38 < 5`,
     and the unconditional odd-set inequalities `∑ i, x_i ≤ 3`, `∑ i, x^{(2)}_i ≤ 3`,
     `∑ i, x^{(3)}_i ≤ 3`, and `(∑ i, x_i) + x_{c1} + x_{c2} ≤ 3`.
4. **Unconditional Quantum-State-to-Quantum-State Approximation on Weighted 7-Cycles `C_7` and `C_7 ⊔ G` (`G146`)**:
   - Combines `G145` with `G138` (`c7Cand`, `c7PolytopeWeights`) and `G106` to establish the
     unconditional single-sample and Best-of-`N` `idealRatio = 7679 / 12500` and
     `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum approximation guarantee
     on all weighted 7-cycles `C_7`, 7-vertex heptagrams, and disjoint unions `C_7 ⊔ G`.
5. **Unconditional Odd-Set Bounds on 10-Edge Triple-Roofed and Fan-Chorded 7-Cycles (`G147`)**:
   - Proves `(∑ i : Fin 7, x_i) + x_{c1} + x_{c2} + x_{c3} ≤ 3` unconditionally on the 10-edge
     triple-roofed heptagon with roof chords `c₁ = (v₀, v₂)`, `c₂ = (v₂, v₄)`, `c₃ = (v₄, v₆)`.
6. **Complete 6-Vertex Edmonds Matching-Polytope Constraints on `K_6` (`G148`)**:
   - Proves that for any 6 distinct vertices and any physical `n`-qubit density matrix `ρ`,
     `statePauliGram ρ` unconditionally satisfies all 6 five-leaf star degree bounds `≤ 1`, all
     20 triangle odd-set bounds `≤ 1`, all 6 ten-edge `K_5` odd-set bounds `≤ 2`, the 15-edge
     capacity bound `∑_{e : Fin 15} x_e ≤ 3`, and the 6-vertex clique spectral bound `≤ 6`.
7. **Closed-Form Klein-Four Peeling Decomposition and Unconditional Quantum Approximation on `B_4` and `K_{2,4}` (`G149`)**:
   - Constructs the closed-form 4-branch Klein-four (`V_4`) + greedy page-peeling convex weight
     distribution `b4PolytopeWeights` on `b4Cand` and proves the unconditional `7679 / 12500` and
     `61431 / 100000` quantum approximation theorem on all weighted 4-page book graphs
     `B_4 = K_2 ∨ K̄_4` and complete bipartite graphs `K_{2,4}`.
8. **Master Round 14 Summary (`G150`)**:
   - Unites `G143`–`G149` with the 5-stage canonical precision pipeline.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex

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
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveCycleUnconditionalAndSubcubic
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.CompleteFiveAndSubcubicApproximation
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.BipartiteBirkhoffAndRoundingPerturbation
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangularPrismAndOddCycleChords

noncomputable section

/-! ## Part I: Parametric Triangle Jordan Idempotents, Universal Odd-Cycle Spectral Bound, and Unconditional 7-Cycle `C_7` Approximation (`G143`–`G146`) -/

/-- Parametric triangle Jordan operator `triangleJordanOp s t u v w` on three vertices `u, v, w ∈ V`:
`J_{s, t}(u, v, w) = s(s + t) P_{uv} + t(s + t) P_{vw} - s t P_{uw}`. -/
def triangleJordanOp {V : Type*} [DecidableEq V] [Fintype V]
    (s t : ℝ) (u v w : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ((s * (s + t) : ℝ) : ℂ) • embedTwoQubit u v qmcEdgeTerm +
    ((t * (s + t) : ℝ) : ℂ) • embedTwoQubit v w qmcEdgeTerm -
    ((s * t : ℝ) : ℂ) • embedTwoQubit u w qmcEdgeTerm

/-- Hermitianness of `triangleJordanOp s t u v w` for any distinct `u, v, w ∈ V`. -/
theorem triangleJordanOp_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (s t : ℝ) (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (triangleJordanOp s t u v w).IsHermitian := by
  rw [Matrix.IsHermitian]
  unfold triangleJordanOp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    (embedTwoQubit_qmcEdgeTerm_isHermitian u v huv).eq,
    (embedTwoQubit_qmcEdgeTerm_isHermitian v w hvw).eq,
    (embedTwoQubit_qmcEdgeTerm_isHermitian u w huw).eq]
  simp

/-- Exact operator polynomial identity for `triangleJordanOp`:
`(triangleJordanOp s t u v w)^2 = (s^2 + s*t + t^2) • triangleJordanOp s t u v w`. -/
theorem triangleJordanOp_sq {V : Type*} [DecidableEq V] [Fintype V]
    (s t : ℝ) (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    triangleJordanOp s t u v w * triangleJordanOp s t u v w =
      ((s ^ 2 + s * t + t ^ 2 : ℝ) : ℂ) • triangleJordanOp s t u v w := by
  unfold triangleJordanOp
  have h_idem_uv := embedTwoQubit_qmcEdgeTerm_idem u v huv
  have h_idem_vw := embedTwoQubit_qmcEdgeTerm_idem v w hvw
  have h_idem_uw := embedTwoQubit_qmcEdgeTerm_idem u w huw
  have hac_u := embedTwoQubit_qmcEdgeTerm_anticomm u v w huv hvw huw
  have hac_v := embedTwoQubit_qmcEdgeTerm_anticomm v u w huv.symm huw hvw
  have hac_w := embedTwoQubit_qmcEdgeTerm_anticomm w u v huw.symm huv hvw.symm
  rw [embedTwoQubit_qmcEdgeTerm_symm u v huv] at hac_v
  rw [embedTwoQubit_qmcEdgeTerm_symm u w huw,
    embedTwoQubit_qmcEdgeTerm_symm v w hvw] at hac_w
  ext x y
  have h1 := congr_fun (congr_fun h_idem_uv x) y
  have h2 := congr_fun (congr_fun h_idem_vw x) y
  have h3 := congr_fun (congr_fun h_idem_uw x) y
  have h4 := congr_fun (congr_fun hac_u x) y
  have h5 := congr_fun (congr_fun hac_v x) y
  have h6 := congr_fun (congr_fun hac_w x) y
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] at h1 h2 h3 h4 h5 h6 ⊢
  linear_combination
    ((s : ℂ) * ((s : ℂ) + (t : ℂ))) ^ 2 * h1 +
    ((t : ℂ) * ((s : ℂ) + (t : ℂ))) ^ 2 * h2 +
    ((s : ℂ) * (t : ℂ)) ^ 2 * h3 +
    (-(s : ℂ) ^ 2 * (t : ℂ) * ((s : ℂ) + (t : ℂ))) * h4 +
    ((s : ℂ) * (t : ℂ) * ((s : ℂ) + (t : ℂ)) ^ 2) * h5 +
    (-(s : ℂ) * (t : ℂ) ^ 2 * ((s : ℂ) + (t : ℂ))) * h6

/-- **`G143` (Parametric Triangle Jordan Idempotent Identity and Singlet Metric Envelope Bounds)**:
For any finite vertex type `V`, any three pairwise distinct vertices `u, v, w ∈ V`, and any
physical `n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`e_uv := (Matrix.trace (embedTwoQubit u v qmcEdgeTerm * ρ)).re`,
`e_vw := (Matrix.trace (embedTwoQubit v w qmcEdgeTerm * ρ)).re`, and
`e_uw := (Matrix.trace (embedTwoQubit u w qmcEdgeTerm * ρ)).re`.
Then:
1. For all `s, t : ℝ`:
   - `triangleJordanOp s t u v w * triangleJordanOp s t u v w = ((s^2 + s*t + t^2 : ℝ) : ℂ) • triangleJordanOp s t u v w`,
   - `0 ≤ s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw`,
   - `s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw ≤ s ^ 2 + s * t + t ^ 2`,
   - `(s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw) ^ 2 ≤ (s ^ 2 + s * t + t ^ 2) * (s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw)`;
2. Concrete linear singlet metric inequalities:
   - `(s, t) = (1, 1)`: `e_uw ≤ 2 * e_uv + 2 * e_vw` and `2 * e_uv + 2 * e_vw - e_uw ≤ 3`,
   - `(s, t) = (2, 1)`: `2 * e_uw ≤ 6 * e_uv + 3 * e_vw` and `6 * e_uv + 3 * e_vw - 2 * e_uw ≤ 7`,
   - `(s, t) = (k, 1)`: `∀ k : ℝ, k * e_uw ≤ k * (k + 1) * e_uv + (k + 1) * e_vw`. -/
theorem parametricTriangleJordan_sq_and_metric_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let e_uv := (Matrix.trace (embedTwoQubit u v qmcEdgeTerm * ρ)).re
    let e_vw := (Matrix.trace (embedTwoQubit v w qmcEdgeTerm * ρ)).re
    let e_uw := (Matrix.trace (embedTwoQubit u w qmcEdgeTerm * ρ)).re
    (∀ s t : ℝ,
      triangleJordanOp s t u v w * triangleJordanOp s t u v w =
        ((s ^ 2 + s * t + t ^ 2 : ℝ) : ℂ) • triangleJordanOp s t u v w ∧
      0 ≤ s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw ∧
      s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw ≤ s ^ 2 + s * t + t ^ 2 ∧
      (s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw) ^ 2 ≤
        (s ^ 2 + s * t + t ^ 2) *
          (s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw)) ∧
      (e_uw ≤ 2 * e_uv + 2 * e_vw ∧ 2 * e_uv + 2 * e_vw - e_uw ≤ 3) ∧
      (2 * e_uw ≤ 6 * e_uv + 3 * e_vw ∧ 6 * e_uv + 3 * e_vw - 2 * e_uw ≤ 7) ∧
      (∀ k : ℝ, k * e_uw ≤ k * (k + 1) * e_uv + (k + 1) * e_vw) := by
  intro e_uv e_vw e_uw
  have hmain : ∀ s t : ℝ,
      triangleJordanOp s t u v w * triangleJordanOp s t u v w =
        ((s ^ 2 + s * t + t ^ 2 : ℝ) : ℂ) • triangleJordanOp s t u v w ∧
      0 ≤ s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw ∧
      s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw ≤ s ^ 2 + s * t + t ^ 2 ∧
      (s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw) ^ 2 ≤
        (s ^ 2 + s * t + t ^ 2) *
          (s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw) := by
    intro s t
    let J := triangleJordanOp s t u v w
    have hJ_herm : J.IsHermitian := triangleJordanOp_isHermitian s t u v w huv hvw huw
    have hJ_sq : J * J = ((s ^ 2 + s * t + t ^ 2 : ℝ) : ℂ) • J :=
      triangleJordanOp_sq s t u v w huv hvw huw
    have htr_J :
        (Matrix.trace (J * ρ)).re =
          s * (s + t) * e_uv + t * (s + t) * e_vw - s * t * e_uw := by
      dsimp [J, triangleJordanOp, e_uv, e_vw, e_uw]
      rw [Matrix.sub_mul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
      simp
    have htr_Jsq :
        (Matrix.trace ((J * J) * ρ)).re =
          (s ^ 2 + s * t + t ^ 2) * (Matrix.trace (J * ρ)).re := by
      rw [hJ_sq, Matrix.smul_mul, Matrix.trace_smul]
      simp [sq]
    have hsq_nonneg : 0 ≤ (Matrix.trace ((J * J) * ρ)).re := by
      rw [Matrix.trace_mul_comm (J * J) ρ]
      exact trace_mul_hermitian_sq_posSemidef_re_nonneg hJ_herm hρ
    have hlam_ident : s ^ 2 + s * t + t ^ 2 = (s + t / 2) ^ 2 + (3 / 4 : ℝ) * t ^ 2 := by ring
    have hlam_nonneg : 0 ≤ s ^ 2 + s * t + t ^ 2 := by
      rw [hlam_ident]; positivity
    have hJ_nonneg : 0 ≤ (Matrix.trace (J * ρ)).re := by
      by_cases ht0 : t = 0
      · by_cases hs0 : s = 0
        · rw [htr_J, hs0, ht0]; norm_num
        · have hlam_pos : 0 < s ^ 2 + s * t + t ^ 2 := by
            rw [ht0, mul_zero, add_zero, zero_pow two_ne_zero, add_zero]
            exact sq_pos_of_ne_zero hs0
          rw [htr_Jsq] at hsq_nonneg
          exact nonneg_of_mul_nonneg_right hsq_nonneg hlam_pos
      · have hlam_pos : 0 < s ^ 2 + s * t + t ^ 2 := by
          rw [hlam_ident]
          have ht2 : 0 < (3 / 4 : ℝ) * t ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero ht0)
          linarith [sq_nonneg (s + t / 2)]
        rw [htr_Jsq] at hsq_nonneg
        exact nonneg_of_mul_nonneg_right hsq_nonneg hlam_pos
    have hcs := trace_hermitian_mul_posSemidef_re_sq_le hJ_herm hρ htr
    have hJ_le : (Matrix.trace (J * ρ)).re ≤ s ^ 2 + s * t + t ^ 2 :=
      trace_hermitian_re_le_of_sq_trace_le hJ_herm hρ htr hlam_nonneg hJ_nonneg
        (le_of_eq htr_Jsq)
    rw [htr_Jsq] at hcs
    rw [htr_J] at hJ_nonneg hJ_le hcs
    exact ⟨hJ_sq, hJ_nonneg, hJ_le, hcs⟩
  have h11 := hmain 1 1
  have h21 := hmain 2 1
  refine ⟨hmain, ⟨by linarith [h11.2.1], by linarith [h11.2.2.1]⟩,
    ⟨by linarith [h21.2.1], by linarith [h21.2.2.1]⟩, fun k => ?_⟩
  have hk1 := (hmain k 1).2.1
  linarith

/-- **`G144` (Quadratic Chord-Step Scaling Law and Universal Odd-Cycle Spectral Bound)**:
1. For any function `E : ℕ → ℝ` satisfying the `(k, 1)` triangle Jordan recurrence
   `∀ k : ℕ, 1 ≤ k → (k : ℝ) * E (k + 1) ≤ ((k : ℝ) + 1) * E k + (k : ℝ) * ((k : ℝ) + 1) * E 1`,
   every step `k ≥ 1` satisfies the quadratic scaling bound:
   `E k ≤ (k : ℝ) ^ 2 * E 1`;
2. Consequently, on any `(2m + 1)`-cycle (`m : ℕ`, `1 ≤ m`) whose cycle energy `E_cycle` and
   step-2 chord energy `E_chord2` satisfy `E_cycle ≤ (m : ℝ) ^ 2 * E_chord2` and the `(1, 1, 2)`
   triangle sum bound `2 * E_cycle + E_chord2 ≤ 3 * (2 * (m : ℝ) + 1) / 2`:
   `E_cycle ≤ 3 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) / (2 * (2 * (m : ℝ) ^ 2 + 1))`;
3. Concrete rational evaluations for `m = 1` (`C_3`), `m = 2` (`C_5`), and `m = 3` (`C_7`):
   - `m = 1`: `3 * (1 : ℝ)^2 * 3 / (2 * (2 * (1 : ℝ)^2 + 1)) = 3 / 2`,
   - `m = 2`: `3 * (2 : ℝ)^2 * 5 / (2 * (2 * (2 : ℝ)^2 + 1)) = 10 / 3` and `10 / 3 < 113 / 33`,
   - `m = 3`: `3 * (3 : ℝ)^2 * 7 / (2 * (2 * (3 : ℝ)^2 + 1)) = 189 / 38` and `189 / 38 < 5`. -/
theorem oddCycle_chordStep_scaling_and_universal_spectral_bound :
    (∀ (E : ℕ → ℝ),
      (∀ k : ℕ, 1 ≤ k →
        (k : ℝ) * E (k + 1) ≤ ((k : ℝ) + 1) * E k + (k : ℝ) * ((k : ℝ) + 1) * E 1) →
      ∀ k : ℕ, 1 ≤ k → E k ≤ (k : ℝ) ^ 2 * E 1) ∧
    (∀ (m : ℕ) (E_cycle E_chord2 : ℝ),
      1 ≤ m →
      E_cycle ≤ (m : ℝ) ^ 2 * E_chord2 →
      2 * E_cycle + E_chord2 ≤ 3 * (2 * (m : ℝ) + 1) / 2 →
      E_cycle ≤
        3 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) / (2 * (2 * (m : ℝ) ^ 2 + 1))) ∧
    (3 * (1 : ℝ) ^ 2 * (2 * (1 : ℝ) + 1) / (2 * (2 * (1 : ℝ) ^ 2 + 1)) = 3 / 2 ∧
      3 * (2 : ℝ) ^ 2 * (2 * (2 : ℝ) + 1) / (2 * (2 * (2 : ℝ) ^ 2 + 1)) = 10 / 3 ∧
      (10 / 3 : ℝ) < 113 / 33 ∧
      3 * (3 : ℝ) ^ 2 * (2 * (3 : ℝ) + 1) / (2 * (2 * (3 : ℝ) ^ 2 + 1)) = 189 / 38 ∧
      (189 / 38 : ℝ) < 5) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro E hrec k hk
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have h_ih := ih hn1
        have h_step := hrec n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have h_mul :
            ((n : ℝ) + 1) * E n + (n : ℝ) * ((n : ℝ) + 1) * E 1 ≤
              (n : ℝ) * (((n : ℝ) + 1) ^ 2 * E 1) := by
          have h_nonneg : 0 ≤ (n : ℝ) + 1 := by positivity
          have h1 := mul_le_mul_of_nonneg_left h_ih h_nonneg
          have h_ident :
              ((n : ℝ) + 1) * ((n : ℝ) ^ 2 * E 1) + (n : ℝ) * ((n : ℝ) + 1) * E 1 =
                (n : ℝ) * (((n : ℝ) + 1) ^ 2 * E 1) := by ring
          linarith
        have h_le : (n : ℝ) * E (n + 1) ≤ (n : ℝ) * (((n : ℝ) + 1) ^ 2 * E 1) :=
          h_step.trans h_mul
        have h_res := le_of_mul_le_mul_left h_le hn_pos
        push_cast
        exact h_res
  · intro m E_cycle E_chord2 hm hscale htri
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hden_pos : 0 < 2 * (2 * (m : ℝ) ^ 2 + 1) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hm2_nonneg : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
    have hmul := mul_le_mul_of_nonneg_left htri hm2_nonneg
    nlinarith

/-- Destination vertex map `c7Chord3Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ : Fin 7 → V` for the 7 step-3 chords
`(v_i, v_{i+3})` of the step-3 heptagram on `v₀, v₁, v₂, v₃, v₄, v₅, v₆`. -/
def c7Chord3Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (i : Fin 7) : V :=
  match i.val with
  | 0 => v₃
  | 1 => v₄
  | 2 => v₅
  | 3 => v₆
  | 4 => v₀
  | 5 => v₁
  | _ => v₂

/-- 7-qubit step-3 heptagram Hamiltonian `sevenChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆`. -/
def sevenChord3Hamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 7,
    embedTwoQubit
      (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
      (c7Chord3Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
      qmcEdgeTerm

/-- Core unconditional spectral bound `E_cycle ≤ 189 / 38 < 5` and step-energy inequalities on any
7 distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆ ∈ V`. -/
theorem sevenCycle_unconditional_spectral_le_189_div_38
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_cycle := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    let E_chord2 := (Matrix.trace (sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    let E_chord3 := (Matrix.trace (sevenChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    0 ≤ E_cycle ∧
      E_chord3 ≤ 4 * E_chord2 ∧
      2 * E_cycle ≤ 6 * E_chord2 + 3 * E_chord3 ∧
      E_cycle ≤ 9 * E_chord2 ∧
      E_cycle ≤ 189 / 38 ∧
      E_cycle < 5 := by
  intro E_cycle E_chord2 E_chord3
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h50 := h05.symm; have h60 := h06.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h61 := h16.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm; have h62 := h26.symm
  have h43 := h34.symm; have h53 := h35.symm; have h63 := h36.symm
  have h54 := h45.symm; have h64 := h46.symm; have h65 := h56.symm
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
  let e4 := (Matrix.trace (embedTwoQubit v₄ v₅ qmcEdgeTerm * ρ)).re
  let e5 := (Matrix.trace (embedTwoQubit v₅ v₆ qmcEdgeTerm * ρ)).re
  let e6 := (Matrix.trace (embedTwoQubit v₆ v₀ qmcEdgeTerm * ρ)).re
  let c0 := (Matrix.trace (embedTwoQubit v₀ v₂ qmcEdgeTerm * ρ)).re
  let c1 := (Matrix.trace (embedTwoQubit v₁ v₃ qmcEdgeTerm * ρ)).re
  let c2 := (Matrix.trace (embedTwoQubit v₂ v₄ qmcEdgeTerm * ρ)).re
  let c3 := (Matrix.trace (embedTwoQubit v₃ v₅ qmcEdgeTerm * ρ)).re
  let c4 := (Matrix.trace (embedTwoQubit v₄ v₆ qmcEdgeTerm * ρ)).re
  let c5 := (Matrix.trace (embedTwoQubit v₅ v₀ qmcEdgeTerm * ρ)).re
  let c6 := (Matrix.trace (embedTwoQubit v₆ v₁ qmcEdgeTerm * ρ)).re
  let d0 := (Matrix.trace (embedTwoQubit v₀ v₃ qmcEdgeTerm * ρ)).re
  let d1 := (Matrix.trace (embedTwoQubit v₁ v₄ qmcEdgeTerm * ρ)).re
  let d2 := (Matrix.trace (embedTwoQubit v₂ v₅ qmcEdgeTerm * ρ)).re
  let d3 := (Matrix.trace (embedTwoQubit v₃ v₆ qmcEdgeTerm * ρ)).re
  let d4 := (Matrix.trace (embedTwoQubit v₄ v₀ qmcEdgeTerm * ρ)).re
  let d5 := (Matrix.trace (embedTwoQubit v₅ v₁ qmcEdgeTerm * ρ)).re
  let d6 := (Matrix.trace (embedTwoQubit v₆ v₂ qmcEdgeTerm * ρ)).re
  have hE1_eq : E_cycle = e0 + e1 + e2 + e3 + e4 + e5 + e6 := by
    dsimp [E_cycle, e0, e1, e2, e3, e4, e5, e6]
    unfold sevenCycleHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_seven]
    rfl
  have hE2_eq : E_chord2 = c0 + c1 + c2 + c3 + c4 + c5 + c6 := by
    dsimp [E_chord2, c0, c1, c2, c3, c4, c5, c6]
    unfold sevenChord2Hamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_seven]
    rfl
  have hE3_eq : E_chord3 = d0 + d1 + d2 + d3 + d4 + d5 + d6 := by
    dsimp [E_chord3, d0, d1, d2, d3, d4, d5, d6]
    unfold sevenChord3Hamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_seven]
    rfl
  have he0_0 := (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₀ v₁ h01).1
  have he1_0 := (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₁ v₂ h12).1
  have he2_0 := (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₂ v₃ h23).1
  have he3_0 := (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₃ v₄ h34).1
  have he4_0 := (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₄ v₅ h45).1
  have he5_0 := (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₅ v₆ h56).1
  have he6_0 := (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₆ v₀ h60).1
  have hE1_nonneg : 0 ≤ E_cycle := by
    rw [hE1_eq]; linarith
  -- (1, 1) metric on (2, 2, 3) triangles (v_i, v_{i+2}, v_{i+4}): d_{i+4} ≤ 2 c_i + 2 c_{i+2}
  have hm11 : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      (Matrix.trace (embedTwoQubit a c qmcEdgeTerm * ρ)).re ≤
        2 * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re +
          2 * (Matrix.trace (embedTwoQubit b c qmcEdgeTerm * ρ)).re :=
    fun a b c hab hbc hac =>
      (parametricTriangleJordan_sq_and_metric_bounds hab hbc hac hρ htr).2.1.1
  have hq0 : d4 ≤ 2 * c0 + 2 * c2 := by
    have h := hm11 v₀ v₂ v₄ h02 h24 h04
    rw [hsymm_edge v₀ v₄ h04] at h; exact h
  have hq1 : d5 ≤ 2 * c1 + 2 * c3 := by
    have h := hm11 v₁ v₃ v₅ h13 h35 h15
    rw [hsymm_edge v₁ v₅ h15] at h; exact h
  have hq2 : d6 ≤ 2 * c2 + 2 * c4 := by
    have h := hm11 v₂ v₄ v₆ h24 h46 h26
    rw [hsymm_edge v₂ v₆ h26] at h; exact h
  have hq3 : d0 ≤ 2 * c3 + 2 * c5 := by
    have h := hm11 v₃ v₅ v₀ h35 h50 h30
    rw [hsymm_edge v₃ v₀ h30] at h; exact h
  have hq4 : d1 ≤ 2 * c4 + 2 * c6 := by
    have h := hm11 v₄ v₆ v₁ h46 h61 h41
    rw [hsymm_edge v₄ v₁ h41] at h; exact h
  have hq5 : d2 ≤ 2 * c5 + 2 * c0 := by
    have h := hm11 v₅ v₀ v₂ h50 h02 h52
    rw [hsymm_edge v₅ v₂ h52] at h; exact h
  have hq6 : d3 ≤ 2 * c6 + 2 * c1 := by
    have h := hm11 v₆ v₁ v₃ h61 h13 h63
    rw [hsymm_edge v₆ v₃ h63] at h; exact h
  have hE3_le_4E2 : E_chord3 ≤ 4 * E_chord2 := by
    rw [hE2_eq, hE3_eq]; linarith
  -- (2, 1) metric on (2, 3, 1) triangles (v_{i+1}, v_{i+3}, v_i): 2 e_i ≤ 6 c_{i+1} + 3 d_i
  have hm21 : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      2 * (Matrix.trace (embedTwoQubit a c qmcEdgeTerm * ρ)).re ≤
        6 * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re +
          3 * (Matrix.trace (embedTwoQubit b c qmcEdgeTerm * ρ)).re :=
    fun a b c hab hbc hac =>
      (parametricTriangleJordan_sq_and_metric_bounds hab hbc hac hρ htr).2.2.1.1
  have hr0 : 2 * e0 ≤ 6 * c1 + 3 * d0 := by
    have h := hm21 v₁ v₃ v₀ h13 h30 h10
    rw [hsymm_edge v₁ v₀ h10, hsymm_edge v₃ v₀ h30] at h; exact h
  have hr1 : 2 * e1 ≤ 6 * c2 + 3 * d1 := by
    have h := hm21 v₂ v₄ v₁ h24 h41 h21
    rw [hsymm_edge v₂ v₁ h21, hsymm_edge v₄ v₁ h41] at h; exact h
  have hr2 : 2 * e2 ≤ 6 * c3 + 3 * d2 := by
    have h := hm21 v₃ v₅ v₂ h35 h52 h32
    rw [hsymm_edge v₃ v₂ h32, hsymm_edge v₅ v₂ h52] at h; exact h
  have hr3 : 2 * e3 ≤ 6 * c4 + 3 * d3 := by
    have h := hm21 v₄ v₆ v₃ h46 h63 h43
    rw [hsymm_edge v₄ v₃ h43, hsymm_edge v₆ v₃ h63] at h; exact h
  have hr4 : 2 * e4 ≤ 6 * c5 + 3 * d4 := by
    have h := hm21 v₅ v₀ v₄ h50 h04 h54
    rw [hsymm_edge v₅ v₄ h54, hsymm_edge v₀ v₄ h04] at h; exact h
  have hr5 : 2 * e5 ≤ 6 * c6 + 3 * d5 := by
    have h := hm21 v₆ v₁ v₅ h61 h15 h65
    rw [hsymm_edge v₆ v₅ h65, hsymm_edge v₁ v₅ h15] at h; exact h
  have hr6 : 2 * e6 ≤ 6 * c0 + 3 * d6 := by
    have h := hm21 v₀ v₂ v₆ h02 h26 h06
    rw [hsymm_edge v₀ v₆ h06, hsymm_edge v₂ v₆ h26] at h; exact h
  have h2E1_le : 2 * E_cycle ≤ 6 * E_chord2 + 3 * E_chord3 := by
    rw [hE1_eq, hE2_eq, hE3_eq]; linarith
  have hE1_le_9E2 : E_cycle ≤ 9 * E_chord2 := by linarith
  have hg137 := sevenCycle_coupled_operator_and_excess_bounds
    h01 h02 h05 h06 h12 h13 h16 h23 h24 h34 h35 h45 h46 h56 hρ htr
  have h2E1_E2 : 2 * E_cycle + E_chord2 ≤ 21 / 2 := hg137.2.1.1
  have hE1_189 : E_cycle ≤ 189 / 38 := by linarith
  exact ⟨hE1_nonneg, hE3_le_4E2, h2E1_le, hE1_le_9E2, hE1_189, by linarith⟩

/-- **`G145` (Unconditional 7-Cycle and Heptagram Spectral Bounds `≤ 189 / 38 < 5` and
Unconditional Odd-Set Inequalities `≤ 3`)**:
For any 7 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆ ∈ V` and any physical `n`-qubit
density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_cycle := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re`,
`E_chord2 := (Matrix.trace (sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re`,
`E_chord3 := (Matrix.trace (sevenChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re`,
`x i := sdpEdgeExcess (statePauliGram ρ (c7Src ... i) (c7Dst ... i))`,
`x2 i := sdpEdgeExcess (statePauliGram ρ (c7Src ... i) (c7Chord2Dst ... i))`,
`x3 i := sdpEdgeExcess (statePauliGram ρ (c7Src ... i) (c7Chord3Dst ... i))`,
`xc1 := sdpEdgeExcess (statePauliGram ρ v₀ v₂)`, and
`xc2 := sdpEdgeExcess (statePauliGram ρ v₃ v₅)`.
Then **unconditionally** (with zero extra spectral or support hypotheses):
1. Step-energy scaling inequalities:
   `E_chord3 ≤ 4 * E_chord2`, `2 * E_cycle ≤ 6 * E_chord2 + 3 * E_chord3`, and
   `E_cycle ≤ 9 * E_chord2`;
2. Universal 7-vertex cycle and heptagram spectral bounds:
   `0 ≤ E_cycle ∧ E_cycle ≤ 189 / 38 ∧ E_cycle < 5`,
   `0 ≤ E_chord2 ∧ E_chord2 ≤ 189 / 38 ∧ E_chord2 < 5`, and
   `0 ≤ E_chord3 ∧ E_chord3 ≤ 189 / 38 ∧ E_chord3 < 5`;
3. Unconditional 7-vertex odd-set inequalities on the 7-cycle, step-2 heptagram, step-3 heptagram,
   and 9-edge double-roofed heptagon:
   `(∑ i : Fin 7, x i) ≤ 3`, `(∑ i : Fin 7, x2 i) ≤ 3`, `(∑ i : Fin 7, x3 i) ≤ 3`, and
   `(∑ i : Fin 7, x i) + xc1 + xc2 ≤ 3`. -/
theorem sevenCycle_unconditional_spectral_and_oddSet_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_cycle := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    let E_chord2 := (Matrix.trace (sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    let E_chord3 := (Matrix.trace (sevenChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    let x : Fin 7 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))
    let x2 : Fin 7 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Chord2Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))
    let x3 : Fin 7 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Chord3Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))
    let xc1 : ℝ := sdpEdgeExcess (statePauliGram ρ v₀ v₂)
    let xc2 : ℝ := sdpEdgeExcess (statePauliGram ρ v₃ v₅)
    (E_chord3 ≤ 4 * E_chord2 ∧
      2 * E_cycle ≤ 6 * E_chord2 + 3 * E_chord3 ∧
      E_cycle ≤ 9 * E_chord2) ∧
    ((0 ≤ E_cycle ∧ E_cycle ≤ 189 / 38 ∧ E_cycle < 5) ∧
      (0 ≤ E_chord2 ∧ E_chord2 ≤ 189 / 38 ∧ E_chord2 < 5) ∧
      (0 ≤ E_chord3 ∧ E_chord3 ≤ 189 / 38 ∧ E_chord3 < 5)) ∧
    ((∑ i : Fin 7, x i) ≤ 3 ∧
      (∑ i : Fin 7, x2 i) ≤ 3 ∧
      (∑ i : Fin 7, x3 i) ≤ 3 ∧
      (∑ i : Fin 7, x i) + xc1 + xc2 ≤ 3) := by
  intro E_cycle E_chord2 E_chord3 x x2 x3 xc1 xc2
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h50 := h05.symm; have h60 := h06.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h61 := h16.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm; have h62 := h26.symm
  have h43 := h34.symm; have h53 := h35.symm; have h63 := h36.symm
  have h54 := h45.symm; have h64 := h46.symm; have h65 := h56.symm
  -- 1. Primary 7-cycle (v₀, v₁, v₂, v₃, v₄, v₅, v₆)
  have hspec1 := sevenCycle_unconditional_spectral_le_189_div_38
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 hρ htr
  have hg137_1 := sevenCycle_coupled_operator_and_excess_bounds
    h01 h02 h05 h06 h12 h13 h16 h23 h24 h34 h35 h45 h46 h56 hρ htr
  have hodd1 : (∑ i : Fin 7, x i) ≤ 3 :=
    hg137_1.2.2.2.2 (Or.inr (le_of_lt hspec1.2.2.2.2.2))
  -- 2. Step-2 heptagram = 7-cycle on (v₀, v₂, v₄, v₆, v₁, v₃, v₅)
  have hH2_eq : sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ =
      sevenCycleHamiltonian v₀ v₂ v₄ v₆ v₁ v₃ v₅ := by
    unfold sevenChord2Hamiltonian sevenCycleHamiltonian
    rw [fin_sum_univ_seven, fin_sum_univ_seven]
    dsimp [c7Src, c7Dst, c7Chord2Dst]
    ext a b
    simp only [Matrix.add_apply]
    ring
  have hspec2 := sevenCycle_unconditional_spectral_le_189_div_38
    h02 h04 h06 h01 h03 h05
    h24 h26 h21 h23 h25
    h46 h41 h43 h45
    h61 h63 h65
    h13 h15 h35 hρ htr
  have hg137_2 := sevenCycle_coupled_operator_and_excess_bounds
    h02 h04 h03 h05 h24 h26 h25 h46 h41 h61 h63 h13 h15 h35 hρ htr
  have hodd2_perm :
      (∑ i : Fin 7,
        sdpEdgeExcess (statePauliGram ρ
          (c7Src v₀ v₂ v₄ v₆ v₁ v₃ v₅ i) (c7Dst v₀ v₂ v₄ v₆ v₁ v₃ v₅ i))) ≤ 3 :=
    hg137_2.2.2.2.2 (Or.inr (le_of_lt hspec2.2.2.2.2.2))
  have hx2_sum_eq :
      (∑ i : Fin 7, x2 i) =
        ∑ i : Fin 7,
          sdpEdgeExcess (statePauliGram ρ
            (c7Src v₀ v₂ v₄ v₆ v₁ v₃ v₅ i) (c7Dst v₀ v₂ v₄ v₆ v₁ v₃ v₅ i)) := by
    rw [fin_sum_univ_seven, fin_sum_univ_seven]
    simp [x2, c7Src, c7Dst, c7Chord2Dst]
    ac_rfl
  have hodd2 : (∑ i : Fin 7, x2 i) ≤ 3 := by
    rw [hx2_sum_eq]; exact hodd2_perm
  have hE2_bounds : 0 ≤ E_chord2 ∧ E_chord2 ≤ 189 / 38 ∧ E_chord2 < 5 := by
    dsimp [E_chord2]
    rw [hH2_eq]
    exact ⟨hspec2.1, hspec2.2.2.2.2.1, hspec2.2.2.2.2.2⟩
  -- 3. Step-3 heptagram = 7-cycle on (v₀, v₃, v₆, v₂, v₅, v₁, v₄)
  have hH3_eq : sevenChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ =
      sevenCycleHamiltonian v₀ v₃ v₆ v₂ v₅ v₁ v₄ := by
    unfold sevenChord3Hamiltonian sevenCycleHamiltonian
    rw [fin_sum_univ_seven, fin_sum_univ_seven]
    dsimp [c7Src, c7Dst, c7Chord3Dst]
    ext a b
    simp only [Matrix.add_apply]
    ring
  have hspec3 := sevenCycle_unconditional_spectral_le_189_div_38
    h03 h06 h02 h05 h01 h04
    h36 h32 h35 h31 h34
    h62 h65 h61 h64
    h25 h21 h24
    h51 h54 h14 hρ htr
  have hg137_3 := sevenCycle_coupled_operator_and_excess_bounds
    h03 h06 h01 h04 h36 h32 h34 h62 h65 h25 h21 h51 h54 h14 hρ htr
  have hodd3_perm :
      (∑ i : Fin 7,
        sdpEdgeExcess (statePauliGram ρ
          (c7Src v₀ v₃ v₆ v₂ v₅ v₁ v₄ i) (c7Dst v₀ v₃ v₆ v₂ v₅ v₁ v₄ i))) ≤ 3 :=
    hg137_3.2.2.2.2 (Or.inr (le_of_lt hspec3.2.2.2.2.2))
  have hx3_sum_eq :
      (∑ i : Fin 7, x3 i) =
        ∑ i : Fin 7,
          sdpEdgeExcess (statePauliGram ρ
            (c7Src v₀ v₃ v₆ v₂ v₅ v₁ v₄ i) (c7Dst v₀ v₃ v₆ v₂ v₅ v₁ v₄ i)) := by
    rw [fin_sum_univ_seven, fin_sum_univ_seven]
    simp [x3, c7Src, c7Dst, c7Chord3Dst]
    ac_rfl
  have hodd3 : (∑ i : Fin 7, x3 i) ≤ 3 := by
    rw [hx3_sum_eq]; exact hodd3_perm
  have hE3_bounds : 0 ≤ E_chord3 ∧ E_chord3 ≤ 189 / 38 ∧ E_chord3 < 5 := by
    dsimp [E_chord3]
    rw [hH3_eq]
    exact ⟨hspec3.1, hspec3.2.2.2.2.1, hspec3.2.2.2.2.2⟩
  -- 4. Unconditional 9-edge double-roofed heptagon bound via G140
  have hg140 := sevenCycle_twoDisjointRoofChords_oddSet_bound
    h01 h02 h03 h05 h06 h12 h13 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 hρ htr
  have hroof2 : (∑ i : Fin 7, x i) + xc1 + xc2 ≤ 3 :=
    hg140.2.2 (Or.inr (Or.inr (Or.inl hodd1)))
  exact ⟨⟨hspec1.2.1, hspec1.2.2.1, hspec1.2.2.2.1⟩,
    ⟨⟨hspec1.1, hspec1.2.2.2.2.1, hspec1.2.2.2.2.2⟩, hE2_bounds, hE3_bounds⟩,
    ⟨hodd1, hodd2, hodd3, hroof2⟩⟩

/-- **`G146` (Unconditional End-to-End Quantum-State-to-Quantum-State Approximation on Weighted
7-Cycles `C_7` and Disjoint Unions `C_7 ⊔ G`)**:
For any 7 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆ ∈ V`, any non-negative edge
weights `w : Fin 7 → ℝ` (`0 ≤ w e`), any physical `n`-qubit reference density matrix `ρ_ref`
(`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K` — with
**zero** conditional hypotheses:
1. The 7-cycle edge excess vector `x_ρ : Fin 7 → ℝ` unconditionally satisfies `(∑ i : Fin 7, x_ρ i) ≤ 3`,
   and the closed-form 29-matching distribution `c7PolytopeWeights x_ρ : C7MatchingIdx → ℝ` is
   non-negative, sums to `1`, and reconstructs every edge excess `x_ρ e` **exactly**;
2. Every single-sample state and multi-sample batch state is a valid physical `n`-qubit density
   matrix (`PosSemidef`, `trace = 1`) achieving the unconditional single-sample and Best-of-`N`
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   quantum-state-to-quantum-state approximation guarantee;
3. For any vertex-disjoint weighted graph `G = (w₂, src₂, dst₂)` with matching-hull family
   `(cand₂, p₂)`, the product matching family `prodCand (c7Cand ...) cand₂` and product distribution
   `prodWeights (c7PolytopeWeights x_ρ) p₂` achieve the unconditional `idealRatio = 7679 / 12500`
   quantum approximation guarantee on the disjoint union `C_7 ⊔ G`. -/
theorem sevenCycle_unconditional_quantum_approximation_and_disjoint_union
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    (w : Fin 7 → ℝ) (hw : ∀ e : Fin 7, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let dst := c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let cand := c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let x_ρ : Fin 7 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let p := c7PolytopeWeights x_ρ
    let j₀ : C7MatchingIdx := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∑ i : Fin 7, x_ρ i) ≤ 3 ∧
      (∀ j : C7MatchingIdx, IsValidMatching (cand j)) ∧
      (∀ (j : C7MatchingIdx) (e : Fin 7), (dst e, src e) ∉ cand j) ∧
      (∀ j : C7MatchingIdx, 0 ≤ p j) ∧
      (∑ j : C7MatchingIdx, p j) = 1 ∧
      (∀ e : Fin 7,
        (∑ j : C7MatchingIdx,
          p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x_ρ e) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Measurable E ∧
      Integrable E (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 7, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 7, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst cand x_ρ p j₀ gVec E E_best
  have hg145 := sevenCycle_unconditional_spectral_and_oddSet_bounds
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 hρ htr
  have hodd3 : (∑ i : Fin 7, x_ρ i) ≤ 3 := hg145.2.2.1
  have hg138 := sevenCycle_closedForm_matching_decomposition_and_quantum_approximation
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    w hw hρ htr k₀
  have hres := hg138.2.2.2 (Or.inl hodd3)
  exact ⟨hres.1, hg138.1, hg138.2.1, hres.2.1, hres.2.2.1, hres.2.2.2.1,
    hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2⟩

/-- **`G147` (Unconditional Odd-Set Bound `≤ 3` on the 10-Edge Triple-Roofed Heptagon)**:
On the 7-cycle `v₀, v₁, v₂, v₃, v₄, v₅, v₆` equipped with three chain-adjacent roof chords
`c₁ = (v₀, v₂)`, `c₂ = (v₂, v₄)`, and `c₃ = (v₄, v₆)` (10 edges total, including shared roof
endpoints at `v₂` and `v₄`), let
`x i := sdpEdgeExcess (statePauliGram ρ (c7Src ... i) (c7Dst ... i))`,
`xc1 := sdpEdgeExcess (statePauliGram ρ v₀ v₂)`,
`xc2 := sdpEdgeExcess (statePauliGram ρ v₂ v₄)`, and
`xc3 := sdpEdgeExcess (statePauliGram ρ v₄ v₆)`.
Then for any physical `n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`),
**unconditionally**:
1. Three roof-triangle zero-excess disjunctions (`G114`):
   `(x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) ∧ (x 2 = 0 ∨ x 3 = 0 ∨ xc2 = 0) ∧ (x 4 = 0 ∨ x 5 = 0 ∨ xc3 = 0)`;
2. Local 3-leaf and 4-leaf star degree bounds at `v₀, v₂, v₄, v₆` (`G74`) and roof triangle bounds
   (`G72`):
   `x 6 + x 0 + xc1 ≤ 1`, `x 1 + x 2 + xc1 + xc2 ≤ 1`, `x 3 + x 4 + xc2 + xc3 ≤ 1`,
   `x 5 + x 6 + xc3 ≤ 1`, `x 0 + x 1 + xc1 ≤ 1`, `x 2 + x 3 + xc2 ≤ 1`, and
   `x 4 + x 5 + xc3 ≤ 1`;
3. Unconditional 10-edge triple-roofed heptagon odd-set inequality:
   `(∑ i : Fin 7, x i) + xc1 + xc2 + xc3 ≤ 3`. -/
theorem sevenCycle_threeRoofChords_unconditional_oddSet_bound
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let x : Fin 7 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))
    let xc1 : ℝ := sdpEdgeExcess (statePauliGram ρ v₀ v₂)
    let xc2 : ℝ := sdpEdgeExcess (statePauliGram ρ v₂ v₄)
    let xc3 : ℝ := sdpEdgeExcess (statePauliGram ρ v₄ v₆)
    ((x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) ∧
      (x 2 = 0 ∨ x 3 = 0 ∨ xc2 = 0) ∧
      (x 4 = 0 ∨ x 5 = 0 ∨ xc3 = 0)) ∧
    (x 6 + x 0 + xc1 ≤ 1 ∧
      x 1 + x 2 + xc1 + xc2 ≤ 1 ∧
      x 3 + x 4 + xc2 + xc3 ≤ 1 ∧
      x 5 + x 6 + xc3 ≤ 1 ∧
      x 0 + x 1 + xc1 ≤ 1 ∧
      x 2 + x 3 + xc2 ≤ 1 ∧
      x 4 + x 5 + xc3 ≤ 1) ∧
    (∑ i : Fin 7, x i) + xc1 + xc2 + xc3 ≤ 3 := by
  intro x xc1 xc2 xc3
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h50 := h05.symm; have h60 := h06.symm
  have h21 := h12.symm; have h41 := h14.symm; have h61 := h16.symm
  have h32 := h23.symm; have h42 := h24.symm; have h62 := h26.symm
  have h43 := h34.symm; have h54 := h45.symm; have h64 := h46.symm; have h65 := h56.symm
  have htri1 := triangle_exists_zero_sdpEdgeExcess hρ htr v₀ v₁ v₂ h01 h12 h02
  have htri2 := triangle_exists_zero_sdpEdgeExcess hρ htr v₂ v₃ v₄ h23 h34 h24
  have htri3 := triangle_exists_zero_sdpEdgeExcess hρ htr v₄ v₅ v₆ h45 h56 h46
  have hstar3 : ∀ c a b d : V, c ≠ a → c ≠ b → c ≠ d → a ≠ b → a ≠ d → b ≠ d →
      sdpEdgeExcess (statePauliGram ρ c a) +
        sdpEdgeExcess (statePauliGram ρ c b) +
        sdpEdgeExcess (statePauliGram ρ c d) ≤ 1 := by
    intro c a b d hca hcb hcd hab had hbd
    have hmem : c ∉ ({a, b, d} : Finset V) := by simp [hca, hcb, hcd]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b, d} : Finset V) hmem
    have ha_not : a ∉ ({b, d} : Finset V) := by simp [hab, had]
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbd, ← add_assoc] at hst
    exact hst
  have hstar4 : ∀ c a b d e : V,
      c ≠ a → c ≠ b → c ≠ d → c ≠ e →
      a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      sdpEdgeExcess (statePauliGram ρ c a) +
        sdpEdgeExcess (statePauliGram ρ c b) +
        sdpEdgeExcess (statePauliGram ρ c d) +
        sdpEdgeExcess (statePauliGram ρ c e) ≤ 1 := by
    intro c a b d e hca hcb hcd hce hab had hae hbd hbe hde
    have hmem : c ∉ ({a, b, d, e} : Finset V) := by simp [hca, hcb, hcd, hce]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b, d, e} : Finset V) hmem
    have ha_not : a ∉ ({b, d, e} : Finset V) := by simp [hab, had, hae]
    have hb_not : b ∉ ({d, e} : Finset V) := by simp [hbd, hbe]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_pair hde] at hst
    linarith
  have hst_v0 : x 6 + x 0 + xc1 ≤ 1 := by
    have h := hstar3 v₀ v₆ v₁ v₂ h06 h01 h02 h61 h62 h12
    rw [statePauliGram_symm ρ v₀ v₆] at h
    exact h
  have hst_v2 : x 1 + x 2 + xc1 + xc2 ≤ 1 := by
    have h := hstar4 v₂ v₁ v₃ v₀ v₄ h21 h23 h20 h24 h13 h10 h14 h30 h34 h04
    rw [statePauliGram_symm ρ v₂ v₁, statePauliGram_symm ρ v₂ v₀] at h
    exact h
  have hst_v4 : x 3 + x 4 + xc2 + xc3 ≤ 1 := by
    have h := hstar4 v₄ v₃ v₅ v₂ v₆ h43 h45 h42 h46 h35 h32 h36 h25.symm h56 h26
    rw [statePauliGram_symm ρ v₄ v₃, statePauliGram_symm ρ v₄ v₂] at h
    exact h
  have hst_v6 : x 5 + x 6 + xc3 ≤ 1 := by
    have h := hstar3 v₆ v₅ v₀ v₄ h65 h60 h64 h50 h54 h04
    rw [statePauliGram_symm ρ v₆ v₅, statePauliGram_symm ρ v₆ v₄] at h
    exact h
  have htr_c1 : x 0 + x 1 + xc1 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ v₂ h01 h12 h02).2.2.2.2.2
    simp [x, xc1, c7Src, c7Dst]; linarith
  have htr_c2 : x 2 + x 3 + xc2 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₂ v₃ v₄ h23 h34 h24).2.2.2.2.2
    simp [x, xc2, c7Src, c7Dst]; linarith
  have htr_c3 : x 4 + x 5 + xc3 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₄ v₅ v₆ h45 h56 h46).2.2.2.2.2
    simp [x, xc3, c7Src, c7Dst]; linarith
  have hg137 := sevenCycle_coupled_operator_and_excess_bounds
    h01 h02 h05 h06 h12 h13 h16 h23 h24 h34 h35 h45 h46 h56 hρ htr
  have hdeg := hg137.2.2.1
  have hd1 := hdeg 1; have hd3 := hdeg 3; have hd5 := hdeg 5; have hd6 := hdeg 6
  change x 1 + x 2 ≤ 1 at hd1; change x 3 + x 4 ≤ 1 at hd3
  change x 5 + x 6 ≤ 1 at hd5; change x 6 + x 0 ≤ 1 at hd6
  have hg145 := sevenCycle_unconditional_spectral_and_oddSet_bounds
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 hρ htr
  have hodd_c7 : (∑ i : Fin 7, x i) ≤ 3 := hg145.2.2.1
  have hsum_x : (∑ i : Fin 7, x i) = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 :=
    fin_sum_univ_seven x
  change x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0 at htri1
  change x 2 = 0 ∨ x 3 = 0 ∨ xc2 = 0 at htri2
  change x 4 = 0 ∨ x 5 = 0 ∨ xc3 = 0 at htri3
  refine ⟨⟨htri1, htri2, htri3⟩,
    ⟨hst_v0, hst_v2, hst_v4, hst_v6, htr_c1, htr_c2, htr_c3⟩, ?_⟩
  rcases htri1 with hx0 | hx1 | hxc1
  · linarith
  · linarith
  · rcases htri3 with hx4 | hx5 | hxc3
    · linarith
    · linarith
    · rcases htri2 with hx2 | hx3 | hxc2 <;> linarith

/-! ## Part II: Complete 6-Vertex Edmonds Matching-Polytope Constraints on `K_6`, Closed-Form Klein-Four Peeling Decomposition on the 4-Page Book `B_4 = K_2 ∨ K̄_4` and `K_{2,4}`, and Master Round 14 Summary (`G148`–`G150`) -/

/-- Helper lemma: on any 5 pairwise distinct vertices `a₀, a₁, a₂, b₁, b₂ ∈ V`, the 10-edge
`K_5` subgraph formed by triangle `{a₀, a₁, a₂}`, edge `(b₁, b₂)`, and all 6 cross-edges between
`{a₀, a₁, a₂}` and `{b₁, b₂}` unconditionally has excess sum at most `2` (`G121`). -/
private theorem k5Subgraph_k6_bound
    {V : Type*} [DecidableEq V] [Fintype V]
    {a₀ a₁ a₂ b₁ b₂ : V}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (ha0b1 : a₀ ≠ b₁) (ha0b2 : a₀ ≠ b₂)
    (ha1b1 : a₁ ≠ b₁) (ha1b2 : a₁ ≠ b₂)
    (ha2b1 : a₂ ≠ b₁) (ha2b2 : a₂ ≠ b₂)
    (hb1b2 : b₁ ≠ b₂)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    (sdpEdgeExcess (statePauliGram ρ a₁ a₂) +
      sdpEdgeExcess (statePauliGram ρ a₂ a₀) +
      sdpEdgeExcess (statePauliGram ρ a₀ a₁)) +
      sdpEdgeExcess (statePauliGram ρ b₁ b₂) +
      (sdpEdgeExcess (statePauliGram ρ a₀ b₁) +
        sdpEdgeExcess (statePauliGram ρ a₁ b₁) +
        sdpEdgeExcess (statePauliGram ρ a₂ b₁)) +
      (sdpEdgeExcess (statePauliGram ρ a₀ b₂) +
        sdpEdgeExcess (statePauliGram ρ a₁ b₂) +
        sdpEdgeExcess (statePauliGram ρ a₂ b₂)) ≤ 2 := by
  have hk5 := (completeFive_triangleFree_classification_and_oddSet_le_two
    ha01 ha02 ha0b1 ha0b2 ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb1b2 hρ htr).2.2.2.2
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at hk5
  simp [c5Src, c5Dst, c5DiagSrc, c5DiagDst] at hk5
  rw [statePauliGram_symm ρ b₂ a₀, statePauliGram_symm ρ a₀ a₂,
    statePauliGram_symm ρ b₁ a₀, statePauliGram_symm ρ b₂ a₁] at hk5
  linarith

/-- **`G148` (Complete 6-Vertex Edmonds Matching-Polytope Constraints and Clique Spectral Bounds
on `K_6`)**:
For any 6 pairwise distinct vertices `u₀, u₁, u₂, v₀, v₁, v₂ ∈ V` and any physical `n`-qubit
density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`x i := sdpEdgeExcess (statePauliGram ρ (prismXSrc u₀ u₁ u₂ i) (prismXDst u₀ u₁ u₂ i))` (`3` edges of `T_u`),
`y i := sdpEdgeExcess (statePauliGram ρ (prismXSrc v₀ v₁ v₂ i) (prismXDst v₀ v₁ v₂ i))` (`3` edges of `T_v`),
`z i j := sdpEdgeExcess (statePauliGram ρ (prismZSrc u₀ u₁ u₂ i) (prismZSrc v₀ v₁ v₂ j))` (`9` cross-edges of `K_{3,3}`),
and `S := ({u₀, u₁, u₂, v₀, v₁, v₂} : Finset V)`.
Then **unconditionally**:
1. Non-negativity on all 15 edges: `(∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ (∀ i j, 0 ≤ z i j)`;
2. All 6 five-leaf star degree bounds of `K_6` (`≤ 1`, `G74`):
   - `x 1 + x 2 + (z 0 0 + z 0 1 + z 0 2) ≤ 1 ∧ x 0 + x 2 + (z 1 0 + z 1 1 + z 1 2) ≤ 1 ∧ x 0 + x 1 + (z 2 0 + z 2 1 + z 2 2) ≤ 1`,
   - `y 1 + y 2 + (z 0 0 + z 1 0 + z 2 0) ≤ 1 ∧ y 0 + y 2 + (z 0 1 + z 1 1 + z 2 1) ≤ 1 ∧ y 0 + y 1 + (z 0 2 + z 1 2 + z 2 2) ≤ 1`;
3. All 20 triangle odd-set bounds of `K_6` (`≤ 1`, `G72`):
   - `x 0 + x 1 + x 2 ≤ 1 ∧ y 0 + y 1 + y 2 ≤ 1`,
   - `∀ j : Fin 3, x 0 + z 1 j + z 2 j ≤ 1 ∧ x 1 + z 2 j + z 0 j ≤ 1 ∧ x 2 + z 0 j + z 1 j ≤ 1`,
   - `∀ i : Fin 3, y 0 + z i 1 + z i 2 ≤ 1 ∧ y 1 + z i 2 + z i 0 ≤ 1 ∧ y 2 + z i 0 + z i 1 ≤ 1`;
4. All 6 five-vertex 10-edge `K_5` odd-set bounds of `K_6` (`≤ 2`, `G121`):
   - `(x 0 + x 1 + x 2) + y 0 + (z 0 1 + z 1 1 + z 2 1) + (z 0 2 + z 1 2 + z 2 2) ≤ 2`,
   - `(x 0 + x 1 + x 2) + y 1 + (z 0 0 + z 1 0 + z 2 0) + (z 0 2 + z 1 2 + z 2 2) ≤ 2`,
   - `(x 0 + x 1 + x 2) + y 2 + (z 0 0 + z 1 0 + z 2 0) + (z 0 1 + z 1 1 + z 2 1) ≤ 2`,
   - `(y 0 + y 1 + y 2) + x 0 + (z 1 0 + z 1 1 + z 1 2) + (z 2 0 + z 2 1 + z 2 2) ≤ 2`,
   - `(y 0 + y 1 + y 2) + x 1 + (z 0 0 + z 0 1 + z 0 2) + (z 2 0 + z 2 1 + z 2 2) ≤ 2`,
   - `(y 0 + y 1 + y 2) + x 2 + (z 0 0 + z 0 1 + z 0 2) + (z 1 0 + z 1 1 + z 1 2) ≤ 2`;
5. Global 15-edge `K_6` capacity bound `≤ 3` and 6-vertex Casimir clique spectral bound `≤ 6`:
   - `2 * (x 0 + x 1 + x 2) + (∑ i : Fin 3, ∑ j : Fin 3, z i j) ≤ 3`,
   - `2 * (y 0 + y 1 + y 2) + (∑ i : Fin 3, ∑ j : Fin 3, z i j) ≤ 3`,
   - `(x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) + (∑ i : Fin 3, ∑ j : Fin 3, z i j) ≤ 3`,
   - `S.card = 6 ∧ 0 ≤ (Matrix.trace (cliqueHamiltonian S * ρ)).re ∧ (Matrix.trace (cliqueHamiltonian S * ρ)).re ≤ 6`. -/
theorem sixVertex_completeEdmonds_constraints_and_clique_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hu0v0 : u₀ ≠ v₀) (hu0v1 : u₀ ≠ v₁) (hu0v2 : u₀ ≠ v₂)
    (hu1v0 : u₁ ≠ v₀) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v0 : u₂ ≠ v₀) (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let x : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (prismXSrc u₀ u₁ u₂ i) (prismXDst u₀ u₁ u₂ i))
    let y : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (prismXSrc v₀ v₁ v₂ i) (prismXDst v₀ v₁ v₂ i))
    let z : Fin 3 → Fin 3 → ℝ := fun i j =>
      sdpEdgeExcess (statePauliGram ρ (prismZSrc u₀ u₁ u₂ i) (prismZSrc v₀ v₁ v₂ j))
    let S : Finset V := {u₀, u₁, u₂, v₀, v₁, v₂}
    ((∀ i : Fin 3, 0 ≤ x i) ∧ (∀ i : Fin 3, 0 ≤ y i) ∧ (∀ i j : Fin 3, 0 ≤ z i j)) ∧
    ((x 1 + x 2 + (z 0 0 + z 0 1 + z 0 2) ≤ 1 ∧
        x 0 + x 2 + (z 1 0 + z 1 1 + z 1 2) ≤ 1 ∧
        x 0 + x 1 + (z 2 0 + z 2 1 + z 2 2) ≤ 1) ∧
      (y 1 + y 2 + (z 0 0 + z 1 0 + z 2 0) ≤ 1 ∧
        y 0 + y 2 + (z 0 1 + z 1 1 + z 2 1) ≤ 1 ∧
        y 0 + y 1 + (z 0 2 + z 1 2 + z 2 2) ≤ 1)) ∧
    ((x 0 + x 1 + x 2 ≤ 1 ∧ y 0 + y 1 + y 2 ≤ 1) ∧
      (∀ j : Fin 3,
        x 0 + z 1 j + z 2 j ≤ 1 ∧ x 1 + z 2 j + z 0 j ≤ 1 ∧ x 2 + z 0 j + z 1 j ≤ 1) ∧
      (∀ i : Fin 3,
        y 0 + z i 1 + z i 2 ≤ 1 ∧ y 1 + z i 2 + z i 0 ≤ 1 ∧ y 2 + z i 0 + z i 1 ≤ 1)) ∧
    (((x 0 + x 1 + x 2) + y 0 + (z 0 1 + z 1 1 + z 2 1) + (z 0 2 + z 1 2 + z 2 2) ≤ 2 ∧
        (x 0 + x 1 + x 2) + y 1 + (z 0 0 + z 1 0 + z 2 0) + (z 0 2 + z 1 2 + z 2 2) ≤ 2 ∧
        (x 0 + x 1 + x 2) + y 2 + (z 0 0 + z 1 0 + z 2 0) + (z 0 1 + z 1 1 + z 2 1) ≤ 2) ∧
      ((y 0 + y 1 + y 2) + x 0 + (z 1 0 + z 1 1 + z 1 2) + (z 2 0 + z 2 1 + z 2 2) ≤ 2 ∧
        (y 0 + y 1 + y 2) + x 1 + (z 0 0 + z 0 1 + z 0 2) + (z 2 0 + z 2 1 + z 2 2) ≤ 2 ∧
        (y 0 + y 1 + y 2) + x 2 + (z 0 0 + z 0 1 + z 0 2) + (z 1 0 + z 1 1 + z 1 2) ≤ 2)) ∧
    (2 * (x 0 + x 1 + x 2) + (∑ i : Fin 3, ∑ j : Fin 3, z i j) ≤ 3 ∧
      2 * (y 0 + y 1 + y 2) + (∑ i : Fin 3, ∑ j : Fin 3, z i j) ≤ 3 ∧
      (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) + (∑ i : Fin 3, ∑ j : Fin 3, z i j) ≤ 3 ∧
      S.card = 6 ∧
      0 ≤ (Matrix.trace (cliqueHamiltonian S * ρ)).re ∧
      (Matrix.trace (cliqueHamiltonian S * ρ)).re ≤ 6) := by
  intro x y z S
  have hu10 := hu01.symm; have hu20 := hu02.symm; have hu21 := hu12.symm
  have hv10 := hv01.symm; have hv20 := hv02.symm; have hv21 := hv12.symm
  have hv0u0 := hu0v0.symm; have hv1u0 := hu0v1.symm; have hv2u0 := hu0v2.symm
  have hv0u1 := hu1v0.symm; have hv1u1 := hu1v1.symm; have hv2u1 := hu1v2.symm
  have hv0u2 := hu2v0.symm; have hv1u2 := hu2v1.symm; have hv2u2 := hu2v2.symm
  have hx0 : ∀ i : Fin 3, 0 ≤ x i := fun _ => le_max_right _ 0
  have hy0 : ∀ i : Fin 3, 0 ≤ y i := fun _ => le_max_right _ 0
  have hz0 : ∀ i j : Fin 3, 0 ≤ z i j := fun _ _ => le_max_right _ 0
  have hstar5 : ∀ c a b d e f : V,
      c ≠ a → c ≠ b → c ≠ d → c ≠ e → c ≠ f →
      a ≠ b → a ≠ d → a ≠ e → a ≠ f →
      b ≠ d → b ≠ e → b ≠ f →
      d ≠ e → d ≠ f → e ≠ f →
      sdpEdgeExcess (statePauliGram ρ c a) +
        sdpEdgeExcess (statePauliGram ρ c b) +
        (sdpEdgeExcess (statePauliGram ρ c d) +
          sdpEdgeExcess (statePauliGram ρ c e) +
          sdpEdgeExcess (statePauliGram ρ c f)) ≤ 1 := by
    intro c a b d e f hca hcb hcd hce hcf hab had hae haf hbd hbe hbf hde hdf hef
    have hmem : c ∉ ({a, b, d, e, f} : Finset V) := by simp [hca, hcb, hcd, hce, hcf]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b, d, e, f} : Finset V) hmem
    have ha_not : a ∉ ({b, d, e, f} : Finset V) := by simp [hab, had, hae, haf]
    have hb_not : b ∉ ({d, e, f} : Finset V) := by simp [hbd, hbe, hbf]
    have hd_not : d ∉ ({e, f} : Finset V) := by simp [hde, hdf]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hd_not,
      Finset.sum_pair hef] at hst
    linarith
  have hdu0 : x 1 + x 2 + (z 0 0 + z 0 1 + z 0 2) ≤ 1 := by
    have h := hstar5 u₀ u₂ u₁ v₀ v₁ v₂ hu02 hu01 hu0v0 hu0v1 hu0v2
      hu21 hu2v0 hu2v1 hu2v2 hu1v0 hu1v1 hu1v2 hv01 hv02 hv12
    simp [x, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ u₂ u₀]
    exact h
  have hdu1 : x 0 + x 2 + (z 1 0 + z 1 1 + z 1 2) ≤ 1 := by
    have h := hstar5 u₁ u₂ u₀ v₀ v₁ v₂ hu12 hu10 hu1v0 hu1v1 hu1v2
      hu20 hu2v0 hu2v1 hu2v2 hu0v0 hu0v1 hu0v2 hv01 hv02 hv12
    simp [x, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ u₀ u₁]
    exact h
  have hdu2 : x 0 + x 1 + (z 2 0 + z 2 1 + z 2 2) ≤ 1 := by
    have h := hstar5 u₂ u₁ u₀ v₀ v₁ v₂ hu21 hu20 hu2v0 hu2v1 hu2v2
      hu10 hu1v0 hu1v1 hu1v2 hu0v0 hu0v1 hu0v2 hv01 hv02 hv12
    simp [x, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ u₁ u₂]
    exact h
  have hdv0 : y 1 + y 2 + (z 0 0 + z 1 0 + z 2 0) ≤ 1 := by
    have h := hstar5 v₀ v₂ v₁ u₀ u₁ u₂ hv02 hv01 hv0u0 hv0u1 hv0u2
      hv21 hv2u0 hv2u1 hv2u2 hv1u0 hv1u1 hv1u2 hu01 hu02 hu12
    simp [y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₂ v₀, statePauliGram_symm ρ u₀ v₀,
      statePauliGram_symm ρ u₁ v₀, statePauliGram_symm ρ u₂ v₀]
    exact h
  have hdv1 : y 0 + y 2 + (z 0 1 + z 1 1 + z 2 1) ≤ 1 := by
    have h := hstar5 v₁ v₂ v₀ u₀ u₁ u₂ hv12 hv10 hv1u0 hv1u1 hv1u2
      hv20 hv2u0 hv2u1 hv2u2 hv0u0 hv0u1 hv0u2 hu01 hu02 hu12
    simp [y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₀ v₁, statePauliGram_symm ρ u₀ v₁,
      statePauliGram_symm ρ u₁ v₁, statePauliGram_symm ρ u₂ v₁]
    exact h
  have hdv2 : y 0 + y 1 + (z 0 2 + z 1 2 + z 2 2) ≤ 1 := by
    have h := hstar5 v₂ v₁ v₀ u₀ u₁ u₂ hv21 hv20 hv2u0 hv2u1 hv2u2
      hv10 hv1u0 hv1u1 hv1u2 hv0u0 hv0u1 hv0u2 hu01 hu02 hu12
    simp [y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₁ v₂, statePauliGram_symm ρ u₀ v₂,
      statePauliGram_symm ρ u₁ v₂, statePauliGram_symm ρ u₂ v₂]
    exact h
  have htri_gen : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      sdpEdgeExcess (statePauliGram ρ a b) +
        sdpEdgeExcess (statePauliGram ρ b c) +
        sdpEdgeExcess (statePauliGram ρ a c) ≤ 1 :=
    fun a b c hab hbc hac =>
      (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b c hab hbc hac).2.2.2.2.2
  have htriX : x 0 + x 1 + x 2 ≤ 1 := by
    have h := htri_gen u₀ u₁ u₂ hu01 hu12 hu02
    simp [x, prismXSrc, prismXDst]; rw [statePauliGram_symm ρ u₂ u₀]; linarith
  have htriY : y 0 + y 1 + y 2 ≤ 1 := by
    have h := htri_gen v₀ v₁ v₂ hv01 hv12 hv02
    simp [y, prismXSrc, prismXDst]; rw [statePauliGram_symm ρ v₂ v₀]; linarith
  have htri_u : ∀ j : Fin 3,
      x 0 + z 1 j + z 2 j ≤ 1 ∧ x 1 + z 2 j + z 0 j ≤ 1 ∧ x 2 + z 0 j + z 1 j ≤ 1 := by
    intro j
    fin_cases j <;> simp [x, z, prismXSrc, prismXDst, prismZSrc]
    · exact ⟨by linarith [htri_gen u₁ u₂ v₀ hu12 hu2v0 hu1v0],
        by linarith [htri_gen u₂ u₀ v₀ hu20 hu0v0 hu2v0],
        by linarith [htri_gen u₀ u₁ v₀ hu01 hu1v0 hu0v0]⟩
    · exact ⟨by linarith [htri_gen u₁ u₂ v₁ hu12 hu2v1 hu1v1],
        by linarith [htri_gen u₂ u₀ v₁ hu20 hu0v1 hu2v1],
        by linarith [htri_gen u₀ u₁ v₁ hu01 hu1v1 hu0v1]⟩
    · exact ⟨by linarith [htri_gen u₁ u₂ v₂ hu12 hu2v2 hu1v2],
        by linarith [htri_gen u₂ u₀ v₂ hu20 hu0v2 hu2v2],
        by linarith [htri_gen u₀ u₁ v₂ hu01 hu1v2 hu0v2]⟩
  have htri_v : ∀ i : Fin 3,
      y 0 + z i 1 + z i 2 ≤ 1 ∧ y 1 + z i 2 + z i 0 ≤ 1 ∧ y 2 + z i 0 + z i 1 ≤ 1 := by
    intro i
    fin_cases i <;> simp [y, z, prismXSrc, prismXDst, prismZSrc]
    · refine ⟨?_, ?_, ?_⟩
      · have h := htri_gen u₀ v₁ v₂ hu0v1 hv12 hu0v2; linarith
      · have h := htri_gen u₀ v₂ v₀ hu0v2 hv20 hu0v0; linarith
      · have h := htri_gen u₀ v₀ v₁ hu0v0 hv01 hu0v1; linarith
    · refine ⟨?_, ?_, ?_⟩
      · have h := htri_gen u₁ v₁ v₂ hu1v1 hv12 hu1v2; linarith
      · have h := htri_gen u₁ v₂ v₀ hu1v2 hv20 hu1v0; linarith
      · have h := htri_gen u₁ v₀ v₁ hu1v0 hv01 hu1v1; linarith
    · refine ⟨?_, ?_, ?_⟩
      · have h := htri_gen u₂ v₁ v₂ hu2v1 hv12 hu2v2; linarith
      · have h := htri_gen u₂ v₂ v₀ hu2v2 hv20 hu2v0; linarith
      · have h := htri_gen u₂ v₀ v₁ hu2v0 hv01 hu2v1; linarith
  have hk5_X0 : (x 0 + x 1 + x 2) + y 0 + (z 0 1 + z 1 1 + z 2 1) + (z 0 2 + z 1 2 + z 2 2) ≤ 2 :=
    k5Subgraph_k6_bound hu01 hu02 hu12 hu0v1 hu0v2 hu1v1 hu1v2 hu2v1 hu2v2 hv12 hρ htr
  have hk5_X1 : (x 0 + x 1 + x 2) + y 1 + (z 0 0 + z 1 0 + z 2 0) + (z 0 2 + z 1 2 + z 2 2) ≤ 2 := by
    have h := k5Subgraph_k6_bound hu01 hu02 hu12 hu0v2 hu0v0 hu1v2 hu1v0 hu2v2 hu2v0 hv20 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]; linarith
  have hk5_X2 : (x 0 + x 1 + x 2) + y 2 + (z 0 0 + z 1 0 + z 2 0) + (z 0 1 + z 1 1 + z 2 1) ≤ 2 := by
    have h := k5Subgraph_k6_bound hu01 hu02 hu12 hu0v0 hu0v1 hu1v0 hu1v1 hu2v0 hu2v1 hv01 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]; linarith
  have hk5_Y0 : (y 0 + y 1 + y 2) + x 0 + (z 1 0 + z 1 1 + z 1 2) + (z 2 0 + z 2 1 + z 2 2) ≤ 2 := by
    have h := k5Subgraph_k6_bound hv01 hv02 hv12 hv0u1 hv0u2 hv1u1 hv1u2 hv2u1 hv2u2 hu12 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₀ u₁, statePauliGram_symm ρ v₁ u₁, statePauliGram_symm ρ v₂ u₁,
      statePauliGram_symm ρ v₀ u₂, statePauliGram_symm ρ v₁ u₂, statePauliGram_symm ρ v₂ u₂] at h
    linarith
  have hk5_Y1 : (y 0 + y 1 + y 2) + x 1 + (z 0 0 + z 0 1 + z 0 2) + (z 2 0 + z 2 1 + z 2 2) ≤ 2 := by
    have h := k5Subgraph_k6_bound hv01 hv02 hv12 hv0u2 hv0u0 hv1u2 hv1u0 hv2u2 hv2u0 hu20 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₀ u₂, statePauliGram_symm ρ v₁ u₂, statePauliGram_symm ρ v₂ u₂,
      statePauliGram_symm ρ v₀ u₀, statePauliGram_symm ρ v₁ u₀, statePauliGram_symm ρ v₂ u₀] at h
    linarith
  have hk5_Y2 : (y 0 + y 1 + y 2) + x 2 + (z 0 0 + z 0 1 + z 0 2) + (z 1 0 + z 1 1 + z 1 2) ≤ 2 := by
    have h := k5Subgraph_k6_bound hv01 hv02 hv12 hv0u0 hv0u1 hv1u0 hv1u1 hv2u0 hv2u1 hu01 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₀ u₀, statePauliGram_symm ρ v₁ u₀, statePauliGram_symm ρ v₂ u₀,
      statePauliGram_symm ρ v₀ u₁, statePauliGram_symm ρ v₁ u₁, statePauliGram_symm ρ v₂ u₁] at h
    linarith
  have hz_sum :
      (∑ i : Fin 3, ∑ j : Fin 3, z i j) =
        (z 0 0 + z 0 1 + z 0 2) + (z 1 0 + z 1 1 + z 1 2) + (z 2 0 + z 2 1 + z 2 2) := by
    simp only [Fin.sum_univ_three]
  have hS_card : S.card = 6 := by
    dsimp [S]
    have h0 : u₀ ∉ ({u₁, u₂, v₀, v₁, v₂} : Finset V) := by
      simp [hu01, hu02, hu0v0, hu0v1, hu0v2]
    have h1 : u₁ ∉ ({u₂, v₀, v₁, v₂} : Finset V) := by
      simp [hu12, hu1v0, hu1v1, hu1v2]
    have h2 : u₂ ∉ ({v₀, v₁, v₂} : Finset V) := by
      simp [hu2v0, hu2v1, hu2v2]
    have h3 : v₀ ∉ ({v₁, v₂} : Finset V) := by
      simp [hv01, hv02]
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3,
      Finset.card_pair hv12]
  have hclique := (cliqueHamiltonian_density_energy_bounds_and_monogamy hρ htr S).1
  rw [hS_card] at hclique
  refine ⟨⟨hx0, hy0, hz0⟩, ⟨⟨hdu0, hdu1, hdu2⟩, ⟨hdv0, hdv1, hdv2⟩⟩,
    ⟨⟨htriX, htriY⟩, htri_u, htri_v⟩,
    ⟨⟨hk5_X0, hk5_X1, hk5_X2⟩, ⟨hk5_Y0, hk5_Y1, hk5_Y2⟩⟩,
    ⟨by linarith, by linarith, by linarith, hS_card, hclique.1, by linarith [hclique.2]⟩⟩

/-- Source vertex map `book4Src a b u₀ u₁ u₂ u₃ : Fin 9 → V` for the 9-edge 4-page book graph
`B_4(a, b; u₀, u₁, u₂, u₃) = K_2(a, b) ∨ K̄_4(u₀, u₁, u₂, u₃)`:
- Edge `0`: spine edge `(a, b)`;
- Edges `1, 2, 3, 4`: star edges `(a, u₀), (a, u₁), (a, u₂), (a, u₃)` centered at `a`;
- Edges `5, 6, 7, 8`: star edges `(b, u₀), (b, u₁), (b, u₂), (b, u₃)` centered at `b`. -/
def book4Src {V : Type*} (a b _u₀ _u₁ _u₂ _u₃ : V) (i : Fin 9) : V :=
  match i.val with
  | 0 => a
  | 1 => a
  | 2 => a
  | 3 => a
  | 4 => a
  | _ => b

/-- Destination vertex map `book4Dst a b u₀ u₁ u₂ u₃ : Fin 9 → V` for the 9-edge 4-page book graph
`B_4(a, b; u₀, u₁, u₂, u₃)`. -/
def book4Dst {V : Type*} (_a b u₀ u₁ u₂ u₃ : V) (i : Fin 9) : V :=
  match i.val with
  | 0 => b
  | 1 => u₀
  | 2 => u₁
  | 3 => u₂
  | 4 => u₃
  | 5 => u₀
  | 6 => u₁
  | 7 => u₂
  | _ => u₃

/-- Assembled 9-edge weight/excess vector `book4EdgeVec eab p q : Fin 9 → ℝ` on
`B_4(a, b; u₀, u₁, u₂, u₃)`. -/
def book4EdgeVec (eab : ℝ) (p q : Fin 4 → ℝ) (i : Fin 9) : ℝ :=
  match i.val with
  | 0 => eab
  | 1 => p 0
  | 2 => p 1
  | 3 => p 2
  | 4 => p 3
  | 5 => q 0
  | 6 => q 1
  | 7 => q 2
  | _ => q 3

/-- Greedy page-3 peeling weights `book4Alpha p q : Fin 3 → ℝ` on an ordered 4-page book. -/
def book4Alpha (p q : Fin 4 → ℝ) (k : Fin 3) : ℝ :=
  let a0 := min (p 0) (q 3)
  let a1 := min (p 1) (q 3 - a0)
  let a2 := min (p 2) (q 3 - a0 - a1)
  match k.val with
  | 0 => a0
  | 1 => a1
  | _ => a2

/-- Residual 3-page vector `book4Rem p q : Fin 3 → ℝ` after greedy page-3 peeling. -/
def book4Rem (p q : Fin 4 → ℝ) (k : Fin 3) : ℝ :=
  match k.val with
  | 0 => p 0 - book4Alpha p q 0
  | 1 => p 1 - book4Alpha p q 1
  | _ => p 2 - book4Alpha p q 2

/-- Index type `Book4OrderedIdx` for the 22 matchings of an ordered 4-page book (`14 + 3 + 3 + 2`). -/
abbrev Book4OrderedIdx : Type := Fin 14 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 2

/-- Candidate matching family `book4OrderedCand a b u₀ u₁ u₂ u₃ : Book4OrderedIdx → List (V × V)`
for an ordered 4-page book `B_4(a, b; u₀, u₁, u₂, u₃)`. -/
def book4OrderedCand {V : Type*} (a b u₀ u₁ u₂ u₃ : V) (j : Book4OrderedIdx) : List (V × V) :=
  match j with
  | Sum.inl j14 => bookCand a b u₀ u₁ u₂ j14
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => [(a, u₀), (b, u₃)]
      | 1 => [(a, u₁), (b, u₃)]
      | _ => [(a, u₂), (b, u₃)]
  | Sum.inr (Sum.inr (Sum.inl k)) =>
      match k.val with
      | 0 => [(a, u₃), (b, u₀)]
      | 1 => [(a, u₃), (b, u₁)]
      | _ => [(a, u₃), (b, u₂)]
  | Sum.inr (Sum.inr (Sum.inr s)) =>
      match s.val with
      | 0 => [(a, u₃)]
      | _ => [(b, u₃)]

/-- Closed-form 22-matching convex weight distribution
`book4OrderedWeights eab p q : Book4OrderedIdx → ℝ` on an ordered 4-page book. -/
def book4OrderedWeights (eab : ℝ) (p q : Fin 4 → ℝ) (j : Book4OrderedIdx) : ℝ :=
  let α := book4Alpha p q
  let β := book4Alpha q p
  let p' := book4Rem p q
  let q' := book4Rem q p
  let eab' := eab + p 3 + q 3
  match j with
  | Sum.inl j14 =>
      if j14.val = 6 then eab else bookPolytopeWeights eab' p' q' j14
  | Sum.inr (Sum.inl k) => α k
  | Sum.inr (Sum.inr (Sum.inl k)) => β k
  | Sum.inr (Sum.inr (Sum.inr s)) =>
      match s.val with
      | 0 => p 3 - (β 0 + β 1 + β 2)
      | _ => q 3 - (α 0 + α 1 + α 2)

private theorem book4Alpha_properties
    (eab : ℝ) (p q : Fin 4 → ℝ)
    (hp : ∀ i : Fin 4, 0 ≤ p i)
    (hq3 : 0 ≤ q 3)
    (hdeg_a : eab + p 0 + p 1 + p 2 + p 3 ≤ 1)
    (htri3 : eab + p 3 + q 3 ≤ 1) :
    (∀ k : Fin 3, 0 ≤ book4Alpha p q k) ∧
      (∀ k : Fin 3, 0 ≤ book4Rem p q k) ∧
      0 ≤ q 3 - (book4Alpha p q 0 + book4Alpha p q 1 + book4Alpha p q 2) ∧
      (eab + p 3 + q 3) + book4Rem p q 0 + book4Rem p q 1 + book4Rem p q 2 ≤ 1 := by
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  have ha0_nonneg : 0 ≤ min (p 0) (q 3) := le_min hp0 hq3
  have ha0_le_p0 : min (p 0) (q 3) ≤ p 0 := min_le_left _ _
  have ha0_le_q3 : min (p 0) (q 3) ≤ q 3 := min_le_right _ _
  have ha1_nonneg : 0 ≤ min (p 1) (q 3 - min (p 0) (q 3)) := le_min hp1 (by linarith)
  have ha1_le_p1 : min (p 1) (q 3 - min (p 0) (q 3)) ≤ p 1 := min_le_left _ _
  have ha1_le_rem : min (p 1) (q 3 - min (p 0) (q 3)) ≤ q 3 - min (p 0) (q 3) := min_le_right _ _
  have ha2_nonneg : 0 ≤ min (p 2) (q 3 - min (p 0) (q 3) - min (p 1) (q 3 - min (p 0) (q 3))) :=
    le_min hp2 (by linarith)
  have ha2_le_p2 : min (p 2) (q 3 - min (p 0) (q 3) - min (p 1) (q 3 - min (p 0) (q 3))) ≤ p 2 :=
    min_le_left _ _
  have ha2_le_rem :
      min (p 2) (q 3 - min (p 0) (q 3) - min (p 1) (q 3 - min (p 0) (q 3))) ≤
        q 3 - min (p 0) (q 3) - min (p 1) (q 3 - min (p 0) (q 3)) :=
    min_le_right _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp [book4Alpha] <;> assumption
  · intro k; fin_cases k <;> simp [book4Rem, book4Alpha] <;> linarith
  · simp [book4Alpha]; linarith
  · simp [book4Rem, book4Alpha]
    rcases min_cases (p 0) (q 3) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases min_cases (p 1) (q 3 - min (p 0) (q 3)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases (p 2) (q 3 - min (p 0) (q 3) - min (p 1) (q 3 - min (p 0) (q 3))) with
      ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    linarith

set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem book4Ordered_closedForm_matching_decomposition
    {V : Type*} [DecidableEq V]
    {a b u₀ u₁ u₂ u₃ : V}
    (hab : a ≠ b) (hau0 : a ≠ u₀) (hau1 : a ≠ u₁) (hau2 : a ≠ u₂) (hau3 : a ≠ u₃)
    (hbu0 : b ≠ u₀) (hbu1 : b ≠ u₁) (hbu2 : b ≠ u₂) (hbu3 : b ≠ u₃)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (eab : ℝ) (p q : Fin 4 → ℝ) :
    (∀ j : Book4OrderedIdx, IsValidMatching (book4OrderedCand a b u₀ u₁ u₂ u₃ j)) ∧
      (∀ (j : Book4OrderedIdx) (i : Fin 9),
        (book4Dst a b u₀ u₁ u₂ u₃ i, book4Src a b u₀ u₁ u₂ u₃ i) ∉
          book4OrderedCand a b u₀ u₁ u₂ u₃ j) ∧
      ((0 ≤ eab ∧ (∀ i : Fin 4, 0 ≤ p i) ∧ (∀ i : Fin 4, 0 ≤ q i) ∧
        eab + p 0 + p 1 + p 2 + p 3 ≤ 1 ∧
        eab + q 0 + q 1 + q 2 + q 3 ≤ 1 ∧
        (∀ i : Fin 4, eab + p i + q i ≤ 1) ∧
        (p 1 + q 1) + (p 3 + q 3) ≤ 1 - eab ∧
        (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab) →
        (∀ j : Book4OrderedIdx, 0 ≤ book4OrderedWeights eab p q j) ∧
          (∑ j : Book4OrderedIdx, book4OrderedWeights eab p q j) = 1) ∧
      (∀ i : Fin 9,
        (∑ j : Book4OrderedIdx,
          book4OrderedWeights eab p q j *
            (if (book4Src a b u₀ u₁ u₂ u₃ i, book4Dst a b u₀ u₁ u₂ u₃ i) ∈
                book4OrderedCand a b u₀ u₁ u₂ u₃ j
              then (1 : ℝ) else 0)) = book4EdgeVec eab p q i) := by
  have hba := hab.symm
  have hu0a := hau0.symm; have hu1a := hau1.symm; have hu2a := hau2.symm; have hu3a := hau3.symm
  have hu0b := hbu0.symm; have hu1b := hbu1.symm; have hu2b := hbu2.symm; have hu3b := hbu3.symm
  have hu10 := hu01.symm; have hu20 := hu02.symm; have hu30 := hu03.symm
  have hu21 := hu12.symm; have hu31 := hu13.symm; have hu32 := hu23.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rcases j with j14 | (k | (k | s))
    · fin_cases j14 <;>
      { dsimp [book4OrderedCand, bookCand, IsValidMatching, matchingVertices]
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_self, and_self, not_false_eq_true,
          hab, hau0, hau1, hau2, hbu0, hbu1, hbu2, hu01, hu02, hu12,
          hu0b, hu1b, hu2b, hu10, hu20, hu21] }
    · fin_cases k <;>
      { dsimp [book4OrderedCand, IsValidMatching, matchingVertices]
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_self, and_self, not_false_eq_true,
          hab, hau0, hau1, hau2, hau3, hbu0, hbu1, hbu2, hbu3, hu03, hu13, hu23,
          hu0b, hu1b, hu2b, hu3b, hu30, hu31, hu32] }
    · fin_cases k <;>
      { dsimp [book4OrderedCand, IsValidMatching, matchingVertices]
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_self, and_self, not_false_eq_true,
          hab, hau0, hau1, hau2, hau3, hbu0, hbu1, hbu2, hbu3, hu03, hu13, hu23,
          hu0b, hu1b, hu2b, hu3b, hu30, hu31, hu32] }
    · fin_cases s <;>
      { dsimp [book4OrderedCand, IsValidMatching, matchingVertices]
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_self, and_self, not_false_eq_true, hau3, hbu3] }
  · intro j i
    rcases j with j14 | (k | (k | s)) <;>
    (try fin_cases j14) <;>
    (try fin_cases k) <;>
    (try fin_cases s) <;>
    fin_cases i <;>
    { dsimp [book4OrderedCand, bookCand, book4Src, book4Dst]
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        or_self, and_self, and_false, and_true, false_and, not_false_eq_true,
        hab, hau0, hau1, hau2, hau3, hbu0, hbu1, hbu2, hbu3,
        hba, hu0a, hu1a, hu2a, hu3a, hu0b, hu1b, hu2b, hu3b] }
  · rintro ⟨heab, hp, hq, hdeg_a, hdeg_b, htri, hpair13, hpair23⟩
    have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
    have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3
    have htr0 := htri 0; have htr1 := htri 1; have htr2 := htri 2; have htr3 := htri 3
    have hα := book4Alpha_properties eab p q hp hq3 hdeg_a htr3
    have hβ := book4Alpha_properties eab q p hq hp3 hdeg_b (by linarith)
    set p' := book4Rem p q
    set q' := book4Rem q p
    set eab' := eab + p 3 + q 3
    have htri'_0 : eab' + p' 0 + q' 0 ≤ 1 := by
      simp [eab', p', q', book4Rem, book4Alpha]
      rcases min_cases (p 0) (q 3) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases min_cases (q 0) (p 3) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      linarith
    have htri'_1 : eab' + p' 1 + q' 1 ≤ 1 := by
      have ha1 := hα.1 1
      have hb1 := hβ.1 1
      simp [eab', p', q', book4Rem] at ha1 hb1 ⊢
      linarith
    have htri'_2 : eab' + p' 2 + q' 2 ≤ 1 := by
      have ha2 := hα.1 2
      have hb2 := hβ.1 2
      simp [eab', p', q', book4Rem] at ha2 hb2 ⊢
      linarith
    have hb3 := bookPolytopeWeights_nonneg_and_sum eab' p' q'
      (by linarith) hα.2.1 hβ.2.1 hα.2.2.2 (by dsimp [eab']; linarith [hβ.2.2.2])
      htri'_0 htri'_1 htri'_2
    refine ⟨?_, ?_⟩
    · intro j
      rcases j with j14 | (k | (k | s))
      · dsimp [book4OrderedWeights]
        split_ifs
        · exact heab
        · exact hb3.2.2.2.2.1 j14
      · exact hα.1 k
      · exact hβ.1 k
      · fin_cases s <;> dsimp [book4OrderedWeights]
        · exact hβ.2.2.1
        · exact hα.2.2.1
    · simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [book4OrderedWeights, bookPolytopeWeights, bookM00, eab'] <;> ring
  · intro i
    fin_cases i <;>
    { simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      dsimp [book4Src, book4Dst, book4OrderedCand, bookCand, book4OrderedWeights,
        bookPolytopeWeights, book4EdgeVec, book4Rem]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
        hab, hau0, hau1, hau2, hau3, hbu0, hbu1, hbu2, hbu3,
        hu01, hu02, hu03, hu12, hu13, hu23,
        hba, hu0b, hu1b, hu2b, hu3b, hu10, hu20, hu30, hu21, hu31, hu32]
      ring }

/-- Active Klein-four (`V_4`) regime selector `book4Regime eab p q : Fin 4` on `B_4`. -/
def book4Regime (eab : ℝ) (p q : Fin 4 → ℝ) : Fin 4 :=
  if (p 1 + q 1) + (p 3 + q 3) ≤ 1 - eab ∧ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab then 0
  else if (p 1 + q 1) + (p 3 + q 3) ≤ 1 - eab then 1
  else if (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab then 2
  else 3

/-- Unified matching index type `Book4MatchingIdx` for the 4-page book `B_4` (`Fin 4 × Book4OrderedIdx`). -/
abbrev Book4MatchingIdx : Type := Fin 4 × Book4OrderedIdx

/-- Candidate matching family `book4Cand a b u₀ u₁ u₂ u₃ : Book4MatchingIdx → List (V × V)`
across the 4 Klein-four (`V_4`) page involutions of `B_4(a, b; u₀, u₁, u₂, u₃)`. -/
def book4Cand {V : Type*} (a b u₀ u₁ u₂ u₃ : V) (m : Book4MatchingIdx) : List (V × V) :=
  match m.1.val with
  | 0 => book4OrderedCand a b u₀ u₁ u₂ u₃ m.2
  | 1 => book4OrderedCand a b u₂ u₃ u₀ u₁ m.2
  | 2 => book4OrderedCand a b u₁ u₀ u₃ u₂ m.2
  | _ => book4OrderedCand a b u₃ u₂ u₁ u₀ m.2

/-- Closed-form Klein-four (`V_4`) + page-peeling weight distribution
`book4PolytopeWeights eab p q : Book4MatchingIdx → ℝ` on `B_4`. -/
def book4PolytopeWeights (eab : ℝ) (p q : Fin 4 → ℝ) (m : Book4MatchingIdx) : ℝ :=
  if m.1 = book4Regime eab p q then
    match m.1.val with
    | 0 => book4OrderedWeights eab p q m.2
    | 1 => book4OrderedWeights eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1] m.2
    | 2 => book4OrderedWeights eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2] m.2
    | _ => book4OrderedWeights eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0] m.2
  else 0

private theorem sum_book4MatchingIdx_ite (r₀ : Fin 4) (g : Fin 4 → Book4OrderedIdx → ℝ) :
    (∑ m : Book4MatchingIdx, (if m.1 = r₀ then g m.1 m.2 else 0)) =
      ∑ j : Book4OrderedIdx, g r₀ j := by
  rw [Fintype.sum_prod_type]
  fin_cases r₀ <;>
    { rw [Fin.sum_univ_four]
      simp }

/-- **`G149` (Closed-Form Klein-Four Peeling Decomposition and Unconditional Quantum Approximation
on the 4-Page Book Graph `B_4 = K_2 ∨ K̄_4` and `K_{2, 4}`)**:
For any 6 pairwise distinct vertices `a, b, u₀, u₁, u₂, u₃ ∈ V`:
1. For any `eab : ℝ` and `p q : Fin 4 → ℝ` satisfying `0 ≤ eab`, `∀ i, 0 ≤ p i`, `∀ i, 0 ≤ q i`,
   the two 5-leaf star degree bounds `eab + p 0 + p 1 + p 2 + p 3 ≤ 1` and
   `eab + q 0 + q 1 + q 2 + q 3 ≤ 1`, and the four page-triangle bounds `∀ i, eab + p i + q i ≤ 1`:
   - `eab + (p 0 + p 1 + p 2 + p 3) + (q 0 + q 1 + q 2 + q 3) ≤ 2`,
   - every `book4Cand a b u₀ u₁ u₂ u₃ m` is a valid matching with no reversed edges,
   - `∀ m : Book4MatchingIdx, 0 ≤ book4PolytopeWeights eab p q m` and
     `(∑ m : Book4MatchingIdx, book4PolytopeWeights eab p q m) = 1`,
   - exact 9-edge marginal reconstruction:
     `∀ e : Fin 9, (∑ m : Book4MatchingIdx, book4PolytopeWeights eab p q m * 1_{(src e, dst e) ∈ book4Cand m}) = book4EdgeVec eab p q e`;
2. Consequently, for any non-negative edge weights `w : Fin 9 → ℝ` (`0 ≤ w e`) on `B_4` (including
   `K_{2, 4}` when `w 0 = 0`), any physical `n`-qubit reference density matrix `ρ_ref`
   (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K` —
   **unconditionally** — the candidate family `book4Cand` and closed-form distribution
   `book4PolytopeWeights` achieve the single-sample and Best-of-`N` `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum approximation guarantee. -/
theorem fourPageBook_closedForm_matching_decomposition_and_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {a b u₀ u₁ u₂ u₃ : V}
    (hab : a ≠ b) (hau0 : a ≠ u₀) (hau1 : a ≠ u₁) (hau2 : a ≠ u₂) (hau3 : a ≠ u₃)
    (hbu0 : b ≠ u₀) (hbu1 : b ≠ u₁) (hbu2 : b ≠ u₂) (hbu3 : b ≠ u₃)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (w : Fin 9 → ℝ) (hw : ∀ e : Fin 9, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := book4Src a b u₀ u₁ u₂ u₃
    let dst := book4Dst a b u₀ u₁ u₂ u₃
    let cand := book4Cand a b u₀ u₁ u₂ u₃
    let eab_ρ := sdpEdgeExcess (statePauliGram ρ_ref a b)
    let p_ρ : Fin 4 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref a u₀),
      sdpEdgeExcess (statePauliGram ρ_ref a u₁),
      sdpEdgeExcess (statePauliGram ρ_ref a u₂),
      sdpEdgeExcess (statePauliGram ρ_ref a u₃)]
    let q_ρ : Fin 4 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref b u₀),
      sdpEdgeExcess (statePauliGram ρ_ref b u₁),
      sdpEdgeExcess (statePauliGram ρ_ref b u₂),
      sdpEdgeExcess (statePauliGram ρ_ref b u₃)]
    let dist_ρ := book4PolytopeWeights eab_ρ p_ρ q_ρ
    let j₀ : Book4MatchingIdx := (0, Sum.inl ⟨13, by decide⟩)
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ m : Book4MatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : Book4MatchingIdx) (e : Fin 9), (dst e, src e) ∉ cand m) ∧
      (∀ (eab : ℝ) (p q : Fin 4 → ℝ),
        0 ≤ eab → (∀ i : Fin 4, 0 ≤ p i) → (∀ i : Fin 4, 0 ≤ q i) →
        eab + p 0 + p 1 + p 2 + p 3 ≤ 1 →
        eab + q 0 + q 1 + q 2 + q 3 ≤ 1 →
        (∀ i : Fin 4, eab + p i + q i ≤ 1) →
        eab + (p 0 + p 1 + p 2 + p 3) + (q 0 + q 1 + q 2 + q 3) ≤ 2 ∧
          (∀ m : Book4MatchingIdx, 0 ≤ book4PolytopeWeights eab p q m) ∧
          (∑ m : Book4MatchingIdx, book4PolytopeWeights eab p q m) = 1 ∧
          (∀ e : Fin 9,
            (∑ m : Book4MatchingIdx,
              book4PolytopeWeights eab p q m *
                (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
              book4EdgeVec eab p q e)) ∧
      (eab_ρ + (p_ρ 0 + p_ρ 1 + p_ρ 2 + p_ρ 3) + (q_ρ 0 + q_ρ 1 + q_ρ 2 + q_ρ 3) ≤ 2 ∧
        (∀ m : Book4MatchingIdx, 0 ≤ dist_ρ m) ∧
        (∑ m : Book4MatchingIdx, dist_ρ m) = 1 ∧
        (∀ e : Fin 9,
          (∑ m : Book4MatchingIdx,
            dist_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ∧
        (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
            Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
        Measurable E ∧
        Integrable E (threeRowLaw (GramIndex V)) ∧
        idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) ∧
        idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
          (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
            E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
        (((1 / 4 : ℝ) * (∑ e : Fin 9, w e) ≤
            (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
          ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
            0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
            ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
            (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
              (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 9, w e) ≤ E_compiled →
            finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
              (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
                targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                  E_compiled))) := by
  intro src dst cand eab_ρ p_ρ q_ρ dist_ρ j₀ gVec E E_best
  have hu10 := hu01.symm; have hu20 := hu02.symm; have hu30 := hu03.symm
  have hu21 := hu12.symm; have hu31 := hu13.symm; have hu32 := hu23.symm
  have hord0 := book4Ordered_closedForm_matching_decomposition
    hab hau0 hau1 hau2 hau3 hbu0 hbu1 hbu2 hbu3 hu01 hu02 hu03 hu12 hu13 hu23
  have hord1 := book4Ordered_closedForm_matching_decomposition
    hab hau2 hau3 hau0 hau1 hbu2 hbu3 hbu0 hbu1 hu23 hu20 hu21 hu30 hu31 hu01
  have hord2 := book4Ordered_closedForm_matching_decomposition
    hab hau1 hau0 hau3 hau2 hbu1 hbu0 hbu3 hbu2 hu10 hu13 hu12 hu03 hu02 hu32
  have hord3 := book4Ordered_closedForm_matching_decomposition
    hab hau3 hau2 hau1 hau0 hbu3 hbu2 hbu1 hbu0 hu32 hu31 hu30 hu21 hu20 hu10
  have hvalid : ∀ m : Book4MatchingIdx, IsValidMatching (cand m) := by
    rintro ⟨r, j⟩
    fin_cases r <;> dsimp [cand, book4Cand]
    · exact (hord0 0 (fun _ => 0) (fun _ => 0)).1 j
    · exact (hord1 0 (fun _ => 0) (fun _ => 0)).1 j
    · exact (hord2 0 (fun _ => 0) (fun _ => 0)).1 j
    · exact (hord3 0 (fun _ => 0) (fun _ => 0)).1 j
  have horient : ∀ (m : Book4MatchingIdx) (e : Fin 9), (dst e, src e) ∉ cand m := by
    rintro ⟨r, j⟩ e
    fin_cases r <;> dsimp [cand, book4Cand]
    · exact (hord0 0 (fun _ => 0) (fun _ => 0)).2.1 j e
    · fin_cases e <;>
      [ exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 0;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 3;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 4;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 1;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 2;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 7;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 8;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 5;
        exact (hord1 0 (fun _ => 0) (fun _ => 0)).2.1 j 6 ]
    · fin_cases e <;>
      [ exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 0;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 2;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 1;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 4;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 3;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 6;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 5;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 8;
        exact (hord2 0 (fun _ => 0) (fun _ => 0)).2.1 j 7 ]
    · fin_cases e <;>
      [ exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 0;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 4;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 3;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 2;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 1;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 8;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 7;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 6;
        exact (hord3 0 (fun _ => 0) (fun _ => 0)).2.1 j 5 ]
  have hpoly : ∀ (eab : ℝ) (p q : Fin 4 → ℝ),
      0 ≤ eab → (∀ i : Fin 4, 0 ≤ p i) → (∀ i : Fin 4, 0 ≤ q i) →
      eab + p 0 + p 1 + p 2 + p 3 ≤ 1 →
      eab + q 0 + q 1 + q 2 + q 3 ≤ 1 →
      (∀ i : Fin 4, eab + p i + q i ≤ 1) →
      eab + (p 0 + p 1 + p 2 + p 3) + (q 0 + q 1 + q 2 + q 3) ≤ 2 ∧
        (∀ m : Book4MatchingIdx, 0 ≤ book4PolytopeWeights eab p q m) ∧
        (∑ m : Book4MatchingIdx, book4PolytopeWeights eab p q m) = 1 ∧
        (∀ e : Fin 9,
          (∑ m : Book4MatchingIdx,
            book4PolytopeWeights eab p q m *
              (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            book4EdgeVec eab p q e) := by
    intro eab p q heab hp hq hdeg_a hdeg_b htri
    have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
    have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3
    have htr0 := htri 0; have htr1 := htri 1; have htr2 := htri 2; have htr3 := htri 3
    have hsum2 : eab + (p 0 + p 1 + p 2 + p 3) + (q 0 + q 1 + q 2 + q 3) ≤ 2 := by linarith
    -- Prove nonnegativity, sum = 1, and edge reconstruction by splitting on book4Regime
    have hcov_r : ∀ e : Fin 9,
        (∑ m : Book4MatchingIdx,
          book4PolytopeWeights eab p q m *
            (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
          book4EdgeVec eab p q e := by
      intro e
      let g_cov : Fin 4 → Book4OrderedIdx → ℝ := fun r j =>
        (match r.val with
          | 0 => book4OrderedWeights eab p q j
          | 1 => book4OrderedWeights eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1] j
          | 2 => book4OrderedWeights eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2] j
          | _ => book4OrderedWeights eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0] j) *
          (if (src e, dst e) ∈ cand (r, j) then (1 : ℝ) else 0)
      have hite :
          (∑ m : Book4MatchingIdx,
            book4PolytopeWeights eab p q m *
              (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
          ∑ m : Book4MatchingIdx,
            (if m.1 = book4Regime eab p q then g_cov m.1 m.2 else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp [book4PolytopeWeights, g_cov]
        split_ifs <;> ring
      rw [hite, sum_book4MatchingIdx_ite (book4Regime eab p q) g_cov]
      generalize book4Regime eab p q = r₀
      fin_cases r₀ <;> dsimp [g_cov, cand, book4Cand]
      · exact (hord0 eab p q).2.2.2 e
      · fin_cases e <;>
        [ exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 0;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 3;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 4;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 1;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 2;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 7;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 8;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 5;
          exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.2 6 ]
      · fin_cases e <;>
        [ exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 0;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 2;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 1;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 4;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 3;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 6;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 5;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 8;
          exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.2 7 ]
      · fin_cases e <;>
        [ exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 0;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 4;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 3;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 2;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 1;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 8;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 7;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 6;
          exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.2 5 ]
    have h_act :
        (∀ j : Book4OrderedIdx,
          0 ≤ (match (book4Regime eab p q).val with
            | 0 => book4OrderedWeights eab p q j
            | 1 => book4OrderedWeights eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1] j
            | 2 => book4OrderedWeights eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2] j
            | _ => book4OrderedWeights eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0] j)) ∧
        (∑ j : Book4OrderedIdx,
          (match (book4Regime eab p q).val with
            | 0 => book4OrderedWeights eab p q j
            | 1 => book4OrderedWeights eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1] j
            | 2 => book4OrderedWeights eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2] j
            | _ => book4OrderedWeights eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0] j)) = 1 := by
      unfold book4Regime
      split_ifs with h0 h1 h2
      · exact (hord0 eab p q).2.2.1
          ⟨heab, hp, hq, hdeg_a, hdeg_b, htri, h0.1, h0.2⟩
      · have hnot2 : ¬ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab := fun hc => h0 ⟨h1, hc⟩
        exact (hord1 eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1]).2.2.1
          ⟨heab,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            by dsimp; linarith,
            by dsimp; linarith,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            by dsimp; linarith,
            by dsimp; linarith⟩
      · exact (hord2 eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2]).2.2.1
          ⟨heab,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            by dsimp; linarith,
            by dsimp; linarith,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            by dsimp; linarith,
            by dsimp; linarith⟩
      · exact (hord3 eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0]).2.2.1
          ⟨heab,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            by dsimp; linarith,
            by dsimp; linarith,
            fun i => by fin_cases i <;> dsimp <;> assumption,
            by dsimp; linarith,
            by dsimp; linarith⟩
    refine ⟨hsum2, ?_, ?_, hcov_r⟩
    · rintro ⟨r, j⟩
      unfold book4PolytopeWeights
      split_ifs with hr
      · subst hr; exact h_act.1 j
      · exact le_refl 0
    · let g_sum : Fin 4 → Book4OrderedIdx → ℝ := fun r j =>
        match r.val with
        | 0 => book4OrderedWeights eab p q j
        | 1 => book4OrderedWeights eab ![p 2, p 3, p 0, p 1] ![q 2, q 3, q 0, q 1] j
        | 2 => book4OrderedWeights eab ![p 1, p 0, p 3, p 2] ![q 1, q 0, q 3, q 2] j
        | _ => book4OrderedWeights eab ![p 3, p 2, p 1, p 0] ![q 3, q 2, q 1, q 0] j
      change (∑ m : Book4MatchingIdx,
        if m.1 = book4Regime eab p q then g_sum m.1 m.2 else 0) = 1
      rw [sum_book4MatchingIdx_ite (book4Regime eab p q) g_sum]
      exact h_act.2
  -- Now instantiate hpoly for ρ_ref
  have heab_ρ0 : 0 ≤ eab_ρ := le_max_right _ 0
  have hp_ρ0 : ∀ i : Fin 4, 0 ≤ p_ρ i := by
    intro i; fin_cases i <;> dsimp [p_ρ] <;> exact le_max_right _ 0
  have hq_ρ0 : ∀ i : Fin 4, 0 ≤ q_ρ i := by
    intro i; fin_cases i <;> dsimp [q_ρ] <;> exact le_max_right _ 0
  have hstar5 : ∀ c v0 v1 v2 v3 v4 : V,
      c ≠ v0 → c ≠ v1 → c ≠ v2 → c ≠ v3 → c ≠ v4 →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 →
      v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
      sdpEdgeExcess (statePauliGram ρ_ref c v0) +
        sdpEdgeExcess (statePauliGram ρ_ref c v1) +
        sdpEdgeExcess (statePauliGram ρ_ref c v2) +
        sdpEdgeExcess (statePauliGram ρ_ref c v3) +
        sdpEdgeExcess (statePauliGram ρ_ref c v4) ≤ 1 := by
    intro c v0 v1 v2 v3 v4 hc0 hc1 hc2 hc3 hc4 h01' h02' h03' h04' h12' h13' h14' h23' h24' h34'
    have hmem : c ∉ ({v0, v1, v2, v3, v4} : Finset V) := by simp [hc0, hc1, hc2, hc3, hc4]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({v0, v1, v2, v3, v4} : Finset V) hmem
    have n0 : v0 ∉ ({v1, v2, v3, v4} : Finset V) := by simp [h01', h02', h03', h04']
    have n1 : v1 ∉ ({v2, v3, v4} : Finset V) := by simp [h12', h13', h14']
    have n2 : v2 ∉ ({v3, v4} : Finset V) := by simp [h23', h24']
    rw [Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2,
      Finset.sum_pair h34'] at hst
    linarith
  have hdeg_a_ρ : eab_ρ + p_ρ 0 + p_ρ 1 + p_ρ 2 + p_ρ 3 ≤ 1 :=
    hstar5 a b u₀ u₁ u₂ u₃ hab hau0 hau1 hau2 hau3
      hbu0 hbu1 hbu2 hbu3 hu01 hu02 hu03 hu12 hu13 hu23
  have hdeg_b_ρ : eab_ρ + q_ρ 0 + q_ρ 1 + q_ρ 2 + q_ρ 3 ≤ 1 := by
    have h := hstar5 b a u₀ u₁ u₂ u₃ hab.symm hbu0 hbu1 hbu2 hbu3
      hau0 hau1 hau2 hau3 hu01 hu02 hu03 hu12 hu13 hu23
    dsimp [eab_ρ, q_ρ]
    rw [statePauliGram_symm ρ_ref b a] at h
    exact h
  have htri_ρ : ∀ i : Fin 4, eab_ρ + p_ρ i + q_ρ i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [eab_ρ, p_ρ, q_ρ]
    · have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₀ hab hbu0 hau0).2.2.2.2.2
      linarith
    · have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₁ hab hbu1 hau1).2.2.2.2.2
      linarith
    · have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₂ hab hbu2 hau2).2.2.2.2.2
      linarith
    · have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₃ hab hbu3 hau3).2.2.2.2.2
      linarith
  obtain ⟨hsum2_ρ, hp0, hp1, hcov_eq⟩ := hpoly eab_ρ p_ρ q_ρ
    heab_ρ0 hp_ρ0 hq_ρ0 hdeg_a_ρ hdeg_b_ρ htri_ρ
  have hne : ∀ e : Fin 9, src e ≠ dst e := by
    intro e
    fin_cases e <;> dsimp [src, dst, book4Src, book4Dst]
    · exact hab
    · exact hau0
    · exact hau1
    · exact hau2
    · exact hau3
    · exact hbu0
    · exact hbu1
    · exact hbu2
    · exact hbu3
  have hcov_exact : ∀ e : Fin 9,
      (∑ m : Book4MatchingIdx,
        dist_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e
    rw [hcov_eq e]
    fin_cases e <;> rfl
  have hcov_le : ∀ e : Fin 9,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ m : Book4MatchingIdx, dist_ρ m * (if (src e, dst e) ∈ cand m then 1 else 0) := by
    intro e; exact le_of_eq (hcov_exact e).symm
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient dist_ρ hp0 hp1 hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient dist_ρ hp0 hp1 hcov_le k₀
  exact ⟨hvalid, horient, hpoly,
    ⟨hsum2_ρ, hp0, hp1, hcov_exact, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩⟩

/-- **`G150` (Master Round 14 Summary: Parametric Triangle Jordan Idempotents, Unconditional
7-Cycle `C_7` Spectral & Matching Polytope Approximation, Triple-Roofed Heptagon, Complete
6-Vertex `K_6` Edmonds Constraints, and 4-Page Book `B_4` / `K_{2, 4}` Approximation)**:
Unites the parametric triangle Jordan operator identity (`G143`), the universal odd-cycle spectral
bound (`G144`), the unconditional 7-cycle spectral bound `E_cycle ≤ 189 / 38 < 5`, odd-set bound
`∑ x_i ≤ 3`, and 29-matching quantum approximation (`G145`–`G146`), the unconditional 10-edge
triple-roofed heptagon bound (`G147`), the complete 6-vertex `K_6` Edmonds constraints (`G148`),
and the unconditional 4-page book `B_4` / `K_{2, 4}` quantum approximation (`G149`). -/
theorem sevenCycleUnconditional_and_sixVertex_master_summary
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    (w_c7 : Fin 7 → ℝ) (hw_c7 : ∀ e : Fin 7, 0 ≤ w_c7 e)
    (w_b4 : Fin 9 → ℝ) (hw_b4 : ∀ e : Fin 9, 0 ≤ w_b4 e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let E_c7 := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ_ref)).re
    let src_c7 := c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let dst_c7 := c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let cand_c7 := c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let x_c7 : Fin 7 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src_c7 e) (dst_c7 e))
    let p_c7 := c7PolytopeWeights x_c7
    let j₀_c7 : C7MatchingIdx := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    let src_b4 := book4Src v₀ v₁ v₂ v₃ v₄ v₅
    let dst_b4 := book4Dst v₀ v₁ v₂ v₃ v₄ v₅
    let cand_b4 := book4Cand v₀ v₁ v₂ v₃ v₄ v₅
    let j₀_b4 : Book4MatchingIdx := (0, Sum.inl ⟨13, by decide⟩)
    let gVec := statePauliGramVec hρ
    let E_sample_c7 := sampleQuantumHybridEnergy w_c7 src_c7 dst_c7 cand_c7 j₀_c7 gVec
    let E_best_c7 := bestOfBatchQuantumEnergy w_c7 src_c7 dst_c7 cand_c7 j₀_c7 gVec k₀
    let E_sample_b4 := sampleQuantumHybridEnergy w_b4 src_b4 dst_b4 cand_b4 j₀_b4 gVec
    let E_best_b4 := bestOfBatchQuantumEnergy w_b4 src_b4 dst_b4 cand_b4 j₀_b4 gVec k₀
    (0 ≤ E_c7 ∧ E_c7 ≤ 189 / 38 ∧ E_c7 < 5) ∧
      (∑ i : Fin 7, x_c7 i) ≤ 3 ∧
      (∀ j : C7MatchingIdx, 0 ≤ p_c7 j) ∧
      (∑ j : C7MatchingIdx, p_c7 j) = 1 ∧
      (∀ e : Fin 7,
        (∑ j : C7MatchingIdx,
          p_c7 j * (if (src_c7 e, dst_c7 e) ∈ cand_c7 j then (1 : ℝ) else 0)) = x_c7 e) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_c7 src_c7 dst_c7 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          E_sample_c7 Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_c7 src_c7 dst_c7 * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best_c7 Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_b4 src_b4 dst_b4 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          E_sample_b4 Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_b4 src_b4 dst_b4 * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best_b4 Z_batch ∂(batchThreeRowLaw K (GramIndex V))) := by
  intro E_c7 src_c7 dst_c7 cand_c7 x_c7 p_c7 j₀_c7
    src_b4 dst_b4 cand_b4 j₀_b4 gVec E_sample_c7 E_best_c7 E_sample_b4 E_best_b4
  have hg145 := sevenCycle_unconditional_spectral_and_oddSet_bounds
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 hρ htr
  have hg146 := sevenCycle_unconditional_quantum_approximation_and_disjoint_union
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    w_c7 hw_c7 hρ htr k₀
  have hg149 := fourPageBook_closedForm_matching_decomposition_and_quantum_approximation
    h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    w_b4 hw_b4 hρ htr k₀
  exact ⟨hg145.2.1.1, hg146.1, hg146.2.2.2.1, hg146.2.2.2.2.1, hg146.2.2.2.2.2.1,
    hg146.2.2.2.2.2.2.2.2.2.1, hg146.2.2.2.2.2.2.2.2.2.2.1,
    hg149.2.2.2.2.2.2.2.2.2.2.1, hg149.2.2.2.2.2.2.2.2.2.2.2.1⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex

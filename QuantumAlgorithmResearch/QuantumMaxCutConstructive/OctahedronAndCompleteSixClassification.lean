import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveWheelAndSixVertexClassification
set_option backward.isDefEq.respectTransparency false
/-!
# 1-Sum Cut-Vertex Coupling, Complete Tripartite `K_{1,2,3}` and Split Graph `K_3 ∨ K̄_3` Classification, Ramsey `R(3,3) = 6` Zero-Triangle Reduction, and Unconditional Quantum Approximation on `K_6` and the Octahedron `K_{2,2,2}` (`G159`–`G166`)

This module advances the constructive Quantum Max-Cut hierarchy with
Round 16 (`G159`–`G166`), establishing the general 1-sum / cut-vertex matching-polytope coupling
for graphs sharing a cut-vertex and completing the unconditional `idealRatio = 7679 / 12500` and
`finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum-state-to-quantum-state
approximation across the entire 6-vertex graph hierarchy (`K_{1,2,3}`, `K_3 ∨ K̄_3`, the 12-edge
regular octahedron `O_6 = K_{2,2,2}`, `K_5 + e`, and the 15-edge complete graph `K_6`):

1. **1-Sum / Cut-Vertex Matching-Polytope Coupling and Marginal Preservation (`G159`)**:
   - Constructs the closed-form 1-sum coupling `cutVertexWeights p₁ p₂ hit₁ hit₂` and candidate
     matching family `cutVertexCand cand₁ cand₂ hit₁ hit₂` on `J₁ × J₂`, proving matching validity,
     non-negativity, exact marginal preservation on both factors (`∑ j₂, W (j₁, j₂) = p₁ j₁` and
     `∑ j₁, W (j₁, j₂) = p₂ j₂`), unit total mass, and exact indicator expectation preservation
     whenever the cut-vertex loads satisfy `cutVertexLoad p₁ hit₁ + cutVertexLoad p₂ hit₂ ≤ 1`.
2. **General 1-Sum / Cut-Vertex Graph Composition and Quantum Approximation (`G160`)**:
   - Proves that for any two weighted graphs `E₁` and `E₂` sharing at most a single cut-vertex,
     composing their matching-hull decompositions via `cutVertexCand` and `cutVertexWeights` yields
     a valid matching-hull decomposition on `E₁ ⊕ E₂` achieving both single-sample (`threeRowLaw`)
     and multi-sample Best-of-`N` (`batchThreeRowLaw K`) `7679 / 12500` and `61431 / 100000`
     quantum-state-to-quantum-state approximation guarantees.
3. **Unconditional Quantum Approximation on `K_5 ∪_{v₀} K_3`, `K_5 ∪_{v₀} K_{1,2}`, and `K_5 + e` (`G161`)**:
   - Instantiates `G160` on the 7-vertex, 13-edge cut-vertex union `K_5 ∪_{v₀} K_3` (which includes
     the 7-vertex, 12-edge `K_5 ∪_{v₀} K_{1,2}` and the 6-vertex, 11-edge `K_5 + e` as weighted
     subgraphs), proving `cutVertexLoad p₁ k5HitZero + cutVertexLoad p₂ triHitZero ≤ 1` and the
     13-edge odd-set bound `≤ 3` unconditionally.
4. **22-Branch Triangle-Free Classification and Unconditional Quantum Approximation on `K_{1,2,3}` (`G162`)**:
   - Proves that for any physical `n`-qubit density matrix `ρ`, the 11 edge excesses of
     `K_{1,2,3} = K_1 ∨ K_{2,3}` satisfy the unconditional odd-set bound `∑ e, x_e ≤ 3` and fall
     into one of 22 triangle-free branches covered by `K_{3,3}` (`G128`), `B_4` (`G149`), and
     Twin-`C_5` (`G152`), yielding unconditional quantum approximation on `K_{1,2,3}`.
5. **Unconditional Quantum Approximation on the 12-Edge Split Graph `K_3 ∨ K̄_3 = K_6 \ E(K_3)` (`G163`)**:
   - Uses the triangle zero-excess theorem (`G114`) on the 3-clique `U` to reduce `K_3 ∨ K̄_3` to
     3 cyclic shifts of `K_{1,2,3}`, proving the unconditional 12-edge odd-set bound `≤ 3` and
     unconditional quantum approximation on `K_3 ∨ K̄_3`.
6. **Ramsey `R(3,3) = 6` Zero-Triangle Theorem and 60-Way `K_{1,2,3}` Reduction on `K_6` (`G164`)**:
   - Proves that for any physical `n`-qubit density matrix `ρ`, since every triangle of `K_6` has at
     least one zero-excess edge (`G114`), by Ramsey's Theorem `R(3,3) = 6` at least one of the
     `C(6,3) = 20` triangles `W_t` (`t : Fin 20`) of `K_6` has all 3 edge excesses equal to `0`
     (reducing `K_6` to `K_3 ∨ K̄_3`), and the complementary triangle `U_t` also has at least one
     zero-excess edge (reducing `K_6` to `K_{1,2,3}`), with 15-edge odd-set sum `≤ 3 = ⌊6 / 2⌋`.
7. **Unconditional Quantum Approximation on `K_6`, the Regular Octahedron `O_6 = K_{2,2,2}`, and All Weighted 6-Vertex Graphs (`G165`)**:
   - Combines `G162`–`G164` into `k6Cand` and `k6PolytopeWeights` on `K6MatchingIdx`, establishing
     the unconditional `7679 / 12500` and `61431 / 100000` quantum approximation guarantee on all
     weighted 6-vertex graphs (`K_6`, `Fin 15`) and specifically on the 12-edge regular octahedron
     `O_6 = K_{2,2,2}` (`Fin 12`).
8. **Master Round 16 Summary (`G166`)**:
   - Unites the 1-sum cut-vertex coupling (`G159`–`G161`), the complete 6-vertex hierarchy
     (`G162`–`G165`), and the 5-stage concrete compilation tolerance pipeline (`G133`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.OctahedronAndCompleteSixClassification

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
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveWheelAndSixVertexClassification

noncomputable section

/-! ## Part I: 1-Sum / Cut-Vertex Matching-Polytope Coupling and Unconditional `K_5 ∪_{v₀} K_3` Quantum Approximation (`G159`–`G161`) -/

/-- Total probability mass `cutVertexLoad p hit` of matchings that saturate a given cut-vertex,
as indicated by `hit : J → Bool`. -/
def cutVertexLoad {J : Type*} [Fintype J] (p : J → ℝ) (hit : J → Bool) : ℝ :=
  ∑ j : J, if hit j then p j else 0

/-- Candidate matching family `cutVertexCand cand₁ cand₂ hit₁ hit₂` for a 1-sum / cut-vertex join:
concatenates `cand₁ j.1 ++ cand₂ j.2` whenever at most one factor hits the cut-vertex, and falls
back to `cand₁ j.1` on the zero-weight conflict branch `hit₁ j.1 && hit₂ j.2`. -/
def cutVertexCand {V J₁ J₂ : Type*}
    (cand₁ : J₁ → List (V × V)) (cand₂ : J₂ → List (V × V))
    (hit₁ : J₁ → Bool) (hit₂ : J₂ → Bool) (j : J₁ × J₂) : List (V × V) :=
  if hit₁ j.1 && hit₂ j.2 then cand₁ j.1 else cand₁ j.1 ++ cand₂ j.2

/-- Closed-form 1-sum / cut-vertex probability coupling `cutVertexWeights p₁ p₂ hit₁ hit₂` on
`J₁ × J₂`, avoiding simultaneous saturation of the cut-vertex (`hit₁ j.1 && hit₂ j.2 = true`)
while preserving both marginals `p₁` and `p₂` whenever `cutVertexLoad p₁ hit₁ + cutVertexLoad p₂ hit₂ ≤ 1`. -/
def cutVertexWeights {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (p₁ : J₁ → ℝ) (p₂ : J₂ → ℝ) (hit₁ : J₁ → Bool) (hit₂ : J₂ → Bool)
    (j : J₁ × J₂) : ℝ :=
  let α₁ := cutVertexLoad p₁ hit₁
  let α₂ := cutVertexLoad p₂ hit₂
  if hit₁ j.1 then
    if hit₂ j.2 then 0
    else p₁ j.1 * p₂ j.2 / (1 - α₂)
  else
    if hit₂ j.2 then p₁ j.1 * p₂ j.2 / (1 - α₁)
    else (1 - α₁ - α₂) * p₁ j.1 * p₂ j.2 / ((1 - α₁) * (1 - α₂))

theorem sum_not_hit_eq_one_sub_cutVertexLoad {J : Type*} [Fintype J]
    (p : J → ℝ) (hit : J → Bool) (hsum : (∑ j : J, p j) = 1) :
    (∑ j : J, if hit j then 0 else p j) = 1 - cutVertexLoad p hit := by
  have h : (∑ j : J, if hit j then p j else 0) + (∑ j : J, if hit j then 0 else p j) =
      ∑ j : J, p j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hit j <;> simp
  unfold cutVertexLoad
  linarith

theorem le_cutVertexLoad_of_hit {J : Type*} [Fintype J]
    {p : J → ℝ} (hp0 : ∀ j : J, 0 ≤ p j) (hit : J → Bool) {j : J} (hj : hit j = true) :
    p j ≤ cutVertexLoad p hit := by
  unfold cutVertexLoad
  have h1 : p j = (if hit j then p j else 0) := by simp [hj]
  rw [h1]
  exact Finset.single_le_sum (f := fun k => if hit k then p k else 0)
    (fun k _ => by split_ifs <;> [exact hp0 k; exact le_refl 0])
    (Finset.mem_univ j)

theorem le_one_sub_cutVertexLoad_of_not_hit {J : Type*} [Fintype J]
    {p : J → ℝ} (hp0 : ∀ j : J, 0 ≤ p j) (hsum : (∑ j : J, p j) = 1)
    (hit : J → Bool) {j : J} (hj : hit j = false) :
    p j ≤ 1 - cutVertexLoad p hit := by
  rw [← sum_not_hit_eq_one_sub_cutVertexLoad p hit hsum]
  have h1 : p j = (if hit j then 0 else p j) := by simp [hj]
  rw [h1]
  exact Finset.single_le_sum (f := fun k => if hit k then 0 else p k)
    (fun k _ => by split_ifs <;> [exact le_refl 0; exact hp0 k])
    (Finset.mem_univ j)

theorem cutVertexLoad_nonneg_and_le_one {J : Type*} [Fintype J]
    {p : J → ℝ} (hp0 : ∀ j : J, 0 ≤ p j) (hsum : (∑ j : J, p j) = 1) (hit : J → Bool) :
    0 ≤ cutVertexLoad p hit ∧ cutVertexLoad p hit ≤ 1 := by
  have h0 : 0 ≤ cutVertexLoad p hit :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hp0 j; exact le_refl 0]
  have h1 : 0 ≤ 1 - cutVertexLoad p hit := by
    rw [← sum_not_hit_eq_one_sub_cutVertexLoad p hit hsum]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact le_refl 0; exact hp0 j]
  exact ⟨h0, by linarith⟩

theorem cutVertexWeights_symm {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (p₁ : J₁ → ℝ) (p₂ : J₂ → ℝ) (hit₁ : J₁ → Bool) (hit₂ : J₂ → Bool)
    (j₁ : J₁) (j₂ : J₂) :
    cutVertexWeights p₁ p₂ hit₁ hit₂ (j₁, j₂) =
      cutVertexWeights p₂ p₁ hit₂ hit₁ (j₂, j₁) := by
  unfold cutVertexWeights
  cases hit₁ j₁ <;> cases hit₂ j₂ <;> dsimp <;> ring

theorem cutVertexWeights_sum_right {A B : Type*} [Fintype A] [Fintype B]
    (q₁ : A → ℝ) (hq₁0 : ∀ a : A, 0 ≤ q₁ a) (hq₁sum : (∑ a : A, q₁ a) = 1)
    (q₂ : B → ℝ) (hq₂0 : ∀ b : B, 0 ≤ q₂ b) (hq₂sum : (∑ b : B, q₂ b) = 1)
    (s₁ : A → Bool) (s₂ : B → Bool)
    (hld : cutVertexLoad q₁ s₁ + cutVertexLoad q₂ s₂ ≤ 1) (a : A) :
    (∑ b : B, cutVertexWeights q₁ q₂ s₁ s₂ (a, b)) = q₁ a := by
  set α₁ := cutVertexLoad q₁ s₁
  set α₂ := cutVertexLoad q₂ s₂
  have hα₁_b := cutVertexLoad_nonneg_and_le_one hq₁0 hq₁sum s₁
  have hα₂_b := cutVertexLoad_nonneg_and_le_one hq₂0 hq₂sum s₂
  have hnot₂ := sum_not_hit_eq_one_sub_cutVertexLoad q₂ s₂ hq₂sum
  cases hsa : s₁ a
  · -- s₁ a = false
    have hqa_le : q₁ a ≤ 1 - α₁ :=
      le_one_sub_cutVertexLoad_of_not_hit hq₁0 hq₁sum s₁ hsa
    have hrew : (∑ b : B, cutVertexWeights q₁ q₂ s₁ s₂ (a, b)) =
        (q₁ a / (1 - α₁)) * (∑ b : B, if s₂ b then q₂ b else 0) +
          ((1 - α₁ - α₂) * q₁ a / ((1 - α₁) * (1 - α₂))) *
            (∑ b : B, if s₂ b then 0 else q₂ b) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold cutVertexWeights
      rw [hsa]
      cases s₂ b <;> dsimp <;> ring
    rw [hrew, hnot₂]
    change (q₁ a / (1 - α₁)) * α₂ +
      ((1 - α₁ - α₂) * q₁ a / ((1 - α₁) * (1 - α₂))) * (1 - α₂) = q₁ a
    by_cases h1 : 1 - α₁ = 0
    · have hqa0 : q₁ a = 0 := le_antisymm (hqa_le.trans (le_of_eq h1)) (hq₁0 a)
      simp [hqa0]
    · by_cases h2 : 1 - α₂ = 0
      · have hα₂_eq : α₂ = 1 := by linarith
        have hα₁_eq : α₁ = 0 := by linarith [hα₁_b.1, hld]
        rw [h2, hα₁_eq, hα₂_eq]
        ring
      · field_simp [h1, h2]
        ring
  · -- s₁ a = true
    have hqa_le : q₁ a ≤ α₁ := le_cutVertexLoad_of_hit hq₁0 s₁ hsa
    have hrew : (∑ b : B, cutVertexWeights q₁ q₂ s₁ s₂ (a, b)) =
        (q₁ a / (1 - α₂)) * (∑ b : B, if s₂ b then 0 else q₂ b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold cutVertexWeights
      rw [hsa]
      cases s₂ b <;> dsimp <;> ring
    rw [hrew, hnot₂]
    change (q₁ a / (1 - α₂)) * (1 - α₂) = q₁ a
    by_cases h2 : 1 - α₂ = 0
    · have hα₁_le : α₁ ≤ 0 := by linarith [hld]
      have hqa0 : q₁ a = 0 := le_antisymm (hqa_le.trans hα₁_le) (hq₁0 a)
      simp [hqa0]
    · exact div_mul_cancel₀ (q₁ a) h2

/-- **`G159` (1-Sum / Cut-Vertex Matching-Polytope Coupling and Marginal Preservation)**:
Let `cand₁ : J₁ → List (V × V)` and `cand₂ : J₂ → List (V × V)` be valid matching families with
cut-vertex saturation predicates `hit₁ : J₁ → Bool` and `hit₂ : J₂ → Bool` such that whenever
`¬(hit₁ j₁ = true ∧ hit₂ j₂ = true)`, `matchingVertices (cand₁ j₁)` and `matchingVertices (cand₂ j₂)`
are disjoint. Let `p₁ : J₁ → ℝ` and `p₂ : J₂ → ℝ` be probability distributions (`0 ≤ p₁`, `∑ p₁ = 1`,
`0 ≤ p₂`, `∑ p₂ = 1`) satisfying the cut-vertex load inequality
`cutVertexLoad p₁ hit₁ + cutVertexLoad p₂ hit₂ ≤ 1`. Then:
1. Every `cutVertexCand cand₁ cand₂ hit₁ hit₂ j` (`j : J₁ × J₂`) is a valid matching;
2. `∀ j : J₁ × J₂, 0 ≤ cutVertexWeights p₁ p₂ hit₁ hit₂ j`;
3. Exact first and second marginals:
   `∀ j₁ : J₁, (∑ j₂ : J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ (j₁, j₂)) = p₁ j₁` and
   `∀ j₂ : J₂, (∑ j₁ : J₁, cutVertexWeights p₁ p₂ hit₁ hit₂ (j₁, j₂)) = p₂ j₂`;
4. Unit total mass: `(∑ j : J₁ × J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ j) = 1`;
5. For any `f₁ : J₁ → ℝ`, `f₂ : J₂ → ℝ`, and `g : J₁ × J₂ → ℝ`:
   `∑ j : J₁ × J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ j * f₁ j.1 = ∑ j₁ : J₁, p₁ j₁ * f₁ j₁` and
   `∑ j : J₁ × J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ j * (if hit₁ j.1 && hit₂ j.2 then g j else f₂ j.2) = ∑ j₂ : J₂, p₂ j₂ * f₂ j₂`. -/
theorem cutVertexCoupling_isValidMatching_and_marginal_preservation
    {V J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (cand₁ : J₁ → List (V × V)) (cand₂ : J₂ → List (V × V))
    (hit₁ : J₁ → Bool) (hit₂ : J₂ → Bool)
    (hvalid₁ : ∀ j₁ : J₁, IsValidMatching (cand₁ j₁))
    (hvalid₂ : ∀ j₂ : J₂, IsValidMatching (cand₂ j₂))
    (hdisj : ∀ (j₁ : J₁) (j₂ : J₂),
      ¬(hit₁ j₁ = true ∧ hit₂ j₂ = true) →
        List.Disjoint (matchingVertices (cand₁ j₁)) (matchingVertices (cand₂ j₂)))
    (p₁ : J₁ → ℝ) (hp₁0 : ∀ j₁ : J₁, 0 ≤ p₁ j₁) (hp₁sum : (∑ j₁ : J₁, p₁ j₁) = 1)
    (p₂ : J₂ → ℝ) (hp₂0 : ∀ j₂ : J₂, 0 ≤ p₂ j₂) (hp₂sum : (∑ j₂ : J₂, p₂ j₂) = 1)
    (hload : cutVertexLoad p₁ hit₁ + cutVertexLoad p₂ hit₂ ≤ 1) :
    (∀ j : J₁ × J₂, IsValidMatching (cutVertexCand cand₁ cand₂ hit₁ hit₂ j)) ∧
      (∀ j : J₁ × J₂, 0 ≤ cutVertexWeights p₁ p₂ hit₁ hit₂ j) ∧
      (∀ j₁ : J₁, (∑ j₂ : J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ (j₁, j₂)) = p₁ j₁) ∧
      (∀ j₂ : J₂, (∑ j₁ : J₁, cutVertexWeights p₁ p₂ hit₁ hit₂ (j₁, j₂)) = p₂ j₂) ∧
      (∑ j : J₁ × J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ j) = 1 ∧
      (∀ f₁ : J₁ → ℝ,
        (∑ j : J₁ × J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ j * f₁ j.1) =
          ∑ j₁ : J₁, p₁ j₁ * f₁ j₁) ∧
      (∀ (f₂ : J₂ → ℝ) (g : J₁ × J₂ → ℝ),
        (∑ j : J₁ × J₂,
          cutVertexWeights p₁ p₂ hit₁ hit₂ j *
            (if hit₁ j.1 && hit₂ j.2 then g j else f₂ j.2)) =
          ∑ j₂ : J₂, p₂ j₂ * f₂ j₂) := by
  have hvalid : ∀ j : J₁ × J₂, IsValidMatching (cutVertexCand cand₁ cand₂ hit₁ hit₂ j) := by
    rintro ⟨j₁, j₂⟩
    unfold cutVertexCand
    by_cases hh : (hit₁ j₁ && hit₂ j₂) = true
    · rw [if_pos hh]
      exact hvalid₁ j₁
    · rw [if_neg hh]
      have hnot : ¬(hit₁ j₁ = true ∧ hit₂ j₂ = true) := by
        rintro ⟨h1, h2⟩
        apply hh
        simp [h1, h2]
      unfold IsValidMatching
      rw [matchingVertices_append]
      exact List.nodup_append.mpr ⟨hvalid₁ j₁, hvalid₂ j₂,
        fun a ha b hb hab => hdisj j₁ j₂ hnot ha (hab ▸ hb)⟩
  have hα₁ := cutVertexLoad_nonneg_and_le_one hp₁0 hp₁sum hit₁
  have hα₂ := cutVertexLoad_nonneg_and_le_one hp₂0 hp₂sum hit₂
  have hw0 : ∀ j : J₁ × J₂, 0 ≤ cutVertexWeights p₁ p₂ hit₁ hit₂ j := by
    rintro ⟨j₁, j₂⟩
    unfold cutVertexWeights
    have hp1 := hp₁0 j₁
    have hp2 := hp₂0 j₂
    have h1 : 0 ≤ 1 - cutVertexLoad p₁ hit₁ := by linarith [hα₁.2]
    have h2 : 0 ≤ 1 - cutVertexLoad p₂ hit₂ := by linarith [hα₂.2]
    have h12 : 0 ≤ 1 - cutVertexLoad p₁ hit₁ - cutVertexLoad p₂ hit₂ := by linarith [hload]
    cases hit₁ j₁ <;> cases hit₂ j₂ <;> dsimp
    · positivity
    · positivity
    · positivity
    · exact le_refl 0
  have hmarg₁ : ∀ j₁ : J₁, (∑ j₂ : J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ (j₁, j₂)) = p₁ j₁ :=
    fun j₁ => cutVertexWeights_sum_right p₁ hp₁0 hp₁sum p₂ hp₂0 hp₂sum hit₁ hit₂ hload j₁
  have hmarg₂ : ∀ j₂ : J₂, (∑ j₁ : J₁, cutVertexWeights p₁ p₂ hit₁ hit₂ (j₁, j₂)) = p₂ j₂ := by
    intro j₂
    simp_rw [cutVertexWeights_symm p₁ p₂ hit₁ hit₂]
    exact cutVertexWeights_sum_right p₂ hp₂0 hp₂sum p₁ hp₁0 hp₁sum hit₂ hit₁ (by linarith [hload]) j₂
  have hsum1 : (∑ j : J₁ × J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ j) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hmarg₁]
    exact hp₁sum
  have hexp₁ : ∀ f₁ : J₁ → ℝ,
      (∑ j : J₁ × J₂, cutVertexWeights p₁ p₂ hit₁ hit₂ j * f₁ j.1) =
        ∑ j₁ : J₁, p₁ j₁ * f₁ j₁ := by
    intro f₁
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    dsimp
    rw [← Finset.sum_mul, hmarg₁ j₁]
  have hexp₂ : ∀ (f₂ : J₂ → ℝ) (g : J₁ × J₂ → ℝ),
      (∑ j : J₁ × J₂,
        cutVertexWeights p₁ p₂ hit₁ hit₂ j *
          (if hit₁ j.1 && hit₂ j.2 then g j else f₂ j.2)) =
        ∑ j₂ : J₂, p₂ j₂ * f₂ j₂ := by
    intro f₂ g
    have hcongr : ∀ j : J₁ × J₂,
        cutVertexWeights p₁ p₂ hit₁ hit₂ j *
            (if hit₁ j.1 && hit₂ j.2 then g j else f₂ j.2) =
          cutVertexWeights p₁ p₂ hit₁ hit₂ j * f₂ j.2 := by
      rintro ⟨j₁, j₂⟩
      unfold cutVertexWeights
      cases hit₁ j₁ <;> cases hit₂ j₂ <;> simp
    simp_rw [hcongr]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    dsimp
    rw [← Finset.sum_mul, hmarg₂ j₂]
  exact ⟨hvalid, hw0, hmarg₁, hmarg₂, hsum1, hexp₁, hexp₂⟩

/-- **`G160` (1-Sum / Cut-Vertex Graph Composition for Matching-Polytope Decompositions and
Unconditional Quantum Max-Cut Approximation)**:
Given two edge types `E₁, E₂` on a common vertex space `V` with weights `w₁, w₂ ≥ 0`, endpoints
`src₁, dst₁` and `src₂, dst₂`, valid matching families `cand₁ : J₁ → List (V × V)` and
`cand₂ : J₂ → List (V × V)`, and cut-vertex saturation predicates `hit₁ : J₁ → Bool` and
`hit₂ : J₂ → Bool` such that `matchingVertices (cand₁ j₁)` and `matchingVertices (cand₂ j₂)` are
disjoint whenever `¬(hit₁ j₁ = true ∧ hit₂ j₂ = true)`, if `(cand₁, p₁)` covers `E₁`, `(cand₂, p₂)`
covers `E₂`, and `cutVertexLoad p₁ hit₁ + cutVertexLoad p₂ hit₂ ≤ 1` for a physical `n`-qubit
reference density matrix `ρ_ref`, then `(cutVertexCand cand₁ cand₂ hit₁ hit₂, cutVertexWeights p₁ p₂ hit₁ hit₂)`
is a valid matching-polytope convex decomposition on `E₁ ⊕ E₂` achieving both single-sample
(`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) `idealRatio = 7679 / 12500` and
`finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem cutVertexJoin_matching_polytope_and_quantum_approximation
    {V E₁ E₂ J₁ J₂ K : Type*} [DecidableEq V] [Fintype V]
    [Fintype E₁] [Fintype E₂] [Fintype J₁] [Fintype J₂] [Fintype K]
    (w₁ : E₁ → ℝ) (hw₁ : ∀ e₁ : E₁, 0 ≤ w₁ e₁)
    (src₁ dst₁ : E₁ → V) (hne₁ : ∀ e₁ : E₁, src₁ e₁ ≠ dst₁ e₁)
    (w₂ : E₂ → ℝ) (hw₂ : ∀ e₂ : E₂, 0 ≤ w₂ e₂)
    (src₂ dst₂ : E₂ → V) (hne₂ : ∀ e₂ : E₂, src₂ e₂ ≠ dst₂ e₂)
    (cand₁ : J₁ → List (V × V)) (j₁₀ : J₁)
    (hvalid₁ : ∀ j₁ : J₁, IsValidMatching (cand₁ j₁))
    (horient₁ : ∀ (j₁ : J₁) (e₁ : E₁), (dst₁ e₁, src₁ e₁) ∉ cand₁ j₁)
    (horient₁₂ : ∀ (j₁ : J₁) (e₂ : E₂), (dst₂ e₂, src₂ e₂) ∉ cand₁ j₁)
    (cand₂ : J₂ → List (V × V)) (j₂₀ : J₂)
    (hvalid₂ : ∀ j₂ : J₂, IsValidMatching (cand₂ j₂))
    (horient₂ : ∀ (j₂ : J₂) (e₂ : E₂), (dst₂ e₂, src₂ e₂) ∉ cand₂ j₂)
    (horient₂₁ : ∀ (j₂ : J₂) (e₁ : E₁), (dst₁ e₁, src₁ e₁) ∉ cand₂ j₂)
    (hit₁ : J₁ → Bool) (hit₂ : J₂ → Bool)
    (hdisj : ∀ (j₁ : J₁) (j₂ : J₂),
      ¬(hit₁ j₁ = true ∧ hit₂ j₂ = true) →
        List.Disjoint (matchingVertices (cand₁ j₁)) (matchingVertices (cand₂ j₂)))
    (p₁ : J₁ → ℝ) (hp₁0 : ∀ j₁ : J₁, 0 ≤ p₁ j₁) (hp₁sum : (∑ j₁ : J₁, p₁ j₁) = 1)
    (p₂ : J₂ → ℝ) (hp₂0 : ∀ j₂ : J₂, 0 ≤ p₂ j₂) (hp₂sum : (∑ j₂ : J₂, p₂ j₂) = 1)
    (hload : cutVertexLoad p₁ hit₁ + cutVertexLoad p₂ hit₂ ≤ 1)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (hcover₁ : ∀ e₁ : E₁,
      sdpEdgeExcess (statePauliGram ρ_ref (src₁ e₁) (dst₁ e₁)) ≤
        ∑ j₁ : J₁, p₁ j₁ * (if (src₁ e₁, dst₁ e₁) ∈ cand₁ j₁ then 1 else 0))
    (hcover₂ : ∀ e₂ : E₂,
      sdpEdgeExcess (statePauliGram ρ_ref (src₂ e₂) (dst₂ e₂)) ≤
        ∑ j₂ : J₂, p₂ j₂ * (if (src₂ e₂, dst₂ e₂) ∈ cand₂ j₂ then 1 else 0))
    (k₀ : K) :
    let w : E₁ ⊕ E₂ → ℝ := Sum.elim w₁ w₂
    let src : E₁ ⊕ E₂ → V := Sum.elim src₁ src₂
    let dst : E₁ ⊕ E₂ → V := Sum.elim dst₁ dst₂
    let cand : J₁ × J₂ → List (V × V) := cutVertexCand cand₁ cand₂ hit₁ hit₂
    let p : J₁ × J₂ → ℝ := cutVertexWeights p₁ p₂ hit₁ hit₂
    let j₀ : J₁ × J₂ := (j₁₀, j₂₀)
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ j : J₁ × J₂, IsValidMatching (cand j)) ∧
      (∀ (j : J₁ × J₂) (e : E₁ ⊕ E₂), (dst e, src e) ∉ cand j) ∧
      (∀ j : J₁ × J₂, 0 ≤ p j) ∧
      (∑ j : J₁ × J₂, p j) = 1 ∧
      (∀ e : E₁ ⊕ E₂,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ j : J₁ × J₂, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) ∧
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
      (((1 / 4 : ℝ) * (∑ e : E₁ ⊕ E₂, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : E₁ ⊕ E₂, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro w src dst cand p j₀ gVec E E_best
  obtain ⟨hvalid, hp0, _, _, hpsum, hexp₁, hexp₂⟩ :=
    cutVertexCoupling_isValidMatching_and_marginal_preservation
      cand₁ cand₂ hit₁ hit₂ hvalid₁ hvalid₂ hdisj p₁ hp₁0 hp₁sum p₂ hp₂0 hp₂sum hload
  have hw : ∀ e : E₁ ⊕ E₂, 0 ≤ w e := by
    rintro (e₁ | e₂)
    · exact hw₁ e₁
    · exact hw₂ e₂
  have hne : ∀ e : E₁ ⊕ E₂, src e ≠ dst e := by
    rintro (e₁ | e₂)
    · exact hne₁ e₁
    · exact hne₂ e₂
  have horient : ∀ (j : J₁ × J₂) (e : E₁ ⊕ E₂), (dst e, src e) ∉ cand j := by
    rintro ⟨j₁, j₂⟩ (e₁ | e₂)
    · dsimp [cand, cutVertexCand, src, dst]
      split_ifs
      · exact horient₁ j₁ e₁
      · rw [List.mem_append, not_or]
        exact ⟨horient₁ j₁ e₁, horient₂₁ j₂ e₁⟩
    · dsimp [cand, cutVertexCand, src, dst]
      split_ifs
      · exact horient₁₂ j₁ e₂
      · rw [List.mem_append, not_or]
        exact ⟨horient₁₂ j₁ e₂, horient₂ j₂ e₂⟩
  have hcover : ∀ e : E₁ ⊕ E₂,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : J₁ × J₂, p j * (if (src e, dst e) ∈ cand j then 1 else 0) := by
    rintro (e₁ | e₂)
    · simp only [src, dst, Sum.elim_inl]
      refine le_trans (hcover₁ e₁) ?_
      rw [← hexp₁ (fun j₁ => if (src₁ e₁, dst₁ e₁) ∈ cand₁ j₁ then (1 : ℝ) else 0)]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp0 j)
      by_cases hmem : (src₁ e₁, dst₁ e₁) ∈ cand₁ j.1
      · have hmem_cand : (src₁ e₁, dst₁ e₁) ∈ cand j := by
          dsimp [cand, cutVertexCand]
          split_ifs
          · exact hmem
          · exact List.mem_append_left _ hmem
        rw [if_pos hmem, if_pos hmem_cand]
      · rw [if_neg hmem]
        split_ifs <;> norm_num
    · simp only [src, dst, Sum.elim_inr]
      refine le_trans (hcover₂ e₂) ?_
      rw [← hexp₂ (fun j₂ => if (src₂ e₂, dst₂ e₂) ∈ cand₂ j₂ then (1 : ℝ) else 0)
        (fun j => if (src₂ e₂, dst₂ e₂) ∈ cand j then (1 : ℝ) else 0)]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp0 j)
      by_cases hh : (hit₁ j.1 && hit₂ j.2) = true
      · rw [if_pos hh]
      · rw [if_neg hh]
        by_cases hmem : (src₂ e₂, dst₂ e₂) ∈ cand₂ j.2
        · have hmem_cand : (src₂ e₂, dst₂ e₂) ∈ cand j := by
            dsimp [cand, cutVertexCand]
            rw [if_neg hh]
            exact List.mem_append_right _ hmem
          rw [if_pos hmem, if_pos hmem_cand]
        · rw [if_neg hmem]
          split_ifs <;> norm_num
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hpsum hcover
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hpsum hcover k₀
  exact ⟨hvalid, horient, hp0, hpsum, hcover, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-- Cut-vertex saturation predicate `k5HitZero j` for `k5Cand v₀ v₁ v₂ v₃ v₄ j`:
returns `true` iff the matching `k5Cand v₀ v₁ v₂ v₃ v₄ j` saturates vertex `v₀`. -/
def k5HitZero (j : K5MatchingIdx) : Bool :=
  match j with
  | Sum.inl (i, _) => i != 0
  | Sum.inr (Sum.inl (Sum.inl k)) => k == 0 || k == 4
  | Sum.inr (Sum.inl (Sum.inr k)) => k == 0 || k == 3
  | Sum.inr (Sum.inr ()) => false

/-- Source vertex map `k3CutSrc v₀ u₀ u₁ : Fin 3 → V` for a triangle `K_3(v₀, u₀, u₁)`
attached at cut-vertex `v₀`. -/
def k3CutSrc {V : Type*} (v₀ u₀ _u₁ : V) (e : Fin 3) : V :=
  match e.val with
  | 0 => v₀
  | 1 => u₀
  | _ => v₀

/-- Destination vertex map `k3CutDst v₀ u₀ u₁ : Fin 3 → V` for `K_3(v₀, u₀, u₁)`. -/
def k3CutDst {V : Type*} (_v₀ u₀ u₁ : V) (e : Fin 3) : V :=
  match e.val with
  | 0 => u₀
  | _ => u₁

/-- Canonical 4-matching candidate family `k3CutCand v₀ u₀ u₁ : Fin 4 → List (V × V)`
for a triangle `K_3(v₀, u₀, u₁)`. -/
def k3CutCand {V : Type*} (v₀ u₀ u₁ : V) (m : Fin 4) : List (V × V) :=
  match m.val with
  | 0 => [(v₀, u₀)]
  | 1 => [(u₀, u₁)]
  | 2 => [(v₀, u₁)]
  | _ => []

/-- Cut-vertex saturation predicate `k3CutHitZero m` for `k3CutCand v₀ u₀ u₁ m`:
returns `true` iff the matching saturates `v₀` (`m = 0` or `m = 2`). -/
def k3CutHitZero (m : Fin 4) : Bool :=
  m == 0 || m == 2

/-- Closed-form 4-matching weight distribution `k3CutWeights y0 y1 y2 : Fin 4 → ℝ` on `K_3(v₀, u₀, u₁)`. -/
def k3CutWeights (y0 y1 y2 : ℝ) (m : Fin 4) : ℝ :=
  ![y0, y1, y2, 1 - (y0 + y1 + y2)] m

set_option linter.unusedSimpArgs false in
theorem k5HitZero_indicator_and_load
    {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (p₁ : K5MatchingIdx → ℝ)
    (x_k5 : Fin 5 ⊕ Fin 5 → ℝ)
    (hrec₁ : ∀ e : Fin 5 ⊕ Fin 5,
      (∑ j : K5MatchingIdx,
        p₁ j * (if (k5Src v₀ v₁ v₂ v₃ v₄ e, k5Dst v₀ v₁ v₂ v₃ v₄ e) ∈ k5Cand v₀ v₁ v₂ v₃ v₄ j
          then (1 : ℝ) else 0)) = x_k5 e) :
    cutVertexLoad p₁ k5HitZero =
      x_k5 (Sum.inl 0) + x_k5 (Sum.inl 4) + x_k5 (Sum.inr 0) + x_k5 (Sum.inr 3) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  have hind : ∀ j : K5MatchingIdx,
      (if k5HitZero j then p₁ j else 0) =
        p₁ j * (if (v₀, v₁) ∈ k5Cand v₀ v₁ v₂ v₃ v₄ j then (1 : ℝ) else 0) +
        p₁ j * (if (v₄, v₀) ∈ k5Cand v₀ v₁ v₂ v₃ v₄ j then (1 : ℝ) else 0) +
        p₁ j * (if (v₀, v₂) ∈ k5Cand v₀ v₁ v₂ v₃ v₄ j then (1 : ℝ) else 0) +
        p₁ j * (if (v₃, v₀) ∈ k5Cand v₀ v₁ v₂ v₃ v₄ j then (1 : ℝ) else 0) := by
    intro j
    rcases j with ⟨i, t⟩ | ((k | k) | ⟨⟩)
    · fin_cases i <;> fin_cases t <;>
        { dsimp [k5HitZero, k5Cand, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
            and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
            h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43]
          ring }
    · fin_cases k <;>
        { dsimp [k5HitZero, k5Cand, c5Src, c5Dst]
          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
            and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
            h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43]
          ring }
    · fin_cases k <;>
        { dsimp [k5HitZero, k5Cand, c5DiagSrc, c5DiagDst]
          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
            and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
            h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43]
          ring }
    · dsimp [k5HitZero, k5Cand]
      simp
  unfold cutVertexLoad
  simp_rw [hind]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h0 := hrec₁ (Sum.inl 0)
  have h4 := hrec₁ (Sum.inl 4)
  have hd0 := hrec₁ (Sum.inr 0)
  have hd3 := hrec₁ (Sum.inr 3)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h4) hd0) hd3

set_option linter.unusedSimpArgs false in
/-- **`G161` (Unconditional Quantum Approximation on `K_5 ∪_{v₀} K_3`, `K_5 ∪_{v₀} K_{1,2}`, and `K_5 + e`)**:
For any 7 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, u₀, u₁ ∈ V` forming `K_5(v₀, v₁, v₂, v₃, v₄)`
(`Fin 5 ⊕ Fin 5`, 10 edges) joined at the cut-vertex `v₀` with `K_3(v₀, u₀, u₁)` (`Fin 3`, 3 edges,
covering the 7-vertex, 13-edge `K_5 ∪_{v₀} K_3`, the 7-vertex, 12-edge `K_5 ∪_{v₀} K_{1,2}`, and the
6-vertex, 11-edge `K_5 + e`):
1. The total 13-edge SDP excess sum satisfies
   `(∑ e : Fin 5 ⊕ Fin 5, x_k5 e) + (∑ e : Fin 3, x_k3 e) ≤ 3`;
2. Every `cutVertexCand (k5Cand v₀ v₁ v₂ v₃ v₄) (k3CutCand v₀ u₀ u₁) k5HitZero k3CutHitZero j`
   (`j : K5MatchingIdx × Fin 4`, 104 matchings) is a valid matching with no reversed edges;
3. There exists a probability distribution `p : K5MatchingIdx × Fin 4 → ℝ` (`0 ≤ p j`, `∑ j, p j = 1`)
   constructed via `cutVertexWeights` that covers all 13 edges of `K_5 ∪_{v₀} K_3`;
4. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem k5CutVertex_star_triangle_and_k5_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ u₀ u₁ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h0u0 : v₀ ≠ u₀) (h0u1 : v₀ ≠ u₁)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h1u0 : v₁ ≠ u₀) (h1u1 : v₁ ≠ u₁)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄)
    (h2u0 : v₂ ≠ u₀) (h2u1 : v₂ ≠ u₁)
    (h34 : v₃ ≠ v₄)
    (h3u0 : v₃ ≠ u₀) (h3u1 : v₃ ≠ u₁)
    (h4u0 : v₄ ≠ u₀) (h4u1 : v₄ ≠ u₁)
    (hu01 : u₀ ≠ u₁)
    (w₁ : Fin 5 ⊕ Fin 5 → ℝ) (hw₁ : ∀ e₁ : Fin 5 ⊕ Fin 5, 0 ≤ w₁ e₁)
    (w₂ : Fin 3 → ℝ) (hw₂ : ∀ e₂ : Fin 3, 0 ≤ w₂ e₂)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src₁ := k5Src v₀ v₁ v₂ v₃ v₄
    let dst₁ := k5Dst v₀ v₁ v₂ v₃ v₄
    let cand₁ := k5Cand v₀ v₁ v₂ v₃ v₄
    let src₂ := k3CutSrc v₀ u₀ u₁
    let dst₂ := k3CutDst v₀ u₀ u₁
    let cand₂ := k3CutCand v₀ u₀ u₁
    let w : (Fin 5 ⊕ Fin 5) ⊕ Fin 3 → ℝ := Sum.elim w₁ w₂
    let src : (Fin 5 ⊕ Fin 5) ⊕ Fin 3 → V := Sum.elim src₁ src₂
    let dst : (Fin 5 ⊕ Fin 5) ⊕ Fin 3 → V := Sum.elim dst₁ dst₂
    let cand : K5MatchingIdx × Fin 4 → List (V × V) :=
      cutVertexCand cand₁ cand₂ k5HitZero k3CutHitZero
    let j₀ : K5MatchingIdx × Fin 4 := (Sum.inr (Sum.inr ()), 3)
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let x_k5 : Fin 5 ⊕ Fin 5 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src₁ e) (dst₁ e))
    let x_k3 : Fin 3 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src₂ e) (dst₂ e))
    (∑ e : Fin 5 ⊕ Fin 5, x_k5 e) + (∑ e : Fin 3, x_k3 e) ≤ 3 ∧
      (∀ j : K5MatchingIdx × Fin 4, IsValidMatching (cand j)) ∧
      (∀ (j : K5MatchingIdx × Fin 4) (e : (Fin 5 ⊕ Fin 5) ⊕ Fin 3), (dst e, src e) ∉ cand j) ∧
      (∃ p : K5MatchingIdx × Fin 4 → ℝ,
        (∀ j : K5MatchingIdx × Fin 4, 0 ≤ p j) ∧
        (∑ j : K5MatchingIdx × Fin 4, p j) = 1 ∧
        (∀ e : (Fin 5 ⊕ Fin 5) ⊕ Fin 3,
          sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
            ∑ j : K5MatchingIdx × Fin 4, p j * (if (src e, dst e) ∈ cand j then 1 else 0))) ∧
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
      (((1 / 4 : ℝ) * (∑ e : (Fin 5 ⊕ Fin 5) ⊕ Fin 3, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) *
              (∑ e : (Fin 5 ⊕ Fin 5) ⊕ Fin 3, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src₁ dst₁ cand₁ src₂ dst₂ cand₂ w src dst cand j₀ gVec E E_best x_k5 x_k3
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have hu00 := h0u0.symm; have hu10_v := h0u1.symm; have hu10 := hu01.symm
  have hg122 := completeFive_unconditional_quantum_approximation
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 w₁ hw₁ hρ htr
  rcases hg122.2.2.2.1 with ⟨p₁, hp₁0, hp₁sum, hp₁rec⟩
  have htri_u := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ u₀ u₁ h0u0 hu01 h0u1).2.2.2.2.2
  have hsum3 : (∑ e : Fin 5 ⊕ Fin 5, x_k5 e) + (∑ e : Fin 3, x_k3 e) ≤ 3 := by
    have hk5 : (∑ e : Fin 5 ⊕ Fin 5, x_k5 e) ≤ 2 := by
      simpa only [x_k5, src₁, dst₁] using hg122.1
    simp only [Fintype.sum_sum_type] at hk5
    rw [Fin.sum_univ_three]
    simp [x_k3, src₂, dst₂, k3CutSrc, k3CutDst]
    linarith [hk5, htri_u]
  let p₂ := k3CutWeights (x_k3 0) (x_k3 1) (x_k3 2)
  have hp₂0 : ∀ m : Fin 4, 0 ≤ p₂ m := by
    intro m; fin_cases m <;> dsimp [p₂, k3CutWeights]
    · exact le_max_right _ 0
    · exact le_max_right _ 0
    · exact le_max_right _ 0
    · simp [x_k3, src₂, dst₂, k3CutSrc, k3CutDst]; linarith [htri_u]
  have hp₂sum : (∑ m : Fin 4, p₂ m) = 1 := by
    rw [Fin.sum_univ_four]; dsimp [p₂, k3CutWeights]; ring
  have hcov₂ : ∀ e₂ : Fin 3,
      sdpEdgeExcess (statePauliGram ρ_ref (src₂ e₂) (dst₂ e₂)) ≤
        ∑ m : Fin 4, p₂ m * (if (src₂ e₂, dst₂ e₂) ∈ cand₂ m then 1 else 0) := by
    intro e₂
    fin_cases e₂ <;>
      { rw [Fin.sum_univ_four]
        dsimp [p₂, k3CutWeights, cand₂, k3CutCand, src₂, dst₂, k3CutSrc, k3CutDst, x_k3]
        simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
          and_self, and_false, false_and, if_true, if_false,
          h0u0, h0u1, hu01, hu00, hu10_v, hu10]
        linarith }
  have hne₁ : ∀ e₁ : Fin 5 ⊕ Fin 5, src₁ e₁ ≠ dst₁ e₁ := by
    intro e₁
    rcases e₁ with i | i <;> fin_cases i <;>
      dsimp [src₁, dst₁, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst] <;>
      first | exact h01 | exact h12 | exact h23 | exact h34 | exact h40
            | exact h02 | exact h13 | exact h24 | exact h30 | exact h14.symm
  have hne₂ : ∀ e₂ : Fin 3, src₂ e₂ ≠ dst₂ e₂ := by
    intro e₂; fin_cases e₂ <;> dsimp [src₂, dst₂, k3CutSrc, k3CutDst]
    · exact h0u0
    · exact hu01
    · exact h0u1
  have hvalid₂ : ∀ m : Fin 4, IsValidMatching (cand₂ m) := by
    intro m; fin_cases m <;>
      { dsimp [cand₂, k3CutCand, IsValidMatching, matchingVertices]
        simp [h0u0, hu01, h0u1] }
  have horient₂ : ∀ (m : Fin 4) (e₂ : Fin 3), (dst₂ e₂, src₂ e₂) ∉ cand₂ m := by
    intro m e₂; fin_cases m <;> fin_cases e₂ <;>
      { dsimp [cand₂, k3CutCand, src₂, dst₂, k3CutSrc, k3CutDst]
        simp [h0u0, hu01, h0u1, hu00, hu10_v, hu10] }
  have horient₁₂ : ∀ (j₁ : K5MatchingIdx) (e₂ : Fin 3), (dst₂ e₂, src₂ e₂) ∉ cand₁ j₁ := by
    intro j₁ e₂
    rcases j₁ with ⟨i, t⟩ | ((k | k) | ⟨⟩) <;>
      (try fin_cases i) <;> (try fin_cases t) <;> (try fin_cases k) <;> fin_cases e₂ <;>
      { dsimp [cand₁, k5Cand, c5Src, c5Dst, c5DiagSrc, c5DiagDst, src₂, dst₂, k3CutSrc, k3CutDst]
        simp [h0u0.symm, h1u0.symm, h2u0.symm, h3u0.symm, h4u0.symm,
          h0u1.symm, h1u1.symm, h2u1.symm, h3u1.symm, h4u1.symm] }
  have horient₂₁ : ∀ (m : Fin 4) (e₁ : Fin 5 ⊕ Fin 5), (dst₁ e₁, src₁ e₁) ∉ cand₂ m := by
    intro m e₁
    fin_cases m <;> rcases e₁ with i | i <;> fin_cases i <;>
      { dsimp [cand₂, k3CutCand, src₁, dst₁, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
        simp [h0u0, h1u0, h2u0, h3u0, h4u0, h0u1, h1u1, h2u1, h3u1, h4u1] }
  have hdisj : ∀ (j₁ : K5MatchingIdx) (m : Fin 4),
      ¬(k5HitZero j₁ = true ∧ k3CutHitZero m = true) →
        List.Disjoint (matchingVertices (cand₁ j₁)) (matchingVertices (cand₂ m)) := by
    intro j₁ m hnot
    rcases j₁ with ⟨i, t⟩ | ((k | k) | ⟨⟩) <;>
      (try fin_cases i) <;> (try fin_cases t) <;> (try fin_cases k) <;> fin_cases m <;>
      { dsimp [k5HitZero, k3CutHitZero] at hnot
        first
        | (exfalso; apply hnot; decide)
        | (dsimp [cand₁, k5Cand, c5Src, c5Dst, c5DiagSrc, c5DiagDst,
            cand₂, k3CutCand, matchingVertices, List.Disjoint];
           simp [h0u0, h0u1, h1u0, h1u1, h2u0, h2u1, h3u0, h3u1, h4u0, h4u1,
            h01, h02, h03, h04, h10, h20, h30, h40]) }
  have hload₁ := k5HitZero_indicator_and_load
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 p₁ x_k5 hp₁rec
  have hload₂ : cutVertexLoad p₂ k3CutHitZero = x_k3 0 + x_k3 2 := by
    unfold cutVertexLoad
    rw [Fin.sum_univ_four]
    dsimp [k3CutHitZero, p₂, k3CutWeights]
    ring
  have hload : cutVertexLoad p₁ k5HitZero + cutVertexLoad p₂ k3CutHitZero ≤ 1 := by
    rw [hload₁, hload₂]
    simp [x_k5, x_k3, src₁, dst₁, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst,
      src₂, dst₂, k3CutSrc, k3CutDst]
    rw [statePauliGram_symm ρ_ref v₄ v₀, statePauliGram_symm ρ_ref v₃ v₀]
    have hmem : v₀ ∉ ({v₁, v₄, v₂, v₃, u₀, u₁} : Finset V) := by
      simp [h01, h04, h02, h03, h0u0, h0u1]
    have hst := statePauliGram_degree_constraint_le_one hρ htr v₀
      ({v₁, v₄, v₂, v₃, u₀, u₁} : Finset V) hmem
    have n1 : v₁ ∉ ({v₄, v₂, v₃, u₀, u₁} : Finset V) := by simp [h14, h12, h13, h1u0, h1u1]
    have n4 : v₄ ∉ ({v₂, v₃, u₀, u₁} : Finset V) := by simp [h24.symm, h34.symm, h4u0, h4u1]
    have n2 : v₂ ∉ ({v₃, u₀, u₁} : Finset V) := by simp [h23, h2u0, h2u1]
    have n3 : v₃ ∉ ({u₀, u₁} : Finset V) := by simp [h3u0, h3u1]
    rw [Finset.sum_insert n1, Finset.sum_insert n4, Finset.sum_insert n2,
      Finset.sum_insert n3, Finset.sum_pair hu01] at hst
    linarith
  have hg160 := cutVertexJoin_matching_polytope_and_quantum_approximation
    w₁ hw₁ src₁ dst₁ hne₁ w₂ hw₂ src₂ dst₂ hne₂
    cand₁ (Sum.inr (Sum.inr ())) hg122.2.1 hg122.2.2.1 horient₁₂
    cand₂ 3 hvalid₂ horient₂ horient₂₁
    k5HitZero k3CutHitZero hdisj
    p₁ hp₁0 hp₁sum p₂ hp₂0 hp₂sum hload hρ htr
    (fun e₁ => le_of_eq (hp₁rec e₁).symm) hcov₂ k₀
  exact ⟨hsum3, hg160.1, hg160.2.1,
    ⟨cutVertexWeights p₁ p₂ k5HitZero k3CutHitZero,
      hg160.2.2.1, hg160.2.2.2.1, hg160.2.2.2.2.1⟩,
    hg160.2.2.2.2.2.1, hg160.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.1,
    hg160.2.2.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.2.2.2⟩

/-! ## Part II: Universal `Fin 6` Matching Lifting, `K_{1,2,3}` and `K_3 ∨ K̄_3` Classification, Ramsey `R(3,3) = 6` Zero-Triangle Reduction, and Unconditional `K_6` and Octahedron `K_{2,2,2}` Quantum Approximation (`G162`–`G166`) -/

/-- Canonical orientation `orientPair p` of an ordered pair `p : Fin 6 × Fin 6` so that the first
coordinate is `≤` the second coordinate. -/
def orientPair (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Canonical orientation `orientFin6Matching M` of a matching `M : List (Fin 6 × Fin 6)`. -/
def orientFin6Matching (M : List (Fin 6 × Fin 6)) : List (Fin 6 × Fin 6) :=
  M.map orientPair

/-- Lift a `Fin 6` matching `M : List (Fin 6 × Fin 6)` to a vertex space `V` via `v : Fin 6 → V`
after canonical `Fin 6` orientation. -/
def liftFin6Matching {V : Type*} (v : Fin 6 → V) (M : List (Fin 6 × Fin 6)) : List (V × V) :=
  (orientFin6Matching M).map (Prod.map v v)

/-- Symmetric (undirected) pair membership `(i, j) ∈ M ∨ (j, i) ∈ M`. -/
def SymmMem {α : Type*} [DecidableEq α] (i j : α) (M : List (α × α)) : Prop :=
  (i, j) ∈ M ∨ (j, i) ∈ M

instance instDecidableSymmMem {α : Type*} [DecidableEq α] (i j : α) (M : List (α × α)) :
    Decidable (SymmMem i j M) :=
  inferInstanceAs (Decidable ((i, j) ∈ M ∨ (j, i) ∈ M))

theorem symmMem_comm {α : Type*} [DecidableEq α] (i j : α) (M : List (α × α)) :
    SymmMem i j M ↔ SymmMem j i M :=
  or_comm

theorem symmMem_iff_mem_of_reverse_not_mem {α : Type*} [DecidableEq α]
    {a b : α} {M : List (α × α)} (hrev : (b, a) ∉ M) :
    SymmMem a b M ↔ (a, b) ∈ M := by
  unfold SymmMem
  simp [hrev]

theorem matchingVertices_map_prod {α β : Type*} (f : α → β) (M : List (α × α)) :
    matchingVertices (M.map (Prod.map f f)) = (matchingVertices M).map f := by
  induction M with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    unfold matchingVertices at ih ⊢
    simp [ih]

theorem isValidMatching_map_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {M : List (α × α)} (hM : IsValidMatching M) :
    IsValidMatching (M.map (Prod.map f f)) := by
  unfold IsValidMatching at hM ⊢
  rw [matchingVertices_map_prod]
  exact hM.map hf

theorem matchingVertices_orientFin6Matching_perm (M : List (Fin 6 × Fin 6)) :
    List.Perm (matchingVertices (orientFin6Matching M)) (matchingVertices M) := by
  induction M with
  | nil => exact List.Perm.nil
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    unfold orientFin6Matching List.map matchingVertices List.flatMap
    have hhead : List.Perm [(orientPair (a, b)).1, (orientPair (a, b)).2] [a, b] := by
      unfold orientPair
      split_ifs
      · exact List.Perm.refl _
      · exact List.Perm.swap a b []
    exact hhead.append ih

theorem isValidMatching_orientFin6Matching {M : List (Fin 6 × Fin 6)}
    (hM : IsValidMatching M) :
    IsValidMatching (orientFin6Matching M) := by
  unfold IsValidMatching at hM ⊢
  exact (matchingVertices_orientFin6Matching_perm M).nodup_iff.mpr hM

theorem isValidMatching_liftFin6Matching {V : Type*} {v : Fin 6 → V} (hv : Function.Injective v)
    {M : List (Fin 6 × Fin 6)} (hM : IsValidMatching M) :
    IsValidMatching (liftFin6Matching v M) :=
  isValidMatching_map_of_injective hv (isValidMatching_orientFin6Matching hM)

theorem mem_map_prod_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (a b : α) (M : List (α × α)) :
    (f a, f b) ∈ M.map (Prod.map f f) ↔ (a, b) ∈ M := by
  simp only [List.mem_map, Prod.map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hx, hy⟩
    rw [← hf hx, ← hf hy]
    exact hxy
  · intro h
    exact ⟨(a, b), h, rfl, rfl⟩

theorem symmMem_map_prod_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (a b : α) (M : List (α × α)) :
    SymmMem (f a) (f b) (M.map (Prod.map f f)) ↔ SymmMem a b M := by
  unfold SymmMem
  rw [mem_map_prod_of_injective hf a b M, mem_map_prod_of_injective hf b a M]

theorem orientPair_ne_of_lt {i j : Fin 6} (hij : i < j) (p : Fin 6 × Fin 6) :
    orientPair p ≠ (j, i) := by
  revert i j hij p; decide

theorem orientPair_eq_iff_of_lt {i j : Fin 6} (hij : i < j) (p : Fin 6 × Fin 6) :
    orientPair p = (i, j) ↔ (p = (i, j) ∨ p = (j, i)) := by
  revert i j hij p; decide

theorem not_mem_liftFin6Matching_of_lt {V : Type*} {v : Fin 6 → V} (hv : Function.Injective v)
    {i j : Fin 6} (hij : i < j) (M : List (Fin 6 × Fin 6)) :
    (v j, v i) ∉ liftFin6Matching v M := by
  unfold liftFin6Matching
  rw [mem_map_prod_of_injective hv j i (orientFin6Matching M)]
  unfold orientFin6Matching
  simp only [List.mem_map, not_exists, not_and]
  intro p _
  exact orientPair_ne_of_lt hij p

theorem mem_liftFin6Matching_iff_symmMem_of_lt {V : Type*} {v : Fin 6 → V}
    (hv : Function.Injective v) {i j : Fin 6} (hij : i < j) (M : List (Fin 6 × Fin 6)) :
    (v i, v j) ∈ liftFin6Matching v M ↔ SymmMem i j M := by
  unfold liftFin6Matching
  rw [mem_map_prod_of_injective hv i j (orientFin6Matching M)]
  unfold orientFin6Matching SymmMem
  simp only [List.mem_map, orientPair_eq_iff_of_lt hij]
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨(i, j), h, Or.inl rfl⟩
    · exact ⟨(j, i), h, Or.inr rfl⟩

theorem fin6Vec_injective {V : Type*} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅) :
    Function.Injective (![v₀, v₁, v₂, v₃, v₄, v₅] : Fin 6 → V) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first | rfl
          | exact False.elim (h01 hij) | exact False.elim (h02 hij)
          | exact False.elim (h03 hij) | exact False.elim (h04 hij) | exact False.elim (h05 hij)
          | exact False.elim (h12 hij) | exact False.elim (h13 hij) | exact False.elim (h14 hij)
          | exact False.elim (h15 hij) | exact False.elim (h23 hij) | exact False.elim (h24 hij)
          | exact False.elim (h25 hij) | exact False.elim (h34 hij) | exact False.elim (h35 hij)
          | exact False.elim (h45 hij)
          | exact False.elim (h01 hij.symm) | exact False.elim (h02 hij.symm)
          | exact False.elim (h03 hij.symm) | exact False.elim (h04 hij.symm)
          | exact False.elim (h05 hij.symm) | exact False.elim (h12 hij.symm)
          | exact False.elim (h13 hij.symm) | exact False.elim (h14 hij.symm)
          | exact False.elim (h15 hij.symm) | exact False.elim (h23 hij.symm)
          | exact False.elim (h24 hij.symm) | exact False.elim (h25 hij.symm)
          | exact False.elim (h34 hij.symm) | exact False.elim (h35 hij.symm)
          | exact False.elim (h45 hij.symm)

/-- Abstract `Fin 6` SDP excess invariants satisfied by `sdpEdgeExcess (statePauliGram ρ (v i) (v j))`
for any 6 pairwise distinct vertices `v : Fin 6 → V` and any physical density matrix `ρ`:
symmetry, non-negativity, 5-leaf star degree bounds `≤ 1`, triangle bounds `≤ 1` and zero-excess
disjunctions, and 5-cycle odd-set bounds `≤ 2`. -/
structure IsFin6SDPExcess (x : Fin 6 → Fin 6 → ℝ) : Prop where
  symm : ∀ i j : Fin 6, x i j = x j i
  nonneg : ∀ i j : Fin 6, 0 ≤ x i j
  star : ∀ σ : Fin 6 → Fin 6, Function.Injective σ →
    x (σ 0) (σ 1) + x (σ 0) (σ 2) + x (σ 0) (σ 3) + x (σ 0) (σ 4) + x (σ 0) (σ 5) ≤ 1
  tri : ∀ a b c : Fin 6, a ≠ b → b ≠ c → a ≠ c →
    x a b + x b c + x a c ≤ 1 ∧ (x a b = 0 ∨ x b c = 0 ∨ x a c = 0)
  c5 : ∀ σ : Fin 6 → Fin 6, Function.Injective σ →
    x (σ 0) (σ 1) + x (σ 1) (σ 2) + x (σ 2) (σ 3) + x (σ 3) (σ 4) + x (σ 4) (σ 0) ≤ 2

theorem IsFin6SDPExcess.comp {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    {σ : Fin 6 → Fin 6} (hσ : Function.Injective σ) :
    IsFin6SDPExcess (fun i j => x (σ i) (σ j)) where
  symm i j := hx.symm (σ i) (σ j)
  nonneg i j := hx.nonneg (σ i) (σ j)
  star τ hτ := hx.star (σ ∘ τ) (hσ.comp hτ)
  tri a b c hab hbc hac := hx.tri (σ a) (σ b) (σ c) (hσ.ne hab) (hσ.ne hbc) (hσ.ne hac)
  c5 τ hτ := hx.c5 (σ ∘ τ) (hσ.comp hτ)

theorem IsFin6SDPExcess.star_apply {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    (a b₁ b₂ b₃ b₄ b₅ : Fin 6) (h : Function.Injective ![a, b₁, b₂, b₃, b₄, b₅]) :
    x a b₁ + x a b₂ + x a b₃ + x a b₄ + x a b₅ ≤ 1 :=
  hx.star ![a, b₁, b₂, b₃, b₄, b₅] h

theorem IsFin6SDPExcess.c5_apply {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    (u₀ u₁ u₂ u₃ u₄ u₅ : Fin 6) (h : Function.Injective ![u₀, u₁, u₂, u₃, u₄, u₅]) :
    x u₀ u₁ + x u₁ u₂ + x u₂ u₃ + x u₃ u₄ + x u₄ u₀ ≤ 2 :=
  hx.c5 ![u₀, u₁, u₂, u₃, u₄, u₅] h

theorem isFin6SDPExcess_statePauliGram {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 6 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    IsFin6SDPExcess (fun i j => sdpEdgeExcess (statePauliGram ρ (v i) (v j))) where
  symm i j := by rw [statePauliGram_symm]
  nonneg _ _ := le_max_right _ 0
  star σ hσ := by
    have hu : Function.Injective (v ∘ σ) := hv.comp hσ
    have hne : ∀ a b : Fin 6, a ≠ b → v (σ a) ≠ v (σ b) := fun a b h => hu.ne h
    have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide)
    have h03 := hne 0 3 (by decide); have h04 := hne 0 4 (by decide)
    have h05 := hne 0 5 (by decide)
    have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide)
    have h14 := hne 1 4 (by decide); have h15 := hne 1 5 (by decide)
    have h23 := hne 2 3 (by decide); have h24 := hne 2 4 (by decide)
    have h25 := hne 2 5 (by decide); have h34 := hne 3 4 (by decide)
    have h35 := hne 3 5 (by decide); have h45 := hne 4 5 (by decide)
    have hmem : v (σ 0) ∉ ({v (σ 1), v (σ 2), v (σ 3), v (σ 4), v (σ 5)} : Finset V) := by
      simp [h01, h02, h03, h04, h05]
    have hst := statePauliGram_degree_constraint_le_one hρ htr (v (σ 0))
      ({v (σ 1), v (σ 2), v (σ 3), v (σ 4), v (σ 5)} : Finset V) hmem
    have n1 : v (σ 1) ∉ ({v (σ 2), v (σ 3), v (σ 4), v (σ 5)} : Finset V) := by
      simp [h12, h13, h14, h15]
    have n2 : v (σ 2) ∉ ({v (σ 3), v (σ 4), v (σ 5)} : Finset V) := by
      simp [h23, h24, h25]
    have n3 : v (σ 3) ∉ ({v (σ 4), v (σ 5)} : Finset V) := by
      simp [h34, h35]
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
      Finset.sum_pair h45] at hst
    linarith
  tri a b c hab hbc hac := by
    have h1 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr
      (v a) (v b) (v c) (hv.ne hab) (hv.ne hbc) (hv.ne hac)).2.2.2.2.2
    have h2 := (triangle_exists_zero_sdpEdgeExcess_and_houseGraph_oddSet
      (hv.ne (by decide : (0 : Fin 6) ≠ 1)) (hv.ne (by decide : (0 : Fin 6) ≠ 2))
      (hv.ne (by decide : (0 : Fin 6) ≠ 3)) (hv.ne (by decide : (0 : Fin 6) ≠ 4))
      (hv.ne (by decide : (1 : Fin 6) ≠ 2)) (hv.ne (by decide : (1 : Fin 6) ≠ 3))
      (hv.ne (by decide : (1 : Fin 6) ≠ 4)) (hv.ne (by decide : (2 : Fin 6) ≠ 3))
      (hv.ne (by decide : (2 : Fin 6) ≠ 4)) (hv.ne (by decide : (3 : Fin 6) ≠ 4))
      hρ htr).1 (v a) (v b) (v c) (hv.ne hab) (hv.ne hbc) (hv.ne hac)
    exact ⟨h1, h2⟩
  c5 σ hσ := by
    have hu : Function.Injective (v ∘ σ) := hv.comp hσ
    have hne : ∀ a b : Fin 6, a ≠ b → v (σ a) ≠ v (σ b) := fun a b h => hu.ne h
    have hc5 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide))
      (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide))
      hρ htr).2.2.2.1
    rw [Fin.sum_univ_five] at hc5
    dsimp [c5Src, c5Dst] at hc5
    exact hc5

/-- Subgraph edge predicate after applying a vertex permutation `σ : Fin 6 → Fin 6`. -/
def isPermSubgraphEdge (isBase : Fin 6 → Fin 6 → Bool) (σ : Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  decide (∃ a b : Fin 6, σ a = i ∧ σ b = j ∧ isBase a b = true)

/-- Generic permutation lifting lemma for `SymmMem` coverage on `Fin 6`. -/
theorem perm_symmMem_cover {J : Type*} [Fintype J]
    {isBase : Fin 6 → Fin 6 → Bool}
    {baseCand : J → List (Fin 6 × Fin 6)}
    {w : J → ℝ} (hw0 : ∀ idx : J, 0 ≤ w idx)
    {x : Fin 6 → Fin 6 → ℝ}
    {σ : Fin 6 → Fin 6} (hσ : Function.Injective σ)
    (hcov : ∀ a b : Fin 6, isBase a b = true →
      x (σ a) (σ b) ≤ ∑ idx : J, w idx * (if SymmMem a b (baseCand idx) then (1 : ℝ) else 0))
    {i j : Fin 6}
    (hor : isPermSubgraphEdge isBase σ i j = true ∨ x i j = 0) :
    x i j ≤ ∑ idx : J, w idx *
      (if SymmMem i j ((baseCand idx).map (Prod.map σ σ)) then (1 : ℝ) else 0) := by
  rcases hor with hmem | hzero
  · rcases of_decide_eq_true hmem with ⟨a, b, rfl, rfl, hab⟩
    refine le_trans (hcov a b hab) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [symmMem_map_prod_of_injective hσ a b (baseCand idx)]
  · rw [hzero]
    refine Finset.sum_nonneg fun idx _ => mul_nonneg (hw0 idx) ?_
    split_ifs <;> norm_num

/-- Non-computable active branch selector `selectBranch P b₀`. -/
noncomputable def selectBranch {B : Type*} (P : B → Prop) (b₀ : B) : B :=
  letI := Classical.propDecidable
  if h : ∃ b : B, P b then Classical.choose h else b₀

theorem selectBranch_spec {B : Type*} (P : B → Prop) (b₀ : B) (h : ∃ b : B, P b) :
    P (selectBranch P b₀) := by
  unfold selectBranch
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Universal `Fin 6` subgraph quantum approximation bridge: any `Fin 6` matching-polytope
decomposition `(baseCand, baseWeights)` covering all directed edges `(eSrc e, eDst e)` with
`eSrc e < eDst e` lifts via `liftFin6Matching` to an unconditional single-sample and Best-of-`N`
`idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
quantum approximation guarantee on any vertex space `V`. -/
theorem fin6Subgraph_quantum_approximation_of_base_coverage
    {V E J K : Type*} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J] [Fintype K]
    {v : Fin 6 → V} (hv : Function.Injective v)
    (eSrc eDst : E → Fin 6) (hlt : ∀ e : E, eSrc e < eDst e)
    (w : E → ℝ) (hw : ∀ e : E, 0 ≤ w e)
    (baseCand : J → List (Fin 6 × Fin 6)) (j₀ : J)
    (hvalid_base : ∀ idx : J, IsValidMatching (baseCand idx))
    (p : J → ℝ) (hp0 : ∀ idx : J, 0 ≤ p idx) (hpsum : (∑ idx : J, p idx) = 1)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (hcov_base : ∀ e : E,
      sdpEdgeExcess (statePauliGram ρ_ref (v (eSrc e)) (v (eDst e))) ≤
        ∑ idx : J, p idx * (if SymmMem (eSrc e) (eDst e) (baseCand idx) then (1 : ℝ) else 0))
    (k₀ : K) :
    let src : E → V := fun e => v (eSrc e)
    let dst : E → V := fun e => v (eDst e)
    let cand : J → List (V × V) := fun idx => liftFin6Matching v (baseCand idx)
    let gVec := statePauliGramVec hρ
    let E_samp := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ idx : J, IsValidMatching (cand idx)) ∧
      (∀ (idx : J) (e : E), (dst e, src e) ∉ cand idx) ∧
      (∀ e : E,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ idx : J, p idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Measurable E_samp ∧
      Integrable E_samp (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : E, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : E, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst cand gVec E_samp E_best
  have hne : ∀ e : E, src e ≠ dst e := fun e => hv.ne (ne_of_lt (hlt e))
  have hvalid : ∀ idx : J, IsValidMatching (cand idx) :=
    fun idx => isValidMatching_liftFin6Matching hv (hvalid_base idx)
  have horient : ∀ (idx : J) (e : E), (dst e, src e) ∉ cand idx :=
    fun idx e => not_mem_liftFin6Matching_of_lt hv (hlt e) (baseCand idx)
  have hcov : ∀ e : E,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ idx : J, p idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0) := by
    intro e
    refine le_trans (hcov_base e) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun idx _ => ?_
    dsimp [src, dst, cand]
    simp only [mem_liftFin6Matching_iff_symmMem_of_lt hv (hlt e) (baseCand idx)]
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hpsum hcov
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hpsum hcov k₀
  exact ⟨hvalid, horient, hcov, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ### Base Subgraph Decompositions on `Fin 6`: `K_{3,3}`, `B_4`, and Twin-`C_5` -/

/-- Edge predicate `isK33BaseEdge i j` for standard `K_{3,3}` on `Fin 6` (`{0, 1, 2}` vs `{3, 4, 5}`). -/
def isK33BaseEdge (i j : Fin 6) : Bool :=
  decide ((i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3))

/-- Base candidate matchings `k33BaseCand` on `Fin 6` for `K_{3,3}`. -/
def k33BaseCand : Fin 6 → List (Fin 6 × Fin 6) :=
  k33Cand 0 1 2 3 4 5

/-- `3 × 3` bipartite matrix `k33BaseMat x` for `K_{3,3}` on `Fin 6`. -/
def k33BaseMat (x : Fin 6 → Fin 6 → ℝ) (a b : Fin 3) : ℝ :=
  x (![0, 1, 2] a) (![3, 4, 5] b)

/-- Closed-form Birkhoff–von Neumann weights `k33BaseWeights x` for `K_{3,3}` on `Fin 6`. -/
def k33BaseWeights (x : Fin 6 → Fin 6 → ℝ) : Fin 6 → ℝ :=
  birkhoff3Weights (nwComplete (k33BaseMat x))

theorem k33Base_coverage {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    (∀ idx : Fin 6, IsValidMatching (k33BaseCand idx)) ∧
      (∀ idx : Fin 6, 0 ≤ k33BaseWeights x idx) ∧
      (∑ idx : Fin 6, k33BaseWeights x idx) = 1 ∧
      (∀ i j : Fin 6, isK33BaseEdge i j = true →
        x i j ≤ ∑ idx : Fin 6, k33BaseWeights x idx *
          (if SymmMem i j (k33BaseCand idx) then (1 : ℝ) else 0)) := by
  have hvalid : ∀ idx : Fin 6, IsValidMatching (k33BaseCand idx) := by decide
  have hX0 : ∀ a b : Fin 3, 0 ≤ k33BaseMat x a b := fun a b => hx.nonneg _ _
  have hrow : ∀ a : Fin 3, k33BaseMat x a 0 + k33BaseMat x a 1 + k33BaseMat x a 2 ≤ 1 := by
    intro a; fin_cases a <;> dsimp [k33BaseMat]
    · linarith [hx.star_apply 0 1 2 3 4 5 (by decide), hx.nonneg 0 1, hx.nonneg 0 2]
    · linarith [hx.star_apply 1 0 2 3 4 5 (by decide), hx.nonneg 1 0, hx.nonneg 1 2]
    · linarith [hx.star_apply 2 0 1 3 4 5 (by decide), hx.nonneg 2 0, hx.nonneg 2 1]
  have hcol : ∀ b : Fin 3, k33BaseMat x 0 b + k33BaseMat x 1 b + k33BaseMat x 2 b ≤ 1 := by
    intro b; fin_cases b <;> dsimp [k33BaseMat]
    · linarith [hx.star_apply 3 0 1 2 4 5 (by decide), hx.symm 0 3, hx.symm 1 3, hx.symm 2 3,
        hx.nonneg 3 4, hx.nonneg 3 5]
    · linarith [hx.star_apply 4 0 1 2 3 5 (by decide), hx.symm 0 4, hx.symm 1 4, hx.symm 2 4,
        hx.nonneg 4 3, hx.nonneg 4 5]
    · linarith [hx.star_apply 5 0 1 2 3 4 (by decide), hx.symm 0 5, hx.symm 1 5, hx.symm 2 5,
        hx.nonneg 5 3, hx.nonneg 5 4]
  obtain ⟨_, hp0, hpsum, hdom⟩ :=
    subDoublyStochastic3_closedForm_birkhoff_majorization.2 (k33BaseMat x) hX0 hrow hcol
  have hmem : ∀ (a b : Fin 3) (idx : Fin 6),
      (if SymmMem (![(0 : Fin 6), 1, 2] a) (![3, 4, 5] b) (k33BaseCand idx) then (1 : ℝ) else 0) =
        (if s3Perm idx a = b then (1 : ℝ) else 0) := by
    intro a b idx
    have hiff : SymmMem (![(0 : Fin 6), 1, 2] a) (![3, 4, 5] b) (k33BaseCand idx) ↔
        s3Perm idx a = b := by
      revert a b idx; decide
    simp [hiff]
  have hcov_ab : ∀ a b : Fin 3,
      x (![0, 1, 2] a) (![3, 4, 5] b) ≤
        ∑ idx : Fin 6, k33BaseWeights x idx *
          (if SymmMem (![0, 1, 2] a) (![3, 4, 5] b) (k33BaseCand idx) then (1 : ℝ) else 0) := by
    intro a b
    simp_rw [hmem a b]
    exact hdom a b
  have hcov : ∀ i j : Fin 6, isK33BaseEdge i j = true →
      x i j ≤ ∑ idx : Fin 6, k33BaseWeights x idx *
        (if SymmMem i j (k33BaseCand idx) then (1 : ℝ) else 0) := by
    intro i j hij
    have hcases : (∃ a b : Fin 3, i = ![0, 1, 2] a ∧ j = ![3, 4, 5] b) ∨
        (∃ a b : Fin 3, j = ![0, 1, 2] a ∧ i = ![3, 4, 5] b) := by
      revert i j hij; decide
    rcases hcases with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · exact hcov_ab a b
    · rw [hx.symm]
      refine le_trans (hcov_ab a b) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [symmMem_comm]
  exact ⟨hvalid, hp0, hpsum, hcov⟩

/-- Edge predicate `isB4BaseEdge i j` for standard `B_4` on `Fin 6` (spine `{0, 1}`, pages `{2, 3, 4, 5}`). -/
def isB4BaseEdge (i j : Fin 6) : Bool :=
  decide (i ≠ j ∧ (i.val < 2 ∨ j.val < 2))

/-- Base candidate matchings `b4BaseCand` on `Fin 6` for `B_4`. -/
def b4BaseCand : Book4MatchingIdx → List (Fin 6 × Fin 6) :=
  book4Cand 0 1 2 3 4 5

/-- Closed-form Klein-four + page-peeling weights `b4BaseWeights x` for `B_4` on `Fin 6`. -/
def b4BaseWeights (x : Fin 6 → Fin 6 → ℝ) : Book4MatchingIdx → ℝ :=
  book4PolytopeWeights (x 0 1) ![x 0 2, x 0 3, x 0 4, x 0 5] ![x 1 2, x 1 3, x 1 4, x 1 5]

theorem b4Base_coverage {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    (∀ idx : Book4MatchingIdx, IsValidMatching (b4BaseCand idx)) ∧
      (∀ idx : Book4MatchingIdx, 0 ≤ b4BaseWeights x idx) ∧
      (∑ idx : Book4MatchingIdx, b4BaseWeights x idx) = 1 ∧
      (∀ i j : Fin 6, isB4BaseEdge i j = true →
        x i j ≤ ∑ idx : Book4MatchingIdx, b4BaseWeights x idx *
          (if SymmMem i j (b4BaseCand idx) then (1 : ℝ) else 0)) := by
  have hg149 := fourPageBook_closedForm_matching_decomposition_and_quantum_approximation
    (V := Fin 6) (K := Unit)
    (a := 0) (b := 1) (u₀ := 2) (u₁ := 3) (u₂ := 4) (u₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun _ => 0) (fun _ => le_refl 0)
    (baseProductState_posSemidef (fun _ => northBloch) (fun _ => northBloch_unit))
    (baseProductState_trace_one (fun _ => northBloch)) ()
  let p_vec : Fin 4 → ℝ := ![x 0 2, x 0 3, x 0 4, x 0 5]
  let q_vec : Fin 4 → ℝ := ![x 1 2, x 1 3, x 1 4, x 1 5]
  have hp0 : ∀ k : Fin 4, 0 ≤ p_vec k := by
    intro k; fin_cases k <;> exact hx.nonneg _ _
  have hq0 : ∀ k : Fin 4, 0 ≤ q_vec k := by
    intro k; fin_cases k <;> exact hx.nonneg _ _
  have hdeg_a : x 0 1 + p_vec 0 + p_vec 1 + p_vec 2 + p_vec 3 ≤ 1 :=
    hx.star_apply 0 1 2 3 4 5 (by decide)
  have hdeg_b : x 0 1 + q_vec 0 + q_vec 1 + q_vec 2 + q_vec 3 ≤ 1 := by
    dsimp [q_vec]; linarith [hx.star_apply 1 0 2 3 4 5 (by decide), hx.symm 0 1]
  have htri : ∀ k : Fin 4, x 0 1 + p_vec k + q_vec k ≤ 1 := by
    intro k; fin_cases k <;> dsimp [p_vec, q_vec]
    · linarith [(hx.tri 0 1 2 (by decide) (by decide) (by decide)).1]
    · linarith [(hx.tri 0 1 3 (by decide) (by decide) (by decide)).1]
    · linarith [(hx.tri 0 1 4 (by decide) (by decide) (by decide)).1]
    · linarith [(hx.tri 0 1 5 (by decide) (by decide) (by decide)).1]
  obtain ⟨_, hw0, hwsum, hrec⟩ := hg149.2.2.1 (x 0 1) p_vec q_vec (hx.nonneg 0 1) hp0 hq0 hdeg_a hdeg_b htri
  have hcov_e : ∀ e : Fin 9,
      x (book4Src 0 1 2 3 4 5 e) (book4Dst 0 1 2 3 4 5 e) ≤
        ∑ idx : Book4MatchingIdx, b4BaseWeights x idx *
          (if SymmMem (book4Src 0 1 2 3 4 5 e) (book4Dst 0 1 2 3 4 5 e) (b4BaseCand idx)
            then (1 : ℝ) else 0) := by
    intro e
    have hvec : x (book4Src 0 1 2 3 4 5 e) (book4Dst 0 1 2 3 4 5 e) =
        book4EdgeVec (x 0 1) p_vec q_vec e := by
      fin_cases e <;> rfl
    rw [hvec, ← hrec e]
    refine le_of_eq (Finset.sum_congr rfl fun idx _ => ?_)
    dsimp [b4BaseWeights, b4BaseCand, p_vec, q_vec]
    simp only [symmMem_iff_mem_of_reverse_not_mem (hg149.2.1 idx e)]
  have hcov : ∀ i j : Fin 6, isB4BaseEdge i j = true →
      x i j ≤ ∑ idx : Book4MatchingIdx, b4BaseWeights x idx *
        (if SymmMem i j (b4BaseCand idx) then (1 : ℝ) else 0) := by
    intro i j hij
    have hcases : (∃ e : Fin 9, i = book4Src 0 1 2 3 4 5 e ∧ j = book4Dst 0 1 2 3 4 5 e) ∨
        (∃ e : Fin 9, j = book4Src 0 1 2 3 4 5 e ∧ i = book4Dst 0 1 2 3 4 5 e) := by
      revert i j hij; decide
    rcases hcases with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact hcov_e e
    · rw [hx.symm]
      refine le_trans (hcov_e e) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [symmMem_comm]
  exact ⟨hg149.1, hw0, hwsum, hcov⟩

/-- Edge predicate `isTwinC5BaseEdge i j` for standard Twin-`C_5` on `Fin 6`
(5-cycle `(0, 1, 2, 3, 4)` and twin `5` adjacent to `1, 4`). -/
def isTwinC5BaseEdge (i j : Fin 6) : Bool :=
  decide (∃ e : Fin 7,
    (i = twinC5Src 0 1 2 3 4 5 e ∧ j = twinC5Dst 0 1 2 3 4 5 e) ∨
    (j = twinC5Src 0 1 2 3 4 5 e ∧ i = twinC5Dst 0 1 2 3 4 5 e))

/-- Base candidate matchings `twinC5BaseCand` on `Fin 6` for Twin-`C_5`. -/
def twinC5BaseCand : TwinC5MatchingIdx → List (Fin 6 × Fin 6) :=
  twinC5Cand 0 1 2 3 4 5

/-- Closed-form 21-matching weights `twinC5BaseWeights x` for Twin-`C_5` on `Fin 6`. -/
def twinC5BaseWeights (x : Fin 6 → Fin 6 → ℝ) : TwinC5MatchingIdx → ℝ :=
  twinC5PolytopeWeights ![x 0 1, x 1 2, x 2 3, x 3 4, x 4 0] (x 5 1) (x 5 4)

theorem twinC5Base_coverage {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    (∀ idx : TwinC5MatchingIdx, IsValidMatching (twinC5BaseCand idx)) ∧
      (∀ idx : TwinC5MatchingIdx, 0 ≤ twinC5BaseWeights x idx) ∧
      (∑ idx : TwinC5MatchingIdx, twinC5BaseWeights x idx) = 1 ∧
      (∀ i j : Fin 6, isTwinC5BaseEdge i j = true →
        x i j ≤ ∑ idx : TwinC5MatchingIdx, twinC5BaseWeights x idx *
          (if SymmMem i j (twinC5BaseCand idx) then (1 : ℝ) else 0)) := by
  let xc : Fin 5 → ℝ := ![x 0 1, x 1 2, x 2 3, x 3 4, x 4 0]
  have hval := twinC5Cand_valid_and_coverage (V := Fin 6)
    (u₀ := 0) (u₁ := 1) (u₂ := 2) (u₃ := 3) (u₄ := 4) (u₅ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    xc (x 5 1) (x 5 4)
  have hxc0 : ∀ k : Fin 5, 0 ≤ xc k := by
    intro k; fin_cases k <;> exact hx.nonneg _ _
  have hd0 : xc 4 + xc 0 ≤ 1 := by
    dsimp [xc]; linarith [hx.star_apply 0 1 2 3 4 5 (by decide), hx.symm 4 0,
      hx.nonneg 0 2, hx.nonneg 0 3, hx.nonneg 0 5]
  have hd1 : xc 0 + xc 1 + x 5 1 ≤ 1 := by
    dsimp [xc]; linarith [hx.star_apply 1 0 2 3 4 5 (by decide), hx.symm 0 1, hx.symm 5 1,
      hx.nonneg 1 3, hx.nonneg 1 4]
  have hd2 : xc 1 + xc 2 ≤ 1 := by
    dsimp [xc]; linarith [hx.star_apply 2 0 1 3 4 5 (by decide), hx.symm 1 2,
      hx.nonneg 2 0, hx.nonneg 2 4, hx.nonneg 2 5]
  have hd3 : xc 2 + xc 3 ≤ 1 := by
    dsimp [xc]; linarith [hx.star_apply 3 0 1 2 4 5 (by decide), hx.symm 2 3,
      hx.nonneg 3 0, hx.nonneg 3 1, hx.nonneg 3 5]
  have hd4 : xc 3 + xc 4 + x 5 4 ≤ 1 := by
    dsimp [xc]; linarith [hx.star_apply 4 0 1 2 3 5 (by decide), hx.symm 3 4, hx.symm 5 4,
      hx.nonneg 4 1, hx.nonneg 4 2]
  have hd5 : x 5 1 + x 5 4 ≤ 1 := by
    linarith [hx.star_apply 5 0 1 2 3 4 (by decide),
      hx.nonneg 5 0, hx.nonneg 5 2, hx.nonneg 5 3]
  have hodd0 : xc 0 + xc 1 + xc 2 + xc 3 + xc 4 ≤ 2 :=
    hx.c5_apply 0 1 2 3 4 5 (by decide)
  have hodd5 : x 5 1 + xc 1 + xc 2 + xc 3 + x 5 4 ≤ 2 := by
    dsimp [xc]; linarith [hx.c5_apply 5 1 2 3 4 0 (by decide), hx.symm 4 5]
  obtain ⟨hw0, hwsum⟩ := twinC5PolytopeWeights_nonneg_and_sum xc (x 5 1) (x 5 4)
    hxc0 (hx.nonneg 5 1) (hx.nonneg 5 4) hd0 hd1 hd2 hd3 hd4 hd5 hodd0 hodd5
  have hcov_e : ∀ e : Fin 7,
      x (twinC5Src 0 1 2 3 4 5 e) (twinC5Dst 0 1 2 3 4 5 e) ≤
        ∑ idx : TwinC5MatchingIdx, twinC5BaseWeights x idx *
          (if SymmMem (twinC5Src 0 1 2 3 4 5 e) (twinC5Dst 0 1 2 3 4 5 e) (twinC5BaseCand idx)
            then (1 : ℝ) else 0) := by
    intro e
    have hvec : x (twinC5Src 0 1 2 3 4 5 e) (twinC5Dst 0 1 2 3 4 5 e) =
        twinC5EdgeVec xc (x 5 1) (x 5 4) e := by
      fin_cases e <;> rfl
    rw [hvec, ← hval.2.2 e]
    refine le_of_eq (Finset.sum_congr rfl fun idx _ => ?_)
    dsimp [twinC5BaseWeights, twinC5BaseCand, xc]
    simp only [symmMem_iff_mem_of_reverse_not_mem (hval.2.1 idx e)]
  have hcov : ∀ i j : Fin 6, isTwinC5BaseEdge i j = true →
      x i j ≤ ∑ idx : TwinC5MatchingIdx, twinC5BaseWeights x idx *
        (if SymmMem i j (twinC5BaseCand idx) then (1 : ℝ) else 0) := by
    intro i j hij
    rcases of_decide_eq_true hij with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hcov_e e
    · rw [hx.symm]
      refine le_trans (hcov_e e) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [symmMem_comm]
  exact ⟨hval.1, hw0, hwsum, hcov⟩

/-! ### 22-Branch Triangle-Free Classification and Unconditional Quantum Approximation on `K_{1,2,3}` (`G162`) -/

/-- Explicit 11-term expansion of `∑ i : Fin 11, f i`. -/
theorem fin_sum_univ_eleven {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    (∑ i : Fin 11, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero, ← add_assoc]
  rfl

/-- Canonical `Fin 6` source vertex map `k123Fin6Src : Fin 11 → Fin 6` for `K_{1,2,3}`
(hub `0`, part `B = {1, 2}`, part `C = {3, 4, 5}`). -/
def k123Fin6Src : Fin 11 → Fin 6 :=
  ![0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- Canonical `Fin 6` destination vertex map `k123Fin6Dst : Fin 11 → Fin 6` for `K_{1,2,3}`. -/
def k123Fin6Dst : Fin 11 → Fin 6 :=
  ![1, 2, 3, 4, 5, 3, 4, 5, 3, 4, 5]

/-- Source vertex map `k123Src v₀ v₁ v₂ v₃ v₄ v₅ : Fin 11 → V` for the 11-edge complete
tripartite graph `K_{1,2,3}`. -/
def k123Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (e : Fin 11) : V :=
  ![v₀, v₁, v₂, v₃, v₄, v₅] (k123Fin6Src e)

/-- Destination vertex map `k123Dst v₀ v₁ v₂ v₃ v₄ v₅ : Fin 11 → V` for `K_{1,2,3}`. -/
def k123Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (e : Fin 11) : V :=
  ![v₀, v₁, v₂, v₃, v₄, v₅] (k123Fin6Dst e)

/-- Symmetric edge predicate `isK123BaseEdge i j` for standard `K_{1,2,3}` on `Fin 6`. -/
def isK123BaseEdge (i j : Fin 6) : Bool :=
  decide (∃ e : Fin 11,
    (i = k123Fin6Src e ∧ j = k123Fin6Dst e) ∨
    (j = k123Fin6Src e ∧ i = k123Fin6Dst e))

/-- The 4 vertex permutations `k123K33Perm : Fin 4 → Fin 6 → Fin 6` embedding `K_{3,3}` into `K_{1,2,3}`. -/
def k123K33Perm (k : Fin 4) : Fin 6 → Fin 6 :=
  match k.val with
  | 0 => ![0, 1, 2, 3, 4, 5]
  | 1 => ![0, 4, 5, 1, 2, 3]
  | 2 => ![0, 3, 5, 1, 2, 4]
  | _ => ![0, 3, 4, 1, 2, 5]

/-- The 6 vertex permutations `k123B4Perm : Fin 6 → Fin 6 → Fin 6` embedding `B_4` into `K_{1,2,3}`. -/
def k123B4Perm (k : Fin 6) : Fin 6 → Fin 6 :=
  match k.val with
  | 0 => ![1, 2, 0, 3, 4, 5]
  | 1 => ![0, 1, 2, 3, 4, 5]
  | 2 => ![0, 2, 1, 3, 4, 5]
  | 3 => ![0, 3, 1, 2, 4, 5]
  | 4 => ![0, 4, 1, 2, 3, 5]
  | _ => ![0, 5, 1, 2, 3, 4]

/-- The 12 vertex permutations `k123TwinPerm : Fin 12 → Fin 6 → Fin 6` embedding Twin-`C_5` into `K_{1,2,3}`. -/
def k123TwinPerm (k : Fin 12) : Fin 6 → Fin 6 :=
  match k.val with
  | 0 => ![4, 0, 2, 3, 1, 5]
  | 1 => ![3, 0, 2, 4, 1, 5]
  | 2 => ![3, 0, 2, 5, 1, 4]
  | 3 => ![3, 1, 5, 0, 2, 4]
  | 4 => ![3, 1, 4, 0, 2, 5]
  | 5 => ![4, 1, 3, 0, 2, 5]
  | 6 => ![4, 0, 1, 3, 2, 5]
  | 7 => ![3, 0, 1, 4, 2, 5]
  | 8 => ![3, 0, 1, 5, 2, 4]
  | 9 => ![3, 1, 0, 5, 2, 4]
  | 10 => ![3, 1, 0, 4, 2, 5]
  | _ => ![4, 1, 0, 3, 2, 5]

/-- Branch index type `K123BranchIdx` for the 22 triangle-free support branches of `K_{1,2,3}`
(`4` copies of `K_{3,3}`, `6` copies of `B_4`, and `12` copies of Twin-`C_5`). -/
abbrev K123BranchIdx : Type := Fin 4 ⊕ Fin 6 ⊕ Fin 12

/-- Unified matching index type `K123MatchingIdx` for `K_{1,2,3}`. -/
abbrev K123MatchingIdx : Type :=
  (Fin 4 × Fin 6) ⊕ (Fin 6 × Book4MatchingIdx) ⊕ (Fin 12 × TwinC5MatchingIdx)

/-- Zero-excess branch condition `k123BranchCond x b` for each of the 22 branches `b : K123BranchIdx`. -/
def k123BranchCond (x : Fin 6 → Fin 6 → ℝ) (b : K123BranchIdx) : Prop :=
  match b with
  | Sum.inl k =>
      match k.val with
      | 0 => x 0 1 = 0 ∧ x 0 2 = 0
      | 1 => x 0 4 = 0 ∧ x 0 5 = 0 ∧ x 1 3 = 0 ∧ x 2 3 = 0
      | 2 => x 0 3 = 0 ∧ x 0 5 = 0 ∧ x 1 4 = 0 ∧ x 2 4 = 0
      | _ => x 0 3 = 0 ∧ x 0 4 = 0 ∧ x 1 5 = 0 ∧ x 2 5 = 0
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => x 0 3 = 0 ∧ x 0 4 = 0 ∧ x 0 5 = 0
      | 1 => x 2 3 = 0 ∧ x 2 4 = 0 ∧ x 2 5 = 0
      | 2 => x 1 3 = 0 ∧ x 1 4 = 0 ∧ x 1 5 = 0
      | 3 => x 1 4 = 0 ∧ x 1 5 = 0 ∧ x 2 4 = 0 ∧ x 2 5 = 0
      | 4 => x 1 3 = 0 ∧ x 1 5 = 0 ∧ x 2 3 = 0 ∧ x 2 5 = 0
      | _ => x 1 3 = 0 ∧ x 1 4 = 0 ∧ x 2 3 = 0 ∧ x 2 4 = 0
  | Sum.inr (Sum.inr k) =>
      match k.val with
      | 0 => x 0 1 = 0 ∧ x 0 3 = 0 ∧ x 2 4 = 0 ∧ x 2 5 = 0
      | 1 => x 0 1 = 0 ∧ x 0 4 = 0 ∧ x 2 3 = 0 ∧ x 2 5 = 0
      | 2 => x 0 1 = 0 ∧ x 0 5 = 0 ∧ x 2 3 = 0 ∧ x 2 4 = 0
      | 3 => x 0 1 = 0 ∧ x 0 3 = 0 ∧ x 0 4 = 0 ∧ x 2 5 = 0
      | 4 => x 0 1 = 0 ∧ x 0 3 = 0 ∧ x 0 5 = 0 ∧ x 2 4 = 0
      | 5 => x 0 1 = 0 ∧ x 0 4 = 0 ∧ x 0 5 = 0 ∧ x 2 3 = 0
      | 6 => x 0 2 = 0 ∧ x 0 3 = 0 ∧ x 1 4 = 0 ∧ x 1 5 = 0
      | 7 => x 0 2 = 0 ∧ x 0 4 = 0 ∧ x 1 3 = 0 ∧ x 1 5 = 0
      | 8 => x 0 2 = 0 ∧ x 0 5 = 0 ∧ x 1 3 = 0 ∧ x 1 4 = 0
      | 9 => x 0 2 = 0 ∧ x 0 3 = 0 ∧ x 0 4 = 0 ∧ x 1 5 = 0
      | 10 => x 0 2 = 0 ∧ x 0 3 = 0 ∧ x 0 5 = 0 ∧ x 1 4 = 0
      | _ => x 0 2 = 0 ∧ x 0 4 = 0 ∧ x 0 5 = 0 ∧ x 1 3 = 0

theorem tri_zero_third {a b c : ℝ} (ht : a = 0 ∨ c = 0 ∨ b = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    c = 0 := by
  rcases ht with h | h | h
  · exact False.elim (ha h)
  · exact h
  · exact False.elim (hb h)

/-- 22-branch triangle-free support classification for `K_{1,2,3}`: any `x : Fin 6 → Fin 6 → ℝ`
satisfying the 6 triangle zero-excess disjunctions on `{0, b, c}` (`b ∈ {1, 2}`, `c ∈ {3, 4, 5}`)
satisfies `k123BranchCond x b` for at least one branch `b : K123BranchIdx`. -/
theorem k123_exists_branch {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    ∃ b : K123BranchIdx, k123BranchCond x b := by
  have ht13 : x 0 1 = 0 ∨ x 1 3 = 0 ∨ x 0 3 = 0 := (hx.tri 0 1 3 (by decide) (by decide) (by decide)).2
  have ht14 : x 0 1 = 0 ∨ x 1 4 = 0 ∨ x 0 4 = 0 := (hx.tri 0 1 4 (by decide) (by decide) (by decide)).2
  have ht15 : x 0 1 = 0 ∨ x 1 5 = 0 ∨ x 0 5 = 0 := (hx.tri 0 1 5 (by decide) (by decide) (by decide)).2
  have ht23 : x 0 2 = 0 ∨ x 2 3 = 0 ∨ x 0 3 = 0 := (hx.tri 0 2 3 (by decide) (by decide) (by decide)).2
  have ht24 : x 0 2 = 0 ∨ x 2 4 = 0 ∨ x 0 4 = 0 := (hx.tri 0 2 4 (by decide) (by decide) (by decide)).2
  have ht25 : x 0 2 = 0 ∨ x 2 5 = 0 ∨ x 0 5 = 0 := (hx.tri 0 2 5 (by decide) (by decide) (by decide)).2
  rcases em (x 0 1 = 0) with h01 | h01 <;> rcases em (x 0 2 = 0) with h02 | h02
  · exact ⟨Sum.inl 0, h01, h02⟩
  · rcases em (x 0 3 = 0) with h03 | h03 <;>
      rcases em (x 0 4 = 0) with h04 | h04 <;>
      rcases em (x 0 5 = 0) with h05 | h05
    · exact ⟨Sum.inr (Sum.inl 0), h03, h04, h05⟩
    · exact ⟨Sum.inr (Sum.inr 3), h01, h03, h04, tri_zero_third ht25 h02 h05⟩
    · exact ⟨Sum.inr (Sum.inr 4), h01, h03, h05, tri_zero_third ht24 h02 h04⟩
    · exact ⟨Sum.inr (Sum.inr 0), h01, h03, tri_zero_third ht24 h02 h04, tri_zero_third ht25 h02 h05⟩
    · exact ⟨Sum.inr (Sum.inr 5), h01, h04, h05, tri_zero_third ht23 h02 h03⟩
    · exact ⟨Sum.inr (Sum.inr 1), h01, h04, tri_zero_third ht23 h02 h03, tri_zero_third ht25 h02 h05⟩
    · exact ⟨Sum.inr (Sum.inr 2), h01, h05, tri_zero_third ht23 h02 h03, tri_zero_third ht24 h02 h04⟩
    · exact ⟨Sum.inr (Sum.inl 1), tri_zero_third ht23 h02 h03, tri_zero_third ht24 h02 h04, tri_zero_third ht25 h02 h05⟩
  · rcases em (x 0 3 = 0) with h03 | h03 <;>
      rcases em (x 0 4 = 0) with h04 | h04 <;>
      rcases em (x 0 5 = 0) with h05 | h05
    · exact ⟨Sum.inr (Sum.inl 0), h03, h04, h05⟩
    · exact ⟨Sum.inr (Sum.inr 9), h02, h03, h04, tri_zero_third ht15 h01 h05⟩
    · exact ⟨Sum.inr (Sum.inr 10), h02, h03, h05, tri_zero_third ht14 h01 h04⟩
    · exact ⟨Sum.inr (Sum.inr 6), h02, h03, tri_zero_third ht14 h01 h04, tri_zero_third ht15 h01 h05⟩
    · exact ⟨Sum.inr (Sum.inr 11), h02, h04, h05, tri_zero_third ht13 h01 h03⟩
    · exact ⟨Sum.inr (Sum.inr 7), h02, h04, tri_zero_third ht13 h01 h03, tri_zero_third ht15 h01 h05⟩
    · exact ⟨Sum.inr (Sum.inr 8), h02, h05, tri_zero_third ht13 h01 h03, tri_zero_third ht14 h01 h04⟩
    · exact ⟨Sum.inr (Sum.inl 2), tri_zero_third ht13 h01 h03, tri_zero_third ht14 h01 h04, tri_zero_third ht15 h01 h05⟩
  · rcases em (x 0 3 = 0) with h03 | h03 <;>
      rcases em (x 0 4 = 0) with h04 | h04 <;>
      rcases em (x 0 5 = 0) with h05 | h05
    · exact ⟨Sum.inr (Sum.inl 0), h03, h04, h05⟩
    · exact ⟨Sum.inl 3, h03, h04, tri_zero_third ht15 h01 h05, tri_zero_third ht25 h02 h05⟩
    · exact ⟨Sum.inl 2, h03, h05, tri_zero_third ht14 h01 h04, tri_zero_third ht24 h02 h04⟩
    · exact ⟨Sum.inr (Sum.inl 3), tri_zero_third ht14 h01 h04, tri_zero_third ht15 h01 h05,
        tri_zero_third ht24 h02 h04, tri_zero_third ht25 h02 h05⟩
    · exact ⟨Sum.inl 1, h04, h05, tri_zero_third ht13 h01 h03, tri_zero_third ht23 h02 h03⟩
    · exact ⟨Sum.inr (Sum.inl 4), tri_zero_third ht13 h01 h03, tri_zero_third ht15 h01 h05,
        tri_zero_third ht23 h02 h03, tri_zero_third ht25 h02 h05⟩
    · exact ⟨Sum.inr (Sum.inl 5), tri_zero_third ht13 h01 h03, tri_zero_third ht14 h01 h04,
        tri_zero_third ht23 h02 h03, tri_zero_third ht24 h02 h04⟩
    · exact ⟨Sum.inr (Sum.inl 2), tri_zero_third ht13 h01 h03, tri_zero_third ht14 h01 h04, tri_zero_third ht15 h01 h05⟩

/-- Base `Fin 6` candidate matching family `k123BaseCand` on `K123MatchingIdx`. -/
def k123BaseCand (m : K123MatchingIdx) : List (Fin 6 × Fin 6) :=
  match m with
  | Sum.inl (k, idx) => (k33BaseCand idx).map (Prod.map (k123K33Perm k) (k123K33Perm k))
  | Sum.inr (Sum.inl (k, idx)) => (b4BaseCand idx).map (Prod.map (k123B4Perm k) (k123B4Perm k))
  | Sum.inr (Sum.inr (k, idx)) => (twinC5BaseCand idx).map (Prod.map (k123TwinPerm k) (k123TwinPerm k))

/-- Lifted candidate matching family `k123Cand v₀ v₁ v₂ v₃ v₄ v₅` on `K_{1,2,3}`. -/
def k123Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (m : K123MatchingIdx) : List (V × V) :=
  liftFin6Matching ![v₀, v₁, v₂, v₃, v₄, v₅] (k123BaseCand m)

/-- Active branch selector `k123ActiveBranch x : K123BranchIdx` on `K_{1,2,3}`. -/
noncomputable def k123ActiveBranch (x : Fin 6 → Fin 6 → ℝ) : K123BranchIdx :=
  selectBranch (k123BranchCond x) (Sum.inl 0)

/-- Base `Fin 6` probability weights `k123BaseWeights x` on `K123MatchingIdx`. -/
noncomputable def k123BaseWeights (x : Fin 6 → Fin 6 → ℝ) (m : K123MatchingIdx) : ℝ :=
  let b := k123ActiveBranch x
  match m with
  | Sum.inl (k, idx) =>
      if b = Sum.inl k then
        k33BaseWeights (fun i j => x (k123K33Perm k i) (k123K33Perm k j)) idx
      else 0
  | Sum.inr (Sum.inl (k, idx)) =>
      if b = Sum.inr (Sum.inl k) then
        b4BaseWeights (fun i j => x (k123B4Perm k i) (k123B4Perm k j)) idx
      else 0
  | Sum.inr (Sum.inr (k, idx)) =>
      if b = Sum.inr (Sum.inr k) then
        twinC5BaseWeights (fun i j => x (k123TwinPerm k i) (k123TwinPerm k j)) idx
      else 0

theorem sum_k123MatchingIdx_ite
    (b_act : K123BranchIdx)
    (g₁ : Fin 4 → Fin 6 → ℝ)
    (g₂ : Fin 6 → Book4MatchingIdx → ℝ)
    (g₃ : Fin 12 → TwinC5MatchingIdx → ℝ) :
    (∑ m : K123MatchingIdx,
      match m with
      | Sum.inl (k, idx) => if b_act = Sum.inl k then g₁ k idx else 0
      | Sum.inr (Sum.inl (k, idx)) => if b_act = Sum.inr (Sum.inl k) then g₂ k idx else 0
      | Sum.inr (Sum.inr (k, idx)) => if b_act = Sum.inr (Sum.inr k) then g₃ k idx else 0) =
    match b_act with
    | Sum.inl k => ∑ idx : Fin 6, g₁ k idx
    | Sum.inr (Sum.inl k) => ∑ idx : Book4MatchingIdx, g₂ k idx
    | Sum.inr (Sum.inr k) => ∑ idx : TwinC5MatchingIdx, g₃ k idx := by
  rcases b_act with k | (k | k) <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem k123K33Perm_injective (k : Fin 4) : Function.Injective (k123K33Perm k) := by
  revert k; decide

theorem k123B4Perm_injective (k : Fin 6) : Function.Injective (k123B4Perm k) := by
  revert k; decide

theorem k123TwinPerm_injective (k : Fin 12) : Function.Injective (k123TwinPerm k) := by
  revert k; decide

theorem k123Base_coverage {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    (∀ m : K123MatchingIdx, IsValidMatching (k123BaseCand m)) ∧
      (∀ m : K123MatchingIdx, 0 ≤ k123BaseWeights x m) ∧
      (∑ m : K123MatchingIdx, k123BaseWeights x m) = 1 ∧
      (∀ e : Fin 11,
        x (k123Fin6Src e) (k123Fin6Dst e) ≤
          ∑ m : K123MatchingIdx, k123BaseWeights x m *
            (if SymmMem (k123Fin6Src e) (k123Fin6Dst e) (k123BaseCand m) then (1 : ℝ) else 0)) ∧
      (∀ i j : Fin 6, isK123BaseEdge i j = true →
        x i j ≤ ∑ m : K123MatchingIdx, k123BaseWeights x m *
          (if SymmMem i j (k123BaseCand m) then (1 : ℝ) else 0)) := by
  have hvalid : ∀ m : K123MatchingIdx, IsValidMatching (k123BaseCand m) := by
    rintro (⟨k, idx⟩ | ⟨k, idx⟩ | ⟨k, idx⟩)
    · exact isValidMatching_map_of_injective (k123K33Perm_injective k) ((k33Base_coverage hx).1 idx)
    · exact isValidMatching_map_of_injective (k123B4Perm_injective k) ((b4Base_coverage hx).1 idx)
    · exact isValidMatching_map_of_injective (k123TwinPerm_injective k) ((twinC5Base_coverage hx).1 idx)
  have hk33 : ∀ k : Fin 4,
      let y := fun i j => x (k123K33Perm k i) (k123K33Perm k j)
      (∀ idx : Fin 6, 0 ≤ k33BaseWeights y idx) ∧
        (∑ idx : Fin 6, k33BaseWeights y idx) = 1 ∧
        (∀ a b : Fin 6, isK33BaseEdge a b = true →
          y a b ≤ ∑ idx : Fin 6, k33BaseWeights y idx *
            (if SymmMem a b (k33BaseCand idx) then (1 : ℝ) else 0)) := by
    intro k
    have h := k33Base_coverage (hx.comp (k123K33Perm_injective k))
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hb4 : ∀ k : Fin 6,
      let y := fun i j => x (k123B4Perm k i) (k123B4Perm k j)
      (∀ idx : Book4MatchingIdx, 0 ≤ b4BaseWeights y idx) ∧
        (∑ idx : Book4MatchingIdx, b4BaseWeights y idx) = 1 ∧
        (∀ a b : Fin 6, isB4BaseEdge a b = true →
          y a b ≤ ∑ idx : Book4MatchingIdx, b4BaseWeights y idx *
            (if SymmMem a b (b4BaseCand idx) then (1 : ℝ) else 0)) := by
    intro k
    have h := b4Base_coverage (hx.comp (k123B4Perm_injective k))
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have htwin : ∀ k : Fin 12,
      let y := fun i j => x (k123TwinPerm k i) (k123TwinPerm k j)
      (∀ idx : TwinC5MatchingIdx, 0 ≤ twinC5BaseWeights y idx) ∧
        (∑ idx : TwinC5MatchingIdx, twinC5BaseWeights y idx) = 1 ∧
        (∀ a b : Fin 6, isTwinC5BaseEdge a b = true →
          y a b ≤ ∑ idx : TwinC5MatchingIdx, twinC5BaseWeights y idx *
            (if SymmMem a b (twinC5BaseCand idx) then (1 : ℝ) else 0)) := by
    intro k
    have h := twinC5Base_coverage (hx.comp (k123TwinPerm_injective k))
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hw0 : ∀ m : K123MatchingIdx, 0 ≤ k123BaseWeights x m := by
    rintro (⟨k, idx⟩ | ⟨k, idx⟩ | ⟨k, idx⟩) <;> dsimp [k123BaseWeights] <;> split_ifs
    · exact (hk33 k).1 idx
    · exact le_refl 0
    · exact (hb4 k).1 idx
    · exact le_refl 0
    · exact (htwin k).1 idx
    · exact le_refl 0
  have hwsum : (∑ m : K123MatchingIdx, k123BaseWeights x m) = 1 := by
    unfold k123BaseWeights
    rw [sum_k123MatchingIdx_ite (k123ActiveBranch x)]
    rcases k123ActiveBranch x with k | (k | k)
    · exact (hk33 k).2.1
    · exact (hb4 k).2.1
    · exact (htwin k).2.1
  have hbranch : k123BranchCond x (k123ActiveBranch x) :=
    selectBranch_spec (k123BranchCond x) (Sum.inl 0) (k123_exists_branch hx)
  have hcov_e : ∀ e : Fin 11,
      x (k123Fin6Src e) (k123Fin6Dst e) ≤
        ∑ m : K123MatchingIdx, k123BaseWeights x m *
          (if SymmMem (k123Fin6Src e) (k123Fin6Dst e) (k123BaseCand m) then (1 : ℝ) else 0) := by
    intro e
    let i := k123Fin6Src e
    let j := k123Fin6Dst e
    let g₁ : Fin 4 → Fin 6 → ℝ := fun k idx =>
      k33BaseWeights (fun a b => x (k123K33Perm k a) (k123K33Perm k b)) idx *
        (if SymmMem i j (k123BaseCand (Sum.inl (k, idx))) then (1 : ℝ) else 0)
    let g₂ : Fin 6 → Book4MatchingIdx → ℝ := fun k idx =>
      b4BaseWeights (fun a b => x (k123B4Perm k a) (k123B4Perm k b)) idx *
        (if SymmMem i j (k123BaseCand (Sum.inr (Sum.inl (k, idx)))) then (1 : ℝ) else 0)
    let g₃ : Fin 12 → TwinC5MatchingIdx → ℝ := fun k idx =>
      twinC5BaseWeights (fun a b => x (k123TwinPerm k a) (k123TwinPerm k b)) idx *
        (if SymmMem i j (k123BaseCand (Sum.inr (Sum.inr (k, idx)))) then (1 : ℝ) else 0)
    have hite :
        (∑ m : K123MatchingIdx, k123BaseWeights x m *
          (if SymmMem i j (k123BaseCand m) then (1 : ℝ) else 0)) =
        ∑ m : K123MatchingIdx,
          match m with
          | Sum.inl (k, idx) => if k123ActiveBranch x = Sum.inl k then g₁ k idx else 0
          | Sum.inr (Sum.inl (k, idx)) => if k123ActiveBranch x = Sum.inr (Sum.inl k) then g₂ k idx else 0
          | Sum.inr (Sum.inr (k, idx)) => if k123ActiveBranch x = Sum.inr (Sum.inr k) then g₃ k idx else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases m with ⟨k, idx⟩ | ⟨k, idx⟩ | ⟨k, idx⟩ <;>
        dsimp [k123BaseWeights, g₁, g₂, g₃] <;> split_ifs <;> ring
    change x i j ≤ ∑ m : K123MatchingIdx, k123BaseWeights x m *
      (if SymmMem i j (k123BaseCand m) then (1 : ℝ) else 0)
    rw [hite, sum_k123MatchingIdx_ite (k123ActiveBranch x) g₁ g₂ g₃]
    generalize k123ActiveBranch x = b_act at hbranch ⊢
    rcases b_act with k | (k | k)
    · apply perm_symmMem_cover (hk33 k).1 (k123K33Perm_injective k) (hk33 k).2.2
      fin_cases k
      · rcases hbranch with ⟨h1, h2⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2
      · rcases hbranch with ⟨h1, h2, h3, h4⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3 | exact Or.inr h4
      · rcases hbranch with ⟨h1, h2, h3, h4⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3 | exact Or.inr h4
      · rcases hbranch with ⟨h1, h2, h3, h4⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3 | exact Or.inr h4
    · apply perm_symmMem_cover (hb4 k).1 (k123B4Perm_injective k) (hb4 k).2.2
      fin_cases k
      · rcases hbranch with ⟨h1, h2, h3⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
      · rcases hbranch with ⟨h1, h2, h3⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
      · rcases hbranch with ⟨h1, h2, h3⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
      · rcases hbranch with ⟨h1, h2, h3, h4⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3 | exact Or.inr h4
      · rcases hbranch with ⟨h1, h2, h3, h4⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3 | exact Or.inr h4
      · rcases hbranch with ⟨h1, h2, h3, h4⟩
        fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3 | exact Or.inr h4
    · apply perm_symmMem_cover (htwin k).1 (k123TwinPerm_injective k) (htwin k).2.2
      fin_cases k <;>
        { rcases hbranch with ⟨h1, h2, h3, h4⟩
          fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3 | exact Or.inr h4 }
  have hcov : ∀ i j : Fin 6, isK123BaseEdge i j = true →
      x i j ≤ ∑ m : K123MatchingIdx, k123BaseWeights x m *
        (if SymmMem i j (k123BaseCand m) then (1 : ℝ) else 0) := by
    intro i j hij
    rcases of_decide_eq_true hij with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hcov_e e
    · rw [hx.symm]
      refine le_trans (hcov_e e) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [symmMem_comm]
  exact ⟨hvalid, hw0, hwsum, hcov_e, hcov⟩

/-- **`G162` (22-Branch Triangle-Free Support Classification and Unconditional Quantum Approximation
on the 11-Edge Complete Tripartite Graph `K_{1,2,3} = K_1 ∨ K_{2,3}`)**:
For any 6 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅ ∈ V` (with hub `A = {v₀}`,
`B = {v₁, v₂}`, `C = {v₃, v₄, v₅}`), any non-negative edge weights `w : Fin 11 → ℝ` (`0 ≤ w e`),
any physical `n`-qubit reference density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`),
and any multi-sample batch index `k₀ : K` — **unconditionally**:
1. The 11 edge excesses `x_ρ e = sdpEdgeExcess (statePauliGram ρ_ref (k123Src ... e) (k123Dst ... e))`
   satisfy the 6-vertex odd-set inequality `(∑ e : Fin 11, x_ρ e) ≤ 3` and fall into at least one of
   the 22 triangle-free support branches `k123BranchCond`;
2. Every `k123Cand v₀ v₁ v₂ v₃ v₄ v₅ m` (`m : K123MatchingIdx`) is a valid matching with no
   reversed edges;
3. The closed-form distribution `p_ρ = k123BaseWeights x_mat` satisfies `0 ≤ p_ρ m`,
   `(∑ m : K123MatchingIdx, p_ρ m) = 1`, and covers every edge `e : Fin 11`;
4. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem completeTripartiteK123_triangleFree_classification_and_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (w : Fin 11 → ℝ) (hw : ∀ e : Fin 11, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let v : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
    let x_mat : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v i) (v j))
    let src := k123Src v₀ v₁ v₂ v₃ v₄ v₅
    let dst := k123Dst v₀ v₁ v₂ v₃ v₄ v₅
    let cand := k123Cand v₀ v₁ v₂ v₃ v₄ v₅
    let p_ρ := k123BaseWeights x_mat
    let j₀ : K123MatchingIdx := Sum.inl (0, 0)
    let gVec := statePauliGramVec hρ
    let E_samp := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∃ b : K123BranchIdx, k123BranchCond x_mat b) ∧
      (∑ e : Fin 11, sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ≤ 3 ∧
      (∀ m : K123MatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : K123MatchingIdx) (e : Fin 11), (dst e, src e) ∉ cand m) ∧
      (∀ m : K123MatchingIdx, 0 ≤ p_ρ m) ∧
      (∑ m : K123MatchingIdx, p_ρ m) = 1 ∧
      (∀ e : Fin 11,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ m : K123MatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Measurable E_samp ∧
      Integrable E_samp (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 11, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 11, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro v x_mat src dst cand p_ρ j₀ gVec E_samp E_best
  have hv : Function.Injective v :=
    fin6Vec_injective h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hx : IsFin6SDPExcess x_mat := isFin6SDPExcess_statePauliGram hv hρ htr
  have hsum3 : (∑ e : Fin 11, x_mat (k123Fin6Src e) (k123Fin6Dst e)) ≤ 3 := by
    rw [fin_sum_univ_eleven]
    dsimp [k123Fin6Src, k123Fin6Dst]
    linarith [hx.star_apply 0 1 2 3 4 5 (by decide),
      hx.star_apply 1 0 2 3 4 5 (by decide),
      hx.star_apply 2 0 1 3 4 5 (by decide),
      hx.nonneg 1 0, hx.nonneg 1 2, hx.nonneg 2 0, hx.nonneg 2 1]
  obtain ⟨hvalid_base, hp0, hpsum, hcov_e, _⟩ := k123Base_coverage hx
  have hlt : ∀ e : Fin 11, k123Fin6Src e < k123Fin6Dst e := by decide
  obtain ⟨hvalid, horient, hcov, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩ :=
    fin6Subgraph_quantum_approximation_of_base_coverage
      hv k123Fin6Src k123Fin6Dst hlt w hw k123BaseCand j₀ hvalid_base p_ρ hp0 hpsum hρ htr hcov_e k₀
  exact ⟨k123_exists_branch hx, hsum3, hvalid, horient, hp0, hpsum, hcov,
    hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ### Unconditional Quantum Approximation on the 12-Edge Split Graph `K_3 ∨ K̄_3 = K_6 \ E(K_3)` (`G163`) -/

/-- Canonical `Fin 6` source vertex map `k3BarK3Fin6Src : Fin 12 → Fin 6` for `K_3 ∨ K̄_3`
(3-clique `U = {0, 1, 2}` and independent set `W = {3, 4, 5}`). -/
def k3BarK3Fin6Src : Fin 12 → Fin 6 :=
  ![0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- Canonical `Fin 6` destination vertex map `k3BarK3Fin6Dst : Fin 12 → Fin 6` for `K_3 ∨ K̄_3`. -/
def k3BarK3Fin6Dst : Fin 12 → Fin 6 :=
  ![1, 2, 2, 3, 4, 5, 3, 4, 5, 3, 4, 5]

/-- Source vertex map `k3BarK3Src v₀ v₁ v₂ v₃ v₄ v₅ : Fin 12 → V` for the 12-edge split graph
`K_3 ∨ K̄_3 = K_6 \ E(K_3)`. -/
def k3BarK3Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (e : Fin 12) : V :=
  ![v₀, v₁, v₂, v₃, v₄, v₅] (k3BarK3Fin6Src e)

/-- Destination vertex map `k3BarK3Dst v₀ v₁ v₂ v₃ v₄ v₅ : Fin 12 → V` for `K_3 ∨ K̄_3`. -/
def k3BarK3Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (e : Fin 12) : V :=
  ![v₀, v₁, v₂, v₃, v₄, v₅] (k3BarK3Fin6Dst e)

/-- Symmetric edge predicate `isK3BarK3BaseEdge i j` for standard `K_3 ∨ K̄_3` on `Fin 6`. -/
def isK3BarK3BaseEdge (i j : Fin 6) : Bool :=
  decide (∃ e : Fin 12,
    (i = k3BarK3Fin6Src e ∧ j = k3BarK3Fin6Dst e) ∨
    (j = k3BarK3Fin6Src e ∧ i = k3BarK3Fin6Dst e))

/-- The 3 vertex permutations `k3BarK3Perm : Fin 3 → Fin 6 → Fin 6` embedding `K_{1,2,3}` into `K_3 ∨ K̄_3`. -/
def k3BarK3Perm (r : Fin 3) : Fin 6 → Fin 6 :=
  match r.val with
  | 0 => ![0, 1, 2, 3, 4, 5]
  | 1 => ![1, 0, 2, 3, 4, 5]
  | _ => ![2, 0, 1, 3, 4, 5]

theorem k3BarK3Perm_injective (r : Fin 3) : Function.Injective (k3BarK3Perm r) := by
  revert r; decide

/-- Branch condition `k3BarK3BranchCond x r` for the 3 triangle-free reductions of `K_3 ∨ K̄_3` to `K_{1,2,3}`. -/
def k3BarK3BranchCond (x : Fin 6 → Fin 6 → ℝ) (r : Fin 3) : Prop :=
  match r.val with
  | 0 => x 1 2 = 0
  | 1 => x 0 2 = 0
  | _ => x 0 1 = 0

theorem k3BarK3_exists_branch {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    ∃ r : Fin 3, k3BarK3BranchCond x r := by
  rcases (hx.tri 0 1 2 (by decide) (by decide) (by decide)).2 with h01 | h12 | h02
  · exact ⟨2, h01⟩
  · exact ⟨0, h12⟩
  · exact ⟨1, h02⟩

/-- Matching index type `K3BarK3MatchingIdx` for `K_3 ∨ K̄_3` (`Fin 3 × K123MatchingIdx`). -/
abbrev K3BarK3MatchingIdx : Type := Fin 3 × K123MatchingIdx

/-- Base `Fin 6` candidate matching family `k3BarK3BaseCand` on `K3BarK3MatchingIdx`. -/
def k3BarK3BaseCand (m : K3BarK3MatchingIdx) : List (Fin 6 × Fin 6) :=
  (k123BaseCand m.2).map (Prod.map (k3BarK3Perm m.1) (k3BarK3Perm m.1))

/-- Lifted candidate matching family `k3BarK3Cand v₀ v₁ v₂ v₃ v₄ v₅` on `K_3 ∨ K̄_3`. -/
def k3BarK3Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (m : K3BarK3MatchingIdx) : List (V × V) :=
  liftFin6Matching ![v₀, v₁, v₂, v₃, v₄, v₅] (k3BarK3BaseCand m)

/-- Active branch selector `k3BarK3ActiveBranch x : Fin 3` on `K_3 ∨ K̄_3`. -/
noncomputable def k3BarK3ActiveBranch (x : Fin 6 → Fin 6 → ℝ) : Fin 3 :=
  selectBranch (k3BarK3BranchCond x) 0

/-- Base `Fin 6` probability weights `k3BarK3BaseWeights x` on `K3BarK3MatchingIdx`. -/
noncomputable def k3BarK3BaseWeights (x : Fin 6 → Fin 6 → ℝ) (m : K3BarK3MatchingIdx) : ℝ :=
  if m.1 = k3BarK3ActiveBranch x then
    k123BaseWeights (fun i j => x (k3BarK3Perm m.1 i) (k3BarK3Perm m.1 j)) m.2
  else 0

theorem sum_prod_branch_ite {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J]
    (b_act : B) (g : B → J → ℝ) :
    (∑ m : B × J, (if m.1 = b_act then g m.1 m.2 else 0)) =
      ∑ j : J, g b_act j := by
  rw [Fintype.sum_prod_type]
  simp

theorem k3BarK3Base_coverage {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    (∀ m : K3BarK3MatchingIdx, IsValidMatching (k3BarK3BaseCand m)) ∧
      (∀ m : K3BarK3MatchingIdx, 0 ≤ k3BarK3BaseWeights x m) ∧
      (∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m) = 1 ∧
      (∀ e : Fin 12,
        x (k3BarK3Fin6Src e) (k3BarK3Fin6Dst e) ≤
          ∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m *
            (if SymmMem (k3BarK3Fin6Src e) (k3BarK3Fin6Dst e) (k3BarK3BaseCand m) then (1 : ℝ) else 0)) ∧
      (∀ i j : Fin 6, isK3BarK3BaseEdge i j = true →
        x i j ≤ ∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m *
          (if SymmMem i j (k3BarK3BaseCand m) then (1 : ℝ) else 0)) := by
  have hvalid : ∀ m : K3BarK3MatchingIdx, IsValidMatching (k3BarK3BaseCand m) :=
    fun m => isValidMatching_map_of_injective (k3BarK3Perm_injective m.1) ((k123Base_coverage hx).1 m.2)
  have hk123 : ∀ r : Fin 3,
      let y := fun i j => x (k3BarK3Perm r i) (k3BarK3Perm r j)
      (∀ idx : K123MatchingIdx, 0 ≤ k123BaseWeights y idx) ∧
        (∑ idx : K123MatchingIdx, k123BaseWeights y idx) = 1 ∧
        (∀ a b : Fin 6, isK123BaseEdge a b = true →
          y a b ≤ ∑ idx : K123MatchingIdx, k123BaseWeights y idx *
            (if SymmMem a b (k123BaseCand idx) then (1 : ℝ) else 0)) := by
    intro r
    have h := k123Base_coverage (hx.comp (k3BarK3Perm_injective r))
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
  have hw0 : ∀ m : K3BarK3MatchingIdx, 0 ≤ k3BarK3BaseWeights x m := by
    rintro ⟨r, idx⟩
    dsimp [k3BarK3BaseWeights]
    split_ifs
    · exact (hk123 r).1 idx
    · exact le_refl 0
  have hwsum : (∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m) = 1 :=
    (sum_prod_branch_ite (k3BarK3ActiveBranch x)
      (fun r idx => k123BaseWeights (fun i j => x (k3BarK3Perm r i) (k3BarK3Perm r j)) idx)).trans
      (hk123 (k3BarK3ActiveBranch x)).2.1
  have hbranch : k3BarK3BranchCond x (k3BarK3ActiveBranch x) :=
    selectBranch_spec (k3BarK3BranchCond x) 0 (k3BarK3_exists_branch hx)
  have hcov_e : ∀ e : Fin 12,
      x (k3BarK3Fin6Src e) (k3BarK3Fin6Dst e) ≤
        ∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m *
          (if SymmMem (k3BarK3Fin6Src e) (k3BarK3Fin6Dst e) (k3BarK3BaseCand m) then (1 : ℝ) else 0) := by
    intro e
    let i := k3BarK3Fin6Src e
    let j := k3BarK3Fin6Dst e
    let g : Fin 3 → K123MatchingIdx → ℝ := fun r idx =>
      k123BaseWeights (fun a b => x (k3BarK3Perm r a) (k3BarK3Perm r b)) idx *
        (if SymmMem i j (k3BarK3BaseCand (r, idx)) then (1 : ℝ) else 0)
    have hite :
        (∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m *
          (if SymmMem i j (k3BarK3BaseCand m) then (1 : ℝ) else 0)) =
        ∑ m : K3BarK3MatchingIdx, (if m.1 = k3BarK3ActiveBranch x then g m.1 m.2 else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [k3BarK3BaseWeights, g]
      split_ifs <;> ring
    change x i j ≤ ∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m *
      (if SymmMem i j (k3BarK3BaseCand m) then (1 : ℝ) else 0)
    rw [hite, sum_prod_branch_ite (k3BarK3ActiveBranch x) g]
    generalize k3BarK3ActiveBranch x = r_act at hbranch ⊢
    apply perm_symmMem_cover (hk123 r_act).1 (k3BarK3Perm_injective r_act) (hk123 r_act).2.2
    fin_cases r_act <;> dsimp [k3BarK3BranchCond] at hbranch <;>
      (fin_cases e <;> first | exact Or.inl (by decide) | exact Or.inr hbranch)
  have hcov : ∀ i j : Fin 6, isK3BarK3BaseEdge i j = true →
      x i j ≤ ∑ m : K3BarK3MatchingIdx, k3BarK3BaseWeights x m *
        (if SymmMem i j (k3BarK3BaseCand m) then (1 : ℝ) else 0) := by
    intro i j hij
    rcases of_decide_eq_true hij with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hcov_e e
    · rw [hx.symm]
      refine le_trans (hcov_e e) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [symmMem_comm]
  exact ⟨hvalid, hw0, hwsum, hcov_e, hcov⟩

/-- **`G163` (Unconditional Quantum Approximation on the 12-Edge Split Graph
`K_3 ∨ K̄_3 = K_6 \ E(K_3)`)**:
For any 6 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅ ∈ V` (with 3-clique `U = {v₀, v₁, v₂}`
and independent set `W = {v₃, v₄, v₅}`), any non-negative edge weights `w : Fin 12 → ℝ` (`0 ≤ w e`),
any physical `n`-qubit reference density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`),
and any multi-sample batch index `k₀ : K` — **unconditionally**:
1. At least one of the 3 clique edges of `U` has zero excess (`∃ r : Fin 3, k3BarK3BranchCond x_mat r`),
   and the 12-edge excess sum satisfies `(∑ e : Fin 12, x_ρ e) ≤ 3`;
2. Every `k3BarK3Cand v₀ v₁ v₂ v₃ v₄ v₅ m` (`m : K3BarK3MatchingIdx`) is a valid matching with no
   reversed edges;
3. The closed-form distribution `p_ρ = k3BarK3BaseWeights x_mat` satisfies `0 ≤ p_ρ m`,
   `(∑ m : K3BarK3MatchingIdx, p_ρ m) = 1`, and covers every edge `e : Fin 12`;
4. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem splitGraphK3BarK3_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (w : Fin 12 → ℝ) (hw : ∀ e : Fin 12, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let v : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
    let x_mat : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v i) (v j))
    let src := k3BarK3Src v₀ v₁ v₂ v₃ v₄ v₅
    let dst := k3BarK3Dst v₀ v₁ v₂ v₃ v₄ v₅
    let cand := k3BarK3Cand v₀ v₁ v₂ v₃ v₄ v₅
    let p_ρ := k3BarK3BaseWeights x_mat
    let j₀ : K3BarK3MatchingIdx := (0, Sum.inl (0, 0))
    let gVec := statePauliGramVec hρ
    let E_samp := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∃ r : Fin 3, k3BarK3BranchCond x_mat r) ∧
      (∑ e : Fin 12, sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ≤ 3 ∧
      (∀ m : K3BarK3MatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : K3BarK3MatchingIdx) (e : Fin 12), (dst e, src e) ∉ cand m) ∧
      (∀ m : K3BarK3MatchingIdx, 0 ≤ p_ρ m) ∧
      (∑ m : K3BarK3MatchingIdx, p_ρ m) = 1 ∧
      (∀ e : Fin 12,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ m : K3BarK3MatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Measurable E_samp ∧
      Integrable E_samp (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 12, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 12, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro v x_mat src dst cand p_ρ j₀ gVec E_samp E_best
  have hv : Function.Injective v :=
    fin6Vec_injective h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hx : IsFin6SDPExcess x_mat := isFin6SDPExcess_statePauliGram hv hρ htr
  have hsum3 : (∑ e : Fin 12, x_mat (k3BarK3Fin6Src e) (k3BarK3Fin6Dst e)) ≤ 3 := by
    rw [fin_sum_univ_twelve]
    dsimp [k3BarK3Fin6Src, k3BarK3Fin6Dst]
    linarith [hx.star_apply 0 1 2 3 4 5 (by decide),
      hx.star_apply 1 0 2 3 4 5 (by decide),
      hx.star_apply 2 0 1 3 4 5 (by decide),
      hx.symm 0 1, hx.symm 0 2, hx.symm 1 2,
      hx.nonneg 0 1, hx.nonneg 0 2, hx.nonneg 1 2]
  obtain ⟨hvalid_base, hp0, hpsum, hcov_e, _⟩ := k3BarK3Base_coverage hx
  have hlt : ∀ e : Fin 12, k3BarK3Fin6Src e < k3BarK3Fin6Dst e := by decide
  obtain ⟨hvalid, horient, hcov, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩ :=
    fin6Subgraph_quantum_approximation_of_base_coverage
      hv k3BarK3Fin6Src k3BarK3Fin6Dst hlt w hw k3BarK3BaseCand j₀ hvalid_base p_ρ hp0 hpsum hρ htr hcov_e k₀
  exact ⟨k3BarK3_exists_branch hx, hsum3, hvalid, horient, hp0, hpsum, hcov,
    hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ### Ramsey $R(3,3) = 6$ Zero-Triangle Reduction (`G164`) and Unconditional `K_6` / Octahedron `K_{2,2,2}` Approximation (`G165`–`G166`) -/

private theorem fin_sum_univ_fifteen {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    (∑ i : Fin 15, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero, ← add_assoc]
  rfl

/-- Base `Fin 6` source map for the 15 edges of the complete graph `K_6` (`i < j`). -/
def k6Fin6Src (e : Fin 15) : Fin 6 :=
  match e.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 3
  | 13 => 3
  | _ => 4

/-- Base `Fin 6` destination map for the 15 edges of the complete graph `K_6` (`i < j`). -/
def k6Fin6Dst (e : Fin 15) : Fin 6 :=
  match e.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 5
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 4
  | 13 => 5
  | _ => 5

/-- Source vertex map `k6Src v₀ v₁ v₂ v₃ v₄ v₅ : Fin 15 → V` for the 15 edges of `K_6`. -/
def k6Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (e : Fin 15) : V :=
  (![v₀, v₁, v₂, v₃, v₄, v₅] : Fin 6 → V) (k6Fin6Src e)

/-- Destination vertex map `k6Dst v₀ v₁ v₂ v₃ v₄ v₅ : Fin 15 → V` for the 15 edges of `K_6`. -/
def k6Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (e : Fin 15) : V :=
  (![v₀, v₁, v₂, v₃, v₄, v₅] : Fin 6 → V) (k6Fin6Dst e)

/-- Base `Fin 6` source map for the 12 edges of the regular octahedron `O_6 = K_{2,2,2}`
matching `octSrc u₀ v₀ u₁ v₁ u₂ v₂` on `v = ![u₀, v₀, u₁, v₁, u₂, v₂]`. -/
def octFin6Src (e : Fin 12) : Fin 6 :=
  match e.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 3
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | _ => 1

/-- Base `Fin 6` destination map for the 12 edges of the regular octahedron `O_6 = K_{2,2,2}`
matching `octDst u₀ v₀ u₁ v₁ u₂ v₂` on `v = ![u₀, v₀, u₁, v₁, u₂, v₂]`. -/
def octFin6Dst (e : Fin 12) : Fin 6 :=
  match e.val with
  | 0 => 2
  | 1 => 3
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 4
  | 7 => 5
  | 8 => 4
  | 9 => 5
  | 10 => 4
  | _ => 5

theorem octSrc_eq_fin6 {V : Type*} (u₀ v₀ u₁ v₁ u₂ v₂ : V) :
    (fun e : Fin 12 => (![u₀, v₀, u₁, v₁, u₂, v₂] : Fin 6 → V) (octFin6Src e)) =
      octSrc u₀ v₀ u₁ v₁ u₂ v₂ := by
  funext e; fin_cases e <;> rfl

theorem octDst_eq_fin6 {V : Type*} (u₀ v₀ u₁ v₁ u₂ v₂ : V) :
    (fun e : Fin 12 => (![u₀, v₀, u₁, v₁, u₂, v₂] : Fin 6 → V) (octFin6Dst e)) =
      octDst u₀ v₀ u₁ v₁ u₂ v₂ := by
  funext e; fin_cases e <;> rfl

/-- The 20 permutations of `Fin 6` indexing the `C(6,3) = 20` triangles `W_t = {σ 3, σ 4, σ 5}`
(with `σ 3 < σ 4 < σ 5`) and their complementary triangles `U_t = {σ 0, σ 1, σ 2}` in `K_6`. -/
def k6TriPerm (t : Fin 20) : Fin 6 → Fin 6 :=
  match t.val with
  | 0  => ![3, 4, 5, 0, 1, 2]
  | 1  => ![2, 4, 5, 0, 1, 3]
  | 2  => ![2, 3, 5, 0, 1, 4]
  | 3  => ![2, 3, 4, 0, 1, 5]
  | 4  => ![1, 4, 5, 0, 2, 3]
  | 5  => ![1, 3, 5, 0, 2, 4]
  | 6  => ![1, 3, 4, 0, 2, 5]
  | 7  => ![1, 2, 5, 0, 3, 4]
  | 8  => ![1, 2, 4, 0, 3, 5]
  | 9  => ![1, 2, 3, 0, 4, 5]
  | 10 => ![0, 4, 5, 1, 2, 3]
  | 11 => ![0, 3, 5, 1, 2, 4]
  | 12 => ![0, 3, 4, 1, 2, 5]
  | 13 => ![0, 2, 5, 1, 3, 4]
  | 14 => ![0, 2, 4, 1, 3, 5]
  | 15 => ![0, 2, 3, 1, 4, 5]
  | 16 => ![0, 1, 5, 2, 3, 4]
  | 17 => ![0, 1, 4, 2, 3, 5]
  | 18 => ![0, 1, 3, 2, 4, 5]
  | _  => ![0, 1, 2, 3, 4, 5]

theorem k6TriPerm_injective (t : Fin 20) : Function.Injective (k6TriPerm t) := by
  revert t
  decide

/-- Zero-excess triangle condition `k6ZeroTriCond x t` for the `t`-th triangle
`W_t = {k6TriPerm t 3, k6TriPerm t 4, k6TriPerm t 5}` of `K_6`. -/
def k6ZeroTriCond (x : Fin 6 → Fin 6 → ℝ) (t : Fin 20) : Prop :=
  let σ := k6TriPerm t
  x (σ 3) (σ 4) = 0 ∧ x (σ 3) (σ 5) = 0 ∧ x (σ 4) (σ 5) = 0

private theorem exists_zero_tri_of_zero_star3 {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    (a b c : Fin 6) (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (t_ab t_ac t_bc : Fin 20)
    (hab_eq : k6TriPerm t_ab 3 = 0 ∧ k6TriPerm t_ab 4 = a ∧ k6TriPerm t_ab 5 = b)
    (hac_eq : k6TriPerm t_ac 3 = 0 ∧ k6TriPerm t_ac 4 = a ∧ k6TriPerm t_ac 5 = c)
    (hbc_eq : k6TriPerm t_bc 3 = 0 ∧ k6TriPerm t_bc 4 = b ∧ k6TriPerm t_bc 5 = c)
    (ha : x 0 a = 0) (hb : x 0 b = 0) (hc : x 0 c = 0) :
    ∃ t : Fin 20, k6ZeroTriCond x t := by
  rcases (hx.tri a b c habc.1 habc.2.2 habc.2.1).2 with hab | hbc | hac
  · refine ⟨t_ab, ?_⟩
    dsimp [k6ZeroTriCond]
    rw [hab_eq.1, hab_eq.2.1, hab_eq.2.2]
    exact ⟨ha, hb, hab⟩
  · refine ⟨t_bc, ?_⟩
    dsimp [k6ZeroTriCond]
    rw [hbc_eq.1, hbc_eq.2.1, hbc_eq.2.2]
    exact ⟨hb, hc, hbc⟩
  · refine ⟨t_ac, ?_⟩
    dsimp [k6ZeroTriCond]
    rw [hac_eq.1, hac_eq.2.1, hac_eq.2.2]
    exact ⟨ha, hc, hac⟩

private theorem exists_zero_tri_of_nonzero_star3 {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    (a b c : Fin 6)
    (h0ab : (0 : Fin 6) ≠ a ∧ (0 : Fin 6) ≠ b ∧ a ≠ b)
    (h0ac : (0 : Fin 6) ≠ a ∧ (0 : Fin 6) ≠ c ∧ a ≠ c)
    (h0bc : (0 : Fin 6) ≠ b ∧ (0 : Fin 6) ≠ c ∧ b ≠ c)
    (t_abc : Fin 20)
    (habc_eq : k6TriPerm t_abc 3 = a ∧ k6TriPerm t_abc 4 = b ∧ k6TriPerm t_abc 5 = c)
    (ha : x 0 a ≠ 0) (hb : x 0 b ≠ 0) (hc : x 0 c ≠ 0) :
    ∃ t : Fin 20, k6ZeroTriCond x t := by
  refine ⟨t_abc, ?_⟩
  dsimp [k6ZeroTriCond]
  rw [habc_eq.1, habc_eq.2.1, habc_eq.2.2]
  exact ⟨tri_zero_third (hx.tri 0 a b h0ab.1 h0ab.2.2 h0ab.2.1).2 ha hb,
    tri_zero_third (hx.tri 0 a c h0ac.1 h0ac.2.2 h0ac.2.1).2 ha hc,
    tri_zero_third (hx.tri 0 b c h0bc.1 h0bc.2.2 h0bc.2.1).2 hb hc⟩

/-- **Ramsey $R(3,3) = 6$ Zero-Triangle Theorem on `K_6`**:
For any `x : Fin 6 → Fin 6 → ℝ` satisfying `IsFin6SDPExcess x` (whose positive-excess edges
`{e : x_e > 0}` form a triangle-free subgraph of `K_6`), at least one of the 20 triangles of `K_6`
has all three edge excesses equal to zero (`∃ t : Fin 20, k6ZeroTriCond x t`). -/
theorem k6_exists_zero_triangle {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    ∃ t : Fin 20, k6ZeroTriCond x t := by
  rcases Classical.em (x 0 1 = 0) with h1 | h1 <;>
    rcases Classical.em (x 0 2 = 0) with h2 | h2 <;>
    rcases Classical.em (x 0 3 = 0) with h3 | h3
  · exact exists_zero_tri_of_zero_star3 hx 1 2 3 (by decide) 0 1 4 (by decide) (by decide) (by decide) h1 h2 h3
  · rcases Classical.em (x 0 4 = 0) with h4 | h4
    · exact exists_zero_tri_of_zero_star3 hx 1 2 4 (by decide) 0 2 5 (by decide) (by decide) (by decide) h1 h2 h4
    · rcases Classical.em (x 0 5 = 0) with h5 | h5
      · exact exists_zero_tri_of_zero_star3 hx 1 2 5 (by decide) 0 3 6 (by decide) (by decide) (by decide) h1 h2 h5
      · exact exists_zero_tri_of_nonzero_star3 hx 3 4 5 (by decide) (by decide) (by decide) 19 (by decide) h3 h4 h5
  · rcases Classical.em (x 0 4 = 0) with h4 | h4
    · exact exists_zero_tri_of_zero_star3 hx 1 3 4 (by decide) 1 2 7 (by decide) (by decide) (by decide) h1 h3 h4
    · rcases Classical.em (x 0 5 = 0) with h5 | h5
      · exact exists_zero_tri_of_zero_star3 hx 1 3 5 (by decide) 1 3 8 (by decide) (by decide) (by decide) h1 h3 h5
      · exact exists_zero_tri_of_nonzero_star3 hx 2 4 5 (by decide) (by decide) (by decide) 18 (by decide) h2 h4 h5
  · rcases Classical.em (x 0 4 = 0) with h4 | h4
    · rcases Classical.em (x 0 5 = 0) with h5 | h5
      · exact exists_zero_tri_of_zero_star3 hx 1 4 5 (by decide) 2 3 9 (by decide) (by decide) (by decide) h1 h4 h5
      · exact exists_zero_tri_of_nonzero_star3 hx 2 3 5 (by decide) (by decide) (by decide) 17 (by decide) h2 h3 h5
    · exact exists_zero_tri_of_nonzero_star3 hx 2 3 4 (by decide) (by decide) (by decide) 16 (by decide) h2 h3 h4
  · rcases Classical.em (x 0 4 = 0) with h4 | h4
    · exact exists_zero_tri_of_zero_star3 hx 2 3 4 (by decide) 4 5 7 (by decide) (by decide) (by decide) h2 h3 h4
    · rcases Classical.em (x 0 5 = 0) with h5 | h5
      · exact exists_zero_tri_of_zero_star3 hx 2 3 5 (by decide) 4 6 8 (by decide) (by decide) (by decide) h2 h3 h5
      · exact exists_zero_tri_of_nonzero_star3 hx 1 4 5 (by decide) (by decide) (by decide) 15 (by decide) h1 h4 h5
  · rcases Classical.em (x 0 4 = 0) with h4 | h4
    · rcases Classical.em (x 0 5 = 0) with h5 | h5
      · exact exists_zero_tri_of_zero_star3 hx 2 4 5 (by decide) 5 6 9 (by decide) (by decide) (by decide) h2 h4 h5
      · exact exists_zero_tri_of_nonzero_star3 hx 1 3 5 (by decide) (by decide) (by decide) 14 (by decide) h1 h3 h5
    · exact exists_zero_tri_of_nonzero_star3 hx 1 3 4 (by decide) (by decide) (by decide) 13 (by decide) h1 h3 h4
  · rcases Classical.em (x 0 4 = 0) with h4 | h4
    · rcases Classical.em (x 0 5 = 0) with h5 | h5
      · exact exists_zero_tri_of_zero_star3 hx 3 4 5 (by decide) 7 8 9 (by decide) (by decide) (by decide) h3 h4 h5
      · exact exists_zero_tri_of_nonzero_star3 hx 1 2 5 (by decide) (by decide) (by decide) 12 (by decide) h1 h2 h5
    · exact exists_zero_tri_of_nonzero_star3 hx 1 2 4 (by decide) (by decide) (by decide) 11 (by decide) h1 h2 h4
  · exact exists_zero_tri_of_nonzero_star3 hx 1 2 3 (by decide) (by decide) (by decide) 10 (by decide) h1 h2 h3

/-- Candidate matching index type `Fin 20 × K3BarK3MatchingIdx` (`20 × 456 = 9120` indices)
for the complete graph `K_6` and regular octahedron `O_6 = K_{2,2,2}`. -/
abbrev K6MatchingIdx := Fin 20 × K3BarK3MatchingIdx

/-- Base `Fin 6` candidate matching family for `K_6` and `O_6 = K_{2,2,2}`. -/
def k6BaseCand (m : K6MatchingIdx) : List (Fin 6 × Fin 6) :=
  (k3BarK3BaseCand m.2).map (Prod.map (k6TriPerm m.1) (k6TriPerm m.1))

/-- Lifted candidate matching family on `V` for `K_6` and `O_6 = K_{2,2,2}`. -/
def k6Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (m : K6MatchingIdx) : List (V × V) :=
  liftFin6Matching ![v₀, v₁, v₂, v₃, v₄, v₅] (k6BaseCand m)

/-- Active zero-triangle branch selector `k6ActiveBranch x : Fin 20` on `K_6`. -/
noncomputable def k6ActiveBranch (x : Fin 6 → Fin 6 → ℝ) : Fin 20 :=
  selectBranch (k6ZeroTriCond x) 0

/-- Closed-form matching probability distribution `k6BaseWeights x` on `K6MatchingIdx`. -/
noncomputable def k6BaseWeights (x : Fin 6 → Fin 6 → ℝ) (m : K6MatchingIdx) : ℝ :=
  if m.1 = k6ActiveBranch x then
    k3BarK3BaseWeights (fun i j => x (k6TriPerm m.1 i) (k6TriPerm m.1 j)) m.2
  else 0

private theorem isPerm_k3BarK3_or_tri (t : Fin 20) (e : Fin 15) :
    isPermSubgraphEdge isK3BarK3BaseEdge (k6TriPerm t) (k6Fin6Src e) (k6Fin6Dst e) = true ∨
      (k6Fin6Src e = k6TriPerm t 3 ∧ k6Fin6Dst e = k6TriPerm t 4) ∨
      (k6Fin6Src e = k6TriPerm t 3 ∧ k6Fin6Dst e = k6TriPerm t 5) ∨
      (k6Fin6Src e = k6TriPerm t 4 ∧ k6Fin6Dst e = k6TriPerm t 5) := by
  revert t e
  decide

private theorem exists_k6Fin6Edge_of_ne {i j : Fin 6} (hij : i ≠ j) :
    ∃ e : Fin 15,
      (k6Fin6Src e = i ∧ k6Fin6Dst e = j) ∨ (k6Fin6Src e = j ∧ k6Fin6Dst e = i) := by
  revert i j hij
  decide

/-- Base `Fin 6` complete-graph matching-polytope coverage theorem: `k6BaseWeights x` is a valid
probability distribution over `k6BaseCand` covering every distinct vertex pair `i ≠ j` in `Fin 6`. -/
theorem k6Base_coverage {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    (∀ m : K6MatchingIdx, IsValidMatching (k6BaseCand m)) ∧
      (∀ m : K6MatchingIdx, 0 ≤ k6BaseWeights x m) ∧
      (∑ m : K6MatchingIdx, k6BaseWeights x m) = 1 ∧
      (∀ e : Fin 15,
        x (k6Fin6Src e) (k6Fin6Dst e) ≤
          ∑ m : K6MatchingIdx, k6BaseWeights x m *
            (if SymmMem (k6Fin6Src e) (k6Fin6Dst e) (k6BaseCand m) then (1 : ℝ) else 0)) ∧
      (∀ i j : Fin 6, i ≠ j →
        x i j ≤ ∑ m : K6MatchingIdx, k6BaseWeights x m *
          (if SymmMem i j (k6BaseCand m) then (1 : ℝ) else 0)) := by
  have hvalid : ∀ m : K6MatchingIdx, IsValidMatching (k6BaseCand m) := by
    rintro ⟨t, idx⟩
    exact isValidMatching_map_of_injective (k6TriPerm_injective t) ((k3BarK3Base_coverage hx).1 idx)
  have hk3bar : ∀ t : Fin 20,
      let y := fun i j => x (k6TriPerm t i) (k6TriPerm t j)
      (∀ idx : K3BarK3MatchingIdx, 0 ≤ k3BarK3BaseWeights y idx) ∧
        (∑ idx : K3BarK3MatchingIdx, k3BarK3BaseWeights y idx) = 1 ∧
        (∀ a b : Fin 6, isK3BarK3BaseEdge a b = true →
          y a b ≤ ∑ idx : K3BarK3MatchingIdx, k3BarK3BaseWeights y idx *
            (if SymmMem a b (k3BarK3BaseCand idx) then (1 : ℝ) else 0)) := by
    intro t
    have h := k3BarK3Base_coverage (hx.comp (k6TriPerm_injective t))
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
  have hw0 : ∀ m : K6MatchingIdx, 0 ≤ k6BaseWeights x m := by
    rintro ⟨t, idx⟩
    dsimp [k6BaseWeights]
    split_ifs
    · exact (hk3bar t).1 idx
    · exact le_refl 0
  have hwsum : (∑ m : K6MatchingIdx, k6BaseWeights x m) = 1 :=
    (sum_prod_branch_ite (k6ActiveBranch x)
      (fun t idx => k3BarK3BaseWeights (fun i j => x (k6TriPerm t i) (k6TriPerm t j)) idx)).trans
      (hk3bar (k6ActiveBranch x)).2.1
  have hbranch : k6ZeroTriCond x (k6ActiveBranch x) :=
    selectBranch_spec (k6ZeroTriCond x) 0 (k6_exists_zero_triangle hx)
  have hcov_e : ∀ e : Fin 15,
      x (k6Fin6Src e) (k6Fin6Dst e) ≤
        ∑ m : K6MatchingIdx, k6BaseWeights x m *
          (if SymmMem (k6Fin6Src e) (k6Fin6Dst e) (k6BaseCand m) then (1 : ℝ) else 0) := by
    intro e
    let i := k6Fin6Src e
    let j := k6Fin6Dst e
    let g : Fin 20 → K3BarK3MatchingIdx → ℝ := fun t idx =>
      k3BarK3BaseWeights (fun a b => x (k6TriPerm t a) (k6TriPerm t b)) idx *
        (if SymmMem i j (k6BaseCand (t, idx)) then (1 : ℝ) else 0)
    have hite :
        (∑ m : K6MatchingIdx, k6BaseWeights x m *
          (if SymmMem i j (k6BaseCand m) then (1 : ℝ) else 0)) =
        ∑ m : K6MatchingIdx, (if m.1 = k6ActiveBranch x then g m.1 m.2 else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [k6BaseWeights, g]
      split_ifs <;> ring
    change x i j ≤ ∑ m : K6MatchingIdx, k6BaseWeights x m *
      (if SymmMem i j (k6BaseCand m) then (1 : ℝ) else 0)
    rw [hite, sum_prod_branch_ite (k6ActiveBranch x) g]
    generalize k6ActiveBranch x = t_act at hbranch ⊢
    apply perm_symmMem_cover (hk3bar t_act).1 (k6TriPerm_injective t_act) (hk3bar t_act).2.2
    rcases isPerm_k3BarK3_or_tri t_act e with hmem | ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · exact Or.inl hmem
    · exact Or.inr (by dsimp [i, j]; rw [hsrc, hdst]; exact hbranch.1)
    · exact Or.inr (by dsimp [i, j]; rw [hsrc, hdst]; exact hbranch.2.1)
    · exact Or.inr (by dsimp [i, j]; rw [hsrc, hdst]; exact hbranch.2.2)
  have hcov : ∀ i j : Fin 6, i ≠ j →
      x i j ≤ ∑ m : K6MatchingIdx, k6BaseWeights x m *
        (if SymmMem i j (k6BaseCand m) then (1 : ℝ) else 0) := by
    intro i j hij
    rcases exists_k6Fin6Edge_of_ne hij with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hcov_e e
    · rw [hx.symm]
      refine le_trans (hcov_e e) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [symmMem_comm]
  exact ⟨hvalid, hw0, hwsum, hcov_e, hcov⟩

/-- **`G164` (Ramsey $R(3,3) = 6$ Zero-Triangle Theorem, 60-Branch Reduction to `K_{1,2,3}`,
and Universal `Fin 6` Matching-Polytope Coverage on `K_6` and `O_6 = K_{2,2,2}`)**:
For any 6 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅ ∈ V` and any physical `n`-qubit
reference density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), let
`v := ![v₀, v₁, v₂, v₃, v₄, v₅]` and
`x_mat i j := sdpEdgeExcess (statePauliGram ρ_ref (v i) (v j))`.
Then **unconditionally**:
1. **Ramsey $R(3,3) = 6$ Zero-Triangle Existence**:
   `∃ t : Fin 20, k6ZeroTriCond x_mat t`, i.e., among the `C(6,3) = 20` triangles of `K_6`,
   at least one triangle `W_t = {σ_t 3, σ_t 4, σ_t 5}` has all three edge excesses equal to zero,
   reducing the active excess support to the 12-edge split graph `σ_t(K_3 ∨ K̄_3)`;
2. **60-Branch Reduction to `K_{1,2,3}`**:
   `∃ p : Fin 20 × Fin 3, k6ZeroTriCond x_mat p.1 ∧ k3BarK3BranchCond (fun i j => x_mat (k6TriPerm p.1 i) (k6TriPerm p.1 j)) p.2`,
   further eliminating at least one edge of the complementary triangle `U_t = {σ_t 0, σ_t 1, σ_t 2}`
   and reducing the active excess support to a permuted copy of the 11-edge complete tripartite graph `K_{1,2,3}`;
3. **15-Edge `K_6` and 12-Edge Octahedron `O_6 = K_{2,2,2}` Odd-Set Excess Bounds**:
   `(∑ e : Fin 15, sdpEdgeExcess (statePauliGram ρ_ref (k6Src v₀ v₁ v₂ v₃ v₄ v₅ e) (k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e))) ≤ 3`
   and
   `(∑ e : Fin 12, sdpEdgeExcess (statePauliGram ρ_ref (octSrc v₀ v₁ v₂ v₃ v₄ v₅ e) (octDst v₀ v₁ v₂ v₃ v₄ v₅ e))) ≤ 3`;
4. **Universal `Fin 6` Matching-Polytope Coverage**:
   Every `k6BaseCand m` (`m : K6MatchingIdx`) is a valid matching on `Fin 6`, `k6BaseWeights x_mat`
   is a valid probability distribution (`0 ≤ k6BaseWeights x_mat m`, `∑ m, k6BaseWeights x_mat m = 1`),
   and `k6BaseWeights x_mat` covers every distinct pair `i ≠ j` in `Fin 6`. -/
theorem completeSix_ramsey_zeroTriangle_and_k123_reduction
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let v : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
    let x_mat : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v i) (v j))
    (∃ t : Fin 20, k6ZeroTriCond x_mat t) ∧
      (∃ p : Fin 20 × Fin 3,
        k6ZeroTriCond x_mat p.1 ∧
          k3BarK3BranchCond (fun i j => x_mat (k6TriPerm p.1 i) (k6TriPerm p.1 j)) p.2) ∧
      (∑ e : Fin 15,
        sdpEdgeExcess (statePauliGram ρ_ref
          (k6Src v₀ v₁ v₂ v₃ v₄ v₅ e) (k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e))) ≤ 3 ∧
      (∑ e : Fin 12,
        sdpEdgeExcess (statePauliGram ρ_ref
          (octSrc v₀ v₁ v₂ v₃ v₄ v₅ e) (octDst v₀ v₁ v₂ v₃ v₄ v₅ e))) ≤ 3 ∧
      (∀ m : K6MatchingIdx, IsValidMatching (k6BaseCand m)) ∧
      (∀ m : K6MatchingIdx, 0 ≤ k6BaseWeights x_mat m) ∧
      (∑ m : K6MatchingIdx, k6BaseWeights x_mat m) = 1 ∧
      (∀ i j : Fin 6, i ≠ j →
        x_mat i j ≤ ∑ m : K6MatchingIdx, k6BaseWeights x_mat m *
          (if SymmMem i j (k6BaseCand m) then (1 : ℝ) else 0)) := by
  intro v x_mat
  have hv : Function.Injective v :=
    fin6Vec_injective h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hx : IsFin6SDPExcess x_mat := isFin6SDPExcess_statePauliGram hv hρ htr
  obtain ⟨t, ht⟩ := k6_exists_zero_triangle hx
  obtain ⟨r, hr⟩ := k3BarK3_exists_branch (hx.comp (k6TriPerm_injective t))
  have hsum_k6 :
      (∑ e : Fin 15, x_mat (k6Fin6Src e) (k6Fin6Dst e)) ≤ 3 := by
    rw [fin_sum_univ_fifteen]
    simp [k6Fin6Src, k6Fin6Dst]
    linarith [hx.star_apply 0 1 2 3 4 5 (by decide),
      hx.star_apply 1 0 2 3 4 5 (by decide),
      hx.star_apply 2 0 1 3 4 5 (by decide),
      hx.star_apply 3 0 1 2 4 5 (by decide),
      hx.star_apply 4 0 1 2 3 5 (by decide),
      hx.star_apply 5 0 1 2 3 4 (by decide),
      hx.symm 0 1, hx.symm 0 2, hx.symm 0 3, hx.symm 0 4, hx.symm 0 5,
      hx.symm 1 2, hx.symm 1 3, hx.symm 1 4, hx.symm 1 5,
      hx.symm 2 3, hx.symm 2 4, hx.symm 2 5,
      hx.symm 3 4, hx.symm 3 5, hx.symm 4 5]
  have hsum_oct :
      (∑ e : Fin 12,
        sdpEdgeExcess (statePauliGram ρ_ref
          (octSrc v₀ v₁ v₂ v₃ v₄ v₅ e) (octDst v₀ v₁ v₂ v₃ v₄ v₅ e))) ≤ 3 :=
    (octahedron_coupled_operator_identities_and_tight_spectral_bounds
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hρ htr).2.2.2.1
  obtain ⟨hvalid, hw0, hwsum, _, hcov⟩ := k6Base_coverage hx
  exact ⟨⟨t, ht⟩, ⟨(t, r), ht, hr⟩, hsum_k6, hsum_oct, hvalid, hw0, hwsum, hcov⟩

/-- **`G165` (Unconditional Constructive Quantum Approximation on the 15-Edge Complete Graph `K_6`
and the 12-Edge Regular Octahedron `O_6 = K_{2,2,2}`)**:
For any 6 pairwise distinct vertices `u₀, v₀, u₁, v₁, u₂, v₂ ∈ V`, any non-negative `K_6` edge
weights `w_k6 : Fin 15 → ℝ` (`0 ≤ w_k6 e`), any non-negative Octahedron `O_6 = K_{2,2,2}` edge
weights `w_oct : Fin 12 → ℝ` (`0 ≤ w_oct e`), any physical `n`-qubit reference density matrix
`ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K`
— **unconditionally**:
1. Every lifted matching `k6Cand u₀ v₀ u₁ v₁ u₂ v₂ m` (`m : K6MatchingIdx`) is a valid matching
   with no reversed edges for both `k6Src`/`k6Dst` (`Fin 15`) and `octSrc`/`octDst` (`Fin 12`),
   and `p_ρ = k6BaseWeights x_mat` is a valid probability distribution (`0 ≤ p_ρ m`,
   `(∑ m : K6MatchingIdx, p_ρ m) = 1`) covering every edge of `K_6` (`Fin 15`) and every edge of
   `O_6 = K_{2,2,2}` (`Fin 12`);
2. On the 15-edge complete graph `K_6`, both single-sample (`threeRowLaw`) and multi-sample
   Best-of-`N` (`batchThreeRowLaw K`) achieve `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`;
3. On the 12-edge regular octahedron `O_6 = K_{2,2,2}`, both single-sample (`threeRowLaw`) and
   multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem completeSix_and_octahedron_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u₀ v₀ u₁ v₁ u₂ v₂ : V}
    (hu0v0 : u₀ ≠ v₀) (hu0u1 : u₀ ≠ u₁) (hu0v1 : u₀ ≠ v₁) (hu0u2 : u₀ ≠ u₂) (hu0v2 : u₀ ≠ v₂)
    (hv0u1 : v₀ ≠ u₁) (hv0v1 : v₀ ≠ v₁) (hv0u2 : v₀ ≠ u₂) (hv0v2 : v₀ ≠ v₂)
    (hu1v1 : u₁ ≠ v₁) (hu1u2 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂)
    (hv1u2 : v₁ ≠ u₂) (hv1v2 : v₁ ≠ v₂) (hu2v2 : u₂ ≠ v₂)
    (w_k6 : Fin 15 → ℝ) (hw_k6 : ∀ e : Fin 15, 0 ≤ w_k6 e)
    (w_oct : Fin 12 → ℝ) (hw_oct : ∀ e : Fin 12, 0 ≤ w_oct e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let v : Fin 6 → V := ![u₀, v₀, u₁, v₁, u₂, v₂]
    let x_mat : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v i) (v j))
    let src_k6 := k6Src u₀ v₀ u₁ v₁ u₂ v₂
    let dst_k6 := k6Dst u₀ v₀ u₁ v₁ u₂ v₂
    let src_oct := octSrc u₀ v₀ u₁ v₁ u₂ v₂
    let dst_oct := octDst u₀ v₀ u₁ v₁ u₂ v₂
    let cand := k6Cand u₀ v₀ u₁ v₁ u₂ v₂
    let p_ρ := k6BaseWeights x_mat
    let j₀ : K6MatchingIdx := (0, (0, Sum.inl (0, 0)))
    let gVec := statePauliGramVec hρ
    let E_samp_k6 := sampleQuantumHybridEnergy w_k6 src_k6 dst_k6 cand j₀ gVec
    let E_best_k6 := bestOfBatchQuantumEnergy w_k6 src_k6 dst_k6 cand j₀ gVec k₀
    let E_samp_oct := sampleQuantumHybridEnergy w_oct src_oct dst_oct cand j₀ gVec
    let E_best_oct := bestOfBatchQuantumEnergy w_oct src_oct dst_oct cand j₀ gVec k₀
    ((∀ m : K6MatchingIdx, IsValidMatching (cand m)) ∧
      (∀ m : K6MatchingIdx, 0 ≤ p_ρ m) ∧
      (∑ m : K6MatchingIdx, p_ρ m) = 1 ∧
      (∀ (m : K6MatchingIdx) (e : Fin 15), (dst_k6 e, src_k6 e) ∉ cand m) ∧
      (∀ e : Fin 15,
        sdpEdgeExcess (statePauliGram ρ_ref (src_k6 e) (dst_k6 e)) ≤
          ∑ m : K6MatchingIdx, p_ρ m * (if (src_k6 e, dst_k6 e) ∈ cand m then (1 : ℝ) else 0)) ∧
      (∀ (m : K6MatchingIdx) (e : Fin 12), (dst_oct e, src_oct e) ∉ cand m) ∧
      (∀ e : Fin 12,
        sdpEdgeExcess (statePauliGram ρ_ref (src_oct e) (dst_oct e)) ≤
          ∑ m : K6MatchingIdx, p_ρ m * (if (src_oct e, dst_oct e) ∈ cand m then (1 : ℝ) else 0))) ∧
    ((∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w_k6 src_k6 dst_k6 cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w_k6 src_k6 dst_k6 cand j₀ gVec Z) = 1) ∧
      Measurable E_samp_k6 ∧
      Integrable E_samp_k6 (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp_k6 Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best_k6 Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 15, w_k6 e) ≤
          (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp_k6 Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 15, w_k6 e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re <
                E_compiled))) ∧
    ((∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w_oct src_oct dst_oct cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w_oct src_oct dst_oct cand j₀ gVec Z) = 1) ∧
      Measurable E_samp_oct ∧
      Integrable E_samp_oct (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp_oct Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best_oct Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 12, w_oct e) ≤
          (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp_oct Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 12, w_oct e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re <
                E_compiled))) := by
  intro v x_mat src_k6 dst_k6 src_oct dst_oct cand p_ρ j₀ gVec E_samp_k6 E_best_k6 E_samp_oct E_best_oct
  have hv : Function.Injective v :=
    fin6Vec_injective hu0v0 hu0u1 hu0v1 hu0u2 hu0v2 hv0u1 hv0v1 hv0u2 hv0v2 hu1v1 hu1u2 hu1v2 hv1u2 hv1v2 hu2v2
  have hx : IsFin6SDPExcess x_mat := isFin6SDPExcess_statePauliGram hv hρ htr
  obtain ⟨hvalid_base, hp0, hpsum, hcov_k6_base, hcov_all⟩ := k6Base_coverage hx
  have hlt_k6 : ∀ e : Fin 15, k6Fin6Src e < k6Fin6Dst e := by decide
  obtain ⟨hvalid, horient_k6, hcov_k6, hpsd_k6, hmeas_k6, hint_k6, hexp_k6, hexp_best_k6, hfin_k6⟩ :=
    fin6Subgraph_quantum_approximation_of_base_coverage
      hv k6Fin6Src k6Fin6Dst hlt_k6 w_k6 hw_k6 k6BaseCand j₀ hvalid_base p_ρ hp0 hpsum hρ htr hcov_k6_base k₀
  have hs_oct : ∀ e : Fin 12, src_oct e = v (octFin6Src e) := by
    intro e; fin_cases e <;> rfl
  have hd_oct : ∀ e : Fin 12, dst_oct e = v (octFin6Dst e) := by
    intro e; fin_cases e <;> rfl
  have hlt_oct : ∀ e : Fin 12, octFin6Src e < octFin6Dst e := by decide
  have hne_oct : ∀ e : Fin 12, src_oct e ≠ dst_oct e := by
    intro e; rw [hs_oct e, hd_oct e]; exact hv.ne (ne_of_lt (hlt_oct e))
  have horient_oct : ∀ (m : K6MatchingIdx) (e : Fin 12), (dst_oct e, src_oct e) ∉ cand m := by
    intro m e; rw [hs_oct e, hd_oct e]
    exact not_mem_liftFin6Matching_of_lt hv (hlt_oct e) (k6BaseCand m)
  have hcov_oct : ∀ e : Fin 12,
      sdpEdgeExcess (statePauliGram ρ_ref (src_oct e) (dst_oct e)) ≤
        ∑ m : K6MatchingIdx, p_ρ m * (if (src_oct e, dst_oct e) ∈ cand m then (1 : ℝ) else 0) := by
    intro e
    simp only [hs_oct e, hd_oct e]
    refine le_trans (hcov_all (octFin6Src e) (octFin6Dst e) (ne_of_lt (hlt_oct e))) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    change p_ρ m * (if SymmMem (octFin6Src e) (octFin6Dst e) (k6BaseCand m) then (1 : ℝ) else 0) =
      p_ρ m * (if (v (octFin6Src e), v (octFin6Dst e)) ∈ liftFin6Matching v (k6BaseCand m) then (1 : ℝ) else 0)
    simp only [mem_liftFin6Matching_iff_symmMem_of_lt hv (hlt_oct e) (k6BaseCand m)]
  obtain ⟨hpsd_oct, hmeas_oct, hint_oct, hexp_oct, hfin_oct⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w_oct hw_oct src_oct dst_oct hne_oct hρ htr cand j₀ hvalid horient_oct p_ρ hp0 hpsum hcov_oct
  obtain ⟨_, _, _, hexp_best_oct, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w_oct hw_oct src_oct dst_oct hne_oct hρ htr cand j₀ hvalid horient_oct p_ρ hp0 hpsum hcov_oct k₀
  exact ⟨⟨hvalid, hp0, hpsum, horient_k6, hcov_k6, horient_oct, hcov_oct⟩,
    ⟨hpsd_k6, hmeas_k6, hint_k6, hexp_k6, hexp_best_k6, hfin_k6⟩,
    ⟨hpsd_oct, hmeas_oct, hint_oct, hexp_oct, hexp_best_oct, hfin_oct⟩⟩

/-- **`G166` (Master Round-16 Synthesis: Cut-Vertex Block-Tree Matching Polytope Decomposition,
`K_{1,2,3}` / `K_3 ∨ K̄_3` Classification, and Ramsey $R(3,3) = 6$ Unconditional Quantum
Approximation on `K_6` and the Regular Octahedron `O_6 = K_{2,2,2}`)**:
Master summary theorem packaging the complete chain of Round-16 structural and constructive
approximation results:
1. Cut-vertex block-tree matching coupling & unconditional quantum approximation on
   `K_5 ∨_{v_4} K_{1,m}`, `K_5 ∨_{v_4} K_3`, and `K_5 ∨_{v_4} K_5` (`G159`–`G161`);
2. 22-branch triangle-free support classification & unconditional quantum approximation on
   the 11-edge complete tripartite graph `K_{1,2,3} = K_1 ∨ K_{2,3}` (`G162`);
3. Clique-edge zero-excess reduction & unconditional quantum approximation on the 12-edge
   split graph `K_3 ∨ K̄_3 = K_6 \ E(K_3)` (`G163`);
4. Ramsey $R(3,3) = 6$ 20-triangle zero-excess theorem, 60-branch reduction to `K_{1,2,3}`,
   and unconditional `idealRatio = 7679 / 12500` / `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   quantum approximation on both the 15-edge complete graph `K_6` and the 12-edge regular
   octahedron `O_6 = K_{2,2,2}` (`G164`–`G165`). -/
theorem completeSix_cutVertex_and_ramsey_master_summary
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u₀ v₀ u₁ v₁ u₂ v₂ : V}
    (hu0v0 : u₀ ≠ v₀) (hu0u1 : u₀ ≠ u₁) (hu0v1 : u₀ ≠ v₁) (hu0u2 : u₀ ≠ u₂) (hu0v2 : u₀ ≠ v₂)
    (hv0u1 : v₀ ≠ u₁) (hv0v1 : v₀ ≠ v₁) (hv0u2 : v₀ ≠ u₂) (hv0v2 : v₀ ≠ v₂)
    (hu1v1 : u₁ ≠ v₁) (hu1u2 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂)
    (hv1u2 : v₁ ≠ u₂) (hv1v2 : v₁ ≠ v₂) (hu2v2 : u₂ ≠ v₂)
    (w_k123 : Fin 11 → ℝ) (hw_k123 : ∀ e : Fin 11, 0 ≤ w_k123 e)
    (w_split : Fin 12 → ℝ) (hw_split : ∀ e : Fin 12, 0 ≤ w_split e)
    (w_k6 : Fin 15 → ℝ) (hw_k6 : ∀ e : Fin 15, 0 ≤ w_k6 e)
    (w_oct : Fin 12 → ℝ) (hw_oct : ∀ e : Fin 12, 0 ≤ w_oct e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let v : Fin 6 → V := ![u₀, v₀, u₁, v₁, u₂, v₂]
    let x_mat : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v i) (v j))
    let src_k123 := k123Src u₀ v₀ u₁ v₁ u₂ v₂
    let dst_k123 := k123Dst u₀ v₀ u₁ v₁ u₂ v₂
    let cand_k123 := k123Cand u₀ v₀ u₁ v₁ u₂ v₂
    let j₀_k123 : K123MatchingIdx := Sum.inl (0, 0)
    let src_split := k3BarK3Src u₀ v₀ u₁ v₁ u₂ v₂
    let dst_split := k3BarK3Dst u₀ v₀ u₁ v₁ u₂ v₂
    let cand_split := k3BarK3Cand u₀ v₀ u₁ v₁ u₂ v₂
    let j₀_split : K3BarK3MatchingIdx := (0, Sum.inl (0, 0))
    let src_k6 := k6Src u₀ v₀ u₁ v₁ u₂ v₂
    let dst_k6 := k6Dst u₀ v₀ u₁ v₁ u₂ v₂
    let src_oct := octSrc u₀ v₀ u₁ v₁ u₂ v₂
    let dst_oct := octDst u₀ v₀ u₁ v₁ u₂ v₂
    let cand_k6 := k6Cand u₀ v₀ u₁ v₁ u₂ v₂
    let j₀_k6 : K6MatchingIdx := (0, (0, Sum.inl (0, 0)))
    let gVec := statePauliGramVec hρ
    (∃ b : K123BranchIdx, k123BranchCond x_mat b) ∧
      (∃ r : Fin 3, k3BarK3BranchCond x_mat r) ∧
      (∃ t : Fin 20, k6ZeroTriCond x_mat t) ∧
      (∃ p : Fin 20 × Fin 3,
        k6ZeroTriCond x_mat p.1 ∧
          k3BarK3BranchCond (fun i j => x_mat (k6TriPerm p.1 i) (k6TriPerm p.1 j)) p.2) ∧
      (∑ e : Fin 15, sdpEdgeExcess (statePauliGram ρ_ref (src_k6 e) (dst_k6 e))) ≤ 3 ∧
      (∑ e : Fin 12, sdpEdgeExcess (statePauliGram ρ_ref (src_oct e) (dst_oct e))) ≤ 3 ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_k123 src_k123 dst_k123 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w_k123 src_k123 dst_k123 cand_k123 j₀_k123 gVec Z
            ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_split src_split dst_split * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w_split src_split dst_split cand_split j₀_split gVec Z
            ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w_k6 src_k6 dst_k6 cand_k6 j₀_k6 gVec Z
            ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_k6 src_k6 dst_k6 * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          bestOfBatchQuantumEnergy w_k6 src_k6 dst_k6 cand_k6 j₀_k6 gVec k₀ Z_batch
            ∂(batchThreeRowLaw K (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w_oct src_oct dst_oct cand_k6 j₀_k6 gVec Z
            ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_oct src_oct dst_oct * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          bestOfBatchQuantumEnergy w_oct src_oct dst_oct cand_k6 j₀_k6 gVec k₀ Z_batch
            ∂(batchThreeRowLaw K (GramIndex V))) := by
  intro v x_mat src_k123 dst_k123 cand_k123 j₀_k123 src_split dst_split cand_split j₀_split
    src_k6 dst_k6 src_oct dst_oct cand_k6 j₀_k6 gVec
  have hk123 := completeTripartiteK123_triangleFree_classification_and_quantum_approximation
    hu0v0 hu0u1 hu0v1 hu0u2 hu0v2 hv0u1 hv0v1 hv0u2 hv0v2 hu1v1 hu1u2 hu1v2 hv1u2 hv1v2 hu2v2
    w_k123 hw_k123 hρ htr k₀
  have hsplit := splitGraphK3BarK3_unconditional_quantum_approximation
    hu0v0 hu0u1 hu0v1 hu0u2 hu0v2 hv0u1 hv0v1 hv0u2 hv0v2 hu1v1 hu1u2 hu1v2 hv1u2 hv1v2 hu2v2
    w_split hw_split hρ htr k₀
  have hramsey := completeSix_ramsey_zeroTriangle_and_k123_reduction
    hu0v0 hu0u1 hu0v1 hu0u2 hu0v2 hv0u1 hv0v1 hv0u2 hv0v2 hu1v1 hu1u2 hu1v2 hv1u2 hv1v2 hu2v2
    hρ htr
  have hk6_oct := completeSix_and_octahedron_unconditional_quantum_approximation
    hu0v0 hu0u1 hu0v1 hu0u2 hu0v2 hv0u1 hv0v1 hv0u2 hv0v2 hu1v1 hu1u2 hu1v2 hv1u2 hv1v2 hu2v2
    w_k6 hw_k6 w_oct hw_oct hρ htr k₀
  exact ⟨hk123.1, hsplit.1, hramsey.1, hramsey.2.1, hramsey.2.2.1, hramsey.2.2.2.1,
    hk123.2.2.2.2.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.2.2.2.1,
    hk6_oct.2.1.2.2.2.1, hk6_oct.2.1.2.2.2.2.1,
    hk6_oct.2.2.2.2.2.1, hk6_oct.2.2.2.2.2.2.1⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.OctahedronAndCompleteSixClassification

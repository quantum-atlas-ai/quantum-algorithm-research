import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveCycleUnconditionalAndSubcubic
set_option backward.isDefEq.respectTransparency false
/-!
# Unconditional 5-Vertex Complete Graph `K_5` Odd-Set Bound, 26-Matching Polytope Decomposition, 3-Page Book / `K_{2, 3}` Approximation, and Canonical 5-Stage Precision Budget (`G119`–`G126`)

This module advances the constructive Quantum Max-Cut research program (Round 11)
by resolving the remaining 5-vertex complete graph (`K_5`) and complete bipartite (`K_{2, 3}`)
matching-polytope questions **unconditionally** for every physical `n`-qubit density matrix `ρ`:

1. **Closed-Form 14-Matching Convex Decomposition and Unconditional Quantum Approximation on the
   7-Edge 3-Page Book Graph `B_3 = K_2 ∨ \overline{K_3} = K_5 \setminus E(K_3)` and `K_{2, 3}`
   (`G119`–`G120`, `R03.4`)**:
   - For any 7 non-negative edge excesses `eab : ℝ` and `p q : Fin 3 → ℝ` satisfying the two
     4-leaf star degree bounds `eab + p 0 + p 1 + p 2 ≤ 1`, `eab + q 0 + q 1 + q 2 ≤ 1` (`G74`)
     and the three triangle odd-set bounds `eab + p i + q i ≤ 1` (`G72`), we construct an explicit
     closed-form 14-matching weight distribution `bookPolytopeWeights eab p q : Fin 14 → ℝ`
     (6 size-2 matchings, 7 size-1 matchings, and 1 empty matching) and prove non-negativity,
     unit sum, validity of all 14 candidate matchings `bookCand`, and exact edge reconstruction
     (`bookGraph_closedForm_matching_polytope_decomposition`, `G119`).
   - Combining `G119` with `G72`, `G74`, and `G91` yields the **unconditional** `idealRatio = 7679 / 12500`
     and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum-state-to-quantum-state
     approximation theorem on all weighted 7-edge book graphs `B_3 = K_5 \setminus E(K_3)` and
     6-edge complete bipartite graphs `K_{2, 3}` (`bookGraph_and_k23_unconditional_quantum_approximation`,
     `G120`).

2. **Triangle-Free Support Classification, Unconditional 10-Edge `K_5` Odd-Set Inequality `≤ 2`,
   26-Matching Convex Hull Theorem, and Unconditional `K_5` Quantum Approximation
   (`G121`–`G122`, `R03.3`–`R03.4`)**:
   - Using the triangle zero-excess property (`G114`) on all 10 triangles of `K_5`, we prove that
     the positive-excess support of any physical `n`-qubit density matrix `ρ` on `K_5` either has
     an empty triangle (reducing `K_5` to one of the 10 book subgraphs `B_3 = K_5 \setminus E(K_3)`)
     or is supported on one of the 12 five-cycles `C_5` of `K_5`. Together with `G74` and `G112`,
     this proves the **unconditional 10-edge `K_5` odd-set inequality**
     `(∑ i : Fin 5, x i) + (∑ i : Fin 5, y i) ≤ 2`
     (`completeFive_triangleFree_classification_and_oddSet_le_two`, `G121`).
   - We assemble the canonical 26-matching candidate family `k5Cand` of `K_5` (15 size-2 matchings,
     10 size-1 matchings, and 1 empty matching indexed by `K5MatchingIdx`) and prove that for every
     physical `n`-qubit density matrix `ρ_ref`, the 10-edge excess vector of `K_5` lies in the
     convex hull of `k5Cand`, establishing the **unconditional** `idealRatio = 7679 / 12500` and
     `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum-state-to-quantum-state
     approximation theorem on **all weighted 5-vertex graphs (`K_5` and all its subgraphs)**
     (`completeFive_unconditional_quantum_approximation`, `G122`).

3. **Vertex-Disjoint `K_5 ⊔ G` Composition, Multi-Sample Best-of-`N` `K_5` Approximation,
   Canonical 5-Stage Precision Allocation `ε_stage = 1 / 2000000`, and Master 5-Vertex Pipeline
   (`G123`–`G126`, `R03.3`, `R03.8`, `R05`)**:
   - We compose `G122` with `G106` to prove unconditional quantum approximation on the
     vertex-disjoint union `K_5 ⊔ G` of `K_5` with any matching-hull graph `G`
     (`completeFive_disjoint_subgraph_quantum_approximation`, `G123`).
   - We specialize the multi-sample joint product law `batchThreeRowLaw K` (`G117`–`G118`) to `K_5`
     to obtain unconditional Best-of-`N` expectation, `[0, W]` boundedness, `MemLp 2`, and
     reverse-Markov tail probability lower bounds on all weighted 5-vertex graphs
     (`completeFive_bestOfBatch_quantum_approximation`, `G124`).
   - We formalize the canonical 5-stage precision budget `canonicalStageEps = 1 / 2000000`
     (`5 * canonicalStageEps = 1 / 400000 = (idealRatio - finiteRatio) / 4`) and explicit SDP
     solver repair threshold `η ≤ 1 / (24000000 * n)` (`canonicalFiveStageErrorAllocation_and_repairPrecision`,
     `G125`), culminating in the master end-to-end 5-vertex constructive pipeline summary
     (`fiveVertexCompleteEndToEndPipelineSummary`, `G126`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CompleteFiveAndSubcubicApproximation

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

noncomputable section

/-! ## Part I: Closed-Form 14-Matching Decomposition and Unconditional Quantum Approximation on the 7-Edge 3-Page Book Graph `B_3 = K_5 \setminus E(K_3)` and `K_{2, 3}` (`G119`–`G120`) -/

/-- Source vertex map `bookSrc a b c d e : Fin 7 → V` for the 7-edge 3-page book graph
`B_3(a, b; c, d, e) = K_2(a, b) ∨ \overline{K_3}(c, d, e) = K_5 \setminus E(K_3(c, d, e))`:
- Edge `0`: spine edge `(a, b)`;
- Edges `1, 2, 3`: star edges `(a, c), (a, d), (a, e)` centered at `a`;
- Edges `4, 5, 6`: star edges `(b, c), (b, d), (b, e)` centered at `b`. -/
def bookSrc {V : Type*} (a b _c _d _e : V) (i : Fin 7) : V :=
  match i.val with
  | 0 => a
  | 1 => a
  | 2 => a
  | 3 => a
  | _ => b

/-- Destination vertex map `bookDst a b c d e : Fin 7 → V` for the 7-edge 3-page book graph
`B_3(a, b; c, d, e) = K_5 \setminus E(K_3(c, d, e))`. -/
def bookDst {V : Type*} (_a b c d e : V) (i : Fin 7) : V :=
  match i.val with
  | 0 => b
  | 1 => c
  | 2 => d
  | 3 => e
  | 4 => c
  | 5 => d
  | _ => e

/-- Assembled 7-edge weight/excess vector `bookEdgeVec eab p q : Fin 7 → ℝ` on `B_3(a, b; c, d, e)`. -/
def bookEdgeVec (eab : ℝ) (p q : Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  match i.val with
  | 0 => eab
  | 1 => p 0
  | 2 => p 1
  | 3 => p 2
  | 4 => q 0
  | 5 => q 1
  | _ => q 2

/-- Closed-form size-2 matching weight `bookM12` (`{(a, c), (b, d)}`). -/
def bookM12 (eab : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  min (p 0) (min (q 1) (1 - eab - p 2 - q 2))

/-- Closed-form size-2 matching weight `bookM21` (`{(a, d), (b, c)}`). -/
def bookM21 (eab : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  min (p 1) (min (q 0) (1 - eab - p 2 - q 2 - bookM12 eab p q))

/-- Closed-form size-2 matching weight `bookM13` (`{(a, c), (b, e)}`). -/
def bookM13 (eab : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  min (p 0 - bookM12 eab p q) (q 2)

/-- Closed-form size-2 matching weight `bookM23` (`{(a, d), (b, e)}`). -/
def bookM23 (eab : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  min (p 1 - bookM21 eab p q) (q 2 - bookM13 eab p q)

/-- Closed-form size-2 matching weight `bookM31` (`{(a, e), (b, c)}`). -/
def bookM31 (eab : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  min (p 2) (q 0 - bookM21 eab p q)

/-- Closed-form size-2 matching weight `bookM32` (`{(a, e), (b, d)}`). -/
def bookM32 (eab : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  min (p 2 - bookM31 eab p q) (q 1 - bookM12 eab p q)

/-- Closed-form empty-matching weight `bookM00` on `B_3(a, b; c, d, e)`. -/
def bookM00 (eab : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  1 - (eab + p 0 + p 1 + p 2 + q 0 + q 1 + q 2 -
    (bookM12 eab p q + bookM13 eab p q + bookM21 eab p q +
      bookM23 eab p q + bookM31 eab p q + bookM32 eab p q))

/-- Unified 14-matching convex weight distribution `bookPolytopeWeights eab p q : Fin 14 → ℝ`
for the 7-edge 3-page book graph `B_3(a, b; c, d, e) = K_5 \setminus E(K_3(c, d, e))`:
- `0..5`: the 6 size-2 matchings `{(a,c),(b,d)}`, `{(a,c),(b,e)}`, `{(a,d),(b,c)}`,
  `{(a,d),(b,e)}`, `{(a,e),(b,c)}`, `{(a,e),(b,d)}`;
- `6..12`: the 7 size-1 matchings `{(a,b)}`, `{(a,c)}`, `{(a,d)}`, `{(a,e)}`,
  `{(b,c)}`, `{(b,d)}`, `{(b,e)}`;
- `13`: the empty matching `[]`. -/
def bookPolytopeWeights (eab : ℝ) (p q : Fin 3 → ℝ) (j : Fin 14) : ℝ :=
  match j.val with
  | 0 => bookM12 eab p q
  | 1 => bookM13 eab p q
  | 2 => bookM21 eab p q
  | 3 => bookM23 eab p q
  | 4 => bookM31 eab p q
  | 5 => bookM32 eab p q
  | 6 => eab
  | 7 => p 0 - (bookM12 eab p q + bookM13 eab p q)
  | 8 => p 1 - (bookM21 eab p q + bookM23 eab p q)
  | 9 => p 2 - (bookM31 eab p q + bookM32 eab p q)
  | 10 => q 0 - (bookM21 eab p q + bookM31 eab p q)
  | 11 => q 1 - (bookM12 eab p q + bookM32 eab p q)
  | 12 => q 2 - (bookM13 eab p q + bookM23 eab p q)
  | _ => bookM00 eab p q

/-- Candidate family of 14 matchings `bookCand a b c d e : Fin 14 → List (V × V)` on
`B_3(a, b; c, d, e) = K_5 \setminus E(K_3(c, d, e))`. -/
def bookCand {V : Type*} (a b c d e : V) (j : Fin 14) : List (V × V) :=
  match j.val with
  | 0 => [(a, c), (b, d)]
  | 1 => [(a, c), (b, e)]
  | 2 => [(a, d), (b, c)]
  | 3 => [(a, d), (b, e)]
  | 4 => [(a, e), (b, c)]
  | 5 => [(a, e), (b, d)]
  | 6 => [(a, b)]
  | 7 => [(a, c)]
  | 8 => [(a, d)]
  | 9 => [(a, e)]
  | 10 => [(b, c)]
  | 11 => [(b, d)]
  | 12 => [(b, e)]
  | _ => []

/-- Pure-real algebraic non-negativity and sum lemma for the 14-matching weights on `B_3`. -/
theorem bookPolytopeWeights_nonneg_and_sum
    (eab : ℝ) (p q : Fin 3 → ℝ)
    (heab : 0 ≤ eab)
    (hp : ∀ i : Fin 3, 0 ≤ p i)
    (hq : ∀ i : Fin 3, 0 ≤ q i)
    (hdeg_a : eab + p 0 + p 1 + p 2 ≤ 1)
    (hdeg_b : eab + q 0 + q 1 + q 2 ≤ 1)
    (htri0 : eab + p 0 + q 0 ≤ 1)
    (htri1 : eab + p 1 + q 1 ≤ 1)
    (htri2 : eab + p 2 + q 2 ≤ 1) :
    (2 * eab + (p 0 + p 1 + p 2) + (q 0 + q 1 + q 2) ≤ 2 ∧
      eab + (p 0 + p 1 + p 2) + (q 0 + q 1 + q 2) ≤ 2) ∧
    (0 ≤ bookM12 eab p q ∧ 0 ≤ bookM13 eab p q ∧ 0 ≤ bookM21 eab p q ∧
      0 ≤ bookM23 eab p q ∧ 0 ≤ bookM31 eab p q ∧ 0 ≤ bookM32 eab p q) ∧
    (bookM12 eab p q + bookM13 eab p q ≤ p 0 ∧
      bookM21 eab p q + bookM23 eab p q ≤ p 1 ∧
      bookM31 eab p q + bookM32 eab p q ≤ p 2 ∧
      bookM21 eab p q + bookM31 eab p q ≤ q 0 ∧
      bookM12 eab p q + bookM32 eab p q ≤ q 1 ∧
      bookM13 eab p q + bookM23 eab p q ≤ q 2) ∧
    0 ≤ bookM00 eab p q ∧
    (∀ j : Fin 14, 0 ≤ bookPolytopeWeights eab p q j) ∧
    (∑ j : Fin 14, bookPolytopeWeights eab p q j) = 1 := by
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2
  have hodd : 2 * eab + (p 0 + p 1 + p 2) + (q 0 + q 1 + q 2) ≤ 2 ∧
      eab + (p 0 + p 1 + p 2) + (q 0 + q 1 + q 2) ≤ 2 := by
    constructor <;> linarith
  have hm12_nonneg : 0 ≤ bookM12 eab p q := by
    unfold bookM12
    exact le_min hp0 (le_min hq1 (by linarith))
  have hm12_le_p0 : bookM12 eab p q ≤ p 0 := min_le_left _ _
  have hm12_le_q1 : bookM12 eab p q ≤ q 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm12_le_cap : bookM12 eab p q ≤ 1 - eab - p 2 - q 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hm21_nonneg : 0 ≤ bookM21 eab p q := by
    unfold bookM21
    exact le_min hp1 (le_min hq0 (by linarith))
  have hm21_le_p1 : bookM21 eab p q ≤ p 1 := min_le_left _ _
  have hm21_le_q0 : bookM21 eab p q ≤ q 0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm21_le_cap : bookM21 eab p q ≤ 1 - eab - p 2 - q 2 - bookM12 eab p q :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hm13_nonneg : 0 ≤ bookM13 eab p q := by
    unfold bookM13
    exact le_min (by linarith) hq2
  have hm13_le_p0 : bookM13 eab p q ≤ p 0 - bookM12 eab p q := min_le_left _ _
  have hm13_le_q2 : bookM13 eab p q ≤ q 2 := min_le_right _ _
  have hm23_nonneg : 0 ≤ bookM23 eab p q := by
    unfold bookM23
    exact le_min (by linarith) (by linarith)
  have hm23_le_p1 : bookM23 eab p q ≤ p 1 - bookM21 eab p q := min_le_left _ _
  have hm23_le_q2 : bookM23 eab p q ≤ q 2 - bookM13 eab p q := min_le_right _ _
  have hm31_nonneg : 0 ≤ bookM31 eab p q := by
    unfold bookM31
    exact le_min hp2 (by linarith)
  have hm31_le_p2 : bookM31 eab p q ≤ p 2 := min_le_left _ _
  have hm31_le_q0 : bookM31 eab p q ≤ q 0 - bookM21 eab p q := min_le_right _ _
  have hm32_nonneg : 0 ≤ bookM32 eab p q := by
    unfold bookM32
    exact le_min (by linarith) (by linarith)
  have hm32_le_p2 : bookM32 eab p q ≤ p 2 - bookM31 eab p q := min_le_left _ _
  have hm32_le_q1 : bookM32 eab p q ≤ q 1 - bookM12 eab p q := min_le_right _ _
  -- Lower bound on M := bookM12 + bookM21
  have hM_ge : eab + p 0 + p 1 + q 0 + q 1 - 1 ≤ bookM12 eab p q + bookM21 eab p q := by
    unfold bookM21
    rcases min_cases (p 1) (min (q 0) (1 - eab - p 2 - q 2 - bookM12 eab p q)) with
      ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [h1]
      unfold bookM12
      rcases min_cases (p 0) (min (q 1) (1 - eab - p 2 - q 2)) with ⟨h3, _⟩ | ⟨h3, _⟩
      · rw [h3]; linarith
      · rw [h3]
        rcases min_cases (q 1) (1 - eab - p 2 - q 2) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
          (rw [h4]; linarith)
    · rw [h1]
      rcases min_cases (q 0) (1 - eab - p 2 - q 2 - bookM12 eab p q) with ⟨h3, _⟩ | ⟨h3, _⟩
      · rw [h3]
        unfold bookM12
        rcases min_cases (p 0) (min (q 1) (1 - eab - p 2 - q 2)) with ⟨h4, _⟩ | ⟨h4, _⟩
        · rw [h4]; linarith
        · rw [h4]
          rcases min_cases (q 1) (1 - eab - p 2 - q 2) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
            (rw [h5]; linarith)
      · rw [h3]; linarith
  -- Lower bound on m13 + m23
  have hm13_23_ge :
      min (p 0 + p 1 - bookM12 eab p q - bookM21 eab p q) (q 2) ≤
        bookM13 eab p q + bookM23 eab p q := by
    unfold bookM23
    rcases min_cases (p 1 - bookM21 eab p q) (q 2 - bookM13 eab p q) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
      unfold bookM13
      rcases min_cases (p 0 - bookM12 eab p q) (q 2) with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h2]; exact le_trans (min_le_left _ _) (by linarith)
      · rw [h2]; exact le_trans (min_le_right _ _) (by linarith)
    · rw [h1]; exact le_trans (min_le_right _ _) (by linarith)
  -- Lower bound on m31 + m32
  have hm31_32_ge :
      min (p 2) (q 0 + q 1 - bookM12 eab p q - bookM21 eab p q) ≤
        bookM31 eab p q + bookM32 eab p q := by
    unfold bookM32
    rcases min_cases (p 2 - bookM31 eab p q) (q 1 - bookM12 eab p q) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact le_trans (min_le_left _ _) (by linarith)
    · rw [h1]
      unfold bookM31
      rcases min_cases (p 2) (q 0 - bookM21 eab p q) with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h2]; exact le_trans (min_le_left _ _) (by linarith)
      · rw [h2]; exact le_trans (min_le_right _ _) (by linarith)
  have hm00_nonneg : 0 ≤ bookM00 eab p q := by
    unfold bookM00
    rcases min_cases (p 0 + p 1 - bookM12 eab p q - bookM21 eab p q) (q 2) with
      ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases min_cases (p 2) (q 0 + q 1 - bookM12 eab p q - bookM21 eab p q) with
      ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    (rw [ha] at hm13_23_ge; rw [hb] at hm31_32_ge; linarith)
  refine ⟨hodd, ⟨hm12_nonneg, hm13_nonneg, hm21_nonneg, hm23_nonneg, hm31_nonneg, hm32_nonneg⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    hm00_nonneg, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [bookPolytopeWeights] <;> linarith
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [bookPolytopeWeights, bookM00]
    ring

/-- **`G119` (Closed-Form 14-Matching Convex Polytope Decomposition on the 7-Edge 3-Page Book
Graph `B_3 = K_5 \setminus E(K_3)`)**:
For any 5 pairwise distinct vertices `a, b, c, d, e : V` and any 7 non-negative edge excesses
`eab : ℝ` and `p q : Fin 3 → ℝ` satisfying the two 4-leaf star degree bounds at `a, b` and the
three triangle odd-set bounds on `{a, b, c}`, `{a, b, d}`, `{a, b, e}`:
1. All 14 candidate edge lists `bookCand a b c d e j` (`j : Fin 14`) are valid matchings with no
   reversed edges;
2. All 14 weights `bookPolytopeWeights eab p q j` are non-negative and sum to `1`;
3. For every edge `i : Fin 7`, the weighted matching indicator sum equals `bookEdgeVec eab p q i`
   **exactly**. -/
theorem bookGraph_closedForm_matching_polytope_decomposition
    {V : Type*} [DecidableEq V]
    {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (eab : ℝ) (p q : Fin 3 → ℝ)
    (heab : 0 ≤ eab)
    (hp : ∀ i : Fin 3, 0 ≤ p i)
    (hq : ∀ i : Fin 3, 0 ≤ q i)
    (hdeg_a : eab + p 0 + p 1 + p 2 ≤ 1)
    (hdeg_b : eab + q 0 + q 1 + q 2 ≤ 1)
    (htri0 : eab + p 0 + q 0 ≤ 1)
    (htri1 : eab + p 1 + q 1 ≤ 1)
    (htri2 : eab + p 2 + q 2 ≤ 1) :
    (eab + (p 0 + p 1 + p 2) + (q 0 + q 1 + q 2) ≤ 2) ∧
      (∀ j : Fin 14, IsValidMatching (bookCand a b c d e j)) ∧
      (∀ (j : Fin 14) (i : Fin 7),
        (bookDst a b c d e i, bookSrc a b c d e i) ∉ bookCand a b c d e j) ∧
      (∀ j : Fin 14, 0 ≤ bookPolytopeWeights eab p q j) ∧
      (∑ j : Fin 14, bookPolytopeWeights eab p q j) = 1 ∧
      (∀ i : Fin 7,
        (∑ j : Fin 14,
          bookPolytopeWeights eab p q j *
            (if (bookSrc a b c d e i, bookDst a b c d e i) ∈ bookCand a b c d e j
              then (1 : ℝ) else 0)) = bookEdgeVec eab p q i) := by
  have hba := hab.symm; have hca := hac.symm; have hda := had.symm; have hea := hae.symm
  have hcb := hbc.symm; have hdb := hbd.symm; have heb := hbe.symm
  have hdc := hcd.symm; have hec := hce.symm; have hed := hde.symm
  have hpoly := bookPolytopeWeights_nonneg_and_sum eab p q heab hp hq
    hdeg_a hdeg_b htri0 htri1 htri2
  refine ⟨hpoly.1.2, ?_, ?_, hpoly.2.2.2.2.1, hpoly.2.2.2.2.2, ?_⟩
  · intro j
    fin_cases j <;>
      { dsimp [bookCand, IsValidMatching, matchingVertices]
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_self, and_self, not_false_eq_true,
          hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
          hcb, hdb, heb, hdc, hec, hed] }
  · intro j i
    fin_cases j <;> fin_cases i <;>
      { dsimp [bookCand, bookSrc, bookDst]
        simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          or_self, and_self, and_false, and_true, not_false_eq_true,
          hab, hac, had, hae, hbc, hbd, hbe,
          hba, hca, hda, hea, hcb, hdb, heb] }
  · intro i
    fin_cases i <;>
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      dsimp [bookSrc, bookDst, bookCand, bookPolytopeWeights, bookEdgeVec]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, or_self, if_true, if_false,
        hab, hbc, hbd, hbe, hcd, hce, hde,
        hba, hcb, hdb, heb, hdc, hec, hed]
      ring

/-- For any physical `n`-qubit density matrix `ρ` (`hρ : ρ.PosSemidef`, `Matrix.trace ρ = 1`) and
any 5 pairwise distinct vertices `a, b, c, d, e : V`, the 7 edge excesses of the 3-page book graph
`B_3(a, b; c, d, e) = K_5 \setminus E(K_3(c, d, e))` unconditionally satisfy all hypotheses of
`bookGraph_closedForm_matching_polytope_decomposition`. -/
theorem statePauliGram_bookGraph_constraints
    {V : Type*} [DecidableEq V] [Fintype V]
    {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let eab := sdpEdgeExcess (statePauliGram ρ a b)
    let p : Fin 3 → ℝ := ![sdpEdgeExcess (statePauliGram ρ a c),
      sdpEdgeExcess (statePauliGram ρ a d), sdpEdgeExcess (statePauliGram ρ a e)]
    let q : Fin 3 → ℝ := ![sdpEdgeExcess (statePauliGram ρ b c),
      sdpEdgeExcess (statePauliGram ρ b d), sdpEdgeExcess (statePauliGram ρ b e)]
    0 ≤ eab ∧
      (∀ i : Fin 3, 0 ≤ p i) ∧
      (∀ i : Fin 3, 0 ≤ q i) ∧
      eab + p 0 + p 1 + p 2 ≤ 1 ∧
      eab + q 0 + q 1 + q 2 ≤ 1 ∧
      eab + p 0 + q 0 ≤ 1 ∧
      eab + p 1 + q 1 ≤ 1 ∧
      eab + p 2 + q 2 ≤ 1 := by
  intro eab p q
  have heab : 0 ≤ eab := le_max_right _ 0
  have hp : ∀ i : Fin 3, 0 ≤ p i := by
    intro i; fin_cases i <;> exact le_max_right _ 0
  have hq : ∀ i : Fin 3, 0 ≤ q i := by
    intro i; fin_cases i <;> exact le_max_right _ 0
  -- 4-leaf star degree bound at a with leaves {b, c, d, e}
  have hstar_a := statePauliGram_degree_constraint_le_one hρ htr a ({b, c, d, e} : Finset V)
    (by simp [hab, hac, had, hae])
  rw [Finset.sum_insert (by simp [hbc, hbd, hbe]),
      Finset.sum_insert (by simp [hcd, hce]),
      Finset.sum_insert (by simp [hde]),
      Finset.sum_singleton] at hstar_a
  -- 4-leaf star degree bound at b with leaves {a, c, d, e}
  have hstar_b := statePauliGram_degree_constraint_le_one hρ htr b ({a, c, d, e} : Finset V)
    (by simp [hab.symm, hbc, hbd, hbe])
  rw [Finset.sum_insert (by simp [hac, had, hae]),
      Finset.sum_insert (by simp [hcd, hce]),
      Finset.sum_insert (by simp [hde]),
      Finset.sum_singleton, statePauliGram_symm ρ b a] at hstar_b
  -- 3 triangle odd-set bounds on {a,b,c}, {a,b,d}, {a,b,e}
  have htri0 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b c hab hbc hac).2.2.2.2.2
  have htri1 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b d hab hbd had).2.2.2.2.2
  have htri2 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b e hab hbe hae).2.2.2.2.2
  refine ⟨heab, hp, hq, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp [eab, p, q]; linarith)

/-- **`G120` (Unconditional End-to-End Quantum-State-to-Quantum-State Approximation on the 7-Edge
3-Page Book Graph `B_3 = K_5 \setminus E(K_3)` and `K_{2, 3}`)**:
For any 5 pairwise distinct vertices `a, b, c, d, e : V`, any non-negative edge weights
`w : Fin 7 → ℝ`, and any physical `n`-qubit reference density matrix `ρ_ref`, the 14-matching
candidate family `bookCand a b c d e` unconditionally achieves the `idealRatio = 7679 / 12500`
expected energy bound and the `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
finite-precision compilation guarantee on `B_3(a, b; c, d, e)` (and on `K_{2, 3}` when `w 0 = 0`). -/
theorem bookGraph_and_k23_unconditional_quantum_approximation
    {V : Type*} [DecidableEq V] [Fintype V]
    {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (w : Fin 7 → ℝ) (hw : ∀ i : Fin 7, 0 ≤ w i)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let src := bookSrc a b c d e
    let dst := bookDst a b c d e
    let eab := sdpEdgeExcess (statePauliGram ρ_ref a b)
    let p_vec : Fin 3 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref a c),
      sdpEdgeExcess (statePauliGram ρ_ref a d), sdpEdgeExcess (statePauliGram ρ_ref a e)]
    let q_vec : Fin 3 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref b c),
      sdpEdgeExcess (statePauliGram ρ_ref b d), sdpEdgeExcess (statePauliGram ρ_ref b e)]
    let x : Fin 7 → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ_ref (src i) (dst i))
    let cand := bookCand a b c d e
    let p := bookPolytopeWeights eab p_vec q_vec
    let j₀ : Fin 14 := ⟨13, by decide⟩
    let gVec := statePauliGramVec hρ
    (∑ i : Fin 7, x i) ≤ 2 ∧
      (∀ j : Fin 14, IsValidMatching (cand j)) ∧
      (∀ j : Fin 14, 0 ≤ p j) ∧
      (∑ j : Fin 14, p j) = 1 ∧
      (∀ i : Fin 7,
        (∑ j : Fin 14,
          p j * (if (src i, dst i) ∈ cand j then (1 : ℝ) else 0)) = x i) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
      Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ i : Fin 7, w i) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
              sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
                ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ i : Fin 7, w i) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst eab p_vec q_vec x cand p j₀ gVec
  have hlen := statePauliGram_bookGraph_constraints
    hab hac had hae hbc hbd hbe hcd hce hde hρ htr
  have hdecomp := bookGraph_closedForm_matching_polytope_decomposition
    hab hac had hae hbc hbd hbe hcd hce hde eab p_vec q_vec
    hlen.1 hlen.2.1 hlen.2.2.1 hlen.2.2.2.1 hlen.2.2.2.2.1
    hlen.2.2.2.2.2.1 hlen.2.2.2.2.2.2.1 hlen.2.2.2.2.2.2.2
  have hx_eq : ∀ i : Fin 7, bookEdgeVec eab p_vec q_vec i = x i := by
    intro i
    fin_cases i <;> rfl
  have hx_sum : (∑ i : Fin 7, x i) ≤ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    have h0 := hx_eq 0; have h1 := hx_eq 1; have h2 := hx_eq 2; have h3 := hx_eq 3
    have h4 := hx_eq 4; have h5 := hx_eq 5; have h6 := hx_eq 6
    simp [bookEdgeVec, p_vec, q_vec] at h0 h1 h2 h3 h4 h5 h6
    have hsum := hdecomp.1
    dsimp [p_vec, q_vec] at hsum
    change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + 0)))))) ≤ 2
    linarith
  have hneq : ∀ i : Fin 7, src i ≠ dst i := by
    intro i
    fin_cases i <;> dsimp [src, dst, bookSrc, bookDst] <;>
      first | exact hab | exact hac | exact had | exact hae
            | exact hbc | exact hbd | exact hbe
  have hrec : ∀ i : Fin 7,
      (∑ j : Fin 14,
        p j * (if (src i, dst i) ∈ cand j then (1 : ℝ) else 0)) = x i := by
    intro i
    rw [hdecomp.2.2.2.2.2 i, hx_eq i]
  have hmain := quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
    w hw src dst hneq hρ htr cand j₀ hdecomp.2.1 hdecomp.2.2.1 p
    hdecomp.2.2.2.1 hdecomp.2.2.2.2.1 (fun i => le_of_eq (hrec i).symm)
  exact ⟨hx_sum, hdecomp.2.1, hdecomp.2.2.2.1, hdecomp.2.2.2.2.1, hrec,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-! ## Part II: Triangle-Free Support Classification, Unconditional 10-Edge `K_5` Odd-Set Bound `≤ 2`, 26-Matching Convex Hull, and Unconditional `K_5` Quantum Approximation (`G121`–`G122`) -/

/-- Diagonal chord source vertex `c5DiagSrc v₀ v₁ v₂ v₃ v₄ i = v_i` (`i : Fin 5`) on `K_5`,
so that edge `i` is `(v_i, v_{i+2}) = (c5ChordSrc ... (i + 1), c5ChordDst ... (i + 1))`. -/
def c5DiagSrc {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) (i : Fin 5) : V :=
  match i.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | _ => v₄

/-- Diagonal chord destination vertex `c5DiagDst v₀ v₁ v₂ v₃ v₄ i = v_{i+2}` (`i : Fin 5`) on `K_5`. -/
def c5DiagDst {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) (i : Fin 5) : V :=
  match i.val with
  | 0 => v₂
  | 1 => v₃
  | 2 => v₄
  | 3 => v₀
  | _ => v₁

/-- For any physical `n`-qubit density matrix `ρ` and any 3 pairwise distinct vertices `u, v, w : V`,
at least one of the 3 triangle edge excesses is `0`. -/
theorem triangle_exists_zero_sdpEdgeExcess
    {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    sdpEdgeExcess (statePauliGram ρ u v) = 0 ∨
      sdpEdgeExcess (statePauliGram ρ v w) = 0 ∨
      sdpEdgeExcess (statePauliGram ρ u w) = 0 := by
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

/-- Support classification predicate `K5SupportClass x y` for the 10 edge excesses `(x, y)` of
`K_5`: either one of the 10 triangles (`T_i` or `S_i`) has all 3 edge excesses equal to `0`
(reducing `K_5` to a 7-edge book graph `B_3 = K_5 \setminus E(K_3)`), or one of the 12 five-cycles
(`Cx`, `Cy`, `CmB_i`, `CmAp_i`) has all 5 complementary edge excesses equal to `0` (reducing `K_5`
to a 5-cycle `C_5`). -/
def K5SupportClass (x y : Fin 5 → ℝ) : Prop :=
  (∃ i : Fin 5, x i = 0 ∧ x (i + 1) = 0 ∧ y i = 0) ∨
    (∃ i : Fin 5, y i = 0 ∧ y (i + 2) = 0 ∧ x (i + 4) = 0) ∨
    (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0) ∨
    (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0) ∨
    (∃ i : Fin 5, x i = 0 ∧ x (i + 2) = 0 ∧ y (i + 2) = 0 ∧ y (i + 3) = 0 ∧ y (i + 4) = 0) ∨
    (∃ i : Fin 5, y i = 0 ∧ x (i + 1) = 0 ∧ y (i + 1) = 0 ∧ x (i + 3) = 0 ∧ x (i + 4) = 0)

/-- 20-leaf propositional unit-propagation decision tree classifying `(x, y)` when `x 0 = 0`. -/
theorem k5_real_classify_of_x0_eq_zero
    (x y : Fin 5 → ℝ)
    (hz0 : x 0 = 0)
    (hT : ∀ i : Fin 5, x i = 0 ∨ x (i + 1) = 0 ∨ y i = 0)
    (hS : ∀ i : Fin 5, y i = 0 ∨ y (i + 2) = 0 ∨ x (i + 4) = 0) :
    K5SupportClass x y := by
  unfold K5SupportClass
  by_cases hz2 : x 2 = 0
  ·
    by_cases hz3 : x 3 = 0
    ·
      by_cases hz7 : y 2 = 0
      ·
        exact Or.inl ⟨2, hz2, hz3, hz7⟩
      · have hp7 : y 2 ≠ 0 := hz7
        by_cases hz1 : x 1 = 0
        ·
          by_cases hz4 : x 4 = 0
          ·
            exact Or.inr (Or.inr (Or.inl ⟨hz0, hz1, hz2, hz3, hz4⟩))
          · have hp4 : x 4 ≠ 0 := hz4
            have hz5 : y 0 = 0 := by
              rcases hS 0 with h | h | h
              · exact h
              · exact absurd h hp7
              · exact absurd h hp4
            exact Or.inl ⟨0, hz0, hz1, hz5⟩
        · have hp1 : x 1 ≠ 0 := hz1
          have hz9 : y 4 = 0 := by
            rcases hS 2 with h | h | h
            · exact absurd h hp7
            · exact h
            · exact absurd h hp1
          by_cases hz4 : x 4 = 0
          ·
            exact Or.inl ⟨4, hz4, hz0, hz9⟩
          · have hp4 : x 4 ≠ 0 := hz4
            have hz5 : y 0 = 0 := by
              rcases hS 0 with h | h | h
              · exact h
              · exact absurd h hp7
              · exact absurd h hp4
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨4, hz9, hz0, hz5, hz2, hz3⟩))))
    · have hp3 : x 3 ≠ 0 := hz3
      by_cases hz4 : x 4 = 0
      ·
        by_cases hz9 : y 4 = 0
        ·
          exact Or.inl ⟨4, hz4, hz0, hz9⟩
        · have hp9 : y 4 ≠ 0 := hz9
          have hz6 : y 1 = 0 := by
            rcases hS 4 with h | h | h
            · exact absurd h hp9
            · exact h
            · exact absurd h hp3
          by_cases hz1 : x 1 = 0
          ·
            exact Or.inl ⟨1, hz1, hz2, hz6⟩
          · have hp1 : x 1 ≠ 0 := hz1
            have hz7 : y 2 = 0 := by
              rcases hS 2 with h | h | h
              · exact h
              · exact absurd h hp9
              · exact absurd h hp1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, hz6, hz2, hz7, hz4, hz0⟩))))
      · have hp4 : x 4 ≠ 0 := hz4
        have hz8 : y 3 = 0 := by
          rcases hT 3 with h | h | h
          · exact absurd h hp3
          · exact absurd h hp4
          · exact h
        by_cases hz5 : y 0 = 0
        ·
          exact Or.inr (Or.inl ⟨3, hz8, hz5, hz2⟩)
        · have hp5 : y 0 ≠ 0 := hz5
          have hz7 : y 2 = 0 := by
            rcases hS 0 with h | h | h
            · exact absurd h hp5
            · exact h
            · exact absurd h hp4
          by_cases hz6 : y 1 = 0
          ·
            exact Or.inr (Or.inl ⟨1, hz6, hz8, hz0⟩)
          · have hp6 : y 1 ≠ 0 := hz6
            have hz9 : y 4 = 0 := by
              rcases hS 4 with h | h | h
              · exact h
              · exact absurd h hp6
              · exact absurd h hp3
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, hz0, hz2, hz7, hz8, hz9⟩))))
  · have hp2 : x 2 ≠ 0 := hz2
    by_cases hz1 : x 1 = 0
    ·
      by_cases hz5 : y 0 = 0
      ·
        exact Or.inl ⟨0, hz0, hz1, hz5⟩
      · have hp5 : y 0 ≠ 0 := hz5
        have hz8 : y 3 = 0 := by
          rcases hS 3 with h | h | h
          · exact h
          · exact absurd h hp5
          · exact absurd h hp2
        by_cases hz3 : x 3 = 0
        ·
          by_cases hz4 : x 4 = 0
          ·
            exact Or.inl ⟨3, hz3, hz4, hz8⟩
          · have hp4 : x 4 ≠ 0 := hz4
            have hz7 : y 2 = 0 := by
              rcases hS 0 with h | h | h
              · exact absurd h hp5
              · exact h
              · exact absurd h hp4
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2, hz7, hz3, hz8, hz0, hz1⟩))))
        · have hp3 : x 3 ≠ 0 := hz3
          have hz7 : y 2 = 0 := by
            rcases hT 2 with h | h | h
            · exact absurd h hp2
            · exact absurd h hp3
            · exact h
          by_cases hz6 : y 1 = 0
          ·
            exact Or.inr (Or.inl ⟨1, hz6, hz8, hz0⟩)
          · have hp6 : y 1 ≠ 0 := hz6
            have hz9 : y 4 = 0 := by
              rcases hS 4 with h | h | h
              · exact h
              · exact absurd h hp6
              · exact absurd h hp3
            exact Or.inr (Or.inl ⟨2, hz7, hz9, hz1⟩)
    · have hp1 : x 1 ≠ 0 := hz1
      have hz6 : y 1 = 0 := by
        rcases hT 1 with h | h | h
        · exact absurd h hp1
        · exact absurd h hp2
        · exact h
      by_cases hz7 : y 2 = 0
      ·
        by_cases hz8 : y 3 = 0
        ·
          exact Or.inr (Or.inl ⟨1, hz6, hz8, hz0⟩)
        · have hp8 : y 3 ≠ 0 := hz8
          have hz5 : y 0 = 0 := by
            rcases hS 3 with h | h | h
            · exact absurd h hp8
            · exact h
            · exact absurd h hp2
          by_cases hz3 : x 3 = 0
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, hz3, hz0, hz5, hz6, hz7⟩))))
          · have hp3 : x 3 ≠ 0 := hz3
            have hz4 : x 4 = 0 := by
              rcases hT 3 with h | h | h
              · exact absurd h hp3
              · exact h
              · exact absurd h hp8
            exact Or.inr (Or.inl ⟨0, hz5, hz7, hz4⟩)
      · have hp7 : y 2 ≠ 0 := hz7
        have hz3 : x 3 = 0 := by
          rcases hT 2 with h | h | h
          · exact absurd h hp2
          · exact h
          · exact absurd h hp7
        have hz9 : y 4 = 0 := by
          rcases hS 2 with h | h | h
          · exact absurd h hp7
          · exact h
          · exact absurd h hp1
        exact Or.inr (Or.inl ⟨4, hz9, hz6, hz3⟩)

/-- Cyclic shift invariance of `K5SupportClass`. -/
theorem k5_real_classify_of_shift
    (x y : Fin 5 → ℝ) (r : Fin 5) (hxr : x r = 0)
    (hT : ∀ i : Fin 5, x i = 0 ∨ x (i + 1) = 0 ∨ y i = 0)
    (hS : ∀ i : Fin 5, y i = 0 ∨ y (i + 2) = 0 ∨ x (i + 4) = 0) :
    K5SupportClass x y := by
  have hcls := k5_real_classify_of_x0_eq_zero
    (fun i => x (i + r)) (fun i => y (i + r))
    (by simpa using hxr)
    (fun i => by
      have h := hT (i + r)
      rwa [add_right_comm i r 1] at h)
    (fun i => by
      have h := hS (i + r)
      rwa [add_right_comm i r 2, add_right_comm i r 4] at h)
  unfold K5SupportClass at hcls ⊢
  rcases hcls with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨i, h1, h2, h3, h4, h5⟩ | ⟨i, h1, h2, h3, h4, h5⟩
  · refine Or.inl ⟨i + r, h1, ?_, h3⟩
    rwa [add_right_comm i r 1]
  · refine Or.inr (Or.inl ⟨i + r, h1, ?_, ?_⟩)
    · rwa [add_right_comm i r 2]
    · rwa [add_right_comm i r 4]
  · refine Or.inr (Or.inr (Or.inl ?_))
    fin_cases r <;> dsimp at h0 h1 h2 h3 h4 <;>
      exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    fin_cases r <;> dsimp at h0 h1 h2 h3 h4 <;>
      exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i + r, h1, ?_, ?_, ?_, ?_⟩))))
    · rwa [add_right_comm i r 2]
    · rwa [add_right_comm i r 2]
    · rwa [add_right_comm i r 3]
    · rwa [add_right_comm i r 4]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i + r, h1, ?_, ?_, ?_, ?_⟩))))
    · rwa [add_right_comm i r 1]
    · rwa [add_right_comm i r 1]
    · rwa [add_right_comm i r 3]
    · rwa [add_right_comm i r 4]

/-- Unconditional pure-real support classification and 10-edge odd-set bound on `K_5`. -/
theorem k5_real_classify_and_oddSet_le_two
    (x y : Fin 5 → ℝ)
    (hx : ∀ i : Fin 5, 0 ≤ x i)
    (hy : ∀ i : Fin 5, 0 ≤ y i)
    (hdeg : ∀ i : Fin 5, x i + x (i + 4) + y i + y (i + 3) ≤ 1)
    (hx_sum : (∑ i : Fin 5, x i) ≤ 2)
    (hy_sum : (∑ i : Fin 5, y i) ≤ 2)
    (hCmB : ∀ i : Fin 5, y i + x (i + 1) + y (i + 1) + x (i + 3) + x (i + 4) ≤ 2)
    (hCmAp : ∀ i : Fin 5, x i + x (i + 2) + y (i + 2) + y (i + 3) + y (i + 4) ≤ 2)
    (hT : ∀ i : Fin 5, x i = 0 ∨ x (i + 1) = 0 ∨ y i = 0)
    (hS : ∀ i : Fin 5, y i = 0 ∨ y (i + 2) = 0 ∨ x (i + 4) = 0) :
    K5SupportClass x y ∧ (∑ i : Fin 5, x i) + (∑ i : Fin 5, y i) ≤ 2 := by
  have hcls : K5SupportClass x y := by
    by_cases hx0 : x 0 = 0
    · exact k5_real_classify_of_shift x y 0 hx0 hT hS
    · by_cases hx1 : x 1 = 0
      · exact k5_real_classify_of_shift x y 1 hx1 hT hS
      · by_cases hx2 : x 2 = 0
        · exact k5_real_classify_of_shift x y 2 hx2 hT hS
        · by_cases hx3 : x 3 = 0
          · exact k5_real_classify_of_shift x y 3 hx3 hT hS
          · by_cases hx4 : x 4 = 0
            · exact k5_real_classify_of_shift x y 4 hx4 hT hS
            · have hy0 : y 0 = 0 := by
                rcases hT 0 with h | h | h
                · exact absurd h hx0
                · exact absurd h hx1
                · exact h
              have hy1 : y 1 = 0 := by
                rcases hT 1 with h | h | h
                · exact absurd h hx1
                · exact absurd h hx2
                · exact h
              have hy2 : y 2 = 0 := by
                rcases hT 2 with h | h | h
                · exact absurd h hx2
                · exact absurd h hx3
                · exact h
              have hy3 : y 3 = 0 := by
                rcases hT 3 with h | h | h
                · exact absurd h hx3
                · exact absurd h hx4
                · exact h
              have hy4 : y 4 = 0 := by
                rcases hT 4 with h | h | h
                · exact absurd h hx4
                · exact absurd h hx0
                · exact h
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy0, hy1, hy2, hy3, hy4⟩)))
  refine ⟨hcls, ?_⟩
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  rw [Fin.sum_univ_five] at hx_sum hy_sum
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4
  have hd0 := hdeg 0; have hd1 := hdeg 1; have hd2 := hdeg 2; have hd3 := hdeg 3; have hd4 := hdeg 4
  have hb0 := hCmB 0; have hb1 := hCmB 1; have hb2 := hCmB 2; have hb3 := hCmB 3; have hb4 := hCmB 4
  have ha0 := hCmAp 0; have ha1 := hCmAp 1; have ha2 := hCmAp 2; have ha3 := hCmAp 3; have ha4 := hCmAp 4
  dsimp at hd0 hd1 hd2 hd3 hd4 hb0 hb1 hb2 hb3 hb4 ha0 ha1 ha2 ha3 ha4
  rcases hcls with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨i, h1, h2, h3, h4, h5⟩ | ⟨i, h1, h2, h3, h4, h5⟩
  · fin_cases i <;> (dsimp at h1 h2 h3; linarith)
  · fin_cases i <;> (dsimp at h1 h2 h3; linarith)
  · linarith
  · linarith
  · fin_cases i <;> (dsimp at h1 h2 h3 h4 h5; linarith)
  · fin_cases i <;> (dsimp at h1 h2 h3 h4 h5; linarith)

/-- **`G121` (Triangle-Free Support Classification and Unconditional 10-Edge Odd-Set Inequality
on the 5-Vertex Complete Graph `K_5`)**:
For any 5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ : V` and any physical `n`-qubit density
matrix `ρ` (`hρ : ρ.PosSemidef`, `Matrix.trace ρ = 1`), let `x : Fin 5 → ℝ` and `y : Fin 5 → ℝ`
be the SDP edge excesses of the 5 cycle edges and 5 diagonal chords of `K_5`:
1. All 5 vertex degree sums `x i + x (i + 4) + y i + y (i + 3)` are `≤ 1`;
2. All 10 mixed 5-cycles of `K_5` satisfy `≤ 2`;
3. `K5SupportClass x y` holds (either a triangle of `K_5` has all 3 edge excesses equal to `0`, or
   a 5-cycle of `K_5` has all 5 complementary edge excesses equal to `0`);
4. The sum of `sdpEdgeExcess` over **all 10 edges of `K_5`** unconditionally satisfies
   `(∑ i : Fin 5, x i) + (∑ i : Fin 5, y i) ≤ 2`. -/
theorem completeFive_triangleFree_classification_and_oddSet_le_two
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let x : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))
    let y : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (c5DiagSrc v₀ v₁ v₂ v₃ v₄ i) (c5DiagDst v₀ v₁ v₂ v₃ v₄ i))
    (∀ i : Fin 5, x i + x (i + 4) + y i + y (i + 3) ≤ 1) ∧
      (∀ i : Fin 5, y i + x (i + 1) + y (i + 1) + x (i + 3) + x (i + 4) ≤ 2) ∧
      (∀ i : Fin 5, x i + x (i + 2) + y (i + 2) + y (i + 3) + y (i + 4) ≤ 2) ∧
      K5SupportClass x y ∧
      (∑ i : Fin 5, x i) + (∑ i : Fin 5, y i) ≤ 2 := by
  intro x y
  have hx : ∀ i : Fin 5, 0 ≤ x i := fun _ => le_max_right _ 0
  have hy : ∀ i : Fin 5, 0 ≤ y i := fun _ => le_max_right _ 0
  -- 5 vertex degree constraints from G120/statePauliGram_bookGraph_constraints
  have hd0 : x 0 + x 4 + y 0 + y 3 ≤ 1 := by
    have h := (statePauliGram_bookGraph_constraints
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr).2.2.2.1
    simp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst] at h ⊢
    rw [statePauliGram_symm ρ v₄ v₀, statePauliGram_symm ρ v₃ v₀]
    linarith
  have hd1 : x 1 + x 0 + y 1 + y 4 ≤ 1 := by
    have h := (statePauliGram_bookGraph_constraints
      h12 h01.symm h13 h14 h02.symm h23 h24 h03 h04 h34 hρ htr).2.2.2.1
    simp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst] at h ⊢
    rw [statePauliGram_symm ρ v₀ v₁, statePauliGram_symm ρ v₄ v₁]
    linarith
  have hd2 : x 2 + x 1 + y 2 + y 0 ≤ 1 := by
    have h := (statePauliGram_bookGraph_constraints
      h23 h02.symm h12.symm h24 h03.symm h13.symm h34 h01 h04 h14 hρ htr).2.2.2.1
    simp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst] at h ⊢
    rw [statePauliGram_symm ρ v₁ v₂, statePauliGram_symm ρ v₀ v₂]
    linarith
  have hd3 : x 3 + x 2 + y 3 + y 1 ≤ 1 := by
    have h := (statePauliGram_bookGraph_constraints
      h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12 hρ htr).2.2.2.1
    simp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst] at h ⊢
    rw [statePauliGram_symm ρ v₂ v₃, statePauliGram_symm ρ v₁ v₃]
    linarith
  have hd4 : x 4 + x 3 + y 4 + y 2 ≤ 1 := by
    have h := (statePauliGram_bookGraph_constraints
      h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23 hρ htr).2.2.2.1
    simp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst] at h ⊢
    rw [statePauliGram_symm ρ v₃ v₄, statePauliGram_symm ρ v₂ v₄]
    linarith
  have hdeg : ∀ i : Fin 5, x i + x (i + 4) + y i + y (i + 3) ≤ 1 := by
    intro i; fin_cases i <;> dsimp
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
  -- Standard 5-cycle and pentagram bounds from G112
  have hc_base := fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  have hx_sum : (∑ i : Fin 5, x i) ≤ 2 := hc_base.2.2.2.1
  have hy_sum : (∑ i : Fin 5, y i) ≤ 2 := by
    have h := hc_base.2.2.2.2
    rw [Fin.sum_univ_five] at h ⊢
    simp [y, c5DiagSrc, c5DiagDst, c5ChordSrc, c5ChordDst] at h ⊢
    linarith
  -- 5 swapped vertex orderings (v_i, v_{i+2}, v_{i+1}, v_{i+3}, v_{i+4}) from G112
  have hc_swap0 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h02 h01 h03 h04 h12.symm h23 h24 h13 h14 h34 hρ htr).2.2.2
  have hc_swap1 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h13 h12 h14 h01.symm h23.symm h34 h03.symm h24 h02.symm h04.symm hρ htr).2.2.2
  have hc_swap2 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h24 h23 h02.symm h12.symm h34.symm h04.symm h14.symm h03.symm h13.symm h01 hρ htr).2.2.2
  have hc_swap3 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h03.symm h34 h13.symm h23.symm h04 h01 h02 h14.symm h24.symm h12 hρ htr).2.2.2
  have hc_swap4 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h14.symm h04.symm h24.symm h34.symm h01.symm h12 h13 h02 h03 h23 hρ htr).2.2.2
  have hCmB : ∀ i : Fin 5, y i + x (i + 1) + y (i + 1) + x (i + 3) + x (i + 4) ≤ 2 := by
    intro i
    fin_cases i <;> simp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
    · have h := hc_swap0.1
      rw [Fin.sum_univ_five] at h
      dsimp [c5Src, c5Dst] at h
      rw [statePauliGram_symm ρ v₂ v₁] at h
      linarith
    · have h := hc_swap1.1
      rw [Fin.sum_univ_five] at h
      dsimp [c5Src, c5Dst] at h
      rw [statePauliGram_symm ρ v₃ v₂] at h
      linarith
    · have h := hc_swap2.1
      rw [Fin.sum_univ_five] at h
      dsimp [c5Src, c5Dst] at h
      rw [statePauliGram_symm ρ v₄ v₃] at h
      linarith
    · have h := hc_swap3.1
      rw [Fin.sum_univ_five] at h
      dsimp [c5Src, c5Dst] at h
      rw [statePauliGram_symm ρ v₀ v₄] at h
      linarith
    · have h := hc_swap4.1
      rw [Fin.sum_univ_five] at h
      dsimp [c5Src, c5Dst] at h
      rw [statePauliGram_symm ρ v₁ v₀] at h
      linarith
  have hCmAp : ∀ i : Fin 5, x i + x (i + 2) + y (i + 2) + y (i + 3) + y (i + 4) ≤ 2 := by
    intro i
    fin_cases i <;> simp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
    · have h := hc_swap0.2
      rw [Fin.sum_univ_five] at h
      dsimp [c5ChordSrc, c5ChordDst] at h
      rw [statePauliGram_symm ρ v₁ v₄, statePauliGram_symm ρ v₄ v₂] at h
      linarith
    · have h := hc_swap1.2
      rw [Fin.sum_univ_five] at h
      dsimp [c5ChordSrc, c5ChordDst] at h
      rw [statePauliGram_symm ρ v₂ v₀, statePauliGram_symm ρ v₀ v₃] at h
      linarith
    · have h := hc_swap2.2
      rw [Fin.sum_univ_five] at h
      dsimp [c5ChordSrc, c5ChordDst] at h
      rw [statePauliGram_symm ρ v₃ v₁, statePauliGram_symm ρ v₁ v₄] at h
      linarith
    · have h := hc_swap3.2
      rw [Fin.sum_univ_five] at h
      dsimp [c5ChordSrc, c5ChordDst] at h
      rw [statePauliGram_symm ρ v₄ v₂, statePauliGram_symm ρ v₂ v₀] at h
      linarith
    · have h := hc_swap4.2
      rw [Fin.sum_univ_five] at h
      dsimp [c5ChordSrc, c5ChordDst] at h
      rw [statePauliGram_symm ρ v₀ v₃, statePauliGram_symm ρ v₃ v₁] at h
      linarith
  -- 10 triangle zero-excess disjunctions from G114
  have hT : ∀ i : Fin 5, x i = 0 ∨ x (i + 1) = 0 ∨ y i = 0 := by
    intro i
    fin_cases i <;> dsimp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₀ v₁ v₂ h01 h12 h02
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₁ v₂ v₃ h12 h23 h13
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₂ v₃ v₄ h23 h34 h24
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₃ v₄ v₀ h34 h04.symm h03.symm
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₄ v₀ v₁ h04.symm h01 h14.symm
  have hS : ∀ i : Fin 5, y i = 0 ∨ y (i + 2) = 0 ∨ x (i + 4) = 0 := by
    intro i
    fin_cases i <;> dsimp [x, y, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₀ v₂ v₄ h02 h24 h04
      rw [statePauliGram_symm ρ v₀ v₄] at h
      exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₁ v₃ v₀ h13 h03.symm h01.symm
      rw [statePauliGram_symm ρ v₁ v₀] at h
      exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₂ v₄ v₁ h24 h14.symm h12.symm
      rw [statePauliGram_symm ρ v₂ v₁] at h
      exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₃ v₀ v₂ h03.symm h02 h23.symm
      rw [statePauliGram_symm ρ v₃ v₂] at h
      exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₄ v₁ v₃ h14.symm h13 h34.symm
      rw [statePauliGram_symm ρ v₄ v₃] at h
      exact h
  have hmain := k5_real_classify_and_oddSet_le_two x y hx hy hdeg hx_sum hy_sum hCmB hCmAp hT hS
  exact ⟨hdeg, hCmB, hCmAp, hmain.1, hmain.2⟩

/-- Canonical index type `K5MatchingIdx` for the 26 matchings of `K_5`:
- `Sum.inl (i, t)` (`i : Fin 5, t : Fin 3`): the 15 size-2 matchings;
- `Sum.inr (Sum.inl (Sum.inl k))` (`k : Fin 5`): the 5 size-1 cycle matchings;
- `Sum.inr (Sum.inl (Sum.inr k))` (`k : Fin 5`): the 5 size-1 chord matchings;
- `Sum.inr (Sum.inr ())`: the 1 empty matching. -/
abbrev K5MatchingIdx : Type := (Fin 5 × Fin 3) ⊕ (Fin 5 ⊕ Fin 5) ⊕ Unit

/-- Source vertex map `k5Src v₀ v₁ v₂ v₃ v₄ : Fin 5 ⊕ Fin 5 → V` for the 10 edges of `K_5`. -/
def k5Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 ⊕ Fin 5 → V :=
  Sum.elim (c5Src v₀ v₁ v₂ v₃ v₄) (c5DiagSrc v₀ v₁ v₂ v₃ v₄)

/-- Destination vertex map `k5Dst v₀ v₁ v₂ v₃ v₄ : Fin 5 ⊕ Fin 5 → V` for the 10 edges of `K_5`. -/
def k5Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 ⊕ Fin 5 → V :=
  Sum.elim (c5Dst v₀ v₁ v₂ v₃ v₄) (c5DiagDst v₀ v₁ v₂ v₃ v₄)

/-- Canonical 26-matching candidate family `k5Cand v₀ v₁ v₂ v₃ v₄ : K5MatchingIdx → List (V × V)`
of the 5-vertex complete graph `K_5`. -/
def k5Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) (j : K5MatchingIdx) : List (V × V) :=
  let sx := c5Src v₀ v₁ v₂ v₃ v₄
  let dx := c5Dst v₀ v₁ v₂ v₃ v₄
  let sy := c5DiagSrc v₀ v₁ v₂ v₃ v₄
  let dy := c5DiagDst v₀ v₁ v₂ v₃ v₄
  match j with
  | Sum.inl (i, t) =>
      match t.val with
      | 0 => [(sx (i + 1), dx (i + 1)), (sx (i + 3), dx (i + 3))]
      | 1 => [(sx (i + 2), dx (i + 2)), (sy (i + 4), dy (i + 4))]
      | _ => [(sy (i + 1), dy (i + 1)), (sy (i + 2), dy (i + 2))]
  | Sum.inr (Sum.inl (Sum.inl k)) => [(sx k, dx k)]
  | Sum.inr (Sum.inl (Sum.inr k)) => [(sy k, dy k)]
  | Sum.inr (Sum.inr ()) => []

/-- Total size-2 matching weight `k5CovX m k` covering cycle edge `x k`. -/
def k5CovX (m : Fin 5 → Fin 3 → ℝ) (k : Fin 5) : ℝ :=
  m (k + 4) 0 + m (k + 2) 0 + m (k + 3) 1

/-- Total size-2 matching weight `k5CovY m k` covering chord edge `y k`. -/
def k5CovY (m : Fin 5 → Fin 3 → ℝ) (k : Fin 5) : ℝ :=
  m (k + 1) 1 + m (k + 4) 2 + m (k + 3) 2

/-- Full 26-matching weight distribution `k5WeightsFromSize2 x y m : K5MatchingIdx → ℝ` induced
by any 15 size-2 matching weights `m : Fin 5 → Fin 3 → ℝ`. -/
def k5WeightsFromSize2 (x y : Fin 5 → ℝ) (m : Fin 5 → Fin 3 → ℝ) (j : K5MatchingIdx) : ℝ :=
  match j with
  | Sum.inl (i, t) => m i t
  | Sum.inr (Sum.inl (Sum.inl k)) => x k - k5CovX m k
  | Sum.inr (Sum.inl (Sum.inr k)) => y k - k5CovY m k
  | Sum.inr (Sum.inr ()) =>
      1 - ((∑ k : Fin 5, x k) + (∑ k : Fin 5, y k) -
        ∑ i : Fin 5, (m i 0 + m i 1 + m i 2))

/-- Validity predicate `IsValidK5Size2 x y m` for the 15 size-2 matching weights `m`. -/
def IsValidK5Size2 (x y : Fin 5 → ℝ) (m : Fin 5 → Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 5, ∀ t : Fin 3, 0 ≤ m i t) ∧
    (∀ k : Fin 5, k5CovX m k ≤ x k) ∧
    (∀ k : Fin 5, k5CovY m k ≤ y k) ∧
    (∑ k : Fin 5, x k) + (∑ k : Fin 5, y k) - 1 ≤
      ∑ i : Fin 5, (m i 0 + m i 1 + m i 2)

/-- Algebraic properties of `k5WeightsFromSize2 x y m` and `k5Cand`. -/
theorem k5WeightsFromSize2_properties
    {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (x y : Fin 5 → ℝ) (m : Fin 5 → Fin 3 → ℝ) :
    (∀ j : K5MatchingIdx, IsValidMatching (k5Cand v₀ v₁ v₂ v₃ v₄ j)) ∧
      (∀ (j : K5MatchingIdx) (e : Fin 5 ⊕ Fin 5),
        (k5Dst v₀ v₁ v₂ v₃ v₄ e, k5Src v₀ v₁ v₂ v₃ v₄ e) ∉ k5Cand v₀ v₁ v₂ v₃ v₄ j) ∧
      (∑ j : K5MatchingIdx, k5WeightsFromSize2 x y m j) = 1 ∧
      (∀ e : Fin 5 ⊕ Fin 5,
        (∑ j : K5MatchingIdx,
          k5WeightsFromSize2 x y m j *
            (if (k5Src v₀ v₁ v₂ v₃ v₄ e, k5Dst v₀ v₁ v₂ v₃ v₄ e) ∈ k5Cand v₀ v₁ v₂ v₃ v₄ j
              then (1 : ℝ) else 0)) = Sum.elim x y e) ∧
      (IsValidK5Size2 x y m → ∀ j : K5MatchingIdx, 0 ≤ k5WeightsFromSize2 x y m j) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases j with ⟨i, t⟩ | ((k | k) | ⟨⟩)
    · fin_cases i <;> fin_cases t <;>
        { dsimp [k5Cand, c5Src, c5Dst, c5DiagSrc, c5DiagDst, IsValidMatching, matchingVertices]
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_self, and_self, not_false_eq_true,
            h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · fin_cases k <;>
        { dsimp [k5Cand, c5Src, c5Dst, IsValidMatching, matchingVertices]
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_false_eq_true, and_true,
            h01, h12, h23, h34, h40] }
    · fin_cases k <;>
        { dsimp [k5Cand, c5DiagSrc, c5DiagDst, IsValidMatching, matchingVertices]
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_false_eq_true, and_true,
            h02, h13, h24, h30, h41] }
    · dsimp [k5Cand, IsValidMatching, matchingVertices]
      exact List.nodup_nil
  · intro j e
    rcases j with ⟨i, t⟩ | ((k | k) | ⟨⟩) <;> rcases e with e | e
    · fin_cases i <;> fin_cases t <;> fin_cases e <;>
        { dsimp [k5Cand, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            or_self, and_self, and_false, and_true, not_false_eq_true,
            h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · fin_cases i <;> fin_cases t <;> fin_cases e <;>
        { dsimp [k5Cand, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            or_self, and_self, and_false, and_true, not_false_eq_true,
            h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · fin_cases k <;> fin_cases e <;>
        { dsimp [k5Cand, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
          simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · fin_cases k <;> fin_cases e <;>
        { dsimp [k5Cand, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
          simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · fin_cases k <;> fin_cases e <;>
        { dsimp [k5Cand, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
          simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · fin_cases k <;> fin_cases e <;>
        { dsimp [k5Cand, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
          simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · dsimp [k5Cand]; exact List.not_mem_nil
    · dsimp [k5Cand]; exact List.not_mem_nil
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fintype.sum_unique]
    dsimp [k5WeightsFromSize2, k5CovX, k5CovY]
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    ring
  · intro e
    rcases e with k | k <;> fin_cases k <;>
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type]
      simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fintype.sum_unique]
      dsimp [k5WeightsFromSize2, k5CovX, k5CovY, k5Cand, k5Src, k5Dst,
        c5Src, c5Dst, c5DiagSrc, c5DiagDst]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, or_self, if_true, if_false,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h10, h20, h30, h40, h21, h31, h41, h32, h42, h43]
      ring
  · intro hm j
    rcases j with ⟨i, t⟩ | ((k | k) | ⟨⟩)
    · exact hm.1 i t
    · have hk := hm.2.1 k
      dsimp [k5WeightsFromSize2]; linarith
    · have hk := hm.2.2.1 k
      dsimp [k5WeightsFromSize2]; linarith
    · have hsum := hm.2.2.2
      dsimp [k5WeightsFromSize2]; linarith

/-- Cyclic shift invariance of `IsValidK5Size2`. -/
theorem isValidK5Size2_of_shift
    (x y : Fin 5 → ℝ) (r : Fin 5) (m : Fin 5 → Fin 3 → ℝ)
    (hm : IsValidK5Size2 (fun k => x (k + r)) (fun k => y (k + r)) m) :
    IsValidK5Size2 x y (fun i t => m (i - r) t) := by
  refine ⟨fun i t => hm.1 (i - r) t, ?_, ?_, ?_⟩
  · intro k
    have hk := hm.2.1 (k - r)
    unfold k5CovX at hk ⊢
    fin_cases r <;> fin_cases k <;> (dsimp at hk ⊢; linarith)
  · intro k
    have hk := hm.2.2.1 (k - r)
    unfold k5CovY at hk ⊢
    fin_cases r <;> fin_cases k <;> (dsimp at hk ⊢; linarith)
  · have hsum := hm.2.2.2
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five] at hsum ⊢
    fin_cases r <;> (dsimp at hsum ⊢; linarith)

/-- Explicit `m : Fin 5 → Fin 3 → ℝ` for base orbit `T_0` (`x 0 = 0, x 1 = 0, y 0 = 0`). -/
def k5Size2_T0 (x y : Fin 5 → ℝ) (i : Fin 5) (t : Fin 3) : ℝ :=
  let eab := x 3
  let p : Fin 3 → ℝ := ![y 3, y 1, x 2]
  let q : Fin 3 → ℝ := ![x 4, y 4, y 2]
  match i.val, t.val with
  | 0, 1 => bookM32 eab p q
  | 0, 2 => bookM23 eab p q
  | 1, 0 => bookM31 eab p q
  | 1, 2 => bookM13 eab p q
  | 2, 1 => bookM21 eab p q
  | 2, 2 => bookM12 eab p q
  | _, _ => 0

/-- Explicit `m : Fin 5 → Fin 3 → ℝ` for base orbit `S_0` (`y 0 = 0, y 2 = 0, x 4 = 0`). -/
def k5Size2_S0 (x y : Fin 5 → ℝ) (i : Fin 5) (t : Fin 3) : ℝ :=
  let eab := y 1
  let p : Fin 3 → ℝ := ![x 0, x 1, y 4]
  let q : Fin 3 → ℝ := ![y 3, x 2, x 3]
  match i.val, t.val with
  | 0, 0 => bookM23 eab p q
  | 0, 1 => bookM32 eab p q
  | 2, 0 => bookM13 eab p q
  | 2, 2 => bookM31 eab p q
  | 4, 0 => bookM12 eab p q
  | 4, 1 => bookM21 eab p q
  | _, _ => 0

/-- Explicit `m : Fin 5 → Fin 3 → ℝ` for base orbit `Cx` (`∀ k, x k = 0`). -/
def k5Size2_Cx (y : Fin 5 → ℝ) (i : Fin 5) (t : Fin 3) : ℝ :=
  let z : Fin 5 → ℝ := ![y 0, y 2, y 4, y 1, y 3]
  match i.val, t.val with
  | 0, 2 => c5Alpha z 0
  | 1, 2 => c5Alpha z 3
  | 2, 2 => c5Alpha z 1
  | 3, 2 => c5Alpha z 4
  | 4, 2 => c5Alpha z 2
  | _, _ => 0

/-- Explicit `m : Fin 5 → Fin 3 → ℝ` for base orbit `Cy` (`∀ k, y k = 0`). -/
def k5Size2_Cy (x : Fin 5 → ℝ) (i : Fin 5) (t : Fin 3) : ℝ :=
  match t.val with
  | 0 => c5Alpha x i
  | _ => 0

/-- Explicit `m : Fin 5 → Fin 3 → ℝ` for base orbit `CmB_0`
(`x 0 = 0, x 2 = 0, y 2 = 0, y 3 = 0, y 4 = 0`). -/
def k5Size2_CmB0 (x y : Fin 5 → ℝ) (i : Fin 5) (t : Fin 3) : ℝ :=
  let z : Fin 5 → ℝ := ![y 0, x 1, y 1, x 3, x 4]
  match i.val, t.val with
  | 0, 0 => c5Alpha z 0
  | 1, 1 => c5Alpha z 2
  | 2, 1 => c5Alpha z 1
  | 3, 0 => c5Alpha z 3
  | 4, 2 => c5Alpha z 4
  | _, _ => 0

/-- Explicit `m : Fin 5 → Fin 3 → ℝ` for base orbit `CmAp_0`
(`y 0 = 0, x 1 = 0, y 1 = 0, x 3 = 0, x 4 = 0`). -/
def k5Size2_CmAp0 (x y : Fin 5 → ℝ) (i : Fin 5) (t : Fin 3) : ℝ :=
  let z : Fin 5 → ℝ := ![x 0, y 4, y 2, x 2, y 3]
  match i.val, t.val with
  | 0, 1 => c5Alpha z 0
  | 1, 2 => c5Alpha z 1
  | 2, 2 => c5Alpha z 3
  | 3, 1 => c5Alpha z 4
  | 4, 0 => c5Alpha z 2
  | _, _ => 0

set_option maxHeartbeats 400000 in
/-- Existence of valid size-2 matching weights `m : Fin 5 → Fin 3 → ℝ` for any `(x, y)` on `K_5`. -/
theorem k5_exists_valid_size2
    (x y : Fin 5 → ℝ)
    (hx : ∀ i : Fin 5, 0 ≤ x i)
    (hy : ∀ i : Fin 5, 0 ≤ y i)
    (hdeg : ∀ i : Fin 5, x i + x (i + 4) + y i + y (i + 3) ≤ 1)
    (hx_sum : (∑ i : Fin 5, x i) ≤ 2)
    (hy_sum : (∑ i : Fin 5, y i) ≤ 2)
    (hCmB : ∀ i : Fin 5, y i + x (i + 1) + y (i + 1) + x (i + 3) + x (i + 4) ≤ 2)
    (hCmAp : ∀ i : Fin 5, x i + x (i + 2) + y (i + 2) + y (i + 3) + y (i + 4) ≤ 2)
    (hT : ∀ i : Fin 5, x i = 0 ∨ x (i + 1) = 0 ∨ y i = 0)
    (hS : ∀ i : Fin 5, y i = 0 ∨ y (i + 2) = 0 ∨ x (i + 4) = 0) :
    ∃ m : Fin 5 → Fin 3 → ℝ, IsValidK5Size2 x y m := by
  have hcls := (k5_real_classify_and_oddSet_le_two
    x y hx hy hdeg hx_sum hy_sum hCmB hCmAp hT hS).1
  -- Helper for base case T_0 on any shifted (x', y')
  have h_case_T0 : ∀ (x' y' : Fin 5 → ℝ),
      (∀ i : Fin 5, 0 ≤ x' i) → (∀ i : Fin 5, 0 ≤ y' i) →
      (∀ i : Fin 5, x' i + x' (i + 4) + y' i + y' (i + 3) ≤ 1) →
      (∀ i : Fin 5, x' i = 0 ∨ x' (i + 1) = 0 ∨ y' i = 0) →
      (∀ i : Fin 5, y' i = 0 ∨ y' (i + 2) = 0 ∨ x' (i + 4) = 0) →
      x' 0 = 0 → x' 1 = 0 → y' 0 = 0 →
      IsValidK5Size2 x' y' (k5Size2_T0 x' y') := by
    intro x' y' hx' hy' hdeg' hT' hS' hz0 hz1 hzy0
    have hd0 := hdeg' 0; have hd1 := hdeg' 1; have hd2 := hdeg' 2
    have hd3 := hdeg' 3; have hd4 := hdeg' 4
    dsimp at hd0 hd1 hd2 hd3 hd4
    have hx0 := hx' 0; have hx1 := hx' 1; have hx2 := hx' 2; have hx3 := hx' 3; have hx4 := hx' 4
    have hy0 := hy' 0; have hy1 := hy' 1; have hy2 := hy' 2; have hy3 := hy' 3; have hy4 := hy' 4
    let eab := x' 3
    let p : Fin 3 → ℝ := ![y' 3, y' 1, x' 2]
    let q : Fin 3 → ℝ := ![x' 4, y' 4, y' 2]
    have hbook := bookPolytopeWeights_nonneg_and_sum eab p q hx3
      (by intro i; fin_cases i <;> dsimp [p] <;> assumption)
      (by intro i; fin_cases i <;> dsimp [q] <;> assumption)
      (by dsimp [eab, p]; linarith)
      (by dsimp [eab, q]; linarith)
      (by dsimp [eab, p, q]; rcases hT' 3 with h | h | h <;> ((try dsimp at h); linarith))
      (by dsimp [eab, p, q]; rcases hS' 4 with h | h | h <;> ((try dsimp at h); linarith))
      (by dsimp [eab, p, q]; rcases hT' 2 with h | h | h <;> ((try dsimp at h); linarith))
    rcases hbook with ⟨_, ⟨hm12, hm13, hm21, hm23, hm31, hm32⟩,
      ⟨hp0, hp1, hp2, hq0, hq1, hq2⟩, hm00, _, _⟩
    dsimp [eab, p, q, bookM00] at hp0 hp1 hp2 hq0 hq1 hq2 hm00
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;>
        (simp [k5Size2_T0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovX, k5Size2_T0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovY, k5Size2_T0] <;> linarith)
    · rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
      simp [k5Size2_T0]
      linarith
  -- Helper for base case S_0 on any shifted (x', y')
  have h_case_S0 : ∀ (x' y' : Fin 5 → ℝ),
      (∀ i : Fin 5, 0 ≤ x' i) → (∀ i : Fin 5, 0 ≤ y' i) →
      (∀ i : Fin 5, x' i + x' (i + 4) + y' i + y' (i + 3) ≤ 1) →
      (∀ i : Fin 5, x' i = 0 ∨ x' (i + 1) = 0 ∨ y' i = 0) →
      (∀ i : Fin 5, y' i = 0 ∨ y' (i + 2) = 0 ∨ x' (i + 4) = 0) →
      y' 0 = 0 → y' 2 = 0 → x' 4 = 0 →
      IsValidK5Size2 x' y' (k5Size2_S0 x' y') := by
    intro x' y' hx' hy' hdeg' hT' hS' hzy0 hzy2 hz4
    have hd0 := hdeg' 0; have hd1 := hdeg' 1; have hd2 := hdeg' 2
    have hd3 := hdeg' 3; have hd4 := hdeg' 4
    dsimp at hd0 hd1 hd2 hd3 hd4
    have hx0 := hx' 0; have hx1 := hx' 1; have hx2 := hx' 2; have hx3 := hx' 3; have hx4 := hx' 4
    have hy0 := hy' 0; have hy1 := hy' 1; have hy2 := hy' 2; have hy3 := hy' 3; have hy4 := hy' 4
    let eab := y' 1
    let p : Fin 3 → ℝ := ![x' 0, x' 1, y' 4]
    let q : Fin 3 → ℝ := ![y' 3, x' 2, x' 3]
    have hbook := bookPolytopeWeights_nonneg_and_sum eab p q hy1
      (by intro i; fin_cases i <;> dsimp [p] <;> assumption)
      (by intro i; fin_cases i <;> dsimp [q] <;> assumption)
      (by dsimp [eab, p]; linarith)
      (by dsimp [eab, q]; linarith)
      (by dsimp [eab, p, q]; rcases hS' 1 with h | h | h <;> ((try dsimp at h); linarith))
      (by dsimp [eab, p, q]; rcases hT' 1 with h | h | h <;> ((try dsimp at h); linarith))
      (by dsimp [eab, p, q]; rcases hS' 4 with h | h | h <;> ((try dsimp at h); linarith))
    rcases hbook with ⟨_, ⟨hm12, hm13, hm21, hm23, hm31, hm32⟩,
      ⟨hp0, hp1, hp2, hq0, hq1, hq2⟩, hm00, _, _⟩
    dsimp [eab, p, q, bookM00] at hp0 hp1 hp2 hq0 hq1 hq2 hm00
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;>
        (simp [k5Size2_S0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovX, k5Size2_S0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovY, k5Size2_S0] <;> linarith)
    · rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
      simp [k5Size2_S0]
      linarith
  -- Helper for base case CmB_0 on any shifted (x', y')
  have h_case_CmB0 : ∀ (x' y' : Fin 5 → ℝ),
      (∀ i : Fin 5, 0 ≤ x' i) → (∀ i : Fin 5, 0 ≤ y' i) →
      (∀ i : Fin 5, x' i + x' (i + 4) + y' i + y' (i + 3) ≤ 1) →
      y' 0 + x' 1 + y' 1 + x' 3 + x' 4 ≤ 2 →
      x' 0 = 0 → x' 2 = 0 → y' 2 = 0 → y' 3 = 0 → y' 4 = 0 →
      IsValidK5Size2 x' y' (k5Size2_CmB0 x' y') := by
    intro x' y' hx' hy' hdeg' hsum' hz0 hz2 hzy2 hzy3 hzy4
    have hd0 := hdeg' 0; have hd1 := hdeg' 1; have hd2 := hdeg' 2
    have hd3 := hdeg' 3; have hd4 := hdeg' 4
    dsimp at hd0 hd1 hd2 hd3 hd4
    have hx0 := hx' 0; have hx1 := hx' 1; have hx2 := hx' 2; have hx3 := hx' 3; have hx4 := hx' 4
    have hy0 := hy' 0; have hy1 := hy' 1; have hy2 := hy' 2; have hy3 := hy' 3; have hy4 := hy' 4
    let z : Fin 5 → ℝ := ![y' 0, x' 1, y' 1, x' 3, x' 4]
    have hc5 := fiveCycle_closedForm_matching_polytope_weights z
      (by intro i; fin_cases i <;> dsimp [z] <;> assumption)
      (by intro i; fin_cases i <;> (dsimp [z]; linarith))
      (by rw [Fin.sum_univ_five]; dsimp [z]; linarith)
    have ha0 := hc5.1 0; have ha1 := hc5.1 1; have ha2 := hc5.1 2
    have ha3 := hc5.1 3; have ha4 := hc5.1 4
    have hb0 := hc5.2.1 0; have hb1 := hc5.2.1 1; have hb2 := hc5.2.1 2
    have hb3 := hc5.2.1 3; have hb4 := hc5.2.1 4
    have hg := hc5.2.2.1
    simp only [c5Beta, c5Gamma, Fin.sum_univ_five] at hb0 hb1 hb2 hb3 hb4 hg
    dsimp [z] at hb0 hb1 hb2 hb3 hb4 hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;>
        (simp [k5Size2_CmB0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovX, k5Size2_CmB0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovY, k5Size2_CmB0] <;> linarith)
    · rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
      simp [k5Size2_CmB0]
      linarith
  -- Helper for base case CmAp_0 on any shifted (x', y')
  have h_case_CmAp0 : ∀ (x' y' : Fin 5 → ℝ),
      (∀ i : Fin 5, 0 ≤ x' i) → (∀ i : Fin 5, 0 ≤ y' i) →
      (∀ i : Fin 5, x' i + x' (i + 4) + y' i + y' (i + 3) ≤ 1) →
      x' 0 + x' 2 + y' 2 + y' 3 + y' 4 ≤ 2 →
      y' 0 = 0 → x' 1 = 0 → y' 1 = 0 → x' 3 = 0 → x' 4 = 0 →
      IsValidK5Size2 x' y' (k5Size2_CmAp0 x' y') := by
    intro x' y' hx' hy' hdeg' hsum' hzy0 hz1 hzy1 hz3 hz4
    have hd0 := hdeg' 0; have hd1 := hdeg' 1; have hd2 := hdeg' 2
    have hd3 := hdeg' 3; have hd4 := hdeg' 4
    dsimp at hd0 hd1 hd2 hd3 hd4
    have hx0 := hx' 0; have hx1 := hx' 1; have hx2 := hx' 2; have hx3 := hx' 3; have hx4 := hx' 4
    have hy0 := hy' 0; have hy1 := hy' 1; have hy2 := hy' 2; have hy3 := hy' 3; have hy4 := hy' 4
    let z : Fin 5 → ℝ := ![x' 0, y' 4, y' 2, x' 2, y' 3]
    have hc5 := fiveCycle_closedForm_matching_polytope_weights z
      (by intro i; fin_cases i <;> dsimp [z] <;> assumption)
      (by intro i; fin_cases i <;> (dsimp [z]; linarith))
      (by rw [Fin.sum_univ_five]; dsimp [z]; linarith)
    have ha0 := hc5.1 0; have ha1 := hc5.1 1; have ha2 := hc5.1 2
    have ha3 := hc5.1 3; have ha4 := hc5.1 4
    have hb0 := hc5.2.1 0; have hb1 := hc5.2.1 1; have hb2 := hc5.2.1 2
    have hb3 := hc5.2.1 3; have hb4 := hc5.2.1 4
    have hg := hc5.2.2.1
    simp only [c5Beta, c5Gamma, Fin.sum_univ_five] at hb0 hb1 hb2 hb3 hb4 hg
    dsimp [z] at hb0 hb1 hb2 hb3 hb4 hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;>
        (simp [k5Size2_CmAp0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovX, k5Size2_CmAp0] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovY, k5Size2_CmAp0] <;> linarith)
    · rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
      simp [k5Size2_CmAp0]
      linarith
  rcases hcls with ⟨r, h1, h2, h3⟩ | ⟨r, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨r, h1, h2, h3, h4, h5⟩ | ⟨r, h1, h2, h3, h4, h5⟩
  · refine ⟨fun i t => k5Size2_T0 (fun k => x (k + r)) (fun k => y (k + r)) (i - r) t,
      isValidK5Size2_of_shift x y r _ (h_case_T0 _ _ (fun i => hx _) (fun i => hy _)
        (fun i => by
          have h := hdeg (i + r)
          rwa [add_right_comm i r 4, add_right_comm i r 3] at h)
        (fun i => by
          have h := hT (i + r)
          rwa [add_right_comm i r 1] at h)
        (fun i => by
          have h := hS (i + r)
          rwa [add_right_comm i r 2, add_right_comm i r 4] at h)
        (by simpa using h1) (by simpa [add_comm] using h2) (by simpa using h3))⟩
  · refine ⟨fun i t => k5Size2_S0 (fun k => x (k + r)) (fun k => y (k + r)) (i - r) t,
      isValidK5Size2_of_shift x y r _ (h_case_S0 _ _ (fun i => hx _) (fun i => hy _)
        (fun i => by
          have h := hdeg (i + r)
          rwa [add_right_comm i r 4, add_right_comm i r 3] at h)
        (fun i => by
          have h := hT (i + r)
          rwa [add_right_comm i r 1] at h)
        (fun i => by
          have h := hS (i + r)
          rwa [add_right_comm i r 2, add_right_comm i r 4] at h)
        (by simpa using h1) (by simpa [add_comm] using h2) (by simpa [add_comm] using h3))⟩
  · -- Cx: all x_k = 0
    refine ⟨k5Size2_Cx y, ?_⟩
    have hd0 := hdeg 0; have hd1 := hdeg 1; have hd2 := hdeg 2
    have hd3 := hdeg 3; have hd4 := hdeg 4
    dsimp at hd0 hd1 hd2 hd3 hd4
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4
    rw [Fin.sum_univ_five] at hy_sum
    let z : Fin 5 → ℝ := ![y 0, y 2, y 4, y 1, y 3]
    have hc5 := fiveCycle_closedForm_matching_polytope_weights z
      (by intro i; fin_cases i <;> dsimp [z] <;> assumption)
      (by intro i; fin_cases i <;> (dsimp [z]; linarith))
      (by rw [Fin.sum_univ_five]; dsimp [z]; linarith)
    have ha0 := hc5.1 0; have ha1 := hc5.1 1; have ha2 := hc5.1 2
    have ha3 := hc5.1 3; have ha4 := hc5.1 4
    have hb0 := hc5.2.1 0; have hb1 := hc5.2.1 1; have hb2 := hc5.2.1 2
    have hb3 := hc5.2.1 3; have hb4 := hc5.2.1 4
    have hg := hc5.2.2.1
    simp only [c5Beta, c5Gamma, Fin.sum_univ_five] at hb0 hb1 hb2 hb3 hb4 hg
    dsimp [z] at hb0 hb1 hb2 hb3 hb4 hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;>
        (simp [k5Size2_Cx] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovX, k5Size2_Cx] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovY, k5Size2_Cx] <;> linarith)
    · rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
      simp [k5Size2_Cx]
      linarith
  · -- Cy: all y_k = 0
    refine ⟨k5Size2_Cy x, ?_⟩
    have hd0 := hdeg 0; have hd1 := hdeg 1; have hd2 := hdeg 2
    have hd3 := hdeg 3; have hd4 := hdeg 4
    dsimp at hd0 hd1 hd2 hd3 hd4
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4
    have hc5 := fiveCycle_closedForm_matching_polytope_weights x hx
      (by intro i; fin_cases i <;> (dsimp; linarith)) hx_sum
    have ha0 := hc5.1 0; have ha1 := hc5.1 1; have ha2 := hc5.1 2
    have ha3 := hc5.1 3; have ha4 := hc5.1 4
    have hb0 := hc5.2.1 0; have hb1 := hc5.2.1 1; have hb2 := hc5.2.1 2
    have hb3 := hc5.2.1 3; have hb4 := hc5.2.1 4
    have hg := hc5.2.2.1
    simp only [c5Beta, c5Gamma, Fin.sum_univ_five] at hb0 hb1 hb2 hb3 hb4 hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;>
        (simp [k5Size2_Cy] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovX, k5Size2_Cy] <;> linarith)
    · intro k; fin_cases k <;>
        (simp [k5CovY, k5Size2_Cy] <;> linarith)
    · rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
      simp [k5Size2_Cy]
      linarith
  · refine ⟨fun i t => k5Size2_CmB0 (fun k => x (k + r)) (fun k => y (k + r)) (i - r) t,
      isValidK5Size2_of_shift x y r _ (h_case_CmB0 _ _ (fun i => hx _) (fun i => hy _)
        (fun i => by
          have h := hdeg (i + r)
          rwa [add_right_comm i r 4, add_right_comm i r 3] at h)
        (by
          have h := hCmB r
          simpa [add_comm] using h)
        (by simpa using h1) (by simpa [add_comm] using h2) (by simpa [add_comm] using h3)
        (by simpa [add_comm] using h4) (by simpa [add_comm] using h5))⟩
  · refine ⟨fun i t => k5Size2_CmAp0 (fun k => x (k + r)) (fun k => y (k + r)) (i - r) t,
      isValidK5Size2_of_shift x y r _ (h_case_CmAp0 _ _ (fun i => hx _) (fun i => hy _)
        (fun i => by
          have h := hdeg (i + r)
          rwa [add_right_comm i r 4, add_right_comm i r 3] at h)
        (by
          have h := hCmAp r
          simpa [add_comm] using h)
        (by simpa using h1) (by simpa [add_comm] using h2) (by simpa [add_comm] using h3)
        (by simpa [add_comm] using h4) (by simpa [add_comm] using h5))⟩

/-- **`G122` (Unconditional 26-Matching Convex Hull and End-to-End Quantum-State-to-Quantum-State
Approximation on the Complete 5-Vertex Graph `K_5` and All Weighted 5-Vertex Graphs)**:
For any 5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ : V`, any non-negative edge weights
`w : Fin 5 ⊕ Fin 5 → ℝ`, and any physical `n`-qubit reference density matrix `ρ_ref`
(`hρ : ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), the canonical 26-matching candidate family
`k5Cand v₀ v₁ v₂ v₃ v₄ : K5MatchingIdx → List (V × V)` unconditionally satisfies:
1. `(∑ e : Fin 5 ⊕ Fin 5, x e) ≤ 2`;
2. Every `k5Cand v₀ v₁ v₂ v₃ v₄ j` (`j : K5MatchingIdx`) is a valid matching with no reversed edges;
3. There exists a probability distribution `p : K5MatchingIdx → ℝ` (`∀ j, 0 ≤ p j`, `∑ j, p j = 1`)
   reconstructing all 10 edge excesses of `K_5` **exactly**;
4. Every Gaussian sample state `sampleGlobalHybridDensity` is a valid physical density matrix
   (`PosSemidef`, `trace = 1`), and `sampleQuantumHybridEnergy` is measurable and integrable under
   `threeRowLaw (GramIndex V)` with expected value `≥ idealRatio * E(ρ_ref)`;
5. Under the five-stage finite-precision compilation error budget `≤ 1 / 400000`, the compiled
   energy satisfies `finiteRatio * E(ρ_ref) ≤ E_compiled` and strict superiority
   `targetRatio * E(ρ_ref) < E_compiled`. -/
theorem completeFive_unconditional_quantum_approximation
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w : Fin 5 ⊕ Fin 5 → ℝ) (hw : ∀ e : Fin 5 ⊕ Fin 5, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let src := k5Src v₀ v₁ v₂ v₃ v₄
    let dst := k5Dst v₀ v₁ v₂ v₃ v₄
    let x : Fin 5 ⊕ Fin 5 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let cand := k5Cand v₀ v₁ v₂ v₃ v₄
    let j₀ : K5MatchingIdx := Sum.inr (Sum.inr ())
    let gVec := statePauliGramVec hρ
    (∑ e : Fin 5 ⊕ Fin 5, x e) ≤ 2 ∧
      (∀ j : K5MatchingIdx, IsValidMatching (cand j)) ∧
      (∀ (j : K5MatchingIdx) (e : Fin 5 ⊕ Fin 5), (dst e, src e) ∉ cand j) ∧
      (∃ p : K5MatchingIdx → ℝ,
        (∀ j : K5MatchingIdx, 0 ≤ p j) ∧
        (∑ j : K5MatchingIdx, p j) = 1 ∧
        (∀ e : Fin 5 ⊕ Fin 5,
          (∑ j : K5MatchingIdx,
            p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x e)) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
      Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 5 ⊕ Fin 5, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
              sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
                ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 5 ⊕ Fin 5, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst x cand j₀ gVec
  let x_cyc : Fin 5 → ℝ := fun i => x (Sum.inl i)
  let y_chd : Fin 5 → ℝ := fun i => x (Sum.inr i)
  have hg121 := completeFive_triangleFree_classification_and_oddSet_le_two
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  have hx_sum : (∑ e : Fin 5 ⊕ Fin 5, x e) ≤ 2 := by
    rw [Fintype.sum_sum_type]
    exact hg121.2.2.2.2
  have hc_base := fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  have hy_sum : (∑ i : Fin 5, y_chd i) ≤ 2 := by
    have h := hc_base.2.2.2.2
    rw [Fin.sum_univ_five] at h ⊢
    simp [y_chd, x, src, dst, k5Src, k5Dst, c5DiagSrc, c5DiagDst, c5ChordSrc, c5ChordDst] at h ⊢
    linarith
  have hT : ∀ i : Fin 5, x_cyc i = 0 ∨ x_cyc (i + 1) = 0 ∨ y_chd i = 0 := by
    intro i; fin_cases i <;>
      dsimp [x_cyc, y_chd, x, src, dst, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₀ v₁ v₂ h01 h12 h02
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₁ v₂ v₃ h12 h23 h13
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₂ v₃ v₄ h23 h34 h24
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₃ v₄ v₀ h34 h04.symm h03.symm
    · exact triangle_exists_zero_sdpEdgeExcess hρ htr v₄ v₀ v₁ h04.symm h01 h14.symm
  have hS : ∀ i : Fin 5, y_chd i = 0 ∨ y_chd (i + 2) = 0 ∨ x_cyc (i + 4) = 0 := by
    intro i; fin_cases i <;>
      dsimp [x_cyc, y_chd, x, src, dst, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst]
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₀ v₂ v₄ h02 h24 h04
      rw [statePauliGram_symm ρ_ref v₀ v₄] at h; exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₁ v₃ v₀ h13 h03.symm h01.symm
      rw [statePauliGram_symm ρ_ref v₁ v₀] at h; exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₂ v₄ v₁ h24 h14.symm h12.symm
      rw [statePauliGram_symm ρ_ref v₂ v₁] at h; exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₃ v₀ v₂ h03.symm h02 h23.symm
      rw [statePauliGram_symm ρ_ref v₃ v₂] at h; exact h
    · have h := triangle_exists_zero_sdpEdgeExcess hρ htr v₄ v₁ v₃ h14.symm h13 h34.symm
      rw [statePauliGram_symm ρ_ref v₄ v₃] at h; exact h
  rcases k5_exists_valid_size2 x_cyc y_chd
    (fun _ => le_max_right _ 0) (fun _ => le_max_right _ 0)
    hg121.1 hc_base.2.2.2.1 hy_sum hg121.2.1 hg121.2.2.1 hT hS with ⟨m, hm⟩
  have hprops := k5WeightsFromSize2_properties
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 x_cyc y_chd m
  let p := k5WeightsFromSize2 x_cyc y_chd m
  have hp_nonneg : ∀ j : K5MatchingIdx, 0 ≤ p j := hprops.2.2.2.2 hm
  have hp_sum : (∑ j : K5MatchingIdx, p j) = 1 := hprops.2.2.1
  have hp_rec : ∀ e : Fin 5 ⊕ Fin 5,
      (∑ j : K5MatchingIdx,
        p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x e := by
    intro e
    rw [hprops.2.2.2.1 e]
    rcases e with i | i <;> rfl
  have hneq : ∀ e : Fin 5 ⊕ Fin 5, src e ≠ dst e := by
    intro e
    rcases e with i | i <;> fin_cases i <;>
      dsimp [src, dst, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst] <;>
      first | exact h01 | exact h12 | exact h23 | exact h34 | exact h04.symm
            | exact h02 | exact h13 | exact h24 | exact h03.symm | exact h14.symm
  have hmain := quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
    w hw src dst hneq hρ htr cand j₀ hprops.1 hprops.2.1 p
    hp_nonneg hp_sum (fun e => le_of_eq (hp_rec e).symm)
  exact ⟨hx_sum, hprops.1, hprops.2.1, ⟨p, hp_nonneg, hp_sum, hp_rec⟩,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-! ## Part III: Vertex-Disjoint `K_5 ⊔ G` Composition, Multi-Sample Best-of-`N` `K_5` Approximation, Canonical 5-Stage Precision Allocation `ε_stage = 1 / 2000000`, and Master 5-Vertex Pipeline (`G123`–`G126`) -/

/-- **`G123` (Unconditional Quantum Approximation on the Vertex-Disjoint Union `K_5 ⊔ G` of `K_5`
with Any Matching-Hull Graph `G`)**:
Composing the unconditional 26-matching convex decomposition of `K_5` (`G122`) with the
vertex-disjoint subgraph composition theorem (`G106`) yields an unconditional
`idealRatio = 7679 / 12500` quantum-state-to-quantum-state approximation guarantee on the disjoint
union `(Fin 5 ⊕ Fin 5) ⊕ E₂` of any weighted 5-vertex graph on `{v₀, v₁, v₂, v₃, v₄}` with any
vertex-disjoint matching-hull graph `E₂`. -/
theorem completeFive_disjoint_subgraph_quantum_approximation
    {V E₂ J₂ : Type*}
    [DecidableEq V] [Fintype V] [Fintype E₂] [Fintype J₂]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w₁ : Fin 5 ⊕ Fin 5 → ℝ) (hw₁ : ∀ e₁ : Fin 5 ⊕ Fin 5, 0 ≤ w₁ e₁)
    (w₂ : E₂ → ℝ) (hw₂ : ∀ e₂ : E₂, 0 ≤ w₂ e₂)
    (src₂ dst₂ : E₂ → V) (hneq₂ : ∀ e₂ : E₂, src₂ e₂ ≠ dst₂ e₂)
    (cand₂ : J₂ → List (V × V)) (j₂₀ : J₂)
    (hvalid₂ : ∀ j₂ : J₂, IsValidMatching (cand₂ j₂))
    (hrev₂ : ∀ (j₂ : J₂) (e₂ : E₂), (dst₂ e₂, src₂ e₂) ∉ cand₂ j₂)
    (hrev₁₂ : ∀ (j₁ : K5MatchingIdx) (e₂ : E₂),
      (dst₂ e₂, src₂ e₂) ∉ k5Cand v₀ v₁ v₂ v₃ v₄ j₁)
    (hrev₂₁ : ∀ (j₂ : J₂) (e₁ : Fin 5 ⊕ Fin 5),
      (k5Dst v₀ v₁ v₂ v₃ v₄ e₁, k5Src v₀ v₁ v₂ v₃ v₄ e₁) ∉ cand₂ j₂)
    (hdisj : ∀ (j₁ : K5MatchingIdx) (j₂ : J₂),
      List.Disjoint (matchingVertices (k5Cand v₀ v₁ v₂ v₃ v₄ j₁))
        (matchingVertices (cand₂ j₂)))
    (p₂ : J₂ → ℝ) (hp₂_nonneg : ∀ j₂ : J₂, 0 ≤ p₂ j₂) (hp₂_sum : (∑ j₂ : J₂, p₂ j₂) = 1)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (hcov₂ : ∀ e₂ : E₂,
      sdpEdgeExcess (statePauliGram ρ_ref (src₂ e₂) (dst₂ e₂)) ≤
        ∑ j₂ : J₂, p₂ j₂ * (if (src₂ e₂, dst₂ e₂) ∈ cand₂ j₂ then 1 else 0)) :
    let src₁ := k5Src v₀ v₁ v₂ v₃ v₄
    let dst₁ := k5Dst v₀ v₁ v₂ v₃ v₄
    let cand₁ := k5Cand v₀ v₁ v₂ v₃ v₄
    let j₁₀ : K5MatchingIdx := Sum.inr (Sum.inr ())
    let w : (Fin 5 ⊕ Fin 5) ⊕ E₂ → ℝ := Sum.elim w₁ w₂
    let src : (Fin 5 ⊕ Fin 5) ⊕ E₂ → V := Sum.elim src₁ src₂
    let dst : (Fin 5 ⊕ Fin 5) ⊕ E₂ → V := Sum.elim dst₁ dst₂
    let cand : K5MatchingIdx × J₂ → List (V × V) := prodCand cand₁ cand₂
    let j₀ : K5MatchingIdx × J₂ := (j₁₀, j₂₀)
    let gVec := statePauliGramVec hρ
    (∀ j : K5MatchingIdx × J₂, IsValidMatching (cand j)) ∧
      (∃ p : K5MatchingIdx × J₂ → ℝ,
        (∀ j : K5MatchingIdx × J₂, 0 ≤ p j) ∧
        (∑ j : K5MatchingIdx × J₂, p j) = 1 ∧
        (∀ e : (Fin 5 ⊕ Fin 5) ⊕ E₂,
          sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
            ∑ j : K5MatchingIdx × J₂,
              p j * (if (src e, dst e) ∈ cand j then 1 else 0))) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw (GramIndex V))) := by
  intro src₁ dst₁ cand₁ j₁₀ w src dst cand j₀ gVec
  have hg122 := completeFive_unconditional_quantum_approximation
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 w₁ hw₁ hρ htr
  rcases hg122.2.2.2.1 with ⟨p₁, hp₁_nonneg, hp₁_sum, hp₁_rec⟩
  have hneq₁ : ∀ e₁ : Fin 5 ⊕ Fin 5, src₁ e₁ ≠ dst₁ e₁ := by
    intro e₁
    rcases e₁ with i | i <;> fin_cases i <;>
      dsimp [src₁, dst₁, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst] <;>
      first | exact h01 | exact h12 | exact h23 | exact h34 | exact h04.symm
            | exact h02 | exact h13 | exact h24 | exact h03.symm | exact h14.symm
  have hcomp := disjointUnion_matching_polytope_and_quantum_approximation
    w₁ hw₁ src₁ dst₁ hneq₁ w₂ hw₂ src₂ dst₂ hneq₂
    cand₁ j₁₀ hg122.2.1 hg122.2.2.1 hrev₁₂
    cand₂ j₂₀ hvalid₂ hrev₂ hrev₂₁ hdisj
    p₁ hp₁_nonneg hp₁_sum p₂ hp₂_nonneg hp₂_sum
    hρ htr (fun e₁ => le_of_eq (hp₁_rec e₁).symm) hcov₂
  exact ⟨hcomp.1, ⟨prodWeights p₁ p₂, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1⟩,
    hcomp.2.2.2.2.1, hcomp.2.2.2.2.2.1, hcomp.2.2.2.2.2.2⟩

/-- **`G124` (Multi-Sample Best-of-`N` Unconditional Quantum Approximation and Reverse-Markov Tail
Bound on `K_5` and All Weighted 5-Vertex Graphs)**:
For any finite sample index type `K` with default index `k₀ : K`, any 5 pairwise distinct vertices
`v₀, v₁, v₂, v₃, v₄ : V`, any non-negative edge weights `w : Fin 5 ⊕ Fin 5 → ℝ`, and any physical
`n`-qubit reference density matrix `ρ_ref`, the multi-sample Best-of-`N` energy
`E_best = bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀` on `K_5` satisfies:
1. For every batch `Z_batch`, `0 ≤ E_best Z_batch ≤ W` and the selected best state `ρStar` is a
   valid physical density matrix (`PosSemidef`, `trace = 1`) with `E_emp Z_batch ≤ E_best Z_batch`;
2. `E_best` is measurable, `MemLp 2`, and integrable under `batchThreeRowLaw K (GramIndex V)` with
   second moment `≤ W ^ 2`;
3. `idealRatio * E(ρ_ref) ≤ ∫ E_best ∂batchThreeRowLaw`;
4. For every threshold `θ ≤ W`, the reverse-Markov tail probability lower bound
   `(∫ E ∂threeRowLaw) - θ ≤ (W - θ) * (batchThreeRowLaw K (GramIndex V)).real {Z_batch | θ ≤ E_best Z_batch}`
   holds;
5. Under the five-stage finite-precision compilation error budget `≤ 1 / 400000`,
   `finiteRatio * E(ρ_ref) ≤ E_compiled` and `targetRatio * E(ρ_ref) < E_compiled`. -/
theorem completeFive_bestOfBatch_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w : Fin 5 ⊕ Fin 5 → ℝ) (hw : ∀ e : Fin 5 ⊕ Fin 5, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := k5Src v₀ v₁ v₂ v₃ v₄
    let dst := k5Dst v₀ v₁ v₂ v₃ v₄
    let cand := k5Cand v₀ v₁ v₂ v₃ v₄
    let j₀ : K5MatchingIdx := Sum.inr (Sum.inr ())
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_emp := empiricalBatchQuantumEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let W := ∑ e : Fin 5 ⊕ Fin 5, w e
    (∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
      let kStar := selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch
      let ρStar := sampleGlobalHybridDensity w src dst cand j₀ gVec (Z_batch kStar)
      (0 ≤ E_best Z_batch ∧ E_best Z_batch ≤ W) ∧
        (ρStar.PosSemidef ∧ Matrix.trace ρStar = 1) ∧
        E_emp Z_batch ≤ E_best Z_batch ∧
        E_best Z_batch = (Matrix.trace (globalGraphHamiltonian w src dst * ρStar)).re) ∧
      Measurable E_best ∧
      Integrable E_best (batchThreeRowLaw K (GramIndex V)) ∧
      MemLp E_best 2 (batchThreeRowLaw K (GramIndex V)) ∧
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
        (E_best Z_batch) ^ 2 ∂(batchThreeRowLaw K (GramIndex V))) ≤ W ^ 2 ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (∀ (θ : ℝ), θ ≤ W →
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) - θ ≤
          (W - θ) * (batchThreeRowLaw K (GramIndex V)).real {Z_batch | θ ≤ E_best Z_batch}) ∧
      (((1 / 4 : ℝ) * W ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
              E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * W ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst cand j₀ gVec E E_emp E_best W
  have hg122 := completeFive_unconditional_quantum_approximation
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 w hw hρ htr
  rcases hg122.2.2.2.1 with ⟨p, hp_nonneg, hp_sum, hp_rec⟩
  have hneq : ∀ e : Fin 5 ⊕ Fin 5, src e ≠ dst e := by
    intro e
    rcases e with i | i <;> fin_cases i <;>
      dsimp [src, dst, k5Src, k5Dst, c5Src, c5Dst, c5DiagSrc, c5DiagDst] <;>
      first | exact h01 | exact h12 | exact h23 | exact h34 | exact h04.symm
            | exact h02 | exact h13 | exact h24 | exact h03.symm | exact h14.symm
  have hg117 := batchThreeRowLaw_bestOfBatch_tail_and_secondMoment_bounds
    w hw src dst hneq cand j₀ hg122.2.1 hg122.2.2.1 gVec k₀
  have hg118 := batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
    w hw src dst hneq hρ htr cand j₀ hg122.2.1 hg122.2.2.1 p
    hp_nonneg hp_sum (fun e => le_of_eq (hp_rec e).symm) k₀
  refine ⟨fun Z_batch => ⟨hg117.1 Z_batch, hg118.1 Z_batch⟩,
    hg118.2.1, hg118.2.2.1, hg117.2.1, hg117.2.2.1, hg118.2.2.2.1,
    fun θ hθ => (hg117.2.2.2 θ hθ).2, hg118.2.2.2.2⟩

/-- Canonical per-stage finite-precision error allocation `canonicalStageEps = 1 / 2000000`
so that all five compilation stages sum to `5 * canonicalStageEps = 1 / 400000 = (idealRatio - finiteRatio) / 4`. -/
def canonicalStageEps : ℝ := 1 / 2000000

/-- **`G125` (Canonical 5-Stage Finite-Precision Error Allocation `ε_stage = 1 / 2000000` and
Explicit SDP Interior-Repair Tolerance `η ≤ 1 / (24000000 * n)`)**:
1. `0 < canonicalStageEps`, `5 * canonicalStageEps = 1 / 400000`, and
   `5 * canonicalStageEps = (idealRatio - finiteRatio) / 4`;
2. For any `n ≥ 1` and `0 ≤ η ≤ 1 / (24000000 * n)`, we have `η ≤ 1` and
   `12 * n * η ≤ canonicalStageEps`;
3. For any weighted graph `(E_graph, w, src, dst)` with a matching-hull decomposition of `ρ_ref`
   and any SDP repair parameters satisfying `0 ≤ η ≤ 1 / (24000000 * n)`, the repaired SDP point
   satisfies strict positivity and objective loss `≤ canonicalStageEps * W`, and any compiled
   energy `E_compiled` within the 5-stage uniform budget `5 * canonicalStageEps * W` achieves
   `finiteRatio * E(ρ_ref) ≤ E_compiled` and `targetRatio * E(ρ_ref) < E_compiled`. -/
theorem canonicalFiveStageErrorAllocation_and_repairPrecision
    {V E_graph J : Type*}
    [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hneq : ∀ e : E_graph, src e ≠ dst e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (hrev : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (p : J → ℝ) (hp_nonneg : ∀ j : J, 0 ≤ p j) (hp_sum : (∑ j : J, p j) = 1)
    (hcov : ∀ e : E_graph,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0))
    (n η gx gx₀ qx nsq G : ℝ)
    (hn : 1 ≤ n) (hη0 : 0 ≤ η) (hη_bound : η ≤ 1 / (24000000 * n))
    (hgx : -η ≤ gx) (hgx₀ : sdpCenterSlack n ≤ gx₀)
    (hnsq : 0 ≤ nsq) (hqx : -η * nsq ≤ qx)
    (hG : G ≤ (2 + η) * (∑ e : E_graph, w e)) :
    let W := ∑ e : E_graph, w e
    let τ := sdpCenterSlack n
    let gVec := statePauliGramVec hρ
    (0 < canonicalStageEps ∧
      5 * canonicalStageEps = 1 / 400000 ∧
      5 * canonicalStageEps = (idealRatio - finiteRatio) / 4) ∧
      (η ≤ 1 ∧ 12 * n * η ≤ canonicalStageEps) ∧
      (0 < τ ∧ τ ≤ 1 / 4) ∧
      0 ≤ sdpRepairPoint η τ gx gx₀ ∧
      0 ≤ sdpRepairPoint η τ qx nsq ∧
      G - sdpRepairPoint η τ G ((1 / 2) * W) ≤ canonicalStageEps * W ∧
      (((1 / 4 : ℝ) * W ≤ (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ E_compiled : ℝ,
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
              sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
                ∂(threeRowLaw (GramIndex V))) -
            (5 * canonicalStageEps) * W ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro W τ gVec
  have hbud : 0 < canonicalStageEps ∧
      5 * canonicalStageEps = 1 / 400000 ∧
      5 * canonicalStageEps = (idealRatio - finiteRatio) / 4 := by
    unfold canonicalStageEps idealRatio finiteRatio
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hn_pos : 0 < n := by linarith
  have h12n_η : 12 * n * η ≤ canonicalStageEps := by
    have hmul : (24000000 * n) * η ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hη_bound (by positivity : 0 ≤ 24000000 * n)
      have hne : 24000000 * n ≠ 0 := by positivity
      rwa [mul_one_div_cancel hne] at h1
    unfold canonicalStageEps
    linarith
  have hη1 : η ≤ 1 := by
    have h1 : 12 * η ≤ 12 * n * η := by nlinarith
    unfold canonicalStageEps at h12n_η
    linarith
  have hg116 := sdpRepair_endToEnd_quantum_approximation_bridge
    w hw src dst hneq hρ htr cand j₀ hvalid hrev p hp_nonneg hp_sum hcov
    n η gx gx₀ qx nsq G canonicalStageEps hn hη0 hη1 hgx hgx₀ hnsq hqx hG h12n_η
  refine ⟨hbud, ⟨hη1, h12n_η⟩, hg116.1, hg116.2.1, hg116.2.2.1, hg116.2.2.2.2.1, ?_⟩
  intro hbase E_compiled hcomp
  exact hg116.2.2.2.2.2 hbase E_compiled
    canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps
    (by unfold canonicalStageEps; norm_num)
    (by unfold canonicalStageEps; norm_num)
    (by
      have h5 : canonicalStageEps + canonicalStageEps + canonicalStageEps +
          canonicalStageEps + canonicalStageEps = 5 * canonicalStageEps := by ring
      rwa [h5])

/-- **`G126` (Master End-to-End 5-Vertex Constructive Quantum Max-Cut Pipeline Summary)**:
Unites the spectral, polyhedral, probabilistic, and finite-precision compilation guarantees on any
5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ : V` and any physical `n`-qubit reference density
matrix `ρ_ref`:
1. **Spectral Bounds (`G112`)**: Both the 5-cycle Hamiltonian and the 5-chord pentagram Hamiltonian
   satisfy `E_cycle ≤ 113 / 33 < 7 / 2` and `E_chord ≤ 113 / 33 < 7 / 2`;
2. **Unconditional `K_5` Odd-Set Inequality (`G121`)**: The sum of `sdpEdgeExcess` over all 10 edges
   of `K_5` satisfies `(∑ e : Fin 5 ⊕ Fin 5, x e) ≤ 2`;
3. **26-Matching Convex Hull & Single-Sample / Best-of-`N` Rounding (`G122`, `G124`)**: The 10-edge
   excess vector lies in the convex hull of the 26 matchings `k5Cand v₀ v₁ v₂ v₃ v₄`, and both the
   single-sample expectation (`threeRowLaw`) and multi-sample Best-of-`N` expectation
   (`batchThreeRowLaw K`) achieve `≥ idealRatio * E(ρ_ref)`;
4. **Canonical 5-Stage Finite-Precision Compilation (`G125`)**: Under the uniform stage budget
   `canonicalStageEps = 1 / 2000000` (`5 * canonicalStageEps = 1 / 400000`), any compiled state
   energy `E_compiled` achieves `finiteRatio * E(ρ_ref) ≤ E_compiled` (`61431 / 100000`) and strict
   improvement `targetRatio * E(ρ_ref) < E_compiled` (`6143 / 10000`). -/
theorem fiveVertexCompleteEndToEndPipelineSummary
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w : Fin 5 ⊕ Fin 5 → ℝ) (hw : ∀ e : Fin 5 ⊕ Fin 5, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := k5Src v₀ v₁ v₂ v₃ v₄
    let dst := k5Dst v₀ v₁ v₂ v₃ v₄
    let x : Fin 5 ⊕ Fin 5 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let cand := k5Cand v₀ v₁ v₂ v₃ v₄
    let j₀ : K5MatchingIdx := Sum.inr (Sum.inr ())
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let W := ∑ e : Fin 5 ⊕ Fin 5, w e
    ((Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ_ref)).re ≤ 113 / 33 ∧
      (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ_ref)).re ≤ 113 / 33) ∧
      (∑ e : Fin 5 ⊕ Fin 5, x e) ≤ 2 ∧
      (∃ p : K5MatchingIdx → ℝ,
        (∀ j : K5MatchingIdx, 0 ≤ p j) ∧
        (∑ j : K5MatchingIdx, p j) = 1 ∧
        (∀ e : Fin 5 ⊕ Fin 5,
          (∑ j : K5MatchingIdx,
            p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x e)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * W ≤ (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ E_compiled : ℝ,
          (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
              E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) -
            (5 * canonicalStageEps) * W ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst x cand j₀ gVec E E_best W
  have hg112 := fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  have hg122 := completeFive_unconditional_quantum_approximation
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 w hw hρ htr
  have hg124 := completeFive_bestOfBatch_quantum_approximation
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 w hw hρ htr k₀
  refine ⟨⟨hg112.2.2.1.1, hg112.2.2.1.2.2.1⟩, hg122.1, hg122.2.2.2.1,
    hg122.2.2.2.2.2.2.2.1, hg124.2.2.2.2.2.1, ?_⟩
  intro hbase E_compiled hcomp
  exact hg124.2.2.2.2.2.2.2 hbase E_compiled
    canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps
    (by unfold canonicalStageEps; norm_num)
    (by unfold canonicalStageEps; norm_num)
    (by
      have h5 : canonicalStageEps + canonicalStageEps + canonicalStageEps +
          canonicalStageEps + canonicalStageEps = 5 * canonicalStageEps := by ring
      rwa [h5])

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CompleteFiveAndSubcubicApproximation

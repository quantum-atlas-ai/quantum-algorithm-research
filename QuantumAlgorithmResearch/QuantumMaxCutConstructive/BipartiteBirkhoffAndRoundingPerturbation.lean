import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CompleteFiveAndSubcubicApproximation
set_option backward.isDefEq.respectTransparency false
/-!
# Closed-Form `3 × 3` Birkhoff–von Neumann Decomposition, Unconditional `K_{3, 3}` Quantum Approximation, Higher-Order Odd-Set Bounds (`|S| = 7` and `(2m + 1)`-House), and Explicit 5-Stage Rounding Perturbation (`G127`–`G134`)

This module advances the constructive Quantum Max-Cut research program (Round 12)
across three tightly coupled fronts:

1. **Closed-Form `3 × 3` Birkhoff–von Neumann Decomposition, North-West Corner Sub-Doubly-Stochastic
   Completion, and Unconditional `K_{3, 3}` Quantum Approximation (`G127`–`G128`, `R03.4`)**:
   - For any `3 × 3` doubly-stochastic matrix `D : Fin 3 → Fin 3 → ℝ` (`0 ≤ D i j`, row sums `1`,
     column sums `1`), we construct a 5-line closed-form convex weight distribution
     `birkhoff3Weights D : Fin 6 → ℝ` over the 6 permutations `s3Perm : Fin 6 → Fin 3 → Fin 3` of
     `S_3` and prove non-negativity, unit sum, and exact entrywise reconstruction.
   - For any `3 × 3` sub-doubly-stochastic matrix `X : Fin 3 → Fin 3 → ℝ` (`0 ≤ X i j`, row sums
     `≤ 1`, column sums `≤ 1`), we construct the explicit North-West Corner slack matrix
     `nwSlack X : Fin 3 → Fin 3 → ℝ` (`0 ≤ nwSlack X i j`) and prove that
     `nwComplete X = X + nwSlack X` is doubly-stochastic and entrywise dominates `X`
     (`subDoublyStochastic3_closedForm_birkhoff_majorization`, `G127`).
   - Combining `G127` with the 3-leaf star degree bounds (`G74`) on the 6-vertex 9-edge complete
     bipartite graph `K_{3, 3}` proves that the 6 perfect matchings `k33Cand` unconditionally
     majorize `sdpEdgeExcess`, establishing the **unconditional** single-sample and Best-of-`N`
     `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
     quantum-state-to-quantum-state approximation theorem on all weighted `K_{3, 3}` graphs and
     all subgraphs of `K_{3, 3}` (including `C_6`, the utility graph, and all subcubic 6-vertex
     bipartite graphs) (`completeBipartiteK33_unconditional_quantum_approximation`, `G128`).

2. **Higher-Cardinality Odd-Set Inequalities (`|S| = 7` and `(2m + 1)`-Vertex Generalized House
   Graphs, `G129`–`G130`, `R03.3`)**:
   - On any 7-vertex subset `S` (`S.card = 7`), we establish the unconditional SU(2) Casimir
     spectral cap `Re Tr(H_{K_7} ρ) ≤ 63 / 8 < 8`, SDP value cap `≤ 63 / 2`, Pauli monogamy
     `≥ -7`, and unconditional odd-set inequality `≤ 3 = ⌊7 / 2⌋` for any 7-vertex graph formed
     by the union of `K_5` (`≤ 2` by `G121`) with a triangle `K_3` (13 edges) or a `d`-leaf star
     (up to 16 edges on 7 vertices for `K_5 ∪ K_{1, 6}`)
     (`sevenVertex_cliqueSpectral_and_k5Union_oddSet_bounds`, `G129`).
   - For any `(2m + 1)`-vertex Generalized House Graph (an odd cycle `C_{2m + 1}` plus a triangle
     chord `(v_0, v_2)`, `2m + 2` edges), combining the triangle zero-excess disjunction (`G114`),
     the 3-leaf star bounds at the chord endpoints (`G74`), and the `2(m - 1)`-edge even-path bound
     (`G115`) proves that the `(2m + 2)`-edge excess sum is bounded by `m = ⌊(2m + 1) / 2⌋` whenever
     either roof edge has zero excess or the cycle sum is at most `m`
     (`generalizedHouseGraph_oddSet_bound`, `G130`).

3. **Explicit Finite-Precision Bloch Rounding, Argmax Matching Selection Perturbation, and
   Concrete 5-Stage Tolerance Instantiation (`G131`–`G134`, `R03.8`, `R05`)**:
   - We prove exact Lipschitz continuity for `cardBaselineEnergy` (constant `144 / 625`),
     `cardExcessGain` (constant `56 / 625`), and `cardPositiveGain` (constant `56 / 625`),
     together with general `foldrMaxIndex` argmax score stability under uniform `δ`-perturbations
     (`blochCardFunctions_lipschitz_and_foldrMaxIndex_perturbation`, `G131`).
   - We prove that for any perturbed unit Bloch assignment `vBloch'` within inner-product tolerance
     `η_bloch` of `vBloch` and any `η_match * W`-optimal matching `j_approx` for `vBloch'`, the
     physical `n`-qubit hybrid state `globalHybridDensity vBloch' (cand j_approx) (cand j_sing)`
     loses at most `((176 / 625) * η_bloch + (22 / 25) * η_match) * W` in global Hamiltonian energy
     (`globalHybridDensity_blochAndMatching_perturbation_bound`, `G132`).
   - We lift this to the samplewise and expected 5-stage finite-precision rounding and gate
     compilation pipeline under concrete numerical tolerances `η_sdp ≤ 1 / (24000000 * n)`,
     `η_gram ≤ 1 / 1000000`, `η_gauss ≤ 1 / 1000000`, `η_match ≤ 1 / 2000000`, and
     `ε_gate ≤ 1 / 2000000` (`fiveStageConcreteTolerances_endToEnd_bridge`, `G133`), culminating
     in the master `K_{3, 3}` and 5-stage perturbation summary theorem
     (`completeBipartiteK33_and_fiveStagePerturbation_master_summary`, `G134`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.BipartiteBirkhoffAndRoundingPerturbation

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

noncomputable section

/-! ## Part I: Closed-Form `3 × 3` Birkhoff–von Neumann Decomposition, North-West Corner Completion, and Unconditional `K_{3, 3}` Quantum Approximation (`G127`–`G128`) -/

/-- The 6 permutations of `Fin 3` (`S_3`):
- `0, 1, 2`: even permutations (`id`, `rot1`, `rot2`);
- `3, 4, 5`: odd permutations (`swap01`, `swap12`, `swap02`). -/
def s3Perm (k : Fin 6) : Fin 3 → Fin 3 :=
  match k.val with
  | 0 => ![0, 1, 2]
  | 1 => ![1, 2, 0]
  | 2 => ![2, 0, 1]
  | 3 => ![1, 0, 2]
  | 4 => ![0, 2, 1]
  | _ => ![2, 1, 0]

/-- Closed-form 6-permutation Birkhoff–von Neumann convex weights for a `3 × 3` doubly-stochastic
matrix `D : Fin 3 → Fin 3 → ℝ`:
- `α₀ = max 0 (max (D 2 2 - D 0 1) (D 1 1 - D 0 2))`,
- `α₁ = α₀ + D 0 1 - D 2 2`,
- `α₂ = α₀ + D 0 2 - D 1 1`,
- `β₀ = D 2 2 - α₀`, `β₁ = D 0 0 - α₀`, `β₂ = D 1 1 - α₀`. -/
def birkhoff3Weights (D : Fin 3 → Fin 3 → ℝ) : Fin 6 → ℝ :=
  let a0 := max 0 (max (D 2 2 - D 0 1) (D 1 1 - D 0 2))
  let a1 := a0 + D 0 1 - D 2 2
  let a2 := a0 + D 0 2 - D 1 1
  let b0 := D 2 2 - a0
  let b1 := D 0 0 - a0
  let b2 := D 1 1 - a0
  ![a0, a1, a2, b0, b1, b2]

theorem birkhoff3Weights_convex_and_reconstruct
    (D : Fin 3 → Fin 3 → ℝ)
    (hD0 : ∀ i j : Fin 3, 0 ≤ D i j)
    (hrow : ∀ i : Fin 3, D i 0 + D i 1 + D i 2 = 1)
    (hcol : ∀ j : Fin 3, D 0 j + D 1 j + D 2 j = 1) :
    (∀ k : Fin 6, 0 ≤ birkhoff3Weights D k) ∧
      (∑ k : Fin 6, birkhoff3Weights D k) = 1 ∧
      (∀ i j : Fin 3,
        (∑ k : Fin 6, birkhoff3Weights D k * (if s3Perm k i = j then (1 : ℝ) else 0)) = D i j) := by
  have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
  have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
  have hd00 := hD0 0 0; have hd01 := hD0 0 1; have hd02 := hD0 0 2
  have hd10 := hD0 1 0; have hd11 := hD0 1 1; have hd12 := hD0 1 2
  have hd20 := hD0 2 0; have hd21 := hD0 2 1; have hd22 := hD0 2 2
  set a0 := max 0 (max (D 2 2 - D 0 1) (D 1 1 - D 0 2))
  have ha0_nonneg : 0 ≤ a0 := le_max_left 0 _
  have ha0_ge1 : D 2 2 - D 0 1 ≤ a0 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have ha0_ge2 : D 1 1 - D 0 2 ≤ a0 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  have ha0_le_d22 : a0 ≤ D 2 2 :=
    max_le hd22 (max_le (by linarith) (by linarith))
  have ha0_le_d00 : a0 ≤ D 0 0 :=
    max_le hd00 (max_le (by linarith) (by linarith))
  have ha0_le_d11 : a0 ≤ D 1 1 :=
    max_le hd11 (max_le (by linarith) (by linarith))
  have hnonneg : ∀ k : Fin 6, 0 ≤ birkhoff3Weights D k := by
    intro k
    fin_cases k <;> dsimp [birkhoff3Weights] <;> linarith
  have hsum : (∑ k : Fin 6, birkhoff3Weights D k) = 1 := by
    simp only [Fin.sum_univ_six, birkhoff3Weights]
    dsimp
    linarith
  have hrec : ∀ i j : Fin 3,
      (∑ k : Fin 6, birkhoff3Weights D k * (if s3Perm k i = j then (1 : ℝ) else 0)) = D i j := by
    intro i j
    simp only [Fin.sum_univ_six, birkhoff3Weights]
    fin_cases i <;> fin_cases j <;>
      simp [s3Perm] <;> linarith
  exact ⟨hnonneg, hsum, hrec⟩

/-- Row slack `1 - (X i 0 + X i 1 + X i 2)` of a `3 × 3` sub-doubly-stochastic matrix `X`. -/
def subDSRowSlack (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 - (X i 0 + X i 1 + X i 2)

/-- Column slack `1 - (X 0 j + X 1 j + X 2 j)` of a `3 × 3` sub-doubly-stochastic matrix `X`. -/
def subDSColSlack (X : Fin 3 → Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  1 - (X 0 j + X 1 j + X 2 j)

/-- Closed-form North-West Corner slack matrix `nwSlack X : Fin 3 → Fin 3 → ℝ` completing any
`3 × 3` sub-doubly-stochastic matrix `X` to a doubly-stochastic matrix `nwComplete X = X + nwSlack X`. -/
def nwSlack (X : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  let r0 := subDSRowSlack X 0
  let r1 := subDSRowSlack X 1
  let c0 := subDSColSlack X 0
  let c1 := subDSColSlack X 1
  let c2 := subDSColSlack X 2
  let e00 := min r0 c0
  let e01 := min (r0 - e00) c1
  let e02 := r0 - e00 - e01
  let e10 := min r1 (c0 - e00)
  let e11 := min (r1 - e10) (c1 - e01)
  let e12 := r1 - e10 - e11
  let e20 := c0 - e00 - e10
  let e21 := c1 - e01 - e11
  let e22 := c2 - e02 - e12
  match i.val, j.val with
  | 0, 0 => e00
  | 0, 1 => e01
  | 0, _ => e02
  | 1, 0 => e10
  | 1, 1 => e11
  | 1, _ => e12
  | _, 0 => e20
  | _, 1 => e21
  | _, _ => e22

/-- Doubly-stochastic completion `nwComplete X = X + nwSlack X` of a `3 × 3`
sub-doubly-stochastic matrix `X`. -/
def nwComplete (X : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  X i j + nwSlack X i j

private theorem min_add_min_sub (a b c : ℝ) (hb : 0 ≤ b) :
    min a c + min b (c - min a c) = min (a + b) c := by
  rcases min_cases a c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases min_cases b (c - min a c) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases min_cases (a + b) c with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    linarith

set_option maxHeartbeats 400000 in
theorem nwComplete_doublyStochastic_and_dominates
    (X : Fin 3 → Fin 3 → ℝ)
    (hX0 : ∀ i j : Fin 3, 0 ≤ X i j)
    (hrow : ∀ i : Fin 3, X i 0 + X i 1 + X i 2 ≤ 1)
    (hcol : ∀ j : Fin 3, X 0 j + X 1 j + X 2 j ≤ 1) :
    (∀ i j : Fin 3, 0 ≤ nwSlack X i j) ∧
      (∀ i j : Fin 3, X i j ≤ nwComplete X i j) ∧
      (∀ i j : Fin 3, 0 ≤ nwComplete X i j) ∧
      (∀ i : Fin 3, nwComplete X i 0 + nwComplete X i 1 + nwComplete X i 2 = 1) ∧
      (∀ j : Fin 3, nwComplete X 0 j + nwComplete X 1 j + nwComplete X 2 j = 1) := by
  have hr0_le := hrow 0; have hr1_le := hrow 1; have hr2_le := hrow 2
  have hc0_le := hcol 0; have hc1_le := hcol 1; have hc2_le := hcol 2
  set r0 := subDSRowSlack X 0
  set r1 := subDSRowSlack X 1
  set r2 := subDSRowSlack X 2
  set c0 := subDSColSlack X 0
  set c1 := subDSColSlack X 1
  set c2 := subDSColSlack X 2
  have hr0 : 0 ≤ r0 := by unfold r0 subDSRowSlack; linarith
  have hr1 : 0 ≤ r1 := by unfold r1 subDSRowSlack; linarith
  have hr2 : 0 ≤ r2 := by unfold r2 subDSRowSlack; linarith
  have hc0 : 0 ≤ c0 := by unfold c0 subDSColSlack; linarith
  have hc1 : 0 ≤ c1 := by unfold c1 subDSColSlack; linarith
  have hc2 : 0 ≤ c2 := by unfold c2 subDSColSlack; linarith
  have hsum_rc : r0 + r1 + r2 = c0 + c1 + c2 := by
    unfold r0 r1 r2 c0 c1 c2 subDSRowSlack subDSColSlack
    ring
  set e00 := min r0 c0
  set e01 := min (r0 - e00) c1
  set e02 := r0 - e00 - e01
  set e10 := min r1 (c0 - e00)
  set e11 := min (r1 - e10) (c1 - e01)
  set e12 := r1 - e10 - e11
  set e20 := c0 - e00 - e10
  set e21 := c1 - e01 - e11
  set e22 := c2 - e02 - e12
  have he00_0 : 0 ≤ e00 := le_min hr0 hc0
  have he00_r0 : e00 ≤ r0 := min_le_left _ _
  have he00_c0 : e00 ≤ c0 := min_le_right _ _
  have he01_0 : 0 ≤ e01 := le_min (by linarith) hc1
  have he01_r0 : e01 ≤ r0 - e00 := min_le_left _ _
  have he01_c1 : e01 ≤ c1 := min_le_right _ _
  have he02_0 : 0 ≤ e02 := by unfold e02; linarith
  have he10_0 : 0 ≤ e10 := le_min hr1 (by linarith)
  have he10_r1 : e10 ≤ r1 := min_le_left _ _
  have he10_c0 : e10 ≤ c0 - e00 := min_le_right _ _
  have he11_0 : 0 ≤ e11 := le_min (by linarith) (by linarith)
  have he11_r1 : e11 ≤ r1 - e10 := min_le_left _ _
  have he11_c1 : e11 ≤ c1 - e01 := min_le_right _ _
  have he12_0 : 0 ≤ e12 := by unfold e12; linarith
  have he20_0 : 0 ≤ e20 := by unfold e20; linarith
  have he21_0 : 0 ≤ e21 := by unfold e21; linarith
  have hcol0_sum : e00 + e10 = min (r0 + r1) c0 :=
    min_add_min_sub r0 r1 c0 hr1
  have hcol1_sum : e01 + e11 = min ((r0 - e00) + (r1 - e10)) c1 :=
    min_add_min_sub (r0 - e00) (r1 - e10) c1 (by linarith)
  have he22_0 : 0 ≤ e22 := by
    unfold e22 e02 e12
    rcases min_cases (r0 + r1) c0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases min_cases ((r0 - e00) + (r1 - e10)) c1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      linarith
  have hslack0 : ∀ i j : Fin 3, 0 ≤ nwSlack X i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [nwSlack]
    · exact he00_0
    · exact he01_0
    · exact he02_0
    · exact he10_0
    · exact he11_0
    · exact he12_0
    · exact he20_0
    · exact he21_0
    · exact he22_0
  have hdom : ∀ i j : Fin 3, X i j ≤ nwComplete X i j := by
    intro i j
    unfold nwComplete
    linarith [hslack0 i j]
  have hcomp0 : ∀ i j : Fin 3, 0 ≤ nwComplete X i j := by
    intro i j
    unfold nwComplete
    linarith [hX0 i j, hslack0 i j]
  have hcomp_row : ∀ i : Fin 3, nwComplete X i 0 + nwComplete X i 1 + nwComplete X i 2 = 1 := by
    intro i
    fin_cases i <;>
      simp [nwComplete, nwSlack, subDSRowSlack, subDSColSlack] <;>
      ring
  have hcomp_col : ∀ j : Fin 3, nwComplete X 0 j + nwComplete X 1 j + nwComplete X 2 j = 1 := by
    intro j
    fin_cases j <;>
      simp [nwComplete, nwSlack, subDSRowSlack, subDSColSlack] <;>
      ring
  exact ⟨hslack0, hdom, hcomp0, hcomp_row, hcomp_col⟩

/-- **`G127` (Closed-Form `3 × 3` Birkhoff–von Neumann Decomposition and North-West Corner
Sub-Doubly-Stochastic Majorization)**:
1. For any `3 × 3` doubly-stochastic matrix `D : Fin 3 → Fin 3 → ℝ` (`0 ≤ D i j`, row sums `1`,
   column sums `1`), `birkhoff3Weights D : Fin 6 → ℝ` is a non-negative probability distribution
   over `Fin 6` that exactly reconstructs `D` as a convex combination of the 6 permutation matrices
   `s3Perm`.
2. For any `3 × 3` sub-doubly-stochastic matrix `X : Fin 3 → Fin 3 → ℝ` (`0 ≤ X i j`, row sums
   `≤ 1`, column sums `≤ 1`), `nwComplete X` is doubly-stochastic and entrywise dominates `X`, and
   `p := birkhoff3Weights (nwComplete X)` satisfies `0 ≤ p k`, `∑ k, p k = 1`, and
   `X i j ≤ ∑ k : Fin 6, p k * (if s3Perm k i = j then 1 else 0)` for all `i, j : Fin 3`. -/
theorem subDoublyStochastic3_closedForm_birkhoff_majorization :
    (∀ (D : Fin 3 → Fin 3 → ℝ),
      (∀ i j : Fin 3, 0 ≤ D i j) →
      (∀ i : Fin 3, D i 0 + D i 1 + D i 2 = 1) →
      (∀ j : Fin 3, D 0 j + D 1 j + D 2 j = 1) →
      (∀ k : Fin 6, 0 ≤ birkhoff3Weights D k) ∧
        (∑ k : Fin 6, birkhoff3Weights D k) = 1 ∧
        (∀ i j : Fin 3,
          (∑ k : Fin 6, birkhoff3Weights D k * (if s3Perm k i = j then (1 : ℝ) else 0)) = D i j)) ∧
    (∀ (X : Fin 3 → Fin 3 → ℝ),
      (∀ i j : Fin 3, 0 ≤ X i j) →
      (∀ i : Fin 3, X i 0 + X i 1 + X i 2 ≤ 1) →
      (∀ j : Fin 3, X 0 j + X 1 j + X 2 j ≤ 1) →
      let p := birkhoff3Weights (nwComplete X)
      (∀ i j : Fin 3, 0 ≤ nwSlack X i j) ∧
        (∀ k : Fin 6, 0 ≤ p k) ∧
        (∑ k : Fin 6, p k) = 1 ∧
        (∀ i j : Fin 3,
          X i j ≤ ∑ k : Fin 6, p k * (if s3Perm k i = j then (1 : ℝ) else 0))) := by
  refine ⟨birkhoff3Weights_convex_and_reconstruct, ?_⟩
  intro X hX0 hrow hcol p
  obtain ⟨hslack0, hdom, hcomp0, hcomp_row, hcomp_col⟩ :=
    nwComplete_doublyStochastic_and_dominates X hX0 hrow hcol
  obtain ⟨hp0, hpsum, hrec⟩ :=
    birkhoff3Weights_convex_and_reconstruct (nwComplete X) hcomp0 hcomp_row hcomp_col
  refine ⟨hslack0, hp0, hpsum, fun i j => ?_⟩
  rw [hrec i j]
  exact hdom i j

/-- Source vertex map `k33Src u₀ u₁ u₂ : Fin 3 × Fin 3 → V` for the 9-edge complete bipartite
graph `K_{3, 3}`. -/
def k33Src {V : Type*} (u₀ u₁ u₂ : V) (e : Fin 3 × Fin 3) : V :=
  ![u₀, u₁, u₂] e.1

/-- Destination vertex map `k33Dst v₀ v₁ v₂ : Fin 3 × Fin 3 → V` for the 9-edge complete bipartite
graph `K_{3, 3}`. -/
def k33Dst {V : Type*} (v₀ v₁ v₂ : V) (e : Fin 3 × Fin 3) : V :=
  ![v₀, v₁, v₂] e.2

/-- The 6 canonical size-3 perfect matchings `k33Cand u₀ u₁ u₂ v₀ v₁ v₂ : Fin 6 → List (V × V)`
of `K_{3, 3}` corresponding to the 6 permutations `s3Perm k` of `S_3`. -/
def k33Cand {V : Type*} (u₀ u₁ u₂ v₀ v₁ v₂ : V) (k : Fin 6) : List (V × V) :=
  [(u₀, ![v₀, v₁, v₂] (s3Perm k 0)),
   (u₁, ![v₀, v₁, v₂] (s3Perm k 1)),
   (u₂, ![v₀, v₁, v₂] (s3Perm k 2))]

theorem k33Cand_isValidMatching_and_mem {V : Type*} [DecidableEq V]
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (huv : ∀ (i j : Fin 3), (![u₀, u₁, u₂] i) ≠ (![v₀, v₁, v₂] j)) :
    (∀ e : Fin 3 × Fin 3, k33Src u₀ u₁ u₂ e ≠ k33Dst v₀ v₁ v₂ e) ∧
      (∀ k : Fin 6, IsValidMatching (k33Cand u₀ u₁ u₂ v₀ v₁ v₂ k)) ∧
      (∀ (k : Fin 6) (e : Fin 3 × Fin 3),
        (k33Dst v₀ v₁ v₂ e, k33Src u₀ u₁ u₂ e) ∉ k33Cand u₀ u₁ u₂ v₀ v₁ v₂ k) ∧
      (∀ (k : Fin 6) (e : Fin 3 × Fin 3),
        ((k33Src u₀ u₁ u₂ e, k33Dst v₀ v₁ v₂ e) ∈ k33Cand u₀ u₁ u₂ v₀ v₁ v₂ k) ↔
          s3Perm k e.1 = e.2) := by
  have h00 : u₀ ≠ v₀ := huv 0 0; have h01 : u₀ ≠ v₁ := huv 0 1; have h02 : u₀ ≠ v₂ := huv 0 2
  have h10 : u₁ ≠ v₀ := huv 1 0; have h11 : u₁ ≠ v₁ := huv 1 1; have h12 : u₁ ≠ v₂ := huv 1 2
  have h20 : u₂ ≠ v₀ := huv 2 0; have h21 : u₂ ≠ v₁ := huv 2 1; have h22 : u₂ ≠ v₂ := huv 2 2
  have hne : ∀ e : Fin 3 × Fin 3, k33Src u₀ u₁ u₂ e ≠ k33Dst v₀ v₁ v₂ e :=
    fun e => huv e.1 e.2
  have hvalid : ∀ k : Fin 6, IsValidMatching (k33Cand u₀ u₁ u₂ v₀ v₁ v₂ k) := by
    intro k
    fin_cases k <;>
      simp [k33Cand, s3Perm, IsValidMatching, matchingVertices,
        hu01, hu02, hu12, hv01, hv02, hv12, hv01.symm, hv02.symm, hv12.symm,
        h00, h01, h02, h10, h11, h12, h20, h21, h22,
        h10.symm, h11.symm, h12.symm, h20.symm, h21.symm, h22.symm]
  have horient : ∀ (k : Fin 6) (e : Fin 3 × Fin 3),
      (k33Dst v₀ v₁ v₂ e, k33Src u₀ u₁ u₂ e) ∉ k33Cand u₀ u₁ u₂ v₀ v₁ v₂ k := by
    rintro k ⟨i, j⟩
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [k33Cand, k33Src, k33Dst, s3Perm,
        h00.symm, h01.symm, h02.symm, h10.symm, h11.symm, h12.symm,
        h20.symm, h21.symm, h22.symm]
  have hmem : ∀ (k : Fin 6) (e : Fin 3 × Fin 3),
      ((k33Src u₀ u₁ u₂ e, k33Dst v₀ v₁ v₂ e) ∈ k33Cand u₀ u₁ u₂ v₀ v₁ v₂ k) ↔
        s3Perm k e.1 = e.2 := by
    rintro k ⟨i, j⟩
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [k33Cand, k33Src, k33Dst, s3Perm,
        hu01, hu02, hu12, hu01.symm, hu02.symm, hu12.symm,
        hv01, hv02, hv12, hv01.symm, hv02.symm, hv12.symm]
  exact ⟨hne, hvalid, horient, hmem⟩

/-- **`G128` (Unconditional Single-Sample and Best-of-`N` Quantum Approximation on the 9-Edge
Complete Bipartite Graph `K_{3, 3}` and All Subcubic 6-Vertex Bipartite Graphs)**:
For any 6 pairwise distinct vertices `{u₀, u₁, u₂}` and `{v₀, v₁, v₂}` in `V`, any non-negative
edge weights `w : Fin 3 × Fin 3 → ℝ` (covering `K_{3, 3}`, `C_6`, the utility graph, and every
subgraph of `K_{3, 3}`), and **every** physical `n`-qubit reference density matrix `ρ_ref`:
1. The `3 × 3` SDP edge-excess matrix `X i j := sdpEdgeExcess (statePauliGram ρ_ref u_i v_j)` is
   sub-doubly-stochastic (`∀ i, ∑ j, X i j ≤ 1` and `∀ j, ∑ i, X i j ≤ 1`), and its 9-edge total
   excess satisfies `(∑ e : Fin 3 × Fin 3, X e.1 e.2) ≤ 3`;
2. The closed-form 6-permutation weights `p := birkhoff3Weights (nwComplete X) : Fin 6 → ℝ`
   satisfy `0 ≤ p k`, `∑ k, p k = 1`, and majorize `X` over the 6 perfect matchings `k33Cand`;
3. Both the single-sample expectation (`threeRowLaw`) and multi-sample Best-of-`N` expectation
   (`batchThreeRowLaw K`) achieve `≥ idealRatio * E(ρ_ref)`, and under the 5-stage error budget
   `≤ 1 / 400000`, `E_compiled` achieves `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem completeBipartiteK33_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (huv : ∀ (i j : Fin 3), (![u₀, u₁, u₂] i) ≠ (![v₀, v₁, v₂] j))
    (w : Fin 3 × Fin 3 → ℝ) (hw : ∀ e : Fin 3 × Fin 3, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := k33Src u₀ u₁ u₂
    let dst := k33Dst v₀ v₁ v₂
    let X : Fin 3 → Fin 3 → ℝ := fun i j =>
      sdpEdgeExcess (statePauliGram ρ_ref (![u₀, u₁, u₂] i) (![v₀, v₁, v₂] j))
    let p := birkhoff3Weights (nwComplete X)
    let cand := k33Cand u₀ u₁ u₂ v₀ v₁ v₂
    let j₀ : Fin 6 := 0
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ i : Fin 3, X i 0 + X i 1 + X i 2 ≤ 1) ∧
      (∀ j : Fin 3, X 0 j + X 1 j + X 2 j ≤ 1) ∧
      (∑ e : Fin 3 × Fin 3, X e.1 e.2) ≤ 3 ∧
      (∀ k : Fin 6, IsValidMatching (cand k)) ∧
      (∀ k : Fin 6, 0 ≤ p k) ∧
      (∑ k : Fin 6, p k) = 1 ∧
      (∀ e : Fin 3 × Fin 3,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ k : Fin 6, p k * (if (src e, dst e) ∈ cand k then (1 : ℝ) else 0)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 3 × Fin 3, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
              E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 3 × Fin 3, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst X p cand j₀ gVec E E_best
  have hstar3 : ∀ (u a b c : V), u ≠ a → u ≠ b → u ≠ c → a ≠ b → a ≠ c → b ≠ c →
      sdpEdgeExcess (statePauliGram ρ_ref u a) +
        sdpEdgeExcess (statePauliGram ρ_ref u b) +
        sdpEdgeExcess (statePauliGram ρ_ref u c) ≤ 1 := by
    intro u a b c hua hub huc hab hac hbc
    have hmem : u ∉ ({a, b, c} : Finset V) := by simp [hua, hub, huc]
    have hst := statePauliGram_degree_constraint_le_one hρ htr u ({a, b, c} : Finset V) hmem
    have habc : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    rw [Finset.sum_insert habc, Finset.sum_pair hbc, ← add_assoc] at hst
    exact hst
  have hX0 : ∀ i j : Fin 3, 0 ≤ X i j := fun _ _ => le_max_right _ 0
  have hrow : ∀ i : Fin 3, X i 0 + X i 1 + X i 2 ≤ 1 := by
    intro i
    fin_cases i
    · exact hstar3 u₀ v₀ v₁ v₂ (huv 0 0) (huv 0 1) (huv 0 2) hv01 hv02 hv12
    · exact hstar3 u₁ v₀ v₁ v₂ (huv 1 0) (huv 1 1) (huv 1 2) hv01 hv02 hv12
    · exact hstar3 u₂ v₀ v₁ v₂ (huv 2 0) (huv 2 1) (huv 2 2) hv01 hv02 hv12
  have hcol : ∀ j : Fin 3, X 0 j + X 1 j + X 2 j ≤ 1 := by
    intro j
    have hsymm (i : Fin 3) :
        X i j = sdpEdgeExcess (statePauliGram ρ_ref (![v₀, v₁, v₂] j) (![u₀, u₁, u₂] i)) := by
      unfold X
      rw [statePauliGram_symm ρ_ref]
    rw [hsymm 0, hsymm 1, hsymm 2]
    fin_cases j
    · exact hstar3 v₀ u₀ u₁ u₂ (huv 0 0).symm (huv 1 0).symm (huv 2 0).symm hu01 hu02 hu12
    · exact hstar3 v₁ u₀ u₁ u₂ (huv 0 1).symm (huv 1 1).symm (huv 2 1).symm hu01 hu02 hu12
    · exact hstar3 v₂ u₀ u₁ u₂ (huv 0 2).symm (huv 1 2).symm (huv 2 2).symm hu01 hu02 hu12
  have hsum3 : (∑ e : Fin 3 × Fin 3, X e.1 e.2) ≤ 3 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    linarith [hrow 0, hrow 1, hrow 2]
  obtain ⟨_, hp0, hpsum, hmaj⟩ :=
    (subDoublyStochastic3_closedForm_birkhoff_majorization).2 X hX0 hrow hcol
  obtain ⟨hne, hvalid, horient, hmem⟩ :=
    k33Cand_isValidMatching_and_mem hu01 hu02 hu12 hv01 hv02 hv12 huv
  have hcover : ∀ e : Fin 3 × Fin 3,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ k : Fin 6, p k * (if (src e, dst e) ∈ cand k then (1 : ℝ) else 0) := by
    rintro ⟨i, j⟩
    have hm := hmaj i j
    refine le_trans hm (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_congr (hmem k (i, j)).symm rfl rfl]
  have hg91 := quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
    w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hpsum hcover
  have hg118 := batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
    w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hpsum hcover k₀
  exact ⟨hrow, hcol, hsum3, hvalid, hp0, hpsum, hcover,
    hg91.2.2.2.1, hg118.2.2.2.1, hg91.2.2.2.2⟩

/-! ## Part II: Higher-Cardinality Odd-Set Inequalities (`|S| = 7` and `(2m + 1)`-Vertex Generalized House Graphs, `G129`–`G130`) -/

/-- **`G129` (Unconditional 7-Vertex Clique Casimir Spectral Bound and `K_5 ∪ K_3` / `K_5 ∪ K_{1, d}`
Odd-Set Inequalities `≤ 3 = ⌊7 / 2⌋`)**:
For any physical `n`-qubit density matrix `ρ ⪰ 0` (`Tr(ρ) = 1`):
1. On any 7-vertex subset `S : Finset V` with `S.card = 7`:
   - `Re Tr(cliqueHamiltonian S * ρ) ≤ 63 / 8 < 8`,
   - `∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v) ≤ 63 / 2`,
   - `-7 ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v`;
2. On any 5 pairwise distinct vertices `{v₀, v₁, v₂, v₃, v₄}` (forming `K_5`, 10 edges) combined
   with any triangle `{u₀, u₁, u₂}` (13 edges total, e.g. `K_5 ∪ K_3` on 7 vertices) or any star
   centered at `u₃` with leaf set `L` (`u₃ ∉ L`, up to 16 edges on 7 vertices for `K_5 ∪ K_{1, 6}`),
   the total SDP edge excess sum is unconditionally at most `3 = ⌊7 / 2⌋`. -/
theorem sevenVertex_cliqueSpectral_and_k5Union_oddSet_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (S : Finset V) (hS : S.card = 7)
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (u₀ u₁ u₂ u₃ : V) (hu01 : u₀ ≠ u₁) (hu12 : u₁ ≠ u₂) (hu02 : u₀ ≠ u₂)
    (L : Finset V) (hu₃ : u₃ ∉ L) :
    let x_k5 : Fin 5 ⊕ Fin 5 → ℝ := fun e =>
      sdpEdgeExcess (statePauliGram ρ (k5Src v₀ v₁ v₂ v₃ v₄ e) (k5Dst v₀ v₁ v₂ v₃ v₄ e))
    ((Matrix.trace (cliqueHamiltonian S * ρ)).re ≤ 63 / 8 ∧
        (63 / 8 : ℝ) < 8 ∧
        (∑ u ∈ S, ∑ v ∈ S.erase u, sdpEdgeVal (statePauliGram ρ u v)) ≤ 63 / 2 ∧
        -(7 : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, statePauliGram ρ u v) ∧
      (∑ e : Fin 5 ⊕ Fin 5, x_k5 e) +
        (sdpEdgeExcess (statePauliGram ρ u₀ u₁) +
          sdpEdgeExcess (statePauliGram ρ u₁ u₂) +
          sdpEdgeExcess (statePauliGram ρ u₀ u₂)) ≤ 3 ∧
      (∑ e : Fin 5 ⊕ Fin 5, x_k5 e) +
        (∑ v ∈ L, sdpEdgeExcess (statePauliGram ρ u₃ v)) ≤ 3 := by
  intro x_k5
  have hcl := cliqueHamiltonian_density_energy_bounds_and_monogamy hpsd htr S
  rw [hS] at hcl
  norm_num at hcl
  have hk5 := (completeFive_unconditional_quantum_approximation
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    (fun _ => 0) (fun _ => le_rfl) hpsd htr).1
  have htri := (embeddedTriangle_statePauliGram_sdp_feasible
    hpsd htr u₀ u₁ u₂ hu01 hu12 hu02).2.2.2.2
  have hstar := statePauliGram_degree_constraint_le_one hpsd htr u₃ L hu₃
  refine ⟨⟨hcl.1.2, by norm_num, hcl.2.1, hcl.2.2⟩, ?_, ?_⟩
  · linarith
  · linarith

/-- **`G130` (Generalized `(2m + 1)`-Vertex House Graph Odd-Set Inequality `≤ m`)**:
For any `m ≥ 1`, any `(2 * m + 1)`-periodic sequence `x : ℕ → ℝ` representing the edge excesses
of a `(2m + 1)`-cycle `C_{2m + 1}`, and any chord excess `x_chord : ℝ` across the roof triangle
`(v_0, v_1, v_2)` (forming a `(2m + 1)`-vertex Generalized House Graph with `2m + 2` edges),
if `x` satisfies adjacent 2-leaf star bounds `x i + x (i + 1) ≤ 1`, the roof-chord endpoints
satisfy 3-leaf star bounds `x (2 * m) + x 0 + x_chord ≤ 1` and `x 1 + x 2 + x_chord ≤ 1`, and the
roof triangle satisfies the zero-excess disjunction `x 0 = 0 ∨ x 1 = 0 ∨ x_chord = 0`:
1. The complementary `2(m - 1)`-edge paths satisfy
   `(∑ i ∈ Finset.range (2 * (m - 1)), x (2 + i)) ≤ m - 1` and
   `(∑ i ∈ Finset.range (2 * (m - 1)), x (3 + i)) ≤ m - 1`;
2. If `x 0 = 0 ∨ x 1 = 0`, then **without any assumption on the `(2m + 1)`-cycle sum**, the
   `(2m + 2)`-edge Generalized House Graph satisfies
   `(∑ i ∈ Finset.range (2 * m + 1), x i) + x_chord ≤ m`;
3. If `x 0 = 0 ∨ x 1 = 0 ∨ (∑ i ∈ Finset.range (2 * m + 1), x i) ≤ m`, then
   `(∑ i ∈ Finset.range (2 * m + 1), x i) + x_chord ≤ m`. -/
theorem generalizedHouseGraph_oddSet_bound
    (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (x_chord : ℝ)
    (hper : ∀ i : ℕ, x (i + (2 * m + 1)) = x i)
    (hdeg : ∀ i : ℕ, x i + x (i + 1) ≤ 1)
    (hstar_left : x (2 * m) + x 0 + x_chord ≤ 1)
    (hstar_right : x 1 + x 2 + x_chord ≤ 1)
    (htri : x 0 = 0 ∨ x 1 = 0 ∨ x_chord = 0) :
    ((∑ i ∈ Finset.range (2 * (m - 1)), x (2 + i)) ≤ (m : ℝ) - 1 ∧
      (∑ i ∈ Finset.range (2 * (m - 1)), x (3 + i)) ≤ (m : ℝ) - 1) ∧
    ((x 0 = 0 ∨ x 1 = 0) →
      (∑ i ∈ Finset.range (2 * m + 1), x i) + x_chord ≤ (m : ℝ)) ∧
    ((x 0 = 0 ∨ x 1 = 0 ∨ (∑ i ∈ Finset.range (2 * m + 1), x i) ≤ (m : ℝ)) →
      (∑ i ∈ Finset.range (2 * m + 1), x i) + x_chord ≤ (m : ℝ)) := by
  have hcast : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hpath2 : (∑ i ∈ Finset.range (2 * (m - 1)), x (2 + i)) ≤ (m : ℝ) - 1 := by
    rw [← hcast]
    exact sum_range_two_mul_le_of_adj_le_one x hdeg 2 (m - 1)
  have hpath3 : (∑ i ∈ Finset.range (2 * (m - 1)), x (3 + i)) ≤ (m : ℝ) - 1 := by
    rw [← hcast]
    exact sum_range_two_mul_le_of_adj_le_one x hdeg 3 (m - 1)
  have hlen : 2 * m + 1 = 2 * (m - 1) + 1 + 1 + 1 := by omega
  have hshift2 := sum_range_shift_of_periodic x (2 * m + 1) hper 2
  have hshift3 := sum_range_shift_of_periodic x (2 * m + 1) hper 3
  have hsplit2 :
      (∑ i ∈ Finset.range (2 * m + 1), x i) =
        (∑ i ∈ Finset.range (2 * (m - 1)), x (2 + i)) + x (2 * m) + x 0 + x 1 := by
    rw [← hshift2, hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hi0 : 2 + 2 * (m - 1) = 2 * m := by omega
    have hi1 : 2 + (2 * (m - 1) + 1) = 0 + (2 * m + 1) := by omega
    have hi2 : 2 + (2 * (m - 1) + 1 + 1) = 1 + (2 * m + 1) := by omega
    rw [hi0, hi1, hi2, hper 0, hper 1]
  have hsplit3 :
      (∑ i ∈ Finset.range (2 * m + 1), x i) =
        (∑ i ∈ Finset.range (2 * (m - 1)), x (3 + i)) + x 0 + x 1 + x 2 := by
    rw [← hshift3, hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hi0 : 3 + 2 * (m - 1) = 0 + (2 * m + 1) := by omega
    have hi1 : 3 + (2 * (m - 1) + 1) = 1 + (2 * m + 1) := by omega
    have hi2 : 3 + (2 * (m - 1) + 1 + 1) = 2 + (2 * m + 1) := by omega
    rw [hi0, hi1, hi2, hper 0, hper 1, hper 2]
  have hroof : (x 0 = 0 ∨ x 1 = 0) →
      (∑ i ∈ Finset.range (2 * m + 1), x i) + x_chord ≤ (m : ℝ) := by
    rintro (hx0 | hx1)
    · rw [hsplit3]
      linarith [hpath3, hstar_right, hx0]
    · rw [hsplit2]
      linarith [hpath2, hstar_left, hx1]
  refine ⟨⟨hpath2, hpath3⟩, hroof, ?_⟩
  rintro (hx0 | hx1 | hcycle)
  · exact hroof (Or.inl hx0)
  · exact hroof (Or.inr hx1)
  · rcases htri with hx0 | hx1 | hxc
    · exact hroof (Or.inl hx0)
    · exact hroof (Or.inr hx1)
    · linarith [hcycle, hxc]

/-! ## Part III: Explicit Finite-Precision Bloch Rounding, Argmax Matching Selection Perturbation, and Concrete 5-Stage Tolerance Instantiation (`G131`–`G134`) -/

private theorem abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  have h1 : -( |a - b| ) ≤ a - b := neg_abs_le (a - b)
  have h2 : a - b ≤ |a - b| := le_abs_self (a - b)
  rcases max_cases a 0 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases max_cases b 0 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
    constructor <;> linarith

/-- **`G131` (Exact Lipschitz Continuity of Bloch Statement Functions and `foldrMaxIndex` Argmax
Perturbation Stability)**:
1. For all `t, t' : ℝ`:
   - `|cardBaselineEnergy t - cardBaselineEnergy t'| = (144 / 625) * |t - t'|`,
   - `|cardExcessGain t - cardExcessGain t'| = (56 / 625) * |t - t'|`,
   - `|cardPositiveGain t - cardPositiveGain t'| ≤ (56 / 625) * |t - t'|`;
2. For any finite candidate list `L : List J`, fallback index `j₀ : J`, exact score
   `score : J → ℝ`, perturbed score `score' : J → ℝ`, and `δ ≥ 0` with
   `∀ j : J, |score' j - score j| ≤ δ`:
   - `score (foldrMaxIndex score j₀ L) - score' (foldrMaxIndex score' j₀ L) ≤ δ`, and
   - `score (foldrMaxIndex score j₀ L) - score (foldrMaxIndex score' j₀ L) ≤ 2 * δ`. -/
theorem blochCardFunctions_lipschitz_and_foldrMaxIndex_perturbation {J : Type*} :
    (∀ t t' : ℝ,
      |cardBaselineEnergy t - cardBaselineEnergy t'| = (144 / 625 : ℝ) * |t - t'| ∧
        |cardExcessGain t - cardExcessGain t'| = (56 / 625 : ℝ) * |t - t'| ∧
        |cardPositiveGain t - cardPositiveGain t'| ≤ (56 / 625 : ℝ) * |t - t'|) ∧
    (∀ (score score' : J → ℝ) (j₀ : J) (L : List J) (δ : ℝ),
      (∀ j : J, |score' j - score j| ≤ δ) →
      score (foldrMaxIndex score j₀ L) - score' (foldrMaxIndex score' j₀ L) ≤ δ ∧
        score (foldrMaxIndex score j₀ L) - score (foldrMaxIndex score' j₀ L) ≤ 2 * δ) := by
  refine ⟨fun t t' => ?_, ?_⟩
  · have hbase : cardBaselineEnergy t - cardBaselineEnergy t' = -(144 / 625 : ℝ) * (t - t') := by
      unfold cardBaselineEnergy
      ring
    have hex : cardExcessGain t - cardExcessGain t' = -(56 / 625 : ℝ) * (t - t') := by
      unfold cardExcessGain
      ring
    have hbase_abs : |cardBaselineEnergy t - cardBaselineEnergy t'| = (144 / 625 : ℝ) * |t - t'| := by
      rw [hbase, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 144 / 625)]
    have hex_abs : |cardExcessGain t - cardExcessGain t'| = (56 / 625 : ℝ) * |t - t'| := by
      rw [hex, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 56 / 625)]
    have hpos_abs : |cardPositiveGain t - cardPositiveGain t'| ≤ (56 / 625 : ℝ) * |t - t'| := by
      unfold cardPositiveGain
      exact (abs_max_zero_sub_max_zero_le (cardExcessGain t) (cardExcessGain t')).trans
        (le_of_eq hex_abs)
    exact ⟨hbase_abs, hex_abs, hpos_abs⟩
  · intro score score' j₀ L δ hδ
    have h_ind : ∀ (M : List J),
        score (foldrMaxIndex score j₀ M) - score' (foldrMaxIndex score' j₀ M) ≤ δ := by
      intro M
      induction M with
      | nil =>
        dsimp [foldrMaxIndex]
        have h := (abs_le.mp (hδ j₀)).1
        linarith
      | cons j rest ih =>
        rw [score_foldrMaxIndex_cons score j₀ j rest,
          score_foldrMaxIndex_cons score' j₀ j rest]
        have hj := (abs_le.mp (hδ j)).1
        rcases max_cases (score (foldrMaxIndex score j₀ rest)) (score j) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases max_cases (score' (foldrMaxIndex score' j₀ rest)) (score' j) with
            ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          linarith
    have h1 := h_ind L
    have h2 := (abs_le.mp (hδ (foldrMaxIndex score' j₀ L))).2
    exact ⟨h1, by linarith⟩

/-- UPM positive-gain matching weight for an arbitrary Bloch vector assignment
`vBloch : V → Fin 3 → ℝ` and candidate matching `M : List (V × V)`. -/
def blochUPMMatchingWeight {V E_graph : Type*} [DecidableEq V] [Fintype E_graph]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (vBloch : V → Fin 3 → ℝ) (M : List (V × V)) : ℝ :=
  ∑ e : E_graph, w e * ((if (src e, dst e) ∈ M then 1 else 0) *
    cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))))

/-- Argmax matching selector for `blochUPMMatchingWeight` over a finite candidate family
`cand : J → List (V × V)` with fallback index `j₀ : J`. -/
def selectMaxBlochMatchingIndex {V E_graph J : Type*}
    [DecidableEq V] [Fintype E_graph] [Fintype J]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (vBloch : V → Fin 3 → ℝ) : J :=
  foldrMaxIndex (fun j => blochUPMMatchingWeight w src dst vBloch (cand j)) j₀
    (Finset.univ : Finset J).toList

/-- **`G132` (Global Hybrid Density Energy Stability Under Perturbed Bloch Vectors and
Approximate Matching Selection)**:
Let `vBloch, vBloch' : V → Fin 3 → ℝ` be unit Bloch vector assignments such that every edge inner
product differs by at most `η_bloch ≥ 0`:
`|blochInner (vBloch' (src e)) (vBloch' (dst e)) - blochInner (vBloch (src e)) (vBloch (dst e))| ≤ η_bloch`.
Let `j_exact := selectMaxBlochMatchingIndex w src dst cand j₀ vBloch`,
`j_sing := selectMaxSingletIndex w src dst cand j₀`, and let `j_approx : J` be any candidate
index that is `η_match * W`-optimal for `blochUPMMatchingWeight w src dst vBloch'`
(in particular, `j_approx = selectMaxBlochMatchingIndex w src dst cand j₀ vBloch'` with `η_match = 0`).
Then:
1. For every candidate `j : J`,
   `|blochUPMMatchingWeight w src dst vBloch' (cand j) - blochUPMMatchingWeight w src dst vBloch (cand j)| ≤ (56 / 625) * η_bloch * W`;
2. Both `ρ_exact := globalHybridDensity vBloch (cand j_exact) (cand j_sing)` and
   `ρ_pert := globalHybridDensity vBloch' (cand j_approx) (cand j_sing)` are physical `n`-qubit
   density matrices (`PosSemidef`, `trace = 1`);
3. The global `n`-qubit Hamiltonian energy of `ρ_pert` satisfies
   `Re Tr(H_G * ρ_exact) - Re Tr(H_G * ρ_pert) ≤ ((176 / 625) * η_bloch + (22 / 25) * η_match) * W`. -/
theorem globalHybridDensity_blochAndMatching_perturbation_bound
    {V E_graph J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (vBloch vBloch' : V → Fin 3 → ℝ)
    (hv : ∀ v : V, ∑ k : Fin 3, (vBloch v k) ^ 2 = 1)
    (hv' : ∀ v : V, ∑ k : Fin 3, (vBloch' v k) ^ 2 = 1)
    (η_bloch η_match : ℝ)
    (hη_bloch : ∀ e : E_graph,
      |blochInner (vBloch' (src e)) (vBloch' (dst e)) -
        blochInner (vBloch (src e)) (vBloch (dst e))| ≤ η_bloch)
    (j_approx : J)
    (hj_approx : ∀ j : J,
      blochUPMMatchingWeight w src dst vBloch' (cand j) - η_match * (∑ e : E_graph, w e) ≤
        blochUPMMatchingWeight w src dst vBloch' (cand j_approx)) :
    let W := ∑ e : E_graph, w e
    let j_exact := selectMaxBlochMatchingIndex w src dst cand j₀ vBloch
    let j_sing := selectMaxSingletIndex w src dst cand j₀
    let ρ_exact := globalHybridDensity vBloch (cand j_exact) (cand j_sing)
    let ρ_pert := globalHybridDensity vBloch' (cand j_approx) (cand j_sing)
    (∀ j : J,
      |blochUPMMatchingWeight w src dst vBloch' (cand j) -
        blochUPMMatchingWeight w src dst vBloch (cand j)| ≤ (56 / 625 : ℝ) * η_bloch * W) ∧
      (ρ_exact.PosSemidef ∧ Matrix.trace ρ_exact = 1) ∧
      (ρ_pert.PosSemidef ∧ Matrix.trace ρ_pert = 1) ∧
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ_exact)).re -
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_pert)).re ≤
        ((176 / 625 : ℝ) * η_bloch + (22 / 25 : ℝ) * η_match) * W := by
  intro W j_exact j_sing ρ_exact ρ_pert
  have hlip := (blochCardFunctions_lipschitz_and_foldrMaxIndex_perturbation (J := J)).1
  have hupm_diff : ∀ j : J,
      |blochUPMMatchingWeight w src dst vBloch' (cand j) -
        blochUPMMatchingWeight w src dst vBloch (cand j)| ≤ (56 / 625 : ℝ) * η_bloch * W := by
    intro j
    unfold blochUPMMatchingWeight W
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun e _ => ?_
    have hgain := (hlip (blochInner (vBloch' (src e)) (vBloch' (dst e)))
      (blochInner (vBloch (src e)) (vBloch (dst e)))).2.2
    have hbe := hη_bloch e
    have hwe := hw e
    have hbe0 : 0 ≤ η_bloch := le_trans (abs_nonneg _) hbe
    by_cases hmem : (src e, dst e) ∈ cand j
    · simp only [if_pos hmem, one_mul]
      have hsub :
          w e * cardPositiveGain (blochInner (vBloch' (src e)) (vBloch' (dst e))) -
            w e * cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))) =
          w e * (cardPositiveGain (blochInner (vBloch' (src e)) (vBloch' (dst e))) -
            cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) := by ring
      rw [hsub, abs_mul, abs_of_nonneg hwe]
      nlinarith
    · simp only [if_neg hmem, zero_mul, mul_zero, sub_self, abs_zero]
      positivity
  have hbase_diff :
      (∑ e : E_graph, w e * cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e)))) -
        (∑ e : E_graph, w e * cardBaselineEnergy (blochInner (vBloch' (src e)) (vBloch' (dst e)))) ≤
      (144 / 625 : ℝ) * η_bloch * W := by
    unfold W
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hsub :
        w e * cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e))) -
          w e * cardBaselineEnergy (blochInner (vBloch' (src e)) (vBloch' (dst e))) =
        w e * (cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e))) -
          cardBaselineEnergy (blochInner (vBloch' (src e)) (vBloch' (dst e)))) := by ring
    rw [hsub]
    have h1 := le_abs_self
      (cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e))) -
        cardBaselineEnergy (blochInner (vBloch' (src e)) (vBloch' (dst e))))
    have h2 := (hlip (blochInner (vBloch (src e)) (vBloch (dst e)))
      (blochInner (vBloch' (src e)) (vBloch' (dst e)))).1
    rw [abs_sub_comm (blochInner (vBloch (src e)) (vBloch (dst e)))] at h2
    have hbe := hη_bloch e
    have hwe := hw e
    nlinarith
  have hpsd_exact := globalHybridDensity_posSemidef_and_trace_one
    vBloch hv (cand j_exact) (cand j_sing) (hvalid j_exact) (hvalid j_sing)
  have hpsd_pert := globalHybridDensity_posSemidef_and_trace_one
    vBloch' hv' (cand j_approx) (cand j_sing) (hvalid j_approx) (hvalid j_sing)
  have htr_exact :
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ_exact)).re =
        (22 / 25 : ℝ) *
          ((∑ e : E_graph, w e *
              cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e)))) +
            blochUPMMatchingWeight w src dst vBloch (cand j_exact)) +
        (3 / 25 : ℝ) *
          (∑ e : E_graph, w e *
            (1 / 4 + if (src e, dst e) ∈ cand j_sing then 3 / 4 else 0)) := by
    unfold ρ_exact globalHybridDensity
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [globalGraphHamiltonian_upm_energy_decomposition w src dst hne
        vBloch hv (cand j_exact) (hvalid j_exact) (horient j_exact),
      globalGraphHamiltonian_singlet_energy_decomposition w src dst hne
        (cand j_sing) (hvalid j_sing) (horient j_sing)]
    rfl
  have htr_pert :
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ_pert)).re =
        (22 / 25 : ℝ) *
          ((∑ e : E_graph, w e *
              cardBaselineEnergy (blochInner (vBloch' (src e)) (vBloch' (dst e)))) +
            blochUPMMatchingWeight w src dst vBloch' (cand j_approx)) +
        (3 / 25 : ℝ) *
          (∑ e : E_graph, w e *
            (1 / 4 + if (src e, dst e) ∈ cand j_sing then 3 / 4 else 0)) := by
    unfold ρ_pert globalHybridDensity
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [globalGraphHamiltonian_upm_energy_decomposition w src dst hne
        vBloch' hv' (cand j_approx) (hvalid j_approx) (horient j_approx),
      globalGraphHamiltonian_singlet_energy_decomposition w src dst hne
        (cand j_sing) (hvalid j_sing) (horient j_sing)]
    rfl
  have hj_diff1 := (abs_le.mp (hupm_diff j_exact)).1
  have hj_diff2 := hj_approx j_exact
  refine ⟨hupm_diff, hpsd_exact, hpsd_pert, ?_⟩
  rw [htr_exact, htr_pert]
  linarith

/-- **`G133` (End-to-End 5-Stage Concrete Tolerance Instantiation and Samplewise Rounding + Gate
Compilation Bridge)**:
Connects concrete numerical solver, Gram/Gaussian rounding, matching selection, and two-qubit gate
compilation tolerances directly to the canonical per-stage budget `canonicalStageEps = 1 / 2000000`:
1. Whenever `1 ≤ n`, `0 ≤ η_sdp ≤ 1 / (24000000 * n)`, `0 ≤ η_gram ≤ 1 / 1000000`,
   `0 ≤ η_gauss ≤ 1 / 1000000`, `0 ≤ η_match ≤ 1 / 2000000`, and `0 ≤ ε_gate ≤ 1 / 2000000`,
   each stage error is bounded by `canonicalStageEps = 1 / 2000000`, and the total 5-stage error
   satisfies
   `12 * n * η_sdp + (176 / 625) * (η_gram + η_gauss) + (22 / 25) * η_match + ε_gate ≤ 5 * canonicalStageEps = 1 / 400000`;
2. For any sample `Z : Fin 3 → EuclideanSpace ℝ (GramIndex V)`, any perturbed unit Bloch assignment
   `vBlochApprox Z` within `η_gram + η_gauss` of `gramRoundedBloch gVec Z` on every edge, any
   `η_match * W`-optimal matching `jApprox Z`, and any compiled `n`-qubit state `ρCompiled Z`
   within two-qubit reduced-state singlet energy `ε_gate` of
   `globalHybridDensity (vBlochApprox Z) (cand (jApprox Z)) (cand j_sing)`:
   `sampleQuantumHybridEnergy w src dst cand j₀ gVec Z - (4 * canonicalStageEps) * W ≤ Re Tr(H_G * ρCompiled Z)`;
3. Combined with the SDP repair stage `12 * n * η_sdp ≤ canonicalStageEps`, any compiled expected
   energy `E_compiled` achieves `finiteRatio * E(ρ_ref) ≤ E_compiled` (`61431 / 100000`) and strict
   improvement `targetRatio * E(ρ_ref) < E_compiled` (`6143 / 10000`). -/
theorem fiveStageConcreteTolerances_endToEnd_bridge
    {V E_graph J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (p : J → ℝ) (hp0 : ∀ j : J, 0 ≤ p j) (hp1 : ∑ j : J, p j = 1)
    (hcov : ∀ e : E_graph,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0))
    (n η_sdp η_gram η_gauss η_match ε_gate : ℝ)
    (hn : 1 ≤ n)
    (hη_sdp0 : 0 ≤ η_sdp) (hη_sdp : η_sdp ≤ 1 / (24000000 * n))
    (hη_gram0 : 0 ≤ η_gram) (hη_gram : η_gram ≤ 1 / 1000000)
    (hη_gauss0 : 0 ≤ η_gauss) (hη_gauss : η_gauss ≤ 1 / 1000000)
    (hη_match0 : 0 ≤ η_match) (hη_match : η_match ≤ 1 / 2000000)
    (hε_gate0 : 0 ≤ ε_gate) (hε_gate : ε_gate ≤ 1 / 2000000) :
    let W := ∑ e : E_graph, w e
    let gVec := statePauliGramVec hρ
    let j_sing := selectMaxSingletIndex w src dst cand j₀
    (12 * n * η_sdp ≤ canonicalStageEps ∧
      (176 / 625 : ℝ) * η_gram ≤ canonicalStageEps ∧
      (176 / 625 : ℝ) * η_gauss ≤ canonicalStageEps ∧
      (22 / 25 : ℝ) * η_match ≤ canonicalStageEps ∧
      ε_gate ≤ canonicalStageEps ∧
      0 ≤ 12 * n * η_sdp + (176 / 625 : ℝ) * (η_gram + η_gauss) +
        (22 / 25 : ℝ) * η_match + ε_gate ∧
      12 * n * η_sdp + (176 / 625 : ℝ) * (η_gram + η_gauss) +
        (22 / 25 : ℝ) * η_match + ε_gate ≤ 5 * canonicalStageEps ∧
      5 * canonicalStageEps = 1 / 400000) ∧
    (∀ (Z : Fin 3 → EuclideanSpace ℝ (GramIndex V))
       (vBlochApprox : V → Fin 3 → ℝ) (jApprox : J)
       (ρCompiled : Matrix (V → Fin 2) (V → Fin 2) ℂ),
      (∀ v : V, ∑ k : Fin 3, (vBlochApprox v k) ^ 2 = 1) →
      (∀ e : E_graph,
        |blochInner (vBlochApprox (src e)) (vBlochApprox (dst e)) -
          blochInner (gramRoundedBloch gVec Z (src e)) (gramRoundedBloch gVec Z (dst e))| ≤
          η_gram + η_gauss) →
      (∀ j : J,
        blochUPMMatchingWeight w src dst vBlochApprox (cand j) - η_match * W ≤
          blochUPMMatchingWeight w src dst vBlochApprox (cand jApprox)) →
      (∀ e : E_graph,
        (Matrix.trace (qmcEdgeTerm *
            twoQubitReducedState (src e) (dst e)
              (globalHybridDensity vBlochApprox (cand jApprox) (cand j_sing)))).re -
          (Matrix.trace (qmcEdgeTerm *
            twoQubitReducedState (src e) (dst e) ρCompiled)).re ≤ ε_gate) →
      sampleQuantumHybridEnergy w src dst cand j₀ gVec Z -
          (4 * canonicalStageEps) * W ≤
        (Matrix.trace (globalGraphHamiltonian w src dst * ρCompiled)).re) ∧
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
  intro W gVec j_sing
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun e _ => hw e
  have hsdp_stage : 12 * n * η_sdp ≤ canonicalStageEps := by
    have hmul : (24000000 * n) * η_sdp ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hη_sdp (by positivity : 0 ≤ 24000000 * n)
      have hne_n : 24000000 * n ≠ 0 := by positivity
      rwa [mul_one_div_cancel hne_n] at h1
    unfold canonicalStageEps
    linarith
  have hgram_stage : (176 / 625 : ℝ) * η_gram ≤ canonicalStageEps := by
    unfold canonicalStageEps; linarith
  have hgauss_stage : (176 / 625 : ℝ) * η_gauss ≤ canonicalStageEps := by
    unfold canonicalStageEps; linarith
  have hmatch_stage : (22 / 25 : ℝ) * η_match ≤ canonicalStageEps := by
    unfold canonicalStageEps; linarith
  have hgate_stage : ε_gate ≤ canonicalStageEps := by
    unfold canonicalStageEps; linarith
  have hsum_nonneg :
      0 ≤ 12 * n * η_sdp + (176 / 625 : ℝ) * (η_gram + η_gauss) +
        (22 / 25 : ℝ) * η_match + ε_gate := by
    have hsdp0 : 0 ≤ 12 * n * η_sdp := by positivity
    linarith [hη_gram0, hη_gauss0, hη_match0, hε_gate0]
  have hsum_stage :
      12 * n * η_sdp + (176 / 625 : ℝ) * (η_gram + η_gauss) +
        (22 / 25 : ℝ) * η_match + ε_gate ≤ 5 * canonicalStageEps := by
    linarith
  have h5_eq : 5 * canonicalStageEps = 1 / 400000 := by
    unfold canonicalStageEps; norm_num
  refine ⟨⟨hsdp_stage, hgram_stage, hgauss_stage, hmatch_stage, hgate_stage,
    hsum_nonneg, hsum_stage, h5_eq⟩,
    ?_, ?_⟩
  · intro Z vBlochApprox jApprox ρCompiled hvApprox hbloch hjApprox hgate
    have hg132 := (globalHybridDensity_blochAndMatching_perturbation_bound
      w hw src dst hne cand j₀ hvalid horient
      (gramRoundedBloch gVec Z) vBlochApprox
      (gramRoundedBloch_unit gVec Z) hvApprox
      (η_gram + η_gauss) η_match hbloch jApprox hjApprox).2.2.2
    have hg85 := (globalGraphHamiltonian_compiled_perturbation_bound
      w hw src dst hne
      (globalHybridDensity vBlochApprox (cand jApprox) (cand j_sing)) ρCompiled).2
      ε_gate hgate
    have hcoeff :
        (176 / 625 : ℝ) * (η_gram + η_gauss) + (22 / 25 : ℝ) * η_match + ε_gate ≤
          4 * canonicalStageEps := by
      linarith
    have hmul_W :
        ((176 / 625 : ℝ) * (η_gram + η_gauss) + (22 / 25 : ℝ) * η_match + ε_gate) * W ≤
          (4 * canonicalStageEps) * W :=
      mul_le_mul_of_nonneg_right hcoeff hW0
    change (Matrix.trace (globalGraphHamiltonian w src dst *
        globalHybridDensity (gramRoundedBloch gVec Z)
          (cand (selectMaxBlochMatchingIndex w src dst cand j₀ (gramRoundedBloch gVec Z)))
          (cand j_sing))).re -
      (4 * canonicalStageEps) * W ≤
      (Matrix.trace (globalGraphHamiltonian w src dst * ρCompiled)).re
    linarith
  · intro hbase E_compiled hcomp
    have hg91 := (quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hp1 hcov).2.2.2.2
    exact hg91 hbase E_compiled
      canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps
      (by unfold canonicalStageEps; norm_num)
      (by unfold canonicalStageEps; norm_num)
      (by
        have h5 : canonicalStageEps + canonicalStageEps + canonicalStageEps +
            canonicalStageEps + canonicalStageEps = 5 * canonicalStageEps := by ring
        rwa [h5])

/-- **`G134` (Master End-to-End `K_{3, 3}` Bipartite Birkhoff–von Neumann and 5-Stage Concrete
Tolerance Pipeline Summary)**:
Unites the closed-form `3 × 3` Birkhoff–von Neumann / North-West Corner majorization on `K_{3, 3}`
(`G127`–`G128`), the 7-vertex clique Casimir spectral cap `≤ 63 / 8` (`G129`), and the concrete
5-stage numerical tolerance bridge (`G133`) for any 6 pairwise distinct vertices
`{u₀, u₁, u₂}` and `{v₀, v₁, v₂}` in `V`, any non-negative weights `w : Fin 3 × Fin 3 → ℝ`, and
any physical `n`-qubit reference density matrix `ρ_ref`. -/
theorem completeBipartiteK33_and_fiveStagePerturbation_master_summary
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (huv : ∀ (i j : Fin 3), (![u₀, u₁, u₂] i) ≠ (![v₀, v₁, v₂] j))
    (w : Fin 3 × Fin 3 → ℝ) (hw : ∀ e : Fin 3 × Fin 3, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K)
    (S : Finset V) (hS : S.card = 7) :
    let src := k33Src u₀ u₁ u₂
    let dst := k33Dst v₀ v₁ v₂
    let X : Fin 3 → Fin 3 → ℝ := fun i j =>
      sdpEdgeExcess (statePauliGram ρ_ref (![u₀, u₁, u₂] i) (![v₀, v₁, v₂] j))
    let p := birkhoff3Weights (nwComplete X)
    let cand := k33Cand u₀ u₁ u₂ v₀ v₁ v₂
    let j₀ : Fin 6 := 0
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let W := ∑ e : Fin 3 × Fin 3, w e
    (Matrix.trace (cliqueHamiltonian S * ρ_ref)).re ≤ 63 / 8 ∧
      (∑ e : Fin 3 × Fin 3, X e.1 e.2) ≤ 3 ∧
      (∀ k : Fin 6, 0 ≤ p k) ∧
      (∑ k : Fin 6, p k) = 1 ∧
      (∀ e : Fin 3 × Fin 3,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ k : Fin 6, p k * (if (src e, dst e) ∈ cand k then (1 : ℝ) else 0)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * W ≤ (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ E_compiled : ℝ,
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
              E Z ∂(threeRowLaw (GramIndex V))) -
            (5 * canonicalStageEps) * W ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst X p cand j₀ gVec E E_best W
  have hcl := (cliqueHamiltonian_density_energy_bounds_and_monogamy hρ htr S).1.2
  rw [hS] at hcl
  norm_num at hcl
  have hg128 := completeBipartiteK33_unconditional_quantum_approximation
    hu01 hu02 hu12 hv01 hv02 hv12 huv w hw hρ htr k₀
  refine ⟨hcl, hg128.2.2.1, hg128.2.2.2.2.1, hg128.2.2.2.2.2.1, hg128.2.2.2.2.2.2.1,
    hg128.2.2.2.2.2.2.2.1, hg128.2.2.2.2.2.2.2.2.1, ?_⟩
  intro hbase E_compiled hcomp
  exact hg128.2.2.2.2.2.2.2.2.2 hbase E_compiled
    canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps
    (by unfold canonicalStageEps; norm_num)
    (by unfold canonicalStageEps; norm_num)
    (by
      have h5 : canonicalStageEps + canonicalStageEps + canonicalStageEps +
          canonicalStageEps + canonicalStageEps = 5 * canonicalStageEps := by ring
      rwa [h5])

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.BipartiteBirkhoffAndRoundingPerturbation

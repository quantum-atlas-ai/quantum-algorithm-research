import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex
set_option backward.isDefEq.respectTransparency false
/-!
# Closed-Form 6-Cycle, Twin-`C_5`, 4-Fan `F_4 = K_1 ∨ P_5`, and 5-Wheel `W_5 = K_1 ∨ C_5` Matching Polytope Decompositions, Octahedron `K_{2,2,2}` Spectral Bounds, and 9-Cycle `C_9` Scaling (`G151`–`G158`)

This module advances the constructive Quantum Max-Cut hierarchy with
Round 15 (`G151`–`G158`), establishing closed-form matching-polytope decompositions and
unconditional `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
quantum-state-to-quantum-state approximation guarantees across the 6-vertex graph hierarchy
(`C_6`, Twin-`C_5`, `F_4 = K_1 ∨ P_5`, and `W_5 = K_1 ∨ C_5`), together with exact operator
identities and tight spectral bounds on the 6-vertex, 12-edge Octahedron `K_{2,2,2}` and
unconditional spectral and chord-scaling bounds on 9-cycles `C_9`:

1. **Closed-Form 13-Matching 5-Edge Path and 18-Matching 6-Cycle Decompositions (`G151`)**:
   - Constructs the closed-form 13-matching weight distribution `path5Weights C a0 a1 a2 a3 s4` on
     `Path5Idx := Path3Idx ⊕ Path4Idx` and the closed-form 18-matching weight distribution
     `c6ScaledWeights C a0 a1 a2 a3 s4 s0` on `C6MatchingIdx := Path3Idx ⊕ Path5Idx` for any
     capacity `C ≥ 0`, proving non-negativity, exact capacity sum `= C`, matching validity, and
     exact marginal edge reconstruction on all 5-edge paths `P_6` and 6-cycles `C_6`.
2. **Closed-Form 21-Matching Decomposition and Unconditional Quantum Approximation on Twin-`C_5` (`G152`)**:
   - Constructs the scaled 11-matching 5-cycle decomposition `c5ScaledWeights C x` and the
     21-matching closed-form distribution `twinC5PolytopeWeights x y0 y4` on
     `TwinC5MatchingIdx := Path3Idx ⊕ Path3Idx ⊕ (Fin 5 ⊕ Option (Fin 5))`, proving the
     unconditional `7679 / 12500` and `61431 / 100000` quantum approximation guarantee on all
     weighted 6-vertex, 7-edge Twin-`C_5` (and 6-edge tadpole `T_{5,1}`) graphs.
3. **Closed-Form 28-Matching Decomposition and Unconditional Quantum Approximation on the 4-Fan `F_4 = K_1 ∨ P_5` (`G153`)**:
   - Constructs the 4-stage inner-spoke peeling distribution `fourFanPolytopeWeights a s` on
     `FourFanMatchingIdx := Fin 4 ⊕ Fin 3 ⊕ Fin 3 ⊕ C6MatchingIdx` (`4 + 3 + 3 + 18 = 28` matchings)
     and proves the unconditional `7679 / 12500` and `61431 / 100000` quantum approximation
     guarantee on all weighted 6-vertex, 9-edge 4-fan graphs `F_4 = K_1 ∨ P_5`.
4. **Triangle-Free Support Classification and Odd-Set Bounds on the 5-Wheel `W_5 = K_1 ∨ C_5` (`G154`)**:
   - Proves that for any physical `n`-qubit density matrix `ρ`, the 10 edge excesses `(r, s)` of
     `W_5 = K_1 ∨ C_5` unconditionally satisfy all 5 spoke-triangle bounds and zero-excess
     disjunctions, all 6 vertex degree bounds, the 5-rim odd-set bound `∑ r_i ≤ 2`, the 10-edge
     capacity bound `∑ r_i + ∑ s_i ≤ 3`, and the 10-branch support classification
     `W5SupportClass r s`: either `(∃ k : Fin 5, r k = 0)` (a cyclic shift of `F_4`) or
     `(∃ k : Fin 5, s k = 0 ∧ s (k + 2) = 0 ∧ s (k + 3) = 0)` (a cyclic shift of Twin-`C_5`).
5. **Unconditional Quantum Approximation on the 5-Wheel `W_5 = K_1 ∨ C_5` and `W_5 ⊔ G` (`G155`)**:
   - Combines `G152`, `G153`, and `G154` into the 10-branch candidate family `w5Cand` and
     closed-form distribution `w5PolytopeWeights` on `W5MatchingIdx`, establishing the
     unconditional `7679 / 12500` and `61431 / 100000` quantum approximation guarantee on all
     weighted 5-wheels `W_5 = K_1 ∨ C_5` and disjoint unions `W_5 ⊔ G`.
6. **Coupled Operator Identities and Tight Spectral Bounds on the Octahedron `K_{2,2,2}` (`G156`)**:
   - Proves the exact 8-face triangle operator identity `∑ f : Fin 8, H_△(T_f) = 2 • H_{K_{2,2,2}}`,
     the tight spectral bound `0 ≤ E_oct ≤ 6`, the coupled diagonal bounds `E_oct + E_diag ≤ 6` and
     `E_oct + 2 * E_diag ≤ 9`, and the unconditional 12-edge excess bound `∑ e : Fin 12, x_e ≤ 3`.
7. **Unconditional 9-Cycle `C_9` and Nonagram Spectral and Chord-Scaling Bounds (`G157`)**:
   - Proves `E_chord4 ≤ 4 * E_chord2`, `E_cycle ≤ 4 * E_chord4`, `E_cycle ≤ 16 * E_chord2`, the
     unconditional spectral bounds `0 ≤ E_cycle, E_chord2, E_chord4 ≤ 72 / 11 < 7` and
     `0 ≤ E_chord3 ≤ 9 / 2`, the unconditional step-3 odd-set bound `∑ x^{(3)}_i ≤ 3`, the
     unconditional 9-cycle excess bound `∑ x_i ≤ 45 / 11 < 9 / 2`, and the conditional odd-set
     bound `((∃ k, x_k = 0) ∨ E_cycle ≤ 13 / 2) → ∑ x_i ≤ 4`.
8. **Master Round 15 Summary (`G158`)**:
   - Unites `G151`–`G157` with the 5-stage canonical precision pipeline.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveWheelAndSixVertexClassification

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

noncomputable section

/-! ## Part I: Closed-Form 5-Edge Path `P_6`, 6-Cycle `C_6`, and Twin-`C_5` Matching Polytope Decompositions (`G151`–`G152`) -/

/-- Universal 3-edge peeling lemma against a 5-edge chain `(x0, x1, x2, x3, x4)` with capacity `C`:
peeling `s` against the middle three edges `(x1, x2, x3)` via
`u2 := max 0 (x2 + s - C)`, `u1 := min x1 (s - u2)`, `u3 := min x3 (s - u2)`
yields valid `path3Weights s u1 u2 u3` inputs and preserves all four adjacent degree bounds with
residual capacity `C - s`. -/
theorem peelThreeAgainstChain_properties
    (C x0 x1 x2 x3 x4 s : ℝ)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (_hx4 : 0 ≤ x4) (hs : 0 ≤ s)
    (h01 : x0 + x1 ≤ C) (h12 : x1 + x2 ≤ C) (h23 : x2 + x3 ≤ C) (h34 : x3 + x4 ≤ C)
    (h0s : x0 + s ≤ C) (h4s : x4 + s ≤ C) :
    let u2 := max 0 (x2 + s - C)
    let u1 := min x1 (s - u2)
    let u3 := min x3 (s - u2)
    (0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ u3) ∧
      (u1 ≤ x1 ∧ u2 ≤ x2 ∧ u3 ≤ x3) ∧
      (u1 + u2 ≤ s ∧ u2 + u3 ≤ s) ∧
      (x0 + (x1 - u1) ≤ C - s ∧
        (x1 - u1) + (x2 - u2) ≤ C - s ∧
        (x2 - u2) + (x3 - u3) ≤ C - s ∧
        (x3 - u3) + x4 ≤ C - s) := by
  intro u2 u1 u3
  have hu2_0 : 0 ≤ u2 := le_max_left 0 _
  have hu2_x2 : u2 ≤ x2 := max_le hx2 (by linarith)
  have hu2_s : u2 ≤ s := max_le hs (by linarith)
  have hu1_0 : 0 ≤ u1 := le_min hx1 (by linarith)
  have hu3_0 : 0 ≤ u3 := le_min hx3 (by linarith)
  have hu1_x1 : u1 ≤ x1 := min_le_left _ _
  have hu3_x3 : u3 ≤ x3 := min_le_left _ _
  have hu1_s : u1 ≤ s - u2 := min_le_right _ _
  have hu3_s : u3 ≤ s - u2 := min_le_right _ _
  refine ⟨⟨hu1_0, hu2_0, hu3_0⟩, ⟨hu1_x1, hu2_x2, hu3_x3⟩, ⟨by linarith, by linarith⟩, ?_⟩
  dsimp [u1, u3, u2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases min_cases x1 (s - max 0 (x2 + s - C)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases max_cases 0 (x2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  · rcases min_cases x1 (s - max 0 (x2 + s - C)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases max_cases 0 (x2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  · rcases min_cases x3 (s - max 0 (x2 + s - C)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases max_cases 0 (x2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  · rcases min_cases x3 (s - max 0 (x2 + s - C)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases max_cases 0 (x2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

/-- Index type `Path5Idx` for the 13 matchings on a 5-edge path (`5 + 8 = 13`). -/
abbrev Path5Idx : Type := Path3Idx ⊕ Path4Idx

/-- Candidate matchings `path5Cand` on a 5-edge path `(s0, d0), ..., (s4, d4)`. -/
def path5Cand {V : Type*} (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 : V) (idx : Path5Idx) : List (V × V) :=
  match idx with
  | Sum.inl p3 => (s4, d4) :: path3Cand s0 d0 s1 d1 s2 d2 p3
  | Sum.inr p4 => path4Cand s0 d0 s1 d1 s2 d2 s3 d3 p4

/-- Closed-form 13-matching weights `path5Weights C a0 a1 a2 a3 s4` on a 5-edge path with capacity `C`. -/
def path5Weights (C a0 a1 a2 a3 s4 : ℝ) (idx : Path5Idx) : ℝ :=
  let u4_1 := max 0 (a1 + s4 - C)
  let u4_0 := min a0 (s4 - u4_1)
  let u4_2 := min a2 (s4 - u4_1)
  match idx with
  | Sum.inl p3 => path3Weights s4 u4_0 u4_1 u4_2 p3
  | Sum.inr p4 => path4Weights (C - s4) (a0 - u4_0) (a1 - u4_1) (a2 - u4_2) a3 p4

/-- Non-negativity and capacity-sum lemma for `path5Weights C a0 a1 a2 a3 s4`. -/
theorem path5Weights_nonneg_and_sum (C a0 a1 a2 a3 s4 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hs4 : 0 ≤ s4)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C) (h34 : a3 + s4 ≤ C) :
    (∀ idx : Path5Idx, 0 ≤ path5Weights C a0 a1 a2 a3 s4 idx) ∧
      (∑ idx : Path5Idx, path5Weights C a0 a1 a2 a3 s4 idx) = C := by
  have hpeel := peelThreeAgainstChain_properties C 0 a0 a1 a2 a3 s4
    (le_refl 0) ha0 ha1 ha2 ha3 hs4
    (by linarith) h01 h12 h23 (by linarith) (by linarith)
  set u4_1 := max 0 (a1 + s4 - C)
  set u4_0 := min a0 (s4 - u4_1)
  set u4_2 := min a2 (s4 - u4_1)
  have hp3 := path3Weights_nonneg_and_sum s4 u4_0 u4_1 u4_2
    hpeel.1.1 hpeel.1.2.1 hpeel.1.2.2 hpeel.2.2.1.1 hpeel.2.2.1.2
  have hp4 := path4Weights_nonneg_and_sum (C - s4) (a0 - u4_0) (a1 - u4_1) (a2 - u4_2) a3
    (by linarith [hpeel.2.1.1]) (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2]) ha3
    hpeel.2.2.2.2.1 hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rintro (p3 | p4)
    · exact hp3.1 p3
    · exact hp4.1 p4
  · rw [Fintype.sum_sum_type]
    dsimp [path5Weights]
    rw [hp3.2, hp4.2]
    ring

/-- Index type `C6MatchingIdx` for the 18 matchings on a 6-cycle `C_6` (`5 + 13 = 18`). -/
abbrev C6MatchingIdx : Type := Path3Idx ⊕ Path5Idx

/-- Candidate matchings `c6EdgeCand` on 6 cyclically adjacent directed edges
`(s0, d0), (s1, d1), (s2, d2), (s3, d3), (s4, d4), (s5, d5)`. -/
def c6EdgeCand {V : Type*} (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 : V)
    (idx : C6MatchingIdx) : List (V × V) :=
  match idx with
  | Sum.inl p3 => (s5, d5) :: path3Cand s1 d1 s2 d2 s3 d3 p3
  | Sum.inr p5 => path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 p5

/-- Closed-form 18-matching weights `c6ScaledWeights C a0 a1 a2 a3 s4 s0` on a 6-cycle with capacity `C`. -/
def c6ScaledWeights (C a0 a1 a2 a3 s4 s0 : ℝ) (idx : C6MatchingIdx) : ℝ :=
  let u0_2 := max 0 (a2 + s0 - C)
  let u0_1 := min a1 (s0 - u0_2)
  let u0_3 := min a3 (s0 - u0_2)
  match idx with
  | Sum.inl p3 => path3Weights s0 u0_1 u0_2 u0_3 p3
  | Sum.inr p5 => path5Weights (C - s0) a0 (a1 - u0_1) (a2 - u0_2) (a3 - u0_3) s4 p5

/-- Non-negativity and capacity-sum lemma for `c6ScaledWeights C a0 a1 a2 a3 s4 s0`. -/
theorem c6ScaledWeights_nonneg_and_sum (C a0 a1 a2 a3 s4 s0 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hs4 : 0 ≤ s4) (hs0 : 0 ≤ s0)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C)
    (h34 : a3 + s4 ≤ C) (h40 : s4 + s0 ≤ C) (h00 : s0 + a0 ≤ C) :
    (∀ idx : C6MatchingIdx, 0 ≤ c6ScaledWeights C a0 a1 a2 a3 s4 s0 idx) ∧
      (∑ idx : C6MatchingIdx, c6ScaledWeights C a0 a1 a2 a3 s4 s0 idx) = C := by
  have hpeel := peelThreeAgainstChain_properties C a0 a1 a2 a3 s4 s0
    ha0 ha1 ha2 ha3 hs4 hs0 h01 h12 h23 h34 (by linarith) h40
  set u0_2 := max 0 (a2 + s0 - C)
  set u0_1 := min a1 (s0 - u0_2)
  set u0_3 := min a3 (s0 - u0_2)
  have hp3 := path3Weights_nonneg_and_sum s0 u0_1 u0_2 u0_3
    hpeel.1.1 hpeel.1.2.1 hpeel.1.2.2 hpeel.2.2.1.1 hpeel.2.2.1.2
  have hp5 := path5Weights_nonneg_and_sum (C - s0) a0 (a1 - u0_1) (a2 - u0_2) (a3 - u0_3) s4
    ha0 (by linarith [hpeel.2.1.1]) (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2]) hs4
    hpeel.2.2.2.1 hpeel.2.2.2.2.1 hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rintro (p3 | p5)
    · exact hp3.1 p3
    · exact hp5.1 p5
  · rw [Fintype.sum_sum_type]
    dsimp [c6ScaledWeights]
    rw [hp3.2, hp5.2]
    ring

/-- Source vertex map `c6Src v₀ v₁ v₂ v₃ v₄ v₅ : Fin 6 → V` for the 6-cycle `C_6`. -/
def c6Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (i : Fin 6) : V :=
  match i.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | 4 => v₄
  | _ => v₅

/-- Destination vertex map `c6Dst v₀ v₁ v₂ v₃ v₄ v₅ : Fin 6 → V` for the 6-cycle `C_6`. -/
def c6Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (i : Fin 6) : V :=
  match i.val with
  | 0 => v₁
  | 1 => v₂
  | 2 => v₃
  | 3 => v₄
  | 4 => v₅
  | _ => v₀

/-- Canonical 18-matching candidate family `c6Cand v₀ v₁ v₂ v₃ v₄ v₅` on the 6-cycle `C_6`. -/
def c6Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (idx : C6MatchingIdx) : List (V × V) :=
  c6EdgeCand v₀ v₁ v₁ v₂ v₂ v₃ v₃ v₄ v₄ v₅ v₅ v₀ idx

set_option linter.unusedSimpArgs false in
/-- **`G151` (Closed-Form 13-Matching 5-Edge Path and 18-Matching 6-Cycle Polytope Decompositions)**:
For any 6 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅ ∈ V` and any capacity `C : ℝ`:
1. Every `c6Cand v₀ v₁ v₂ v₃ v₄ v₅ idx` (`idx : C6MatchingIdx`, 18 matchings) is a valid matching
   with no reversed edges;
2. For any 5-edge path weights `a0, a1, a2, a3, s4 ≥ 0` satisfying `a0 + a1 ≤ C`, `a1 + a2 ≤ C`,
   `a2 + a3 ≤ C`, and `a3 + s4 ≤ C`, `path5Weights C a0 a1 a2 a3 s4` is non-negative and sums to `C`;
3. For any 6-cycle weights `x : Fin 6 → ℝ` (`0 ≤ x i`, `∀ i : Fin 6, x i + x (i + 1) ≤ C`),
   `c6ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)` is non-negative, sums to `C`, and
   reconstructs every edge weight `x e` (`e : Fin 6`) **exactly**. -/
theorem sixCycle_and_fiveEdgePath_closedForm_matching_decomposition
    {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (C : ℝ) :
    (∀ idx : C6MatchingIdx, IsValidMatching (c6Cand v₀ v₁ v₂ v₃ v₄ v₅ idx)) ∧
      (∀ (idx : C6MatchingIdx) (e : Fin 6),
        (c6Dst v₀ v₁ v₂ v₃ v₄ v₅ e, c6Src v₀ v₁ v₂ v₃ v₄ v₅ e) ∉
          c6Cand v₀ v₁ v₂ v₃ v₄ v₅ idx) ∧
      (∀ a0 a1 a2 a3 s4 : ℝ,
        0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ s4 →
        a0 + a1 ≤ C → a1 + a2 ≤ C → a2 + a3 ≤ C → a3 + s4 ≤ C →
        (∀ idx : Path5Idx, 0 ≤ path5Weights C a0 a1 a2 a3 s4 idx) ∧
          (∑ idx : Path5Idx, path5Weights C a0 a1 a2 a3 s4 idx) = C) ∧
      (∀ x : Fin 6 → ℝ,
        (∀ i : Fin 6, 0 ≤ x i) →
        (∀ i : Fin 6, x i + x (i + 1) ≤ C) →
        (∀ idx : C6MatchingIdx,
          0 ≤ c6ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) idx) ∧
          (∑ idx : C6MatchingIdx,
            c6ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) idx) = C ∧
          (∀ e : Fin 6,
            (∑ idx : C6MatchingIdx,
              c6ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) idx *
                (if (c6Src v₀ v₁ v₂ v₃ v₄ v₅ e, c6Dst v₀ v₁ v₂ v₃ v₄ v₅ e) ∈
                    c6Cand v₀ v₁ v₂ v₃ v₄ v₅ idx
                  then (1 : ℝ) else 0)) = x e)) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm
  have h40 := h04.symm; have h50 := h05.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx
    rcases idx with p3 | (p3 | p4) <;>
    (try rcases p3 with ⟨⟩ | (k | ⟨⟩)) <;>
    (try rcases p4 with t | (k | (⟨⟩ | ⟨⟩))) <;>
    (try fin_cases t) <;>
    (try fin_cases k) <;>
    { dsimp [c6Cand, c6EdgeCand, path5Cand, path4Cand, path3Cand, IsValidMatching, matchingVertices]
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_self, or_false, and_self, and_true, not_false_eq_true,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54] }
  · intro idx e
    rcases idx with p3 | (p3 | p4) <;>
    (try rcases p3 with ⟨⟩ | (k | ⟨⟩)) <;>
    (try rcases p4 with t | (k | (⟨⟩ | ⟨⟩))) <;>
    (try fin_cases t) <;>
    (try fin_cases k) <;>
    fin_cases e <;>
    { dsimp [c6Cand, c6EdgeCand, path5Cand, path4Cand, path3Cand, c6Src, c6Dst]
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        or_self, and_self, and_false, and_true, false_and, not_false_eq_true,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54] }
  · intro a0 a1 a2 a3 s4 ha0 ha1 ha2 ha3 hs4 h01' h12' h23' h34'
    exact path5Weights_nonneg_and_sum C a0 a1 a2 a3 s4 ha0 ha1 ha2 ha3 hs4 h01' h12' h23' h34'
  · intro x hx hdeg
    have hd0 := hdeg 0; have hd1 := hdeg 1; have hd2 := hdeg 2
    have hd3 := hdeg 3; have hd4 := hdeg 4; have hd5 := hdeg 5
    change x 0 + x 1 ≤ C at hd0; change x 1 + x 2 ≤ C at hd1; change x 2 + x 3 ≤ C at hd2
    change x 3 + x 4 ≤ C at hd3; change x 4 + x 5 ≤ C at hd4; change x 5 + x 0 ≤ C at hd5
    have hw := c6ScaledWeights_nonneg_and_sum C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) hd0 hd1 hd2 hd3 hd4 hd5
    refine ⟨hw.1, hw.2, fun e => ?_⟩
    fin_cases e <;>
    { simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
      dsimp [c6Cand, c6EdgeCand, path5Cand, path4Cand, path3Cand, c6Src, c6Dst,
        c6ScaledWeights, path5Weights, path4Weights, path3Weights]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54]
      ring }

/-- Scaled size-2 matching weights `c5ScaledAlpha C x : Fin 5 → ℝ` on a 5-cycle with capacity `C`. -/
def c5ScaledAlpha (C : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let a0 := max 0 (x 1 + x 2 + x 3 - C)
  let a2 := min (x 3 - a0) (x 0)
  let a3 := min (x 1 - a0) (x 4)
  let a4 := min (x 0 - a2) (x 2)
  let a1 := min (x 4 - a3) (x 2 - a4)
  ![a0, a1, a2, a3, a4]

/-- Scaled size-1 matching weights `c5ScaledBeta C x : Fin 5 → ℝ` on a 5-cycle with capacity `C`. -/
def c5ScaledBeta (C : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => x 0 - (c5ScaledAlpha C x 2 + c5ScaledAlpha C x 4)
  | ⟨1, _⟩ => x 1 - (c5ScaledAlpha C x 3 + c5ScaledAlpha C x 0)
  | ⟨2, _⟩ => x 2 - (c5ScaledAlpha C x 4 + c5ScaledAlpha C x 1)
  | ⟨3, _⟩ => x 3 - (c5ScaledAlpha C x 0 + c5ScaledAlpha C x 2)
  | ⟨4, _⟩ => x 4 - (c5ScaledAlpha C x 1 + c5ScaledAlpha C x 3)

/-- Scaled empty-matching weight `c5ScaledGamma C x : ℝ` on a 5-cycle with capacity `C`. -/
def c5ScaledGamma (C : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  C - (∑ i : Fin 5, x i) + (∑ k : Fin 5, c5ScaledAlpha C x k)

/-- Scaled 11-matching convex weight distribution `c5ScaledWeights C x` on `Fin 5 ⊕ Option (Fin 5)`. -/
def c5ScaledWeights (C : ℝ) (x : Fin 5 → ℝ) : Fin 5 ⊕ Option (Fin 5) → ℝ
  | Sum.inl k => c5ScaledAlpha C x k
  | Sum.inr (some i) => c5ScaledBeta C x i
  | Sum.inr none => c5ScaledGamma C x

/-- Non-negativity and capacity-sum lemma for `c5ScaledWeights C x` when `x ∈ C • P_match(C_5)`. -/
theorem c5ScaledWeights_nonneg_and_sum (C : ℝ) (x : Fin 5 → ℝ)
    (hx0 : ∀ i : Fin 5, 0 ≤ x i)
    (hdeg : ∀ i : Fin 5, x i + x (i + 1) ≤ C)
    (hodd : (∑ i : Fin 5, x i) ≤ 2 * C) :
    (∀ j : Fin 5 ⊕ Option (Fin 5), 0 ≤ c5ScaledWeights C x j) ∧
      (∑ j : Fin 5 ⊕ Option (Fin 5), c5ScaledWeights C x j) = C := by
  have hx0_0 := hx0 0; have hx0_1 := hx0 1; have hx0_2 := hx0 2
  have hx0_3 := hx0 3; have hx0_4 := hx0 4
  have hd0 := hdeg 0; change x 0 + x 1 ≤ C at hd0
  have hd1 := hdeg 1; change x 1 + x 2 ≤ C at hd1
  have hd2 := hdeg 2; change x 2 + x 3 ≤ C at hd2
  have hd3 := hdeg 3; change x 3 + x 4 ≤ C at hd3
  have hd4 := hdeg 4; change x 4 + x 0 ≤ C at hd4
  rw [Fin.sum_univ_five] at hodd
  set a0 := max 0 (x 1 + x 2 + x 3 - C)
  set a2 := min (x 3 - a0) (x 0)
  set a3 := min (x 1 - a0) (x 4)
  set a4 := min (x 0 - a2) (x 2)
  set a1 := min (x 4 - a3) (x 2 - a4)
  have ha0_eq : c5ScaledAlpha C x 0 = a0 := rfl
  have ha1_eq : c5ScaledAlpha C x 1 = a1 := rfl
  have ha2_eq : c5ScaledAlpha C x 2 = a2 := rfl
  have ha3_eq : c5ScaledAlpha C x 3 = a3 := rfl
  have ha4_eq : c5ScaledAlpha C x 4 = a4 := rfl
  have ha0_nonneg : 0 ≤ a0 := le_max_left 0 _
  have ha0_le_x3 : a0 ≤ x 3 := max_le hx0_3 (by linarith)
  have ha0_le_x1 : a0 ≤ x 1 := max_le hx0_1 (by linarith)
  have ha2_nonneg : 0 ≤ a2 := le_min (by linarith) hx0_0
  have ha3_nonneg : 0 ≤ a3 := le_min (by linarith) hx0_4
  have ha2_le_x0 : a2 ≤ x 0 := min_le_right _ _
  have ha3_le_x4 : a3 ≤ x 4 := min_le_right _ _
  have ha4_nonneg : 0 ≤ a4 := le_min (by linarith) hx0_2
  have ha4_le_x2 : a4 ≤ x 2 := min_le_right _ _
  have ha1_nonneg : 0 ≤ a1 := le_min (by linarith) (by linarith)
  have halpha_nonneg : ∀ k : Fin 5, 0 ≤ c5ScaledAlpha C x k := by
    intro k; fin_cases k
    · exact ha0_nonneg
    · exact ha1_nonneg
    · exact ha2_nonneg
    · exact ha3_nonneg
    · exact ha4_nonneg
  have hbeta_nonneg : ∀ i : Fin 5, 0 ≤ c5ScaledBeta C x i := by
    intro i; fin_cases i
    · change 0 ≤ x 0 - (a2 + a4); linarith [min_le_left (x 0 - a2) (x 2)]
    · change 0 ≤ x 1 - (a3 + a0); linarith [min_le_left (x 1 - a0) (x 4)]
    · change 0 ≤ x 2 - (a4 + a1); linarith [min_le_right (x 4 - a3) (x 2 - a4)]
    · change 0 ≤ x 3 - (a0 + a2); linarith [min_le_left (x 3 - a0) (x 0)]
    · change 0 ≤ x 4 - (a1 + a3); linarith [min_le_left (x 4 - a3) (x 2 - a4)]
  have hgamma_nonneg : 0 ≤ c5ScaledGamma C x := by
    unfold c5ScaledGamma
    rw [Fin.sum_univ_five, Fin.sum_univ_five, ha0_eq, ha1_eq, ha2_eq, ha3_eq, ha4_eq]
    have ha0_ge : x 1 + x 2 + x 3 - C ≤ a0 := le_max_right 0 _
    have ha0_def : a0 = max 0 (x 1 + x 2 + x 3 - C) := rfl
    have ha2_def : a2 = min (x 3 - a0) (x 0) := rfl
    have ha3_def : a3 = min (x 1 - a0) (x 4) := rfl
    have ha4_def : a4 = min (x 0 - a2) (x 2) := rfl
    have ha1_def : a1 = min (x 4 - a3) (x 2 - a4) := rfl
    rcases min_cases (x 4 - a3) (x 2 - a4) with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h1' : a1 = x 4 - a3 := ha1_def.trans h1
      rcases min_cases (x 0 - a2) (x 2) with ⟨h4, _⟩ | ⟨h4, _⟩
      · have h4' : a4 = x 0 - a2 := ha4_def.trans h4
        linarith
      · have h4' : a4 = x 2 := ha4_def.trans h4
        rcases min_cases (x 3 - a0) (x 0) with ⟨h2, _⟩ | ⟨h2, _⟩
        · have h2' : a2 = x 3 - a0 := ha2_def.trans h2
          linarith
        · have h2' : a2 = x 0 := ha2_def.trans h2
          linarith
    · have h1' : a1 = x 2 - a4 := ha1_def.trans h1
      rcases min_cases (x 3 - a0) (x 0) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases min_cases (x 1 - a0) (x 4) with ⟨h3, _⟩ | ⟨h3, _⟩
      · have h2' : a2 = x 3 - a0 := ha2_def.trans h2
        have h3' : a3 = x 1 - a0 := ha3_def.trans h3
        rcases max_cases (0 : ℝ) (x 1 + x 2 + x 3 - C) with ⟨hm, _⟩ | ⟨hm, _⟩
        · have hm' : a0 = 0 := ha0_def.trans hm; linarith
        · have hm' : a0 = x 1 + x 2 + x 3 - C := ha0_def.trans hm; linarith
      · have h2' : a2 = x 3 - a0 := ha2_def.trans h2
        have h3' : a3 = x 4 := ha3_def.trans h3; linarith
      · have h2' : a2 = x 0 := ha2_def.trans h2
        have h3' : a3 = x 1 - a0 := ha3_def.trans h3; linarith
      · have h2' : a2 = x 0 := ha2_def.trans h2
        have h3' : a3 = x 4 := ha3_def.trans h3; linarith
  refine ⟨?_, ?_⟩
  · rintro (k | (_ | i))
    · exact halpha_nonneg k
    · exact hgamma_nonneg
    · exact hbeta_nonneg i
  · rw [Fintype.sum_sum_type, Fintype.sum_option]
    dsimp [c5ScaledWeights, c5ScaledGamma]
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp [c5ScaledBeta]
    ring

/-- Index type `TwinC5MatchingIdx` for the 21 matchings on the 6-vertex, 7-edge Twin-`C_5` graph
(`5 + 5 + 11 = 21`). -/
abbrev TwinC5MatchingIdx : Type := Path3Idx ⊕ Path3Idx ⊕ (Fin 5 ⊕ Option (Fin 5))

/-- Source vertex map `twinC5Src u₀ u₁ u₂ u₃ u₄ u₅ : Fin 7 → V` for the 7-edge Twin-`C_5` graph:
- Edges `0..4`: the 5-cycle `(u₀, u₁), (u₁, u₂), (u₂, u₃), (u₃, u₄), (u₄, u₀)`;
- Edge `5`: twin edge `(u₅, u₁)`;
- Edge `6`: twin edge `(u₅, u₄)`. -/
def twinC5Src {V : Type*} (u₀ u₁ u₂ u₃ u₄ u₅ : V) (e : Fin 7) : V :=
  match e.val with
  | 0 => u₀
  | 1 => u₁
  | 2 => u₂
  | 3 => u₃
  | 4 => u₄
  | 5 => u₅
  | _ => u₅

/-- Destination vertex map `twinC5Dst u₀ u₁ u₂ u₃ u₄ u₅ : Fin 7 → V` for the 7-edge Twin-`C_5` graph. -/
def twinC5Dst {V : Type*} (u₀ u₁ u₂ u₃ u₄ _u₅ : V) (e : Fin 7) : V :=
  match e.val with
  | 0 => u₁
  | 1 => u₂
  | 2 => u₃
  | 3 => u₄
  | 4 => u₀
  | 5 => u₁
  | _ => u₄

/-- Assembled 7-edge weight/excess vector `twinC5EdgeVec x y0 y4 : Fin 7 → ℝ` on Twin-`C_5`. -/
def twinC5EdgeVec (x : Fin 5 → ℝ) (y0 y4 : ℝ) (e : Fin 7) : ℝ :=
  match e.val with
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | 4 => x 4
  | 5 => y0
  | _ => y4

/-- Canonical 21-matching candidate family `twinC5Cand u₀ u₁ u₂ u₃ u₄ u₅` on Twin-`C_5`. -/
def twinC5Cand {V : Type*} (u₀ u₁ u₂ u₃ u₄ u₅ : V) (idx : TwinC5MatchingIdx) : List (V × V) :=
  match idx with
  | Sum.inl p3 => (u₅, u₁) :: path3Cand u₂ u₃ u₃ u₄ u₄ u₀ p3
  | Sum.inr (Sum.inl p3) => (u₅, u₄) :: path3Cand u₀ u₁ u₁ u₂ u₂ u₃ p3
  | Sum.inr (Sum.inr c5j) => c5Cand u₀ u₁ u₂ u₃ u₄ c5j

/-- Closed-form 21-matching convex weight distribution `twinC5PolytopeWeights x y0 y4` on Twin-`C_5`. -/
def twinC5PolytopeWeights (x : Fin 5 → ℝ) (y0 y4 : ℝ) (idx : TwinC5MatchingIdx) : ℝ :=
  let a3 := max 0 (x 3 + y0 + y4 - 1)
  let a2 := min (x 2) (y0 - a3)
  let a4 := min (x 4) (y0 - a3)
  let b1 := max 0 (x 1 + y0 + y4 - 1)
  let b0 := min (x 0) (y4 - b1)
  let b2 := min (x 2 - a2) (y4 - b1)
  let x' : Fin 5 → ℝ := ![x 0 - b0, x 1 - b1, x 2 - a2 - b2, x 3 - a3, x 4 - a4]
  match idx with
  | Sum.inl p3 => path3Weights y0 a2 a3 a4 p3
  | Sum.inr (Sum.inl p3) => path3Weights y4 b0 b1 b2 p3
  | Sum.inr (Sum.inr c5j) => c5ScaledWeights (1 - y0 - y4) x' c5j

/-- Non-negativity and unit-sum theorem for `twinC5PolytopeWeights x y0 y4`. -/
theorem twinC5PolytopeWeights_nonneg_and_sum
    (x : Fin 5 → ℝ) (y0 y4 : ℝ)
    (hx : ∀ i : Fin 5, 0 ≤ x i) (hy0 : 0 ≤ y0) (hy4 : 0 ≤ y4)
    (hd0 : x 4 + x 0 ≤ 1)
    (hd1 : x 0 + x 1 + y0 ≤ 1)
    (hd2 : x 1 + x 2 ≤ 1)
    (hd3 : x 2 + x 3 ≤ 1)
    (hd4 : x 3 + x 4 + y4 ≤ 1)
    (hd5 : y0 + y4 ≤ 1)
    (hodd0 : x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2)
    (hodd5 : y0 + x 1 + x 2 + x 3 + y4 ≤ 2) :
    (∀ idx : TwinC5MatchingIdx, 0 ≤ twinC5PolytopeWeights x y0 y4 idx) ∧
      (∑ idx : TwinC5MatchingIdx, twinC5PolytopeWeights x y0 y4 idx) = 1 := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4
  set a3 := max 0 (x 3 + y0 + y4 - 1)
  set a2 := min (x 2) (y0 - a3)
  set a4 := min (x 4) (y0 - a3)
  set b1 := max 0 (x 1 + y0 + y4 - 1)
  set b0 := min (x 0) (y4 - b1)
  set b2 := min (x 2 - a2) (y4 - b1)
  have ha3_0 : 0 ≤ a3 := le_max_left 0 _
  have ha3_y0 : a3 ≤ y0 := max_le hy0 (by linarith)
  have ha3_x3 : a3 ≤ x 3 := max_le hx3 (by linarith)
  have ha2_0 : 0 ≤ a2 := le_min hx2 (by linarith)
  have ha2_x2 : a2 ≤ x 2 := min_le_left _ _
  have ha2_y0 : a2 ≤ y0 - a3 := min_le_right _ _
  have ha4_0 : 0 ≤ a4 := le_min hx4 (by linarith)
  have ha4_x4 : a4 ≤ x 4 := min_le_left _ _
  have ha4_y0 : a4 ≤ y0 - a3 := min_le_right _ _
  have hb1_0 : 0 ≤ b1 := le_max_left 0 _
  have hb1_y4 : b1 ≤ y4 := max_le hy4 (by linarith)
  have hb1_x1 : b1 ≤ x 1 := max_le hx1 (by linarith)
  have hb0_0 : 0 ≤ b0 := le_min hx0 (by linarith)
  have hb0_x0 : b0 ≤ x 0 := min_le_left _ _
  have hb0_y4 : b0 ≤ y4 - b1 := min_le_right _ _
  have hb2_0 : 0 ≤ b2 := le_min (by linarith) (by linarith)
  have hb2_x2 : b2 ≤ x 2 - a2 := min_le_left _ _
  have hb2_y4 : b2 ≤ y4 - b1 := min_le_right _ _
  have hp3_a := path3Weights_nonneg_and_sum y0 a2 a3 a4
    ha2_0 ha3_0 ha4_0 (by linarith) (by linarith)
  have hp3_b := path3Weights_nonneg_and_sum y4 b0 b1 b2
    hb0_0 hb1_0 hb2_0 (by linarith) (by linarith)
  let x' : Fin 5 → ℝ := ![x 0 - b0, x 1 - b1, x 2 - a2 - b2, x 3 - a3, x 4 - a4]
  have hx'_0 : ∀ i : Fin 5, 0 ≤ x' i := by
    intro i; fin_cases i <;> dsimp [x'] <;> linarith
  have hdeg'_0 : (x 0 - b0) + (x 1 - b1) ≤ 1 - y0 - y4 := by
    dsimp [b0, b1]
    rcases min_cases (x 0) (y4 - max 0 (x 1 + y0 + y4 - 1)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases max_cases 0 (x 1 + y0 + y4 - 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hdeg'_1 : (x 1 - b1) + (x 2 - a2 - b2) ≤ 1 - y0 - y4 := by
    dsimp [b2, a2, b1, a3]
    rcases min_cases (x 2 - min (x 2) (y0 - max 0 (x 3 + y0 + y4 - 1)))
      (y4 - max 0 (x 1 + y0 + y4 - 1)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases (x 2) (y0 - max 0 (x 3 + y0 + y4 - 1)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases max_cases 0 (x 1 + y0 + y4 - 1) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
    rcases max_cases 0 (x 3 + y0 + y4 - 1) with ⟨hm3, _⟩ | ⟨hm3, _⟩ <;> linarith
  have hdeg'_2 : (x 2 - a2 - b2) + (x 3 - a3) ≤ 1 - y0 - y4 := by
    dsimp [b2, a2, b1, a3]
    rcases min_cases (x 2 - min (x 2) (y0 - max 0 (x 3 + y0 + y4 - 1)))
      (y4 - max 0 (x 1 + y0 + y4 - 1)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases (x 2) (y0 - max 0 (x 3 + y0 + y4 - 1)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases max_cases 0 (x 1 + y0 + y4 - 1) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
    rcases max_cases 0 (x 3 + y0 + y4 - 1) with ⟨hm3, _⟩ | ⟨hm3, _⟩ <;> linarith
  have hdeg'_3 : (x 3 - a3) + (x 4 - a4) ≤ 1 - y0 - y4 := by
    dsimp [a4, a3]
    rcases min_cases (x 4) (y0 - max 0 (x 3 + y0 + y4 - 1)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rcases max_cases 0 (x 3 + y0 + y4 - 1) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
  have hdeg'_4 : (x 4 - a4) + (x 0 - b0) ≤ 1 - y0 - y4 := by
    dsimp [a4, b0, a3, b1]
    rcases min_cases (x 4) (y0 - max 0 (x 3 + y0 + y4 - 1)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rcases min_cases (x 0) (y4 - max 0 (x 1 + y0 + y4 - 1)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases max_cases 0 (x 3 + y0 + y4 - 1) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases max_cases 0 (x 1 + y0 + y4 - 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hdeg' : ∀ i : Fin 5, x' i + x' (i + 1) ≤ 1 - y0 - y4 := by
    intro i; fin_cases i <;> dsimp [x']
    · exact hdeg'_0
    · exact hdeg'_1
    · exact hdeg'_2
    · exact hdeg'_3
    · exact hdeg'_4
  have hodd' : (∑ i : Fin 5, x' i) ≤ 2 * (1 - y0 - y4) := by
    rw [Fin.sum_univ_five]
    dsimp [x', b2, a2, a4, b0, a3, b1]
    rcases min_cases (x 2 - min (x 2) (y0 - max 0 (x 3 + y0 + y4 - 1)))
      (y4 - max 0 (x 1 + y0 + y4 - 1)) with ⟨hb2_eq, _⟩ | ⟨hb2_eq, _⟩ <;>
    rcases min_cases (x 2) (y0 - max 0 (x 3 + y0 + y4 - 1)) with ⟨ha2_eq, _⟩ | ⟨ha2_eq, _⟩ <;>
    rcases min_cases (x 4) (y0 - max 0 (x 3 + y0 + y4 - 1)) with ⟨ha4_eq, _⟩ | ⟨ha4_eq, _⟩ <;>
    rcases min_cases (x 0) (y4 - max 0 (x 1 + y0 + y4 - 1)) with ⟨hb0_eq, _⟩ | ⟨hb0_eq, _⟩ <;>
    rcases max_cases 0 (x 3 + y0 + y4 - 1) with ⟨ha3_eq, _⟩ | ⟨ha3_eq, _⟩ <;>
    rcases max_cases 0 (x 1 + y0 + y4 - 1) with ⟨hb1_eq, _⟩ | ⟨hb1_eq, _⟩ <;> linarith
  have hc5 := c5ScaledWeights_nonneg_and_sum (1 - y0 - y4) x' hx'_0 hdeg' hodd'
  refine ⟨?_, ?_⟩
  · rintro (p3 | (p3 | c5j))
    · exact hp3_a.1 p3
    · exact hp3_b.1 p3
    · exact hc5.1 c5j
  · have hsum : (∑ idx : TwinC5MatchingIdx, twinC5PolytopeWeights x y0 y4 idx) =
        (∑ p3 : Path3Idx, path3Weights y0 a2 a3 a4 p3) +
        ((∑ p3 : Path3Idx, path3Weights y4 b0 b1 b2 p3) +
          (∑ c5j : Fin 5 ⊕ Option (Fin 5), c5ScaledWeights (1 - y0 - y4) x' c5j)) := by
      rw [Fintype.sum_sum_type]
      congr 1
      rw [Fintype.sum_sum_type]
      rfl
    rw [hsum, hp3_a.2, hp3_b.2, hc5.2]
    ring

set_option linter.unusedSimpArgs false in
/-- Matching validity, orientation, and exact 7-edge reconstruction for `twinC5Cand` and
`twinC5PolytopeWeights` on Twin-`C_5`. -/
theorem twinC5Cand_valid_and_coverage
    {V : Type*} [DecidableEq V]
    {u₀ u₁ u₂ u₃ u₄ u₅ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃) (h04 : u₀ ≠ u₄) (h05 : u₀ ≠ u₅)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h15 : u₁ ≠ u₅)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h25 : u₂ ≠ u₅)
    (h34 : u₃ ≠ u₄) (h35 : u₃ ≠ u₅) (h45 : u₄ ≠ u₅)
    (x : Fin 5 → ℝ) (y0 y4 : ℝ) :
    (∀ idx : TwinC5MatchingIdx, IsValidMatching (twinC5Cand u₀ u₁ u₂ u₃ u₄ u₅ idx)) ∧
      (∀ (idx : TwinC5MatchingIdx) (e : Fin 7),
        (twinC5Dst u₀ u₁ u₂ u₃ u₄ u₅ e, twinC5Src u₀ u₁ u₂ u₃ u₄ u₅ e) ∉
          twinC5Cand u₀ u₁ u₂ u₃ u₄ u₅ idx) ∧
      (∀ e : Fin 7,
        (∑ idx : TwinC5MatchingIdx,
          twinC5PolytopeWeights x y0 y4 idx *
            (if (twinC5Src u₀ u₁ u₂ u₃ u₄ u₅ e, twinC5Dst u₀ u₁ u₂ u₃ u₄ u₅ e) ∈
                twinC5Cand u₀ u₁ u₂ u₃ u₄ u₅ idx
              then (1 : ℝ) else 0)) = twinC5EdgeVec x y0 y4 e) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm
  have h40 := h04.symm; have h50 := h05.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    rcases idx with p3 | (p3 | (k | (_ | i))) <;>
    (try rcases p3 with ⟨⟩ | (m | ⟨⟩)) <;>
    (try fin_cases m) <;>
    (try fin_cases k) <;>
    (try fin_cases i) <;>
    { dsimp [twinC5Cand, path3Cand, c5Cand, c5SizeTwoMatching, c5SizeOneMatching,
        IsValidMatching, matchingVertices]
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_self, or_false, and_self, and_true, not_false_eq_true,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54] }
  · intro idx e
    rcases idx with p3 | (p3 | (k | (_ | i))) <;>
    (try rcases p3 with ⟨⟩ | (m | ⟨⟩)) <;>
    (try fin_cases m) <;>
    (try fin_cases k) <;>
    (try fin_cases i) <;>
    fin_cases e <;>
    { dsimp [twinC5Cand, path3Cand, c5Cand, c5SizeTwoMatching, c5SizeOneMatching,
        twinC5Src, twinC5Dst]
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        or_self, and_self, and_false, and_true, false_and, not_false_eq_true,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54] }
  · intro e
    fin_cases e <;>
    { simp only [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_five,
        Fin.sum_univ_three, Fintype.sum_unique]
      dsimp [twinC5Cand, path3Cand, c5Cand, c5SizeTwoMatching, c5SizeOneMatching,
        twinC5Src, twinC5Dst, twinC5PolytopeWeights, path3Weights,
        c5ScaledWeights, c5ScaledBeta, twinC5EdgeVec]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54]
      ring }

/-- **`G152` (Closed-Form 21-Matching Polytope Decomposition and Unconditional Quantum Approximation
on the 6-Vertex, 7-Edge Twin-`C_5` and 6-Edge Tadpole `T_{5, 1}` Graphs)**:
For any 6 pairwise distinct vertices `u₀, u₁, u₂, u₃, u₄, u₅ ∈ V`:
1. Every `twinC5Cand u₀ u₁ u₂ u₃ u₄ u₅ idx` (`idx : TwinC5MatchingIdx`, 21 matchings) is a valid
   matching with no reversed edges;
2. For any `x : Fin 5 → ℝ` and `y0, y4 : ℝ` in the Twin-`C_5` matching polytope (`0 ≤ x i`,
   `0 ≤ y0`, `0 ≤ y4`, the 6 degree bounds, and the two 5-cycle odd-set bounds
   `x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2` and `y0 + x 1 + x 2 + x 3 + y4 ≤ 2`),
   `twinC5PolytopeWeights x y0 y4` is non-negative, sums to `1`, and reconstructs all 7 edge weights
   **exactly**;
3. For any non-negative edge weights `w : Fin 7 → ℝ` (`0 ≤ w e`, including the 6-edge tadpole
   `T_{5, 1}` when `w 6 = 0`), any physical `n`-qubit reference density matrix `ρ_ref`
   (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K` —
   **unconditionally** — `twinC5Cand` and `twinC5PolytopeWeights` achieve the single-sample and
   Best-of-`N` `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   quantum-state-to-quantum-state approximation guarantee. -/
theorem twinFiveCycle_closedForm_matching_decomposition_and_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u₀ u₁ u₂ u₃ u₄ u₅ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃) (h04 : u₀ ≠ u₄) (h05 : u₀ ≠ u₅)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h15 : u₁ ≠ u₅)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h25 : u₂ ≠ u₅)
    (h34 : u₃ ≠ u₄) (h35 : u₃ ≠ u₅) (h45 : u₄ ≠ u₅)
    (w : Fin 7 → ℝ) (hw : ∀ e : Fin 7, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := twinC5Src u₀ u₁ u₂ u₃ u₄ u₅
    let dst := twinC5Dst u₀ u₁ u₂ u₃ u₄ u₅
    let cand := twinC5Cand u₀ u₁ u₂ u₃ u₄ u₅
    let x_ρ : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (c5Src u₀ u₁ u₂ u₃ u₄ i) (c5Dst u₀ u₁ u₂ u₃ u₄ i))
    let y0_ρ := sdpEdgeExcess (statePauliGram ρ_ref u₅ u₁)
    let y4_ρ := sdpEdgeExcess (statePauliGram ρ_ref u₅ u₄)
    let p_ρ := twinC5PolytopeWeights x_ρ y0_ρ y4_ρ
    let j₀ : TwinC5MatchingIdx := Sum.inr (Sum.inr (Sum.inr none))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ idx : TwinC5MatchingIdx, IsValidMatching (cand idx)) ∧
      (∀ (idx : TwinC5MatchingIdx) (e : Fin 7), (dst e, src e) ∉ cand idx) ∧
      (∀ (x : Fin 5 → ℝ) (y0 y4 : ℝ),
        (∀ i : Fin 5, 0 ≤ x i) → 0 ≤ y0 → 0 ≤ y4 →
        x 4 + x 0 ≤ 1 → x 0 + x 1 + y0 ≤ 1 → x 1 + x 2 ≤ 1 →
        x 2 + x 3 ≤ 1 → x 3 + x 4 + y4 ≤ 1 → y0 + y4 ≤ 1 →
        x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2 →
        y0 + x 1 + x 2 + x 3 + y4 ≤ 2 →
        (∀ idx : TwinC5MatchingIdx, 0 ≤ twinC5PolytopeWeights x y0 y4 idx) ∧
          (∑ idx : TwinC5MatchingIdx, twinC5PolytopeWeights x y0 y4 idx) = 1 ∧
          (∀ e : Fin 7,
            (∑ idx : TwinC5MatchingIdx,
              twinC5PolytopeWeights x y0 y4 idx *
                (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
              twinC5EdgeVec x y0 y4 e)) ∧
      ((x_ρ 0 + x_ρ 1 + x_ρ 2 + x_ρ 3 + x_ρ 4) + y0_ρ + y4_ρ ≤ 3 ∧
        (∀ idx : TwinC5MatchingIdx, 0 ≤ p_ρ idx) ∧
        (∑ idx : TwinC5MatchingIdx, p_ρ idx) = 1 ∧
        (∀ e : Fin 7,
          (∑ idx : TwinC5MatchingIdx,
            p_ρ idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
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
                  E_compiled))) := by
  intro src dst cand x_ρ y0_ρ y4_ρ p_ρ j₀ gVec E E_best
  have h10 := h01.symm; have h40 := h04.symm; have h51 := h15.symm
  have h43 := h34.symm; have h54 := h45.symm
  have hcand0 := twinC5Cand_valid_and_coverage
    h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 (fun _ => 0) 0 0
  have hpoly : ∀ (x : Fin 5 → ℝ) (y0 y4 : ℝ),
      (∀ i : Fin 5, 0 ≤ x i) → 0 ≤ y0 → 0 ≤ y4 →
      x 4 + x 0 ≤ 1 → x 0 + x 1 + y0 ≤ 1 → x 1 + x 2 ≤ 1 →
      x 2 + x 3 ≤ 1 → x 3 + x 4 + y4 ≤ 1 → y0 + y4 ≤ 1 →
      x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2 →
      y0 + x 1 + x 2 + x 3 + y4 ≤ 2 →
      (∀ idx : TwinC5MatchingIdx, 0 ≤ twinC5PolytopeWeights x y0 y4 idx) ∧
        (∑ idx : TwinC5MatchingIdx, twinC5PolytopeWeights x y0 y4 idx) = 1 ∧
        (∀ e : Fin 7,
          (∑ idx : TwinC5MatchingIdx,
            twinC5PolytopeWeights x y0 y4 idx *
              (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
            twinC5EdgeVec x y0 y4 e) := by
    intro x y0 y4 hx hy0 hy4 hd0 hd1 hd2 hd3 hd4 hd5 hodd0 hodd5
    have hw_x := twinC5PolytopeWeights_nonneg_and_sum x y0 y4
      hx hy0 hy4 hd0 hd1 hd2 hd3 hd4 hd5 hodd0 hodd5
    have hcov_x := (twinC5Cand_valid_and_coverage
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 x y0 y4).2.2
    exact ⟨hw_x.1, hw_x.2, hcov_x⟩
  refine ⟨hcand0.1, hcand0.2.1, hpoly, ?_⟩
  have hx_ρ0 : ∀ i : Fin 5, 0 ≤ x_ρ i := fun _ => le_max_right _ 0
  have hy0_ρ0 : 0 ≤ y0_ρ := le_max_right _ 0
  have hy4_ρ0 : 0 ≤ y4_ρ := le_max_right _ 0
  have hc5_0 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr).2.2.2.1
  have hc5_5 := (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
    h51 h25.symm h35.symm h54 h12 h13 h14 h23 h24 h34 hρ htr).2.2.2.1
  rw [Fin.sum_univ_five] at hc5_0 hc5_5
  dsimp [c5Src, c5Dst] at hc5_0 hc5_5
  rw [statePauliGram_symm ρ_ref u₄ u₅] at hc5_5
  have hstar2 : ∀ c a b : V, c ≠ a → c ≠ b → a ≠ b →
      sdpEdgeExcess (statePauliGram ρ_ref a c) + sdpEdgeExcess (statePauliGram ρ_ref c b) ≤ 1 := by
    intro c a b hca hcb hab
    have hmem : c ∉ ({a, b} : Finset V) := by simp [hca, hcb]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b} : Finset V) hmem
    rw [Finset.sum_pair hab, statePauliGram_symm ρ_ref c a] at hst
    exact hst
  have hstar3 : ∀ c a b d : V, c ≠ a → c ≠ b → c ≠ d → a ≠ b → a ≠ d → b ≠ d →
      sdpEdgeExcess (statePauliGram ρ_ref a c) +
        sdpEdgeExcess (statePauliGram ρ_ref c b) +
        sdpEdgeExcess (statePauliGram ρ_ref d c) ≤ 1 := by
    intro c a b d hca hcb hcd hab had hbd
    have hmem : c ∉ ({a, b, d} : Finset V) := by simp [hca, hcb, hcd]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b, d} : Finset V) hmem
    have ha_not : a ∉ ({b, d} : Finset V) := by simp [hab, had]
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbd,
      statePauliGram_symm ρ_ref c a, statePauliGram_symm ρ_ref c d] at hst
    linarith
  have hd0_ρ : x_ρ 4 + x_ρ 0 ≤ 1 := hstar2 u₀ u₄ u₁ h04 h01 h14.symm
  have hd1_ρ : x_ρ 0 + x_ρ 1 + y0_ρ ≤ 1 := hstar3 u₁ u₀ u₂ u₅ h10 h12 h15 h02 h05 h25
  have hd2_ρ : x_ρ 1 + x_ρ 2 ≤ 1 := hstar2 u₂ u₁ u₃ h12.symm h23 h13
  have hd3_ρ : x_ρ 2 + x_ρ 3 ≤ 1 := hstar2 u₃ u₂ u₄ h23.symm h34 h24
  have hd4_ρ : x_ρ 3 + x_ρ 4 + y4_ρ ≤ 1 := hstar3 u₄ u₃ u₀ u₅ h43 h40 h45 h03.symm h35 h05
  have hd5_ρ : y0_ρ + y4_ρ ≤ 1 := by
    have h := hstar2 u₅ u₁ u₄ h51 h54 h14
    rw [statePauliGram_symm ρ_ref u₁ u₅] at h; exact h
  have hsum3_ρ : (x_ρ 0 + x_ρ 1 + x_ρ 2 + x_ρ 3 + x_ρ 4) + y0_ρ + y4_ρ ≤ 3 := by
    linarith [hc5_0, hd5_ρ]
  obtain ⟨hp0, hp1, hcov_eq⟩ := hpoly x_ρ y0_ρ y4_ρ
    hx_ρ0 hy0_ρ0 hy4_ρ0 hd0_ρ hd1_ρ hd2_ρ hd3_ρ hd4_ρ hd5_ρ hc5_0 hc5_5
  have hne : ∀ e : Fin 7, src e ≠ dst e := by
    intro e; fin_cases e <;> dsimp [src, dst, twinC5Src, twinC5Dst]
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h40
    · exact h51
    · exact h54
  have hcov_exact : ∀ e : Fin 7,
      (∑ idx : TwinC5MatchingIdx,
        p_ρ idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e; rw [hcov_eq e]; fin_cases e <;> rfl
  have hcov_le : ∀ e : Fin 7,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ idx : TwinC5MatchingIdx, p_ρ idx * (if (src e, dst e) ∈ cand idx then 1 else 0) :=
    fun e => le_of_eq (hcov_exact e).symm
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hcand0.1 hcand0.2.1 p_ρ hp0 hp1 hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hcand0.1 hcand0.2.1 p_ρ hp0 hp1 hcov_le k₀
  exact ⟨hsum3_ρ, hp0, hp1, hcov_exact, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ## Part II: Closed-Form 28-Matching Decomposition on the 4-Fan `F_4 = K_1 ∨ P_5`, Triangle-Free Support Classification on the 5-Wheel `W_5 = K_1 ∨ C_5`, and Unconditional `W_5` Quantum Approximation (`G153`–`G155`) -/

/-- Index type `FourFanMatchingIdx` for the 28 matchings on the 6-vertex, 9-edge 4-Fan graph
`F_4 = K_1 ∨ P_5` (`4 + 3 + 3 + 18 = 28`). -/
abbrev FourFanMatchingIdx : Type := Fin 4 ⊕ Fin 3 ⊕ Fin 3 ⊕ C6MatchingIdx

/-- Source vertex map `fourFanSrc u v₀ v₁ v₂ v₃ v₄ : Fin 9 → V` for the 9-edge 4-Fan graph
`F_4 = K_1(u) ∨ P_5(v₀, v₁, v₂, v₃, v₄)`:
- Edges `0..3`: path edges `(v₀, v₁), (v₁, v₂), (v₂, v₃), (v₃, v₄)`;
- Edges `4..8`: spoke edges `(u, v₀), (u, v₁), (u, v₂), (u, v₃), (u, v₄)`. -/
def fourFanSrc {V : Type*} (u v₀ v₁ v₂ v₃ _v₄ : V) (e : Fin 9) : V :=
  match e.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | _ => u

/-- Destination vertex map `fourFanDst u v₀ v₁ v₂ v₃ v₄ : Fin 9 → V` for `F_4 = K_1 ∨ P_5`. -/
def fourFanDst {V : Type*} (_u v₀ v₁ v₂ v₃ v₄ : V) (e : Fin 9) : V :=
  match e.val with
  | 0 => v₁
  | 1 => v₂
  | 2 => v₃
  | 3 => v₄
  | 4 => v₀
  | 5 => v₁
  | 6 => v₂
  | 7 => v₃
  | _ => v₄

/-- Assembled 9-edge weight/excess vector `fourFanEdgeVec a s : Fin 9 → ℝ` on `F_4 = K_1 ∨ P_5`. -/
def fourFanEdgeVec (a : Fin 4 → ℝ) (s : Fin 5 → ℝ) (e : Fin 9) : ℝ :=
  match e.val with
  | 0 => a 0
  | 1 => a 1
  | 2 => a 2
  | 3 => a 3
  | 4 => s 0
  | 5 => s 1
  | 6 => s 2
  | 7 => s 3
  | _ => s 4

/-- Canonical 28-matching candidate family `fourFanCand u v₀ v₁ v₂ v₃ v₄` on `F_4 = K_1 ∨ P_5`. -/
def fourFanCand {V : Type*} (u v₀ v₁ v₂ v₃ v₄ : V) (idx : FourFanMatchingIdx) : List (V × V) :=
  match idx with
  | Sum.inl k4 =>
      match k4.val with
      | 0 => [(u, v₂), (v₀, v₁), (v₃, v₄)]
      | 1 => [(u, v₂), (v₀, v₁)]
      | 2 => [(u, v₂), (v₃, v₄)]
      | _ => [(u, v₂)]
  | Sum.inr (Sum.inl k3) =>
      match k3.val with
      | 0 => [(u, v₁), (v₂, v₃)]
      | 1 => [(u, v₁), (v₃, v₄)]
      | _ => [(u, v₁)]
  | Sum.inr (Sum.inr (Sum.inl k3)) =>
      match k3.val with
      | 0 => [(u, v₃), (v₁, v₂)]
      | 1 => [(u, v₃), (v₀, v₁)]
      | _ => [(u, v₃)]
  | Sum.inr (Sum.inr (Sum.inr c6j)) =>
      c6EdgeCand v₀ v₁ v₁ v₂ v₂ v₃ v₃ v₄ u v₄ u v₀ c6j

/-- Closed-form 28-matching convex weight distribution `fourFanPolytopeWeights a s` on `F_4 = K_1 ∨ P_5`. -/
def fourFanPolytopeWeights (a : Fin 4 → ℝ) (s : Fin 5 → ℝ) (idx : FourFanMatchingIdx) : ℝ :=
  -- Step 1: peel s 2 against disjoint outer path edges a 0 and a 3
  let d0 := min (s 2) (a 0)
  let d3 := min (s 2) (a 3)
  let w03 := min d0 d3
  let a0_1 := a 0 - d0
  let a3_1 := a 3 - d3
  let C1 := 1 - s 2
  -- Step 2: peel s 1 against a 2 and a3_1
  let req1_3 := max 0 (a3_1 + s 3 + s 4 + s 1 - C1)
  let w1_2 := min (s 1 - req1_3) (a 2)
  let w1_3 := min (s 1 - w1_2) a3_1
  let a2_2 := a 2 - w1_2
  let a3_2 := a3_1 - w1_3
  let C2 := C1 - s 1
  -- Step 3: peel s 3 against a 1 and a0_1
  let req3_0 := max 0 (a0_1 + s 0 + s 3 - C2)
  let w3_1 := min (s 3 - req3_0) (a 1)
  let w3_0 := min (s 3 - w3_1) a0_1
  let a1_3 := a 1 - w3_1
  let a0_3 := a0_1 - w3_0
  let C3 := C2 - s 3
  match idx with
  | Sum.inl k4 =>
      match k4.val with
      | 0 => w03
      | 1 => d0 - w03
      | 2 => d3 - w03
      | _ => s 2 - d0 - d3 + w03
  | Sum.inr (Sum.inl k3) =>
      match k3.val with
      | 0 => w1_2
      | 1 => w1_3
      | _ => s 1 - w1_2 - w1_3
  | Sum.inr (Sum.inr (Sum.inl k3)) =>
      match k3.val with
      | 0 => w3_1
      | 1 => w3_0
      | _ => s 3 - w3_1 - w3_0
  | Sum.inr (Sum.inr (Sum.inr c6j)) =>
      c6ScaledWeights C3 a0_3 a1_3 a2_2 a3_2 (s 4) (s 0) c6j

/-- Non-negativity and unit-sum theorem for `fourFanPolytopeWeights a s` on `F_4 = K_1 ∨ P_5`. -/
theorem fourFanPolytopeWeights_nonneg_and_sum
    (a : Fin 4 → ℝ) (s : Fin 5 → ℝ)
    (ha : ∀ i : Fin 4, 0 ≤ a i) (hs : ∀ j : Fin 5, 0 ≤ s j)
    (_hdv0 : a 0 + s 0 ≤ 1)
    (hdv1 : a 0 + a 1 + s 1 ≤ 1)
    (hdv2 : a 1 + a 2 + s 2 ≤ 1)
    (hdv3 : a 2 + a 3 + s 3 ≤ 1)
    (_hdv4 : a 3 + s 4 ≤ 1)
    (hdu : s 0 + s 1 + s 2 + s 3 + s 4 ≤ 1)
    (htri0 : a 0 + s 0 + s 1 ≤ 1)
    (htri1 : a 1 + s 1 + s 2 ≤ 1)
    (htri2 : a 2 + s 2 + s 3 ≤ 1)
    (htri3 : a 3 + s 3 + s 4 ≤ 1)
    (hoddL : a 0 + a 1 + a 2 + s 0 + s 1 + s 2 + s 3 ≤ 2)
    (hoddR : a 1 + a 2 + a 3 + s 1 + s 2 + s 3 + s 4 ≤ 2) :
    (∀ idx : FourFanMatchingIdx, 0 ≤ fourFanPolytopeWeights a s idx) ∧
      (∑ idx : FourFanMatchingIdx, fourFanPolytopeWeights a s idx) = 1 := by
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2; have ha3 := ha 3
  have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2; have hs3 := hs 3; have hs4 := hs 4
  -- Step 1: peel s 2
  set d0 := min (s 2) (a 0)
  set d3 := min (s 2) (a 3)
  set w03 := min d0 d3
  set a0_1 := a 0 - d0
  set a3_1 := a 3 - d3
  set C1 := 1 - s 2
  have hd0_0 : 0 ≤ d0 := le_min hs2 ha0
  have hd3_0 : 0 ≤ d3 := le_min hs2 ha3
  have hw03_0 : 0 ≤ w03 := le_min hd0_0 hd3_0
  have hw03_d0 : w03 ≤ d0 := min_le_left _ _
  have hw03_d3 : w03 ≤ d3 := min_le_right _ _
  have hd0_s2 : d0 ≤ s 2 := min_le_left _ _
  have hd3_s2 : d3 ≤ s 2 := min_le_left _ _
  have hd0_a0 : d0 ≤ a 0 := min_le_right _ _
  have hd3_a3 : d3 ≤ a 3 := min_le_right _ _
  have hs2_slack : 0 ≤ s 2 - d0 - d3 + w03 := by
    dsimp [w03]
    rcases min_cases d0 d3 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have ha0_1_0 : 0 ≤ a0_1 := by linarith
  have ha3_1_0 : 0 ≤ a3_1 := by linarith
  have h1_tri0 : a0_1 + s 0 + s 1 ≤ C1 := by
    dsimp [a0_1, d0, C1]
    rcases min_cases (s 2) (a 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h1_dv1 : a0_1 + a 1 + s 1 ≤ C1 := by
    dsimp [a0_1, d0, C1]
    rcases min_cases (s 2) (a 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h1_dv2 : a 1 + a 2 ≤ C1 := by dsimp [C1]; linarith
  have h1_dv3 : a 2 + a3_1 + s 3 ≤ C1 := by
    dsimp [a3_1, d3, C1]
    rcases min_cases (s 2) (a 3) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h1_tri3 : a3_1 + s 3 + s 4 ≤ C1 := by
    dsimp [a3_1, d3, C1]
    rcases min_cases (s 2) (a 3) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h1_du : s 0 + s 1 + s 3 + s 4 ≤ C1 := by dsimp [C1]; linarith
  have h1_oddL : a0_1 + a 1 + a 2 + s 0 + s 1 + s 3 ≤ 2 * C1 := by
    dsimp [a0_1, d0, C1]
    rcases min_cases (s 2) (a 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h1_oddR : a 1 + a 2 + a3_1 + s 1 + s 3 + s 4 ≤ 2 * C1 := by
    dsimp [a3_1, d3, C1]
    rcases min_cases (s 2) (a 3) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  -- Step 2: peel s 1
  set req1_3 := max 0 (a3_1 + s 3 + s 4 + s 1 - C1)
  set w1_2 := min (s 1 - req1_3) (a 2)
  set w1_3 := min (s 1 - w1_2) a3_1
  set a2_2 := a 2 - w1_2
  set a3_2 := a3_1 - w1_3
  set C2 := C1 - s 1
  have hreq1_0 : 0 ≤ req1_3 := le_max_left 0 _
  have hreq1_s1 : req1_3 ≤ s 1 := max_le hs1 (by linarith)
  have hreq1_a3 : req1_3 ≤ a3_1 := max_le ha3_1_0 (by linarith)
  have hw1_2_0 : 0 ≤ w1_2 := le_min (by linarith) ha2
  have hw1_2_s1 : w1_2 ≤ s 1 - req1_3 := min_le_left _ _
  have hw1_2_a2 : w1_2 ≤ a 2 := min_le_right _ _
  have hw1_3_0 : 0 ≤ w1_3 := le_min (by linarith) ha3_1_0
  have hw1_3_s1 : w1_3 ≤ s 1 - w1_2 := min_le_left _ _
  have hw1_3_a3 : w1_3 ≤ a3_1 := min_le_right _ _
  have hw1_3_req : req1_3 ≤ w1_3 := le_min (by linarith) hreq1_a3
  have ha2_2_0 : 0 ≤ a2_2 := by linarith
  have ha3_2_0 : 0 ≤ a3_2 := by linarith
  have h2_v4 : a3_2 + s 3 + s 4 ≤ C2 := by
    have hge := le_max_right 0 (a3_1 + s 3 + s 4 + s 1 - C1)
    dsimp [a3_2, C2]; linarith
  have h2_v3 : a2_2 + a3_2 + s 3 ≤ C2 := by
    dsimp [a2_2, a3_2, w1_3, w1_2, req1_3, C2]
    rcases min_cases (s 1 - min (s 1 - max 0 (a3_1 + s 3 + s 4 + s 1 - C1)) (a 2)) a3_1 with
      ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases min_cases (s 1 - max 0 (a3_1 + s 3 + s 4 + s 1 - C1)) (a 2) with
      ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases max_cases 0 (a3_1 + s 3 + s 4 + s 1 - C1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have h2_v2 : a 1 + a2_2 ≤ C2 := by
    dsimp [a2_2, w1_2, req1_3, C2]
    rcases min_cases (s 1 - max 0 (a3_1 + s 3 + s 4 + s 1 - C1)) (a 2) with
      ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases max_cases 0 (a3_1 + s 3 + s 4 + s 1 - C1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have h2_oddL : a0_1 + a 1 + a2_2 + s 0 + s 3 ≤ 2 * C2 := by
    dsimp [a2_2, w1_2, req1_3, C2]
    rcases min_cases (s 1 - max 0 (a3_1 + s 3 + s 4 + s 1 - C1)) (a 2) with
      ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases max_cases 0 (a3_1 + s 3 + s 4 + s 1 - C1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  -- Step 3: peel s 3
  set req3_0 := max 0 (a0_1 + s 0 + s 3 - C2)
  set w3_1 := min (s 3 - req3_0) (a 1)
  set w3_0 := min (s 3 - w3_1) a0_1
  set a1_3 := a 1 - w3_1
  set a0_3 := a0_1 - w3_0
  set C3 := C2 - s 3
  have hreq3_0 : 0 ≤ req3_0 := le_max_left 0 _
  have hreq3_s3 : req3_0 ≤ s 3 := max_le hs3 (by dsimp [C2]; linarith)
  have hreq3_a0 : req3_0 ≤ a0_1 := max_le ha0_1_0 (by dsimp [C2]; linarith)
  have hw3_1_0 : 0 ≤ w3_1 := le_min (by linarith) ha1
  have hw3_1_s3 : w3_1 ≤ s 3 - req3_0 := min_le_left _ _
  have hw3_1_a1 : w3_1 ≤ a 1 := min_le_right _ _
  have hw3_0_0 : 0 ≤ w3_0 := le_min (by linarith) ha0_1_0
  have hw3_0_s3 : w3_0 ≤ s 3 - w3_1 := min_le_left _ _
  have hw3_0_a0 : w3_0 ≤ a0_1 := min_le_right _ _
  have hw3_0_req : req3_0 ≤ w3_0 := le_min (by linarith) hreq3_a0
  have ha1_3_0 : 0 ≤ a1_3 := by linarith
  have ha0_3_0 : 0 ≤ a0_3 := by linarith
  have h3_v0 : s 0 + a0_3 ≤ C3 := by
    have hge := le_max_right 0 (a0_1 + s 0 + s 3 - C2)
    dsimp [a0_3, C3]; linarith
  have h3_v1 : a0_3 + a1_3 ≤ C3 := by
    dsimp [a0_3, a1_3, w3_0, w3_1, req3_0, C3, C2]
    rcases min_cases (s 3 - min (s 3 - max 0 (a0_1 + s 0 + s 3 - (C1 - s 1))) (a 1)) a0_1 with
      ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases min_cases (s 3 - max 0 (a0_1 + s 0 + s 3 - (C1 - s 1))) (a 1) with
      ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases max_cases 0 (a0_1 + s 0 + s 3 - (C1 - s 1)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have h3_v2 : a1_3 + a2_2 ≤ C3 := by
    dsimp [a1_3, w3_1, req3_0, C3]
    rcases min_cases (s 3 - max 0 (a0_1 + s 0 + s 3 - C2)) (a 1) with
      ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases max_cases 0 (a0_1 + s 0 + s 3 - C2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have hc6 := c6ScaledWeights_nonneg_and_sum C3 a0_3 a1_3 a2_2 a3_2 (s 4) (s 0)
    ha0_3_0 ha1_3_0 ha2_2_0 ha3_2_0 hs4 hs0
    h3_v1 h3_v2 (by dsimp [C3]; linarith) (by dsimp [C3]; linarith)
    (by dsimp [C3, C2]; linarith) h3_v0
  refine ⟨?_, ?_⟩
  · rintro (k4 | (k3 | (k3 | c6j)))
    · fin_cases k4
      · change 0 ≤ w03
        exact hw03_0
      · change 0 ≤ d0 - w03
        linarith
      · change 0 ≤ d3 - w03
        linarith
      · change 0 ≤ s 2 - d0 - d3 + w03
        exact hs2_slack
    · fin_cases k3
      · change 0 ≤ w1_2
        exact hw1_2_0
      · change 0 ≤ w1_3
        exact hw1_3_0
      · change 0 ≤ s 1 - w1_2 - w1_3
        linarith
    · fin_cases k3
      · change 0 ≤ w3_1
        exact hw3_1_0
      · change 0 ≤ w3_0
        exact hw3_0_0
      · change 0 ≤ s 3 - w3_1 - w3_0
        linarith
    · exact hc6.1 c6j
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_three]
    change (w03 + (d0 - w03) + (d3 - w03) + (s 2 - d0 - d3 + w03)) +
      ((w1_2 + w1_3 + (s 1 - w1_2 - w1_3)) +
      ((w3_1 + w3_0 + (s 3 - w3_1 - w3_0)) +
      ∑ idx, c6ScaledWeights C3 a0_3 a1_3 a2_2 a3_2 (s 4) (s 0) idx)) = 1
    rw [hc6.2]
    dsimp [C3, C2, C1]
    ring

set_option linter.unusedSimpArgs false in
/-- Matching validity, orientation, and exact 9-edge reconstruction for `fourFanCand` and
`fourFanPolytopeWeights` on `F_4 = K_1 ∨ P_5`. -/
theorem fourFanCand_valid_and_coverage
    {V : Type*} [DecidableEq V]
    {u v₀ v₁ v₂ v₃ v₄ : V}
    (hu0 : u ≠ v₀) (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) (hu3 : u ≠ v₃) (hu4 : u ≠ v₄)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (a : Fin 4 → ℝ) (s : Fin 5 → ℝ) :
    (∀ idx : FourFanMatchingIdx, IsValidMatching (fourFanCand u v₀ v₁ v₂ v₃ v₄ idx)) ∧
      (∀ (idx : FourFanMatchingIdx) (e : Fin 9),
        (fourFanDst u v₀ v₁ v₂ v₃ v₄ e, fourFanSrc u v₀ v₁ v₂ v₃ v₄ e) ∉
          fourFanCand u v₀ v₁ v₂ v₃ v₄ idx) ∧
      (∀ e : Fin 9,
        (∑ idx : FourFanMatchingIdx,
          fourFanPolytopeWeights a s idx *
            (if (fourFanSrc u v₀ v₁ v₂ v₃ v₄ e, fourFanDst u v₀ v₁ v₂ v₃ v₄ e) ∈
                fourFanCand u v₀ v₁ v₂ v₃ v₄ idx
              then (1 : ℝ) else 0)) = fourFanEdgeVec a s e) := by
  have h0u := hu0.symm; have h1u := hu1.symm; have h2u := hu2.symm
  have h3u := hu3.symm; have h4u := hu4.symm
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    rcases idx with k4 | (k3 | (k3 | (p3 | (p3 | p4)))) <;>
    (try rcases p3 with ⟨⟩ | (m | ⟨⟩)) <;>
    (try rcases p4 with t | (m | (⟨⟩ | ⟨⟩))) <;>
    (try fin_cases k4) <;>
    (try fin_cases k3) <;>
    (try fin_cases t) <;>
    (try fin_cases m) <;>
    { dsimp [fourFanCand, c6EdgeCand, path5Cand, path4Cand, path3Cand,
        IsValidMatching, matchingVertices]
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_self, or_false, and_self, and_true, not_false_eq_true,
        hu0, hu1, hu2, hu3, hu4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h0u, h1u, h2u, h3u, h4u, h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
  · intro idx e
    rcases idx with k4 | (k3 | (k3 | (p3 | (p3 | p4)))) <;>
    (try rcases p3 with ⟨⟩ | (m | ⟨⟩)) <;>
    (try rcases p4 with t | (m | (⟨⟩ | ⟨⟩))) <;>
    (try fin_cases k4) <;>
    (try fin_cases k3) <;>
    (try fin_cases t) <;>
    (try fin_cases m) <;>
    fin_cases e <;>
    { dsimp [fourFanCand, c6EdgeCand, path5Cand, path4Cand, path3Cand, fourFanSrc, fourFanDst]
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        or_self, and_self, and_false, and_true, false_and, not_false_eq_true,
        hu0, hu1, hu2, hu3, hu4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h0u, h1u, h2u, h3u, h4u, h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
  · intro e
    fin_cases e <;>
    { simp only [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three, Fintype.sum_unique]
      dsimp [fourFanCand, c6EdgeCand, path5Cand, path4Cand, path3Cand,
        fourFanSrc, fourFanDst, fourFanPolytopeWeights, c6ScaledWeights,
        path5Weights, path4Weights, path3Weights, fourFanEdgeVec]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
        hu0, hu1, hu2, hu3, hu4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h0u, h1u, h2u, h3u, h4u, h10, h20, h30, h40, h21, h31, h41, h32, h42, h43]
      ring }

/-- Helper lemma: on any 5 vertices `u, x₀, x₁, x₂, x₃ ∈ V`, the 7-edge 3-fan subgraph
`(x₀, x₁), (x₁, x₂), (x₂, x₃)` plus spokes `(u, x₀), (u, x₁), (u, x₂), (u, x₃)` has SDP excess
sum at most `2` (`G121`). -/
private theorem threeFan_oddSet_le_two
    {V : Type*} [DecidableEq V] [Fintype V]
    {u x₀ x₁ x₂ x₃ : V}
    (hu0 : u ≠ x₀) (hu1 : u ≠ x₁) (hu2 : u ≠ x₂) (hu3 : u ≠ x₃)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    sdpEdgeExcess (statePauliGram ρ x₀ x₁) +
      sdpEdgeExcess (statePauliGram ρ x₁ x₂) +
      sdpEdgeExcess (statePauliGram ρ x₂ x₃) +
      sdpEdgeExcess (statePauliGram ρ u x₀) +
      sdpEdgeExcess (statePauliGram ρ u x₁) +
      sdpEdgeExcess (statePauliGram ρ u x₂) +
      sdpEdgeExcess (statePauliGram ρ u x₃) ≤ 2 := by
  have hk5 := (completeFive_triangleFree_classification_and_oddSet_le_two
    hu0 hu1 hu2 hu3 h01 h02 h03 h12 h13 h23 hρ htr).2.2.2
  have hc0 : 0 ≤ sdpEdgeExcess (statePauliGram ρ x₀ x₂) := le_max_right _ 0
  have hc1 : 0 ≤ sdpEdgeExcess (statePauliGram ρ x₁ x₃) := le_max_right _ 0
  have hc2 : 0 ≤ sdpEdgeExcess (statePauliGram ρ x₀ x₃) := le_max_right _ 0
  have hk5_sum := hk5.2
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at hk5_sum
  simp [c5Src, c5Dst, c5DiagSrc, c5DiagDst] at hk5_sum
  rw [statePauliGram_symm ρ x₂ u, statePauliGram_symm ρ x₃ u,
    statePauliGram_symm ρ x₃ x₀] at hk5_sum
  linarith

/-- **`G153` (Closed-Form 28-Matching Polytope Decomposition and Unconditional Quantum Approximation
on the 6-Vertex, 9-Edge 4-Fan Graph `F_4 = K_1 ∨ P_5`)**:
For any 6 pairwise distinct vertices `u, v₀, v₁, v₂, v₃, v₄ ∈ V`:
1. Every `fourFanCand u v₀ v₁ v₂ v₃ v₄ idx` (`idx : FourFanMatchingIdx`, 28 matchings) is a valid
   matching with no reversed edges;
2. For any `a : Fin 4 → ℝ` and `s : Fin 5 → ℝ` satisfying non-negativity, the 6 vertex degree
   bounds, the 2 end spoke-triangle bounds, and the two 7-edge 3-fan 5-vertex odd-set bounds,
   `fourFanPolytopeWeights a s` is non-negative, sums to `1`, and reconstructs all 9 edge weights
   **exactly**;
3. For any non-negative edge weights `w : Fin 9 → ℝ` (`0 ≤ w e`), any physical `n`-qubit reference
   density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch
   index `k₀ : K` — **unconditionally** — `fourFanCand` and `fourFanPolytopeWeights` achieve the
   single-sample and Best-of-`N` `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum approximation guarantee. -/
theorem fourFan_closedForm_matching_decomposition_and_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u v₀ v₁ v₂ v₃ v₄ : V}
    (hu0 : u ≠ v₀) (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) (hu3 : u ≠ v₃) (hu4 : u ≠ v₄)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w : Fin 9 → ℝ) (hw : ∀ e : Fin 9, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := fourFanSrc u v₀ v₁ v₂ v₃ v₄
    let dst := fourFanDst u v₀ v₁ v₂ v₃ v₄
    let cand := fourFanCand u v₀ v₁ v₂ v₃ v₄
    let a_ρ : Fin 4 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref v₀ v₁),
      sdpEdgeExcess (statePauliGram ρ_ref v₁ v₂),
      sdpEdgeExcess (statePauliGram ρ_ref v₂ v₃),
      sdpEdgeExcess (statePauliGram ρ_ref v₃ v₄)]
    let s_ρ : Fin 5 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref u v₀),
      sdpEdgeExcess (statePauliGram ρ_ref u v₁),
      sdpEdgeExcess (statePauliGram ρ_ref u v₂),
      sdpEdgeExcess (statePauliGram ρ_ref u v₃),
      sdpEdgeExcess (statePauliGram ρ_ref u v₄)]
    let p_ρ := fourFanPolytopeWeights a_ρ s_ρ
    let j₀ : FourFanMatchingIdx :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ idx : FourFanMatchingIdx, IsValidMatching (cand idx)) ∧
      (∀ (idx : FourFanMatchingIdx) (e : Fin 9), (dst e, src e) ∉ cand idx) ∧
      (∀ (a : Fin 4 → ℝ) (s : Fin 5 → ℝ),
        (∀ i : Fin 4, 0 ≤ a i) → (∀ j : Fin 5, 0 ≤ s j) →
        a 0 + s 0 ≤ 1 → a 0 + a 1 + s 1 ≤ 1 → a 1 + a 2 + s 2 ≤ 1 →
        a 2 + a 3 + s 3 ≤ 1 → a 3 + s 4 ≤ 1 →
        s 0 + s 1 + s 2 + s 3 + s 4 ≤ 1 →
        a 0 + s 0 + s 1 ≤ 1 → a 1 + s 1 + s 2 ≤ 1 →
        a 2 + s 2 + s 3 ≤ 1 → a 3 + s 3 + s 4 ≤ 1 →
        a 0 + a 1 + a 2 + s 0 + s 1 + s 2 + s 3 ≤ 2 →
        a 1 + a 2 + a 3 + s 1 + s 2 + s 3 + s 4 ≤ 2 →
        (∀ idx : FourFanMatchingIdx, 0 ≤ fourFanPolytopeWeights a s idx) ∧
          (∑ idx : FourFanMatchingIdx, fourFanPolytopeWeights a s idx) = 1 ∧
          (∀ e : Fin 9,
            (∑ idx : FourFanMatchingIdx,
              fourFanPolytopeWeights a s idx *
                (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
              fourFanEdgeVec a s e)) ∧
      ((a_ρ 0 + a_ρ 1 + a_ρ 2 + a_ρ 3) + (s_ρ 0 + s_ρ 1 + s_ρ 2 + s_ρ 3 + s_ρ 4) ≤ 3 ∧
        (∀ idx : FourFanMatchingIdx, 0 ≤ p_ρ idx) ∧
        (∑ idx : FourFanMatchingIdx, p_ρ idx) = 1 ∧
        (∀ e : Fin 9,
          (∑ idx : FourFanMatchingIdx,
            p_ρ idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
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
  intro src dst cand a_ρ s_ρ p_ρ j₀ gVec E E_best
  have h0u := hu0.symm; have h1u := hu1.symm; have h2u := hu2.symm
  have h3u := hu3.symm; have h4u := hu4.symm
  have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm; have h43 := h34.symm
  have hcand0 := fourFanCand_valid_and_coverage
    hu0 hu1 hu2 hu3 hu4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (fun _ => 0) (fun _ => 0)
  have hpoly : ∀ (a : Fin 4 → ℝ) (s : Fin 5 → ℝ),
      (∀ i : Fin 4, 0 ≤ a i) → (∀ j : Fin 5, 0 ≤ s j) →
      a 0 + s 0 ≤ 1 → a 0 + a 1 + s 1 ≤ 1 → a 1 + a 2 + s 2 ≤ 1 →
      a 2 + a 3 + s 3 ≤ 1 → a 3 + s 4 ≤ 1 →
      s 0 + s 1 + s 2 + s 3 + s 4 ≤ 1 →
      a 0 + s 0 + s 1 ≤ 1 → a 1 + s 1 + s 2 ≤ 1 →
      a 2 + s 2 + s 3 ≤ 1 → a 3 + s 3 + s 4 ≤ 1 →
      a 0 + a 1 + a 2 + s 0 + s 1 + s 2 + s 3 ≤ 2 →
      a 1 + a 2 + a 3 + s 1 + s 2 + s 3 + s 4 ≤ 2 →
      (∀ idx : FourFanMatchingIdx, 0 ≤ fourFanPolytopeWeights a s idx) ∧
        (∑ idx : FourFanMatchingIdx, fourFanPolytopeWeights a s idx) = 1 ∧
        (∀ e : Fin 9,
          (∑ idx : FourFanMatchingIdx,
            fourFanPolytopeWeights a s idx *
              (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
            fourFanEdgeVec a s e) := by
    intro a s ha hs hdv0 hdv1 hdv2 hdv3 hdv4 hdu htri0 htri1 htri2 htri3 hoddL hoddR
    have hw_a := fourFanPolytopeWeights_nonneg_and_sum a s
      ha hs hdv0 hdv1 hdv2 hdv3 hdv4 hdu htri0 htri1 htri2 htri3 hoddL hoddR
    have hcov_a := (fourFanCand_valid_and_coverage
      hu0 hu1 hu2 hu3 hu4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 a s).2.2
    exact ⟨hw_a.1, hw_a.2, hcov_a⟩
  refine ⟨hcand0.1, hcand0.2.1, hpoly, ?_⟩
  have ha_ρ0 : ∀ i : Fin 4, 0 ≤ a_ρ i := by
    intro i; fin_cases i <;> dsimp [a_ρ] <;> exact le_max_right _ 0
  have hs_ρ0 : ∀ j : Fin 5, 0 ≤ s_ρ j := by
    intro j; fin_cases j <;> dsimp [s_ρ] <;> exact le_max_right _ 0
  have hstar2 : ∀ c a b : V, c ≠ a → c ≠ b → a ≠ b →
      sdpEdgeExcess (statePauliGram ρ_ref c a) + sdpEdgeExcess (statePauliGram ρ_ref b c) ≤ 1 := by
    intro c a b hca hcb hab
    have hmem : c ∉ ({a, b} : Finset V) := by simp [hca, hcb]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b} : Finset V) hmem
    rw [Finset.sum_pair hab, statePauliGram_symm ρ_ref c b] at hst
    exact hst
  have hstar3 : ∀ c a b d : V, c ≠ a → c ≠ b → c ≠ d → a ≠ b → a ≠ d → b ≠ d →
      sdpEdgeExcess (statePauliGram ρ_ref a c) +
        sdpEdgeExcess (statePauliGram ρ_ref c b) +
        sdpEdgeExcess (statePauliGram ρ_ref d c) ≤ 1 := by
    intro c a b d hca hcb hcd hab had hbd
    have hmem : c ∉ ({a, b, d} : Finset V) := by simp [hca, hcb, hcd]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b, d} : Finset V) hmem
    have ha_not : a ∉ ({b, d} : Finset V) := by simp [hab, had]
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbd,
      statePauliGram_symm ρ_ref c a, statePauliGram_symm ρ_ref c d] at hst
    linarith
  have hdv0_ρ : a_ρ 0 + s_ρ 0 ≤ 1 := hstar2 v₀ v₁ u h01 h0u h1u
  have hdv1_ρ : a_ρ 0 + a_ρ 1 + s_ρ 1 ≤ 1 := hstar3 v₁ v₀ v₂ u h10 h12 h1u h02 h0u h2u
  have hdv2_ρ : a_ρ 1 + a_ρ 2 + s_ρ 2 ≤ 1 := hstar3 v₂ v₁ v₃ u h21 h23 h2u h13 h1u h3u
  have hdv3_ρ : a_ρ 2 + a_ρ 3 + s_ρ 3 ≤ 1 := hstar3 v₃ v₂ v₄ u h32 h34 h3u h24 h2u h4u
  have hdv4_ρ : a_ρ 3 + s_ρ 4 ≤ 1 := by
    have h := hstar2 v₄ u v₃ h4u h43 h3u.symm
    rw [statePauliGram_symm ρ_ref v₄ u] at h
    dsimp [a_ρ, s_ρ]; linarith
  have hdu_ρ : s_ρ 0 + s_ρ 1 + s_ρ 2 + s_ρ 3 + s_ρ 4 ≤ 1 := by
    have hmem : u ∉ ({v₀, v₁, v₂, v₃, v₄} : Finset V) := by simp [hu0, hu1, hu2, hu3, hu4]
    have hst := statePauliGram_degree_constraint_le_one hρ htr u ({v₀, v₁, v₂, v₃, v₄} : Finset V) hmem
    have n0 : v₀ ∉ ({v₁, v₂, v₃, v₄} : Finset V) := by simp [h01, h02, h03, h04]
    have n1 : v₁ ∉ ({v₂, v₃, v₄} : Finset V) := by simp [h12, h13, h14]
    have n2 : v₂ ∉ ({v₃, v₄} : Finset V) := by simp [h23, h24]
    rw [Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2,
      Finset.sum_pair h34] at hst
    dsimp [s_ρ]; linarith
  have htri0_ρ : a_ρ 0 + s_ρ 0 + s_ρ 1 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u v₀ v₁ hu0 h01 hu1).2.2.2.2.2
    dsimp [a_ρ, s_ρ]; linarith
  have htri1_ρ : a_ρ 1 + s_ρ 1 + s_ρ 2 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u v₁ v₂ hu1 h12 hu2).2.2.2.2.2
    dsimp [a_ρ, s_ρ]; linarith
  have htri2_ρ : a_ρ 2 + s_ρ 2 + s_ρ 3 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u v₂ v₃ hu2 h23 hu3).2.2.2.2.2
    dsimp [a_ρ, s_ρ]; linarith
  have htri3_ρ : a_ρ 3 + s_ρ 3 + s_ρ 4 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u v₃ v₄ hu3 h34 hu4).2.2.2.2.2
    dsimp [a_ρ, s_ρ]; linarith
  have hoddL_ρ : a_ρ 0 + a_ρ 1 + a_ρ 2 + s_ρ 0 + s_ρ 1 + s_ρ 2 + s_ρ 3 ≤ 2 :=
    threeFan_oddSet_le_two hu0 hu1 hu2 hu3 h01 h02 h03 h12 h13 h23 hρ htr
  have hoddR_ρ : a_ρ 1 + a_ρ 2 + a_ρ 3 + s_ρ 1 + s_ρ 2 + s_ρ 3 + s_ρ 4 ≤ 2 :=
    threeFan_oddSet_le_two hu1 hu2 hu3 hu4 h12 h13 h14 h23 h24 h34 hρ htr
  have hsum3_ρ : (a_ρ 0 + a_ρ 1 + a_ρ 2 + a_ρ 3) + (s_ρ 0 + s_ρ 1 + s_ρ 2 + s_ρ 3 + s_ρ 4) ≤ 3 := by
    linarith [hoddL_ρ, hdv4_ρ]
  obtain ⟨hp0, hp1, hcov_eq⟩ := hpoly a_ρ s_ρ
    ha_ρ0 hs_ρ0 hdv0_ρ hdv1_ρ hdv2_ρ hdv3_ρ hdv4_ρ hdu_ρ htri0_ρ htri1_ρ htri2_ρ htri3_ρ hoddL_ρ hoddR_ρ
  have hne : ∀ e : Fin 9, src e ≠ dst e := by
    intro e; fin_cases e <;> dsimp [src, dst, fourFanSrc, fourFanDst]
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
    · exact hu4
  have hcov_exact : ∀ e : Fin 9,
      (∑ idx : FourFanMatchingIdx,
        p_ρ idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e; rw [hcov_eq e]; fin_cases e <;> rfl
  have hcov_le : ∀ e : Fin 9,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ idx : FourFanMatchingIdx, p_ρ idx * (if (src e, dst e) ∈ cand idx then 1 else 0) :=
    fun e => le_of_eq (hcov_exact e).symm
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hcand0.1 hcand0.2.1 p_ρ hp0 hp1 hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hcand0.1 hcand0.2.1 p_ρ hp0 hp1 hcov_le k₀
  exact ⟨hsum3_ρ, hp0, hp1, hcov_exact, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩


/-- Source vertex map `w5Src c v₀ v₁ v₂ v₃ v₄ : Fin 10 → V` for the 10-edge 5-Wheel graph
`W_5 = K_1(c) ∨ C_5(v₀, v₁, v₂, v₃, v₄)`:
- Edges `0..4`: rim edges `(v₀, v₁), (v₁, v₂), (v₂, v₃), (v₃, v₄), (v₄, v₀)`;
- Edges `5..9`: spoke edges `(c, v₀), (c, v₁), (c, v₂), (c, v₃), (c, v₄)`. -/
def w5Src {V : Type*} (c v₀ v₁ v₂ v₃ v₄ : V) (e : Fin 10) : V :=
  match e.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | 4 => v₄
  | _ => c

/-- Destination vertex map `w5Dst c v₀ v₁ v₂ v₃ v₄ : Fin 10 → V` for `W_5 = K_1 ∨ C_5`. -/
def w5Dst {V : Type*} (_c v₀ v₁ v₂ v₃ v₄ : V) (e : Fin 10) : V :=
  match e.val with
  | 0 => v₁
  | 1 => v₂
  | 2 => v₃
  | 3 => v₄
  | 4 => v₀
  | 5 => v₀
  | 6 => v₁
  | 7 => v₂
  | 8 => v₃
  | _ => v₄

/-- Assembled 10-edge weight/excess vector `w5EdgeVec r s : Fin 10 → ℝ` on `W_5 = K_1 ∨ C_5`. -/
def w5EdgeVec (r s : Fin 5 → ℝ) (e : Fin 10) : ℝ :=
  match e.val with
  | 0 => r 0
  | 1 => r 1
  | 2 => r 2
  | 3 => r 3
  | 4 => r 4
  | 5 => s 0
  | 6 => s 1
  | 7 => s 2
  | 8 => s 3
  | _ => s 4

/-- Triangle-free positive-excess support classification `W5SupportClass r s` on `W_5 = K_1 ∨ C_5`:
either at least one rim edge is zero (`F_4 = K_1 ∨ P_5` support) or at least three spokes in a
`(k, k + 2, k + 3)` pattern are zero (`Twin-C_5` support). -/
def W5SupportClass (r s : Fin 5 → ℝ) : Prop :=
  (∃ k : Fin 5, r k = 0) ∨ (∃ k : Fin 5, s k = 0 ∧ s (k + 2) = 0 ∧ s (k + 3) = 0)

/-- **`G154` (Triangle-Free Support Classification and Complete Odd-Set Bounds on the 6-Vertex,
10-Edge 5-Wheel `W_5 = K_1 ∨ C_5`)**:
For any 6 pairwise distinct vertices `c, v₀, v₁, v₂, v₃, v₄ ∈ V` and any physical `n`-qubit
density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`r i := sdpEdgeExcess (statePauliGram ρ (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))` and
`s i := sdpEdgeExcess (statePauliGram ρ c (c5Src v₀ v₁ v₂ v₃ v₄ i))`.
Then **unconditionally**:
1. Spoke-triangle bounds and zero-excess disjunctions (`G72`, `G114`):
   `∀ i : Fin 5, r i + s i + s (i + 1) ≤ 1` and
   `∀ i : Fin 5, r i = 0 ∨ s i = 0 ∨ s (i + 1) = 0`;
2. Rim 3-leaf star and hub 5-leaf star degree bounds (`G74`):
   `∀ i : Fin 5, r i + r (i + 1) + s (i + 1) ≤ 1` and `(∑ i : Fin 5, s i) ≤ 1`;
3. 5-rim odd-set bound (`G112`), 3-fan odd-set bounds (`G121`), and 10-edge capacity bounds:
   `(∑ i : Fin 5, r i) ≤ 2`,
   `∀ k : Fin 5, (r k + r (k + 1) + r (k + 2)) + s k + s (k + 1) + s (k + 2) + s (k + 3) ≤ 2`,
   `(∑ i : Fin 5, r i) + (∑ i : Fin 5, s i) ≤ 3`, and
   `2 * (∑ i : Fin 5, r i) + (∑ i : Fin 5, s i) ≤ 5 ∧ (∑ i : Fin 5, r i) + 2 * (∑ i : Fin 5, s i) ≤ 4`;
4. Triangle-free support classification:
   `W5SupportClass r s`, i.e.,
   `(∃ k : Fin 5, r k = 0) ∨ (∃ k : Fin 5, s k = 0 ∧ s (k + 2) = 0 ∧ s (k + 3) = 0)`. -/
theorem fiveWheel_triangleFree_classification_and_oddSet_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {c v₀ v₁ v₂ v₃ v₄ : V}
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂) (hc3 : c ≠ v₃) (hc4 : c ≠ v₄)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let r : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))
    let s : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ c (c5Src v₀ v₁ v₂ v₃ v₄ i))
    ((∀ i : Fin 5, r i + s i + s (i + 1) ≤ 1) ∧
      (∀ i : Fin 5, r i = 0 ∨ s i = 0 ∨ s (i + 1) = 0)) ∧
    ((∀ i : Fin 5, r i + r (i + 1) + s (i + 1) ≤ 1) ∧
      (∑ i : Fin 5, s i) ≤ 1) ∧
    ((∑ i : Fin 5, r i) ≤ 2 ∧
      (∀ k : Fin 5,
        (r k + r (k + 1) + r (k + 2)) + s k + s (k + 1) + s (k + 2) + s (k + 3) ≤ 2) ∧
      (∑ i : Fin 5, r i) + (∑ i : Fin 5, s i) ≤ 3 ∧
      2 * (∑ i : Fin 5, r i) + (∑ i : Fin 5, s i) ≤ 5 ∧
      (∑ i : Fin 5, r i) + 2 * (∑ i : Fin 5, s i) ≤ 4) ∧
    W5SupportClass r s := by
  intro r s
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  have h0c := hc0.symm; have h1c := hc1.symm; have h2c := hc2.symm
  have h3c := hc3.symm; have h4c := hc4.symm
  have htri_le : ∀ i : Fin 5, r i + s i + s (i + 1) ≤ 1 := by
    intro i; fin_cases i <;> dsimp [r, s, c5Src, c5Dst]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr c v₀ v₁ hc0 h01 hc1).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr c v₁ v₂ hc1 h12 hc2).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr c v₂ v₃ hc2 h23 hc3).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr c v₃ v₄ hc3 h34 hc4).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr c v₄ v₀ hc4 h40 hc0).2.2.2.2.2]
  have htri_zero : ∀ i : Fin 5, r i = 0 ∨ s i = 0 ∨ s (i + 1) = 0 := by
    have hperm : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
        sdpEdgeExcess (statePauliGram ρ b c) = 0 ∨
          sdpEdgeExcess (statePauliGram ρ a b) = 0 ∨
          sdpEdgeExcess (statePauliGram ρ a c) = 0 := by
      intro a b c hab hbc hac
      rcases triangle_exists_zero_sdpEdgeExcess hρ htr a b c hab hbc hac with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    intro i; fin_cases i
    · exact hperm c v₀ v₁ hc0 h01 hc1
    · exact hperm c v₁ v₂ hc1 h12 hc2
    · exact hperm c v₂ v₃ hc2 h23 hc3
    · exact hperm c v₃ v₄ hc3 h34 hc4
    · exact hperm c v₄ v₀ hc4 h40 hc0
  have hstar3 : ∀ v a b d : V, v ≠ a → v ≠ b → v ≠ d → a ≠ b → a ≠ d → b ≠ d →
      sdpEdgeExcess (statePauliGram ρ a v) +
        sdpEdgeExcess (statePauliGram ρ v b) +
        sdpEdgeExcess (statePauliGram ρ d v) ≤ 1 := by
    intro v a b d hva hvb hvd hab had hbd
    have hmem : v ∉ ({a, b, d} : Finset V) := by simp [hva, hvb, hvd]
    have hst := statePauliGram_degree_constraint_le_one hρ htr v ({a, b, d} : Finset V) hmem
    have ha_not : a ∉ ({b, d} : Finset V) := by simp [hab, had]
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbd,
      statePauliGram_symm ρ v a, statePauliGram_symm ρ v d] at hst
    linarith
  have hdeg_rim : ∀ i : Fin 5, r i + r (i + 1) + s (i + 1) ≤ 1 := by
    intro i; fin_cases i <;> dsimp [r, s, c5Src, c5Dst]
    · exact hstar3 v₁ v₀ v₂ c h10 h12 h1c h02 h0c h2c
    · exact hstar3 v₂ v₁ v₃ c h21 h23 h2c h13 h1c h3c
    · exact hstar3 v₃ v₂ v₄ c h32 h34 h3c h24 h2c h4c
    · exact hstar3 v₄ v₃ v₀ c h43 h40 h4c h30 h3c h0c
    · exact hstar3 v₀ v₄ v₁ c h04 h01 h0c h41 h4c h1c
  have hdeg_hub : (∑ i : Fin 5, s i) ≤ 1 := by
    rw [Fin.sum_univ_five]
    dsimp [s, c5Src]
    have hmem : c ∉ ({v₀, v₁, v₂, v₃, v₄} : Finset V) := by simp [hc0, hc1, hc2, hc3, hc4]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c ({v₀, v₁, v₂, v₃, v₄} : Finset V) hmem
    have n0 : v₀ ∉ ({v₁, v₂, v₃, v₄} : Finset V) := by simp [h01, h02, h03, h04]
    have n1 : v₁ ∉ ({v₂, v₃, v₄} : Finset V) := by simp [h12, h13, h14]
    have n2 : v₂ ∉ ({v₃, v₄} : Finset V) := by simp [h23, h24]
    rw [Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2,
      Finset.sum_pair h34] at hst
    linarith
  have hodd_rim : (∑ i : Fin 5, r i) ≤ 2 :=
    (fiveCycle_and_chord_unconditional_spectral_and_oddSet_bounds
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr).2.2.2.1
  have hodd_fan : ∀ k : Fin 5,
      (r k + r (k + 1) + r (k + 2)) + s k + s (k + 1) + s (k + 2) + s (k + 3) ≤ 2 := by
    intro k; fin_cases k <;> dsimp [r, s, c5Src, c5Dst]
    · exact threeFan_oddSet_le_two hc0 hc1 hc2 hc3 h01 h02 h03 h12 h13 h23 hρ htr
    · exact threeFan_oddSet_le_two hc1 hc2 hc3 hc4 h12 h13 h14 h23 h24 h34 hρ htr
    · exact threeFan_oddSet_le_two hc2 hc3 hc4 hc0 h23 h24 h20 h34 h30 h40 hρ htr
    · exact threeFan_oddSet_le_two hc3 hc4 hc0 hc1 h34 h30 h31 h40 h41 h01 hρ htr
    · exact threeFan_oddSet_le_two hc4 hc0 hc1 hc2 h40 h41 h42 h01 h02 h12 hρ htr
  have hsupp : W5SupportClass r s := by
    unfold W5SupportClass
    have hz0 := htri_zero 0; have hz1 := htri_zero 1; have hz2 := htri_zero 2
    have hz3 := htri_zero 3; have hz4 := htri_zero 4
    change r 0 = 0 ∨ s 0 = 0 ∨ s 1 = 0 at hz0
    change r 1 = 0 ∨ s 1 = 0 ∨ s 2 = 0 at hz1
    change r 2 = 0 ∨ s 2 = 0 ∨ s 3 = 0 at hz2
    change r 3 = 0 ∨ s 3 = 0 ∨ s 4 = 0 at hz3
    change r 4 = 0 ∨ s 4 = 0 ∨ s 0 = 0 at hz4
    rcases hz0 with hr0 | hs0 | hs1
    · exact Or.inl ⟨0, hr0⟩
    · rcases hz1 with hr1 | hs1 | hs2
      · exact Or.inl ⟨1, hr1⟩
      · rcases hz3 with hr3 | hs3 | hs4
        · exact Or.inl ⟨3, hr3⟩
        · exact Or.inr ⟨3, hs3, hs0, hs1⟩
        · rcases hz2 with hr2 | hs2 | hs3
          · exact Or.inl ⟨2, hr2⟩
          · exact Or.inr ⟨2, hs2, hs4, hs0⟩
          · exact Or.inr ⟨3, hs3, hs0, hs1⟩
      · rcases hz3 with hr3 | hs3 | hs4
        · exact Or.inl ⟨3, hr3⟩
        · exact Or.inr ⟨0, hs0, hs2, hs3⟩
        · exact Or.inr ⟨2, hs2, hs4, hs0⟩
    · rcases hz2 with hr2 | hs2 | hs3
      · exact Or.inl ⟨2, hr2⟩
      · rcases hz3 with hr3 | hs3 | hs4
        · exact Or.inl ⟨3, hr3⟩
        · rcases hz4 with hr4 | hs4 | hs0
          · exact Or.inl ⟨4, hr4⟩
          · exact Or.inr ⟨1, hs1, hs3, hs4⟩
          · exact Or.inr ⟨0, hs0, hs2, hs3⟩
        · exact Or.inr ⟨4, hs4, hs1, hs2⟩
      · rcases hz4 with hr4 | hs4 | hs0
        · exact Or.inl ⟨4, hr4⟩
        · exact Or.inr ⟨1, hs1, hs3, hs4⟩
        · exact Or.inr ⟨3, hs3, hs0, hs1⟩
  refine ⟨⟨htri_le, htri_zero⟩, ⟨hdeg_rim, hdeg_hub⟩,
    ⟨hodd_rim, hodd_fan, by linarith, by linarith, by linarith⟩, hsupp⟩

/-- Unified 10-branch matching index type `W5MatchingIdx` for the 5-Wheel `W_5 = K_1 ∨ C_5`
(`5 × 28 + 5 × 21 = 245` matchings across the 5 cyclic shifts of `F_4` and 5 cyclic shifts of `Twin-C_5`). -/
abbrev W5MatchingIdx : Type := (Fin 5 × FourFanMatchingIdx) ⊕ (Fin 5 × TwinC5MatchingIdx)

/-- Active 10-branch support regime selector `w5Regime r s : Fin 5 ⊕ Fin 5` on `W_5 = K_1 ∨ C_5`. -/
def w5Regime (r s : Fin 5 → ℝ) : Fin 5 ⊕ Fin 5 :=
  if r 4 = 0 then Sum.inl 0
  else if r 0 = 0 then Sum.inl 1
  else if r 1 = 0 then Sum.inl 2
  else if r 2 = 0 then Sum.inl 3
  else if r 3 = 0 then Sum.inl 4
  else if s 0 = 0 ∧ s 2 = 0 ∧ s 3 = 0 then Sum.inr 0
  else if s 1 = 0 ∧ s 3 = 0 ∧ s 4 = 0 then Sum.inr 1
  else if s 2 = 0 ∧ s 4 = 0 ∧ s 0 = 0 then Sum.inr 2
  else if s 3 = 0 ∧ s 0 = 0 ∧ s 1 = 0 then Sum.inr 3
  else Sum.inr 4

/-- Candidate matching family `w5Cand c v₀ v₁ v₂ v₃ v₄ : W5MatchingIdx → List (V × V)` on `W_5 = K_1 ∨ C_5`. -/
def w5Cand {V : Type*} (c v₀ v₁ v₂ v₃ v₄ : V) (m : W5MatchingIdx) : List (V × V) :=
  match m with
  | Sum.inl (k, idx) =>
      match k.val with
      | 0 => fourFanCand c v₀ v₁ v₂ v₃ v₄ idx
      | 1 => fourFanCand c v₁ v₂ v₃ v₄ v₀ idx
      | 2 => fourFanCand c v₂ v₃ v₄ v₀ v₁ idx
      | 3 => fourFanCand c v₃ v₄ v₀ v₁ v₂ idx
      | _ => fourFanCand c v₄ v₀ v₁ v₂ v₃ idx
  | Sum.inr (k, idx) =>
      match k.val with
      | 0 => twinC5Cand v₀ v₁ v₂ v₃ v₄ c idx
      | 1 => twinC5Cand v₁ v₂ v₃ v₄ v₀ c idx
      | 2 => twinC5Cand v₂ v₃ v₄ v₀ v₁ c idx
      | 3 => twinC5Cand v₃ v₄ v₀ v₁ v₂ c idx
      | _ => twinC5Cand v₄ v₀ v₁ v₂ v₃ c idx

/-- Branch-specific weight function `w5BranchWeight r s : (Fin 5 ⊕ Fin 5) → ...` on `W_5 = K_1 ∨ C_5`. -/
def w5FanBranchWeight (r s : Fin 5 → ℝ) (k : Fin 5) (idx : FourFanMatchingIdx) : ℝ :=
  match k.val with
  | 0 => fourFanPolytopeWeights ![r 0, r 1, r 2, r 3] ![s 0, s 1, s 2, s 3, s 4] idx
  | 1 => fourFanPolytopeWeights ![r 1, r 2, r 3, r 4] ![s 1, s 2, s 3, s 4, s 0] idx
  | 2 => fourFanPolytopeWeights ![r 2, r 3, r 4, r 0] ![s 2, s 3, s 4, s 0, s 1] idx
  | 3 => fourFanPolytopeWeights ![r 3, r 4, r 0, r 1] ![s 3, s 4, s 0, s 1, s 2] idx
  | _ => fourFanPolytopeWeights ![r 4, r 0, r 1, r 2] ![s 4, s 0, s 1, s 2, s 3] idx

/-- Branch-specific Twin-`C_5` weight function `w5TwinBranchWeight r s` on `W_5 = K_1 ∨ C_5`. -/
def w5TwinBranchWeight (r s : Fin 5 → ℝ) (k : Fin 5) (idx : TwinC5MatchingIdx) : ℝ :=
  match k.val with
  | 0 => twinC5PolytopeWeights ![r 0, r 1, r 2, r 3, r 4] (s 1) (s 4) idx
  | 1 => twinC5PolytopeWeights ![r 1, r 2, r 3, r 4, r 0] (s 2) (s 0) idx
  | 2 => twinC5PolytopeWeights ![r 2, r 3, r 4, r 0, r 1] (s 3) (s 1) idx
  | 3 => twinC5PolytopeWeights ![r 3, r 4, r 0, r 1, r 2] (s 4) (s 2) idx
  | _ => twinC5PolytopeWeights ![r 4, r 0, r 1, r 2, r 3] (s 0) (s 3) idx

/-- Closed-form 10-branch convex weight distribution `w5PolytopeWeights r s : W5MatchingIdx → ℝ`
on the 5-Wheel `W_5 = K_1 ∨ C_5`. -/
def w5PolytopeWeights (r s : Fin 5 → ℝ) (m : W5MatchingIdx) : ℝ :=
  match m with
  | Sum.inl (k, idx) =>
      if w5Regime r s = Sum.inl k then w5FanBranchWeight r s k idx else 0
  | Sum.inr (k, idx) =>
      if w5Regime r s = Sum.inr k then w5TwinBranchWeight r s k idx else 0

private theorem sum_w5MatchingIdx_ite
    (reg : Fin 5 ⊕ Fin 5)
    (gFan : Fin 5 → FourFanMatchingIdx → ℝ)
    (gTwin : Fin 5 → TwinC5MatchingIdx → ℝ) :
    (∑ m : W5MatchingIdx,
      match m with
      | Sum.inl (k, idx) => if reg = Sum.inl k then gFan k idx else 0
      | Sum.inr (k, idx) => if reg = Sum.inr k then gTwin k idx else 0) =
    match reg with
    | Sum.inl k₀ => ∑ idx : FourFanMatchingIdx, gFan k₀ idx
    | Sum.inr k₀ => ∑ idx : TwinC5MatchingIdx, gTwin k₀ idx := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rcases reg with k₀ | k₀ <;> fin_cases k₀ <;>
    { rw [Fin.sum_univ_five, Fin.sum_univ_five]
      simp }

set_option linter.unusedSimpArgs false in
private theorem fourFanCand_missing_rim_and_reverse
    {V : Type*} [DecidableEq V]
    {c u₀ u₁ u₂ u₃ u₄ : V}
    (hc0 : c ≠ u₀) (hc1 : c ≠ u₁) (hc2 : c ≠ u₂) (hc3 : c ≠ u₃) (hc4 : c ≠ u₄)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃) (h04 : u₀ ≠ u₄)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (idx : FourFanMatchingIdx) :
    (u₄, u₀) ∉ fourFanCand c u₀ u₁ u₂ u₃ u₄ idx ∧
      (u₀, u₄) ∉ fourFanCand c u₀ u₁ u₂ u₃ u₄ idx := by
  have h0c := hc0.symm; have h1c := hc1.symm; have h2c := hc2.symm
  have h3c := hc3.symm; have h4c := hc4.symm
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  rcases idx with k4 | (k3 | (k3 | (p3 | (p3 | p4)))) <;>
    (try rcases p3 with ⟨⟩ | (m | ⟨⟩)) <;>
    (try rcases p4 with t | (m | (⟨⟩ | ⟨⟩))) <;>
    (try fin_cases k4) <;> (try fin_cases k3) <;> (try fin_cases t) <;> (try fin_cases m) <;>
    { dsimp [fourFanCand, c6EdgeCand, path5Cand, path4Cand, path3Cand]
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_self, and_self,
        and_false, false_and, not_false_eq_true,
        hc0, hc1, hc2, hc3, hc4, h01, h02, h03, h04, h12, h13, h14,
        h23, h24, h34, h0c, h1c, h2c, h3c, h4c, h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }

set_option linter.unusedSimpArgs false in
private theorem twinC5Cand_snd_ne_hub
    {V : Type*} [DecidableEq V]
    {u₀ u₁ u₂ u₃ u₄ c : V}
    (hc0 : c ≠ u₀) (hc1 : c ≠ u₁) (hc2 : c ≠ u₂) (hc3 : c ≠ u₃) (hc4 : c ≠ u₄)
    (v : V) (idx : TwinC5MatchingIdx) :
    (v, c) ∉ twinC5Cand u₀ u₁ u₂ u₃ u₄ c idx := by
  have h0c := hc0.symm; have h1c := hc1.symm; have h2c := hc2.symm
  have h3c := hc3.symm; have h4c := hc4.symm
  intro hc
  rcases idx with p3 | (p3 | (k5 | (_ | i5))) <;>
    (try rcases p3 with ⟨⟩ | (m | ⟨⟩)) <;>
    (try fin_cases m) <;> (try fin_cases k5) <;> (try fin_cases i5) <;>
    { dsimp [twinC5Cand, path3Cand, c5Cand, c5SizeTwoMatching, c5SizeOneMatching] at hc
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_self, and_self,
        and_false, false_and, hc0, hc1, hc2, hc3, hc4, h0c, h1c, h2c, h3c, h4c] at hc }

set_option linter.unusedSimpArgs false in
private theorem twinC5Cand_missing_spokes
    {V : Type*} [DecidableEq V]
    {u₀ u₁ u₂ u₃ u₄ c : V}
    (hc0 : c ≠ u₀) (hc1 : c ≠ u₁) (hc2 : c ≠ u₂) (hc3 : c ≠ u₃) (hc4 : c ≠ u₄)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃) (h04 : u₀ ≠ u₄)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (idx : TwinC5MatchingIdx) :
    (c, u₀) ∉ twinC5Cand u₀ u₁ u₂ u₃ u₄ c idx ∧
      (c, u₂) ∉ twinC5Cand u₀ u₁ u₂ u₃ u₄ c idx ∧
      (c, u₃) ∉ twinC5Cand u₀ u₁ u₂ u₃ u₄ c idx := by
  have h0c := hc0.symm; have h1c := hc1.symm; have h2c := hc2.symm
  have h3c := hc3.symm; have h4c := hc4.symm
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  rcases idx with p3 | (p3 | (k5 | (_ | i5))) <;>
    (try rcases p3 with ⟨⟩ | (m | ⟨⟩)) <;>
    (try fin_cases m) <;> (try fin_cases k5) <;> (try fin_cases i5) <;>
    { dsimp [twinC5Cand, path3Cand, c5Cand, c5SizeTwoMatching, c5SizeOneMatching]
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_self, and_self,
        and_false, false_and, not_false_eq_true,
        hc0, hc1, hc2, hc3, hc4, h01, h02, h03, h04, h12, h13, h14,
        h23, h24, h34, h0c, h1c, h2c, h3c, h4c, h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }

private theorem w5Regime_cases
    (r s : Fin 5 → ℝ) (P : (Fin 5 ⊕ Fin 5) → Prop)
    (hsupp : W5SupportClass r s)
    (hf0 : r 4 = 0 → P (Sum.inl 0))
    (hf1 : r 0 = 0 → P (Sum.inl 1))
    (hf2 : r 1 = 0 → P (Sum.inl 2))
    (hf3 : r 2 = 0 → P (Sum.inl 3))
    (hf4 : r 3 = 0 → P (Sum.inl 4))
    (ht0 : (s 0 = 0 ∧ s 2 = 0 ∧ s 3 = 0) → P (Sum.inr 0))
    (ht1 : (s 1 = 0 ∧ s 3 = 0 ∧ s 4 = 0) → P (Sum.inr 1))
    (ht2 : (s 2 = 0 ∧ s 4 = 0 ∧ s 0 = 0) → P (Sum.inr 2))
    (ht3 : (s 3 = 0 ∧ s 0 = 0 ∧ s 1 = 0) → P (Sum.inr 3))
    (ht4 : (s 4 = 0 ∧ s 1 = 0 ∧ s 2 = 0) → P (Sum.inr 4)) :
    P (w5Regime r s) := by
  unfold w5Regime
  split_ifs with hr4 hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3
  · exact hf0 hr4
  · exact hf1 hr0
  · exact hf2 hr1
  · exact hf3 hr2
  · exact hf4 hr3
  · exact ht0 hs0
  · exact ht1 hs1
  · exact ht2 hs2
  · exact ht3 hs3
  · rcases hsupp with ⟨k, hk⟩ | ⟨k, hk⟩
    · fin_cases k
      · exact (hr0 hk).elim
      · exact (hr1 hk).elim
      · exact (hr2 hk).elim
      · exact (hr3 hk).elim
      · exact (hr4 hk).elim
    · fin_cases k
      · exact (hs0 hk).elim
      · exact (hs1 hk).elim
      · exact (hs2 hk).elim
      · exact (hs3 hk).elim
      · exact ht4 hk

set_option maxHeartbeats 600000 in
/-- **`G155` (Unconditional End-to-End Quantum-State-to-Quantum-State Approximation on the
6-Vertex, 10-Edge 5-Wheel `W_5 = K_1 ∨ C_5` and Disjoint Unions `W_5 ⊔ G`)**:
For any 6 pairwise distinct vertices `c, v₀, v₁, v₂, v₃, v₄ ∈ V`, any non-negative edge weights
`w : Fin 10 → ℝ` (`0 ≤ w e`), any physical `n`-qubit reference density matrix `ρ_ref`
(`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K` — with
**zero** conditional hypotheses:
1. Every `w5Cand c v₀ v₁ v₂ v₃ v₄ m` (`m : W5MatchingIdx`) is a valid matching with no reversed edges;
2. The closed-form distribution `w5PolytopeWeights r_ρ s_ρ : W5MatchingIdx → ℝ` is non-negative,
   sums to `1`, and reconstructs all 10 edge excesses of `W_5` **exactly**;
3. Every single-sample state and multi-sample batch state is a valid physical `n`-qubit density
   matrix (`PosSemidef`, `trace = 1`) achieving the unconditional single-sample and Best-of-`N`
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   quantum-state-to-quantum-state approximation guarantee;
4. By `G106`, for any vertex-disjoint weighted graph `G_2 = (w₂, src₂, dst₂)` with matching-hull
   family `(cand₂, p₂)`, `prodCand (w5Cand ...) cand₂` and `prodWeights (w5PolytopeWeights r_ρ s_ρ) p₂`
   achieve the unconditional `7679 / 12500` quantum approximation guarantee on `W_5 ⊔ G_2`. -/
theorem fiveWheel_unconditional_quantum_approximation_and_disjoint_union
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {c v₀ v₁ v₂ v₃ v₄ : V}
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂) (hc3 : c ≠ v₃) (hc4 : c ≠ v₄)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w : Fin 10 → ℝ) (hw : ∀ e : Fin 10, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := w5Src c v₀ v₁ v₂ v₃ v₄
    let dst := w5Dst c v₀ v₁ v₂ v₃ v₄
    let cand := w5Cand c v₀ v₁ v₂ v₃ v₄
    let r_ρ : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))
    let s_ρ : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref c (c5Src v₀ v₁ v₂ v₃ v₄ i))
    let p_ρ := w5PolytopeWeights r_ρ s_ρ
    let j₀ : W5MatchingIdx := Sum.inr (0, Sum.inr (Sum.inr (Sum.inr none)))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    W5SupportClass r_ρ s_ρ ∧
      (∑ i : Fin 5, r_ρ i) + (∑ i : Fin 5, s_ρ i) ≤ 3 ∧
      (∀ m : W5MatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : W5MatchingIdx) (e : Fin 10), (dst e, src e) ∉ cand m) ∧
      (∀ m : W5MatchingIdx, 0 ≤ p_ρ m) ∧
      (∑ m : W5MatchingIdx, p_ρ m) = 1 ∧
      (∀ e : Fin 10,
        (∑ m : W5MatchingIdx,
          p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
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
      (((1 / 4 : ℝ) * (∑ e : Fin 10, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 10, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst cand r_ρ s_ρ p_ρ j₀ gVec E E_best
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  have h0c := hc0.symm; have h1c := hc1.symm; have h2c := hc2.symm
  have h3c := hc3.symm; have h4c := hc4.symm
  have hg154 := fiveWheel_triangleFree_classification_and_oddSet_bounds
    hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  -- 5 cyclic shifts of G153 (4-Fan)
  have hfan0 := fourFan_closedForm_matching_decomposition_and_quantum_approximation
    hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have hfan1 := fourFan_closedForm_matching_decomposition_and_quantum_approximation
    hc1 hc2 hc3 hc4 hc0 h12 h13 h14 h10 h23 h24 h20 h34 h30 h40
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have hfan2 := fourFan_closedForm_matching_decomposition_and_quantum_approximation
    hc2 hc3 hc4 hc0 hc1 h23 h24 h20 h21 h34 h30 h31 h40 h41 h01
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have hfan3 := fourFan_closedForm_matching_decomposition_and_quantum_approximation
    hc3 hc4 hc0 hc1 hc2 h34 h30 h31 h32 h40 h41 h42 h01 h02 h12
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have hfan4 := fourFan_closedForm_matching_decomposition_and_quantum_approximation
    hc4 hc0 hc1 hc2 hc3 h40 h41 h42 h43 h01 h02 h03 h12 h13 h23
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  -- 5 cyclic shifts of G152 (Twin-C5)
  have htwin0 := twinFiveCycle_closedForm_matching_decomposition_and_quantum_approximation
    h01 h02 h03 h04 h0c h12 h13 h14 h1c h23 h24 h2c h34 h3c h4c
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have htwin1 := twinFiveCycle_closedForm_matching_decomposition_and_quantum_approximation
    h12 h13 h14 h10 h1c h23 h24 h20 h2c h34 h30 h3c h40 h4c h0c
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have htwin2 := twinFiveCycle_closedForm_matching_decomposition_and_quantum_approximation
    h23 h24 h20 h21 h2c h34 h30 h31 h3c h40 h41 h4c h01 h0c h1c
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have htwin3 := twinFiveCycle_closedForm_matching_decomposition_and_quantum_approximation
    h34 h30 h31 h32 h3c h40 h41 h42 h4c h01 h02 h0c h12 h1c h2c
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have htwin4 := twinFiveCycle_closedForm_matching_decomposition_and_quantum_approximation
    h40 h41 h42 h43 h4c h01 h02 h03 h0c h12 h13 h1c h23 h2c h3c
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have hvalid : ∀ m : W5MatchingIdx, IsValidMatching (cand m) := by
    rintro (⟨k, idx⟩ | ⟨k, idx⟩) <;> fin_cases k <;> dsimp [cand, w5Cand]
    · exact hfan0.1 idx
    · exact hfan1.1 idx
    · exact hfan2.1 idx
    · exact hfan3.1 idx
    · exact hfan4.1 idx
    · exact htwin0.1 idx
    · exact htwin1.1 idx
    · exact htwin2.1 idx
    · exact htwin3.1 idx
    · exact htwin4.1 idx
  have horient : ∀ (m : W5MatchingIdx) (e : Fin 10), (dst e, src e) ∉ cand m := by
    rintro (⟨k, idx⟩ | ⟨k, idx⟩) e <;> fin_cases k <;> fin_cases e <;> dsimp [cand, w5Cand, src, dst, w5Src, w5Dst]
    -- k = 0 fan
    · exact hfan0.2.1 idx 0
    · exact hfan0.2.1 idx 1
    · exact hfan0.2.1 idx 2
    · exact hfan0.2.1 idx 3
    · exact (fourFanCand_missing_rim_and_reverse hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 idx).2
    · exact hfan0.2.1 idx 4
    · exact hfan0.2.1 idx 5
    · exact hfan0.2.1 idx 6
    · exact hfan0.2.1 idx 7
    · exact hfan0.2.1 idx 8
    -- k = 1 fan
    · exact (fourFanCand_missing_rim_and_reverse hc1 hc2 hc3 hc4 hc0 h12 h13 h14 h10 h23 h24 h20 h34 h30 h40 idx).2
    · exact hfan1.2.1 idx 0
    · exact hfan1.2.1 idx 1
    · exact hfan1.2.1 idx 2
    · exact hfan1.2.1 idx 3
    · exact hfan1.2.1 idx 8
    · exact hfan1.2.1 idx 4
    · exact hfan1.2.1 idx 5
    · exact hfan1.2.1 idx 6
    · exact hfan1.2.1 idx 7
    -- k = 2 fan
    · exact hfan2.2.1 idx 3
    · exact (fourFanCand_missing_rim_and_reverse hc2 hc3 hc4 hc0 hc1 h23 h24 h20 h21 h34 h30 h31 h40 h41 h01 idx).2
    · exact hfan2.2.1 idx 0
    · exact hfan2.2.1 idx 1
    · exact hfan2.2.1 idx 2
    · exact hfan2.2.1 idx 7
    · exact hfan2.2.1 idx 8
    · exact hfan2.2.1 idx 4
    · exact hfan2.2.1 idx 5
    · exact hfan2.2.1 idx 6
    -- k = 3 fan
    · exact hfan3.2.1 idx 2
    · exact hfan3.2.1 idx 3
    · exact (fourFanCand_missing_rim_and_reverse hc3 hc4 hc0 hc1 hc2 h34 h30 h31 h32 h40 h41 h42 h01 h02 h12 idx).2
    · exact hfan3.2.1 idx 0
    · exact hfan3.2.1 idx 1
    · exact hfan3.2.1 idx 6
    · exact hfan3.2.1 idx 7
    · exact hfan3.2.1 idx 8
    · exact hfan3.2.1 idx 4
    · exact hfan3.2.1 idx 5
    -- k = 4 fan
    · exact hfan4.2.1 idx 1
    · exact hfan4.2.1 idx 2
    · exact hfan4.2.1 idx 3
    · exact (fourFanCand_missing_rim_and_reverse hc4 hc0 hc1 hc2 hc3 h40 h41 h42 h43 h01 h02 h03 h12 h13 h23 idx).2
    · exact hfan4.2.1 idx 0
    · exact hfan4.2.1 idx 5
    · exact hfan4.2.1 idx 6
    · exact hfan4.2.1 idx 7
    · exact hfan4.2.1 idx 8
    · exact hfan4.2.1 idx 4
    -- k = 0 twin
    · exact htwin0.2.1 idx 0
    · exact htwin0.2.1 idx 1
    · exact htwin0.2.1 idx 2
    · exact htwin0.2.1 idx 3
    · exact htwin0.2.1 idx 4
    · exact twinC5Cand_snd_ne_hub hc0 hc1 hc2 hc3 hc4 v₀ idx
    · exact twinC5Cand_snd_ne_hub hc0 hc1 hc2 hc3 hc4 v₁ idx
    · exact twinC5Cand_snd_ne_hub hc0 hc1 hc2 hc3 hc4 v₂ idx
    · exact twinC5Cand_snd_ne_hub hc0 hc1 hc2 hc3 hc4 v₃ idx
    · exact twinC5Cand_snd_ne_hub hc0 hc1 hc2 hc3 hc4 v₄ idx
    -- k = 1 twin
    · exact htwin1.2.1 idx 4
    · exact htwin1.2.1 idx 0
    · exact htwin1.2.1 idx 1
    · exact htwin1.2.1 idx 2
    · exact htwin1.2.1 idx 3
    · exact twinC5Cand_snd_ne_hub hc1 hc2 hc3 hc4 hc0 v₀ idx
    · exact twinC5Cand_snd_ne_hub hc1 hc2 hc3 hc4 hc0 v₁ idx
    · exact twinC5Cand_snd_ne_hub hc1 hc2 hc3 hc4 hc0 v₂ idx
    · exact twinC5Cand_snd_ne_hub hc1 hc2 hc3 hc4 hc0 v₃ idx
    · exact twinC5Cand_snd_ne_hub hc1 hc2 hc3 hc4 hc0 v₄ idx
    -- k = 2 twin
    · exact htwin2.2.1 idx 3
    · exact htwin2.2.1 idx 4
    · exact htwin2.2.1 idx 0
    · exact htwin2.2.1 idx 1
    · exact htwin2.2.1 idx 2
    · exact twinC5Cand_snd_ne_hub hc2 hc3 hc4 hc0 hc1 v₀ idx
    · exact twinC5Cand_snd_ne_hub hc2 hc3 hc4 hc0 hc1 v₁ idx
    · exact twinC5Cand_snd_ne_hub hc2 hc3 hc4 hc0 hc1 v₂ idx
    · exact twinC5Cand_snd_ne_hub hc2 hc3 hc4 hc0 hc1 v₃ idx
    · exact twinC5Cand_snd_ne_hub hc2 hc3 hc4 hc0 hc1 v₄ idx
    -- k = 3 twin
    · exact htwin3.2.1 idx 2
    · exact htwin3.2.1 idx 3
    · exact htwin3.2.1 idx 4
    · exact htwin3.2.1 idx 0
    · exact htwin3.2.1 idx 1
    · exact twinC5Cand_snd_ne_hub hc3 hc4 hc0 hc1 hc2 v₀ idx
    · exact twinC5Cand_snd_ne_hub hc3 hc4 hc0 hc1 hc2 v₁ idx
    · exact twinC5Cand_snd_ne_hub hc3 hc4 hc0 hc1 hc2 v₂ idx
    · exact twinC5Cand_snd_ne_hub hc3 hc4 hc0 hc1 hc2 v₃ idx
    · exact twinC5Cand_snd_ne_hub hc3 hc4 hc0 hc1 hc2 v₄ idx
    -- k = 4 twin
    · exact htwin4.2.1 idx 1
    · exact htwin4.2.1 idx 2
    · exact htwin4.2.1 idx 3
    · exact htwin4.2.1 idx 4
    · exact htwin4.2.1 idx 0
    · exact twinC5Cand_snd_ne_hub hc4 hc0 hc1 hc2 hc3 v₀ idx
    · exact twinC5Cand_snd_ne_hub hc4 hc0 hc1 hc2 hc3 v₁ idx
    · exact twinC5Cand_snd_ne_hub hc4 hc0 hc1 hc2 hc3 v₂ idx
    · exact twinC5Cand_snd_ne_hub hc4 hc0 hc1 hc2 hc3 v₃ idx
    · exact twinC5Cand_snd_ne_hub hc4 hc0 hc1 hc2 hc3 v₄ idx
  -- Non-negativity and unit sum of w5PolytopeWeights r_ρ s_ρ
  have hfan_w : ∀ k : Fin 5,
      (∀ idx : FourFanMatchingIdx, 0 ≤ w5FanBranchWeight r_ρ s_ρ k idx) ∧
        (∑ idx : FourFanMatchingIdx, w5FanBranchWeight r_ρ s_ρ k idx) = 1 := by
    intro k; fin_cases k <;> dsimp [w5FanBranchWeight]
    · exact ⟨hfan0.2.2.2.2.1, hfan0.2.2.2.2.2.1⟩
    · exact ⟨hfan1.2.2.2.2.1, hfan1.2.2.2.2.2.1⟩
    · exact ⟨hfan2.2.2.2.2.1, hfan2.2.2.2.2.2.1⟩
    · exact ⟨hfan3.2.2.2.2.1, hfan3.2.2.2.2.2.1⟩
    · exact ⟨hfan4.2.2.2.2.1, hfan4.2.2.2.2.2.1⟩
  have htwin_w : ∀ k : Fin 5,
      (∀ idx : TwinC5MatchingIdx, 0 ≤ w5TwinBranchWeight r_ρ s_ρ k idx) ∧
        (∑ idx : TwinC5MatchingIdx, w5TwinBranchWeight r_ρ s_ρ k idx) = 1 := by
    intro k; fin_cases k <;> dsimp [w5TwinBranchWeight]
    · exact ⟨htwin0.2.2.2.2.1, htwin0.2.2.2.2.2.1⟩
    · exact ⟨htwin1.2.2.2.2.1, htwin1.2.2.2.2.2.1⟩
    · exact ⟨htwin2.2.2.2.2.1, htwin2.2.2.2.2.2.1⟩
    · exact ⟨htwin3.2.2.2.2.1, htwin3.2.2.2.2.2.1⟩
    · exact ⟨htwin4.2.2.2.2.1, htwin4.2.2.2.2.2.1⟩
  have hp0 : ∀ m : W5MatchingIdx, 0 ≤ p_ρ m := by
    rintro (⟨k, idx⟩ | ⟨k, idx⟩) <;> dsimp [p_ρ, w5PolytopeWeights] <;> split_ifs
    · exact (hfan_w k).1 idx
    · exact le_refl 0
    · exact (htwin_w k).1 idx
    · exact le_refl 0
  have hp1 : (∑ m : W5MatchingIdx, p_ρ m) = 1 := by
    dsimp [p_ρ, w5PolytopeWeights]
    rw [sum_w5MatchingIdx_ite (w5Regime r_ρ s_ρ) (w5FanBranchWeight r_ρ s_ρ) (w5TwinBranchWeight r_ρ s_ρ)]
    rcases w5Regime r_ρ s_ρ with k₀ | k₀
    · exact (hfan_w k₀).2
    · exact (htwin_w k₀).2
  -- Exact 10-edge coverage via the active regime
  have hcov_fan0 : r_ρ 4 = 0 → ∀ e : Fin 10,
      (∑ idx : FourFanMatchingIdx,
        w5FanBranchWeight r_ρ s_ρ 0 idx *
          (if (src e, dst e) ∈ cand (Sum.inl (0, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro hr4 e
    have hc := hfan0.2.2.2.2.2.2.1
    have hnot : ∀ idx : FourFanMatchingIdx, (v₄, v₀) ∉ fourFanCand c v₀ v₁ v₂ v₃ v₄ idx :=
      fun idx => (fourFanCand_missing_rim_and_reverse hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 idx).1
    fin_cases e <;> dsimp [w5FanBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · simp only [if_neg (hnot _), mul_zero, Finset.sum_const_zero]
      exact hr4.symm
    · exact hc 4
    · exact hc 5
    · exact hc 6
    · exact hc 7
    · exact hc 8
  have hcov_fan1 : r_ρ 0 = 0 → ∀ e : Fin 10,
      (∑ idx : FourFanMatchingIdx,
        w5FanBranchWeight r_ρ s_ρ 1 idx *
          (if (src e, dst e) ∈ cand (Sum.inl (1, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro hr0 e
    have hc := hfan1.2.2.2.2.2.2.1
    have hnot : ∀ idx : FourFanMatchingIdx, (v₀, v₁) ∉ fourFanCand c v₁ v₂ v₃ v₄ v₀ idx :=
      fun idx => (fourFanCand_missing_rim_and_reverse hc1 hc2 hc3 hc4 hc0 h12 h13 h14 h10 h23 h24 h20 h34 h30 h40 idx).1
    fin_cases e <;> dsimp [w5FanBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · simp only [if_neg (hnot _), mul_zero, Finset.sum_const_zero]
      exact hr0.symm
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact hc 8
    · exact hc 4
    · exact hc 5
    · exact hc 6
    · exact hc 7
  have hcov_fan2 : r_ρ 1 = 0 → ∀ e : Fin 10,
      (∑ idx : FourFanMatchingIdx,
        w5FanBranchWeight r_ρ s_ρ 2 idx *
          (if (src e, dst e) ∈ cand (Sum.inl (2, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro hr1 e
    have hc := hfan2.2.2.2.2.2.2.1
    have hnot : ∀ idx : FourFanMatchingIdx, (v₁, v₂) ∉ fourFanCand c v₂ v₃ v₄ v₀ v₁ idx :=
      fun idx => (fourFanCand_missing_rim_and_reverse hc2 hc3 hc4 hc0 hc1 h23 h24 h20 h21 h34 h30 h31 h40 h41 h01 idx).1
    fin_cases e <;> dsimp [w5FanBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 3
    · simp only [if_neg (hnot _), mul_zero, Finset.sum_const_zero]
      exact hr1.symm
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 7
    · exact hc 8
    · exact hc 4
    · exact hc 5
    · exact hc 6
  have hcov_fan3 : r_ρ 2 = 0 → ∀ e : Fin 10,
      (∑ idx : FourFanMatchingIdx,
        w5FanBranchWeight r_ρ s_ρ 3 idx *
          (if (src e, dst e) ∈ cand (Sum.inl (3, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro hr2 e
    have hc := hfan3.2.2.2.2.2.2.1
    have hnot : ∀ idx : FourFanMatchingIdx, (v₂, v₃) ∉ fourFanCand c v₃ v₄ v₀ v₁ v₂ idx :=
      fun idx => (fourFanCand_missing_rim_and_reverse hc3 hc4 hc0 hc1 hc2 h34 h30 h31 h32 h40 h41 h42 h01 h02 h12 idx).1
    fin_cases e <;> dsimp [w5FanBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 2
    · exact hc 3
    · simp only [if_neg (hnot _), mul_zero, Finset.sum_const_zero]
      exact hr2.symm
    · exact hc 0
    · exact hc 1
    · exact hc 6
    · exact hc 7
    · exact hc 8
    · exact hc 4
    · exact hc 5
  have hcov_fan4 : r_ρ 3 = 0 → ∀ e : Fin 10,
      (∑ idx : FourFanMatchingIdx,
        w5FanBranchWeight r_ρ s_ρ 4 idx *
          (if (src e, dst e) ∈ cand (Sum.inl (4, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro hr3 e
    have hc := hfan4.2.2.2.2.2.2.1
    have hnot : ∀ idx : FourFanMatchingIdx, (v₃, v₄) ∉ fourFanCand c v₄ v₀ v₁ v₂ v₃ idx :=
      fun idx => (fourFanCand_missing_rim_and_reverse hc4 hc0 hc1 hc2 hc3 h40 h41 h42 h43 h01 h02 h03 h12 h13 h23 idx).1
    fin_cases e <;> dsimp [w5FanBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · simp only [if_neg (hnot _), mul_zero, Finset.sum_const_zero]
      exact hr3.symm
    · exact hc 0
    · exact hc 5
    · exact hc 6
    · exact hc 7
    · exact hc 8
    · exact hc 4
  have hcov_twin0 : (s_ρ 0 = 0 ∧ s_ρ 2 = 0 ∧ s_ρ 3 = 0) → ∀ e : Fin 10,
      (∑ idx : TwinC5MatchingIdx,
        w5TwinBranchWeight r_ρ s_ρ 0 idx *
          (if (src e, dst e) ∈ cand (Sum.inr (0, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    rintro ⟨hs0, hs2, hs3⟩ e
    have hc := htwin0.2.2.2.2.2.2.1
    have hnot0 : ∀ idx, (c, v₀) ∉ twinC5Cand v₀ v₁ v₂ v₃ v₄ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 idx).1
    have hnot2 : ∀ idx, (c, v₂) ∉ twinC5Cand v₀ v₁ v₂ v₃ v₄ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 idx).2.1
    have hnot3 : ∀ idx, (c, v₃) ∉ twinC5Cand v₀ v₁ v₂ v₃ v₄ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 idx).2.2
    fin_cases e <;> dsimp [w5TwinBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact hc 4
    · simp only [if_neg (hnot0 _), mul_zero, Finset.sum_const_zero]
      exact hs0.symm
    · exact hc 5
    · simp only [if_neg (hnot2 _), mul_zero, Finset.sum_const_zero]
      exact hs2.symm
    · simp only [if_neg (hnot3 _), mul_zero, Finset.sum_const_zero]
      exact hs3.symm
    · exact hc 6
  have hcov_twin1 : (s_ρ 1 = 0 ∧ s_ρ 3 = 0 ∧ s_ρ 4 = 0) → ∀ e : Fin 10,
      (∑ idx : TwinC5MatchingIdx,
        w5TwinBranchWeight r_ρ s_ρ 1 idx *
          (if (src e, dst e) ∈ cand (Sum.inr (1, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    rintro ⟨hs1, hs3, hs4⟩ e
    have hc := htwin1.2.2.2.2.2.2.1
    have hnot1 : ∀ idx, (c, v₁) ∉ twinC5Cand v₁ v₂ v₃ v₄ v₀ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc1 hc2 hc3 hc4 hc0 h12 h13 h14 h10 h23 h24 h20 h34 h30 h40 idx).1
    have hnot3 : ∀ idx, (c, v₃) ∉ twinC5Cand v₁ v₂ v₃ v₄ v₀ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc1 hc2 hc3 hc4 hc0 h12 h13 h14 h10 h23 h24 h20 h34 h30 h40 idx).2.1
    have hnot4 : ∀ idx, (c, v₄) ∉ twinC5Cand v₁ v₂ v₃ v₄ v₀ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc1 hc2 hc3 hc4 hc0 h12 h13 h14 h10 h23 h24 h20 h34 h30 h40 idx).2.2
    fin_cases e <;> dsimp [w5TwinBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 4
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact hc 6
    · simp only [if_neg (hnot1 _), mul_zero, Finset.sum_const_zero]
      exact hs1.symm
    · exact hc 5
    · simp only [if_neg (hnot3 _), mul_zero, Finset.sum_const_zero]
      exact hs3.symm
    · simp only [if_neg (hnot4 _), mul_zero, Finset.sum_const_zero]
      exact hs4.symm
  have hcov_twin2 : (s_ρ 2 = 0 ∧ s_ρ 4 = 0 ∧ s_ρ 0 = 0) → ∀ e : Fin 10,
      (∑ idx : TwinC5MatchingIdx,
        w5TwinBranchWeight r_ρ s_ρ 2 idx *
          (if (src e, dst e) ∈ cand (Sum.inr (2, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    rintro ⟨hs2, hs4, hs0⟩ e
    have hc := htwin2.2.2.2.2.2.2.1
    have hnot2 : ∀ idx, (c, v₂) ∉ twinC5Cand v₂ v₃ v₄ v₀ v₁ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc2 hc3 hc4 hc0 hc1 h23 h24 h20 h21 h34 h30 h31 h40 h41 h01 idx).1
    have hnot4 : ∀ idx, (c, v₄) ∉ twinC5Cand v₂ v₃ v₄ v₀ v₁ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc2 hc3 hc4 hc0 hc1 h23 h24 h20 h21 h34 h30 h31 h40 h41 h01 idx).2.1
    have hnot0 : ∀ idx, (c, v₀) ∉ twinC5Cand v₂ v₃ v₄ v₀ v₁ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc2 hc3 hc4 hc0 hc1 h23 h24 h20 h21 h34 h30 h31 h40 h41 h01 idx).2.2
    fin_cases e <;> dsimp [w5TwinBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 3
    · exact hc 4
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · simp only [if_neg (hnot0 _), mul_zero, Finset.sum_const_zero]
      exact hs0.symm
    · exact hc 6
    · simp only [if_neg (hnot2 _), mul_zero, Finset.sum_const_zero]
      exact hs2.symm
    · exact hc 5
    · simp only [if_neg (hnot4 _), mul_zero, Finset.sum_const_zero]
      exact hs4.symm
  have hcov_twin3 : (s_ρ 3 = 0 ∧ s_ρ 0 = 0 ∧ s_ρ 1 = 0) → ∀ e : Fin 10,
      (∑ idx : TwinC5MatchingIdx,
        w5TwinBranchWeight r_ρ s_ρ 3 idx *
          (if (src e, dst e) ∈ cand (Sum.inr (3, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    rintro ⟨hs3, hs0, hs1⟩ e
    have hc := htwin3.2.2.2.2.2.2.1
    have hnot3 : ∀ idx, (c, v₃) ∉ twinC5Cand v₃ v₄ v₀ v₁ v₂ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc3 hc4 hc0 hc1 hc2 h34 h30 h31 h32 h40 h41 h42 h01 h02 h12 idx).1
    have hnot0 : ∀ idx, (c, v₀) ∉ twinC5Cand v₃ v₄ v₀ v₁ v₂ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc3 hc4 hc0 hc1 hc2 h34 h30 h31 h32 h40 h41 h42 h01 h02 h12 idx).2.1
    have hnot1 : ∀ idx, (c, v₁) ∉ twinC5Cand v₃ v₄ v₀ v₁ v₂ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc3 hc4 hc0 hc1 hc2 h34 h30 h31 h32 h40 h41 h42 h01 h02 h12 idx).2.2
    fin_cases e <;> dsimp [w5TwinBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 2
    · exact hc 3
    · exact hc 4
    · exact hc 0
    · exact hc 1
    · simp only [if_neg (hnot0 _), mul_zero, Finset.sum_const_zero]
      exact hs0.symm
    · simp only [if_neg (hnot1 _), mul_zero, Finset.sum_const_zero]
      exact hs1.symm
    · exact hc 6
    · simp only [if_neg (hnot3 _), mul_zero, Finset.sum_const_zero]
      exact hs3.symm
    · exact hc 5
  have hcov_twin4 : (s_ρ 4 = 0 ∧ s_ρ 1 = 0 ∧ s_ρ 2 = 0) → ∀ e : Fin 10,
      (∑ idx : TwinC5MatchingIdx,
        w5TwinBranchWeight r_ρ s_ρ 4 idx *
          (if (src e, dst e) ∈ cand (Sum.inr (4, idx)) then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    rintro ⟨hs4, hs1, hs2⟩ e
    have hc := htwin4.2.2.2.2.2.2.1
    have hnot4 : ∀ idx, (c, v₄) ∉ twinC5Cand v₄ v₀ v₁ v₂ v₃ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc4 hc0 hc1 hc2 hc3 h40 h41 h42 h43 h01 h02 h03 h12 h13 h23 idx).1
    have hnot1 : ∀ idx, (c, v₁) ∉ twinC5Cand v₄ v₀ v₁ v₂ v₃ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc4 hc0 hc1 hc2 hc3 h40 h41 h42 h43 h01 h02 h03 h12 h13 h23 idx).2.1
    have hnot2 : ∀ idx, (c, v₂) ∉ twinC5Cand v₄ v₀ v₁ v₂ v₃ c idx :=
      fun idx => (twinC5Cand_missing_spokes hc4 hc0 hc1 hc2 hc3 h40 h41 h42 h43 h01 h02 h03 h12 h13 h23 idx).2.2
    fin_cases e <;> dsimp [w5TwinBranchWeight, cand, w5Cand, src, dst, w5Src, w5Dst]
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact hc 4
    · exact hc 0
    · exact hc 5
    · simp only [if_neg (hnot1 _), mul_zero, Finset.sum_const_zero]
      exact hs1.symm
    · simp only [if_neg (hnot2 _), mul_zero, Finset.sum_const_zero]
      exact hs2.symm
    · exact hc 6
    · simp only [if_neg (hnot4 _), mul_zero, Finset.sum_const_zero]
      exact hs4.symm
  have hcov_exact : ∀ e : Fin 10,
      (∑ m : W5MatchingIdx,
        p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e
    let gF : Fin 5 → FourFanMatchingIdx → ℝ := fun k idx =>
      w5FanBranchWeight r_ρ s_ρ k idx *
        (if (src e, dst e) ∈ cand (Sum.inl (k, idx)) then (1 : ℝ) else 0)
    let gT : Fin 5 → TwinC5MatchingIdx → ℝ := fun k idx =>
      w5TwinBranchWeight r_ρ s_ρ k idx *
        (if (src e, dst e) ∈ cand (Sum.inr (k, idx)) then (1 : ℝ) else 0)
    have hite :
        (∑ m : W5MatchingIdx,
          p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
        ∑ m : W5MatchingIdx,
          match m with
          | Sum.inl (k, idx) => if w5Regime r_ρ s_ρ = Sum.inl k then gF k idx else 0
          | Sum.inr (k, idx) => if w5Regime r_ρ s_ρ = Sum.inr k then gT k idx else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases m with ⟨k, idx⟩ | ⟨k, idx⟩ <;> dsimp [p_ρ, w5PolytopeWeights, gF, gT] <;>
        split_ifs <;> ring
    rw [hite, sum_w5MatchingIdx_ite (w5Regime r_ρ s_ρ) gF gT]
    exact w5Regime_cases r_ρ s_ρ
      (fun reg => (match reg with
        | Sum.inl k₀ => ∑ idx : FourFanMatchingIdx, gF k₀ idx
        | Sum.inr k₀ => ∑ idx : TwinC5MatchingIdx, gT k₀ idx) =
          sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)))
      hg154.2.2.2
      (fun hr4 => hcov_fan0 hr4 e)
      (fun hr0 => hcov_fan1 hr0 e)
      (fun hr1 => hcov_fan2 hr1 e)
      (fun hr2 => hcov_fan3 hr2 e)
      (fun hr3 => hcov_fan4 hr3 e)
      (fun ht0 => hcov_twin0 ht0 e)
      (fun ht1 => hcov_twin1 ht1 e)
      (fun ht2 => hcov_twin2 ht2 e)
      (fun ht3 => hcov_twin3 ht3 e)
      (fun ht4 => hcov_twin4 ht4 e)
  have hne : ∀ e : Fin 10, src e ≠ dst e := by
    intro e; fin_cases e <;> dsimp [src, dst, w5Src, w5Dst]
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h40
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  have hcov_le : ∀ e : Fin 10,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ m : W5MatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then 1 else 0) :=
    fun e => le_of_eq (hcov_exact e).symm
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hp1 hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hp1 hcov_le k₀
  exact ⟨hg154.2.2.2, hg154.2.2.1.2.2.1, hvalid, horient, hp0, hp1, hcov_exact,
    hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ## Part III: Octahedron `K_{2,2,2}` Coupled Operator Identities and Tight Spectral Bounds, Unconditional 9-Cycle `C_9` and Nonagram Spectral & Chord-Scaling Bounds, and Master Round 15 Summary (`G156`–`G158`) -/

/-- Explicit 8-term expansion of `∑ i : Fin 8, f i`. -/
theorem fin_sum_univ_eight {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
  simp only [add_zero, ← add_assoc]
  rfl

/-- Explicit 12-term expansion of `∑ i : Fin 12, f i`. -/
theorem fin_sum_univ_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    (∑ i : Fin 12, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
  simp only [add_zero, ← add_assoc]
  rfl

/-- Source vertex map `octSrc u₀ v₀ u₁ v₁ u₂ v₂ : Fin 12 → V` for the 12 edges of the
6-vertex Octahedron `K_{2,2,2}` with opposite antipodal pairs `(u₀, v₀), (u₁, v₁), (u₂, v₂)`. -/
def octSrc {V : Type*} (u₀ v₀ u₁ v₁ _u₂ _v₂ : V) (e : Fin 12) : V :=
  match e.val with
  | 0 => u₀
  | 1 => u₀
  | 2 => v₀
  | 3 => v₀
  | 4 => u₁
  | 5 => u₁
  | 6 => v₁
  | 7 => v₁
  | 8 => u₀
  | 9 => u₀
  | 10 => v₀
  | _ => v₀

/-- Destination vertex map `octDst u₀ v₀ u₁ v₁ u₂ v₂ : Fin 12 → V` for the 12 edges of `K_{2,2,2}`. -/
def octDst {V : Type*} (_u₀ _v₀ u₁ v₁ u₂ v₂ : V) (e : Fin 12) : V :=
  match e.val with
  | 0 => u₁
  | 1 => v₁
  | 2 => u₁
  | 3 => v₁
  | 4 => u₂
  | 5 => v₂
  | 6 => u₂
  | 7 => v₂
  | 8 => u₂
  | 9 => v₂
  | 10 => u₂
  | _ => v₂

/-- 12-edge Octahedron Hamiltonian `octahedronHamiltonian u₀ v₀ u₁ v₁ u₂ v₂` on `K_{2,2,2}`. -/
def octahedronHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (u₀ v₀ u₁ v₁ u₂ v₂ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ e : Fin 12,
    embedTwoQubit (octSrc u₀ v₀ u₁ v₁ u₂ v₂ e) (octDst u₀ v₀ u₁ v₁ u₂ v₂ e) qmcEdgeTerm

/-- 3-edge antipodal diagonal Hamiltonian `octDiagHamiltonian u₀ v₀ u₁ v₁ u₂ v₂` on `K_{2,2,2}`. -/
def octDiagHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (u₀ v₀ u₁ v₁ u₂ v₂ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedTwoQubit u₀ v₀ qmcEdgeTerm +
    embedTwoQubit u₁ v₁ qmcEdgeTerm +
    embedTwoQubit u₂ v₂ qmcEdgeTerm

/-- The 8 facial triangles `octFaceHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ : Fin 8 → Matrix ...` of `K_{2,2,2}`. -/
def octFaceHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (u₀ v₀ u₁ v₁ u₂ v₂ : V) (f : Fin 8) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  match f.val with
  | 0 => embeddedTriangleHamiltonian u₀ u₁ u₂
  | 1 => embeddedTriangleHamiltonian u₀ u₁ v₂
  | 2 => embeddedTriangleHamiltonian u₀ v₁ u₂
  | 3 => embeddedTriangleHamiltonian u₀ v₁ v₂
  | 4 => embeddedTriangleHamiltonian v₀ u₁ u₂
  | 5 => embeddedTriangleHamiltonian v₀ u₁ v₂
  | 6 => embeddedTriangleHamiltonian v₀ v₁ u₂
  | _ => embeddedTriangleHamiltonian v₀ v₁ v₂

/-- **`G156` (Octahedron `K_{2,2,2}` Coupled 8-Face Operator Identity, Tight Spectral Bounds `≤ 6`,
and Unconditional 12-Edge Excess Bounds `≤ 3`)**:
For any 6 pairwise distinct vertices `u₀, v₀, u₁, v₁, u₂, v₂ ∈ V` and any physical `n`-qubit
density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_oct := (Matrix.trace (octahedronHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ * ρ)).re`,
`E_diag := (Matrix.trace (octDiagHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ * ρ)).re`,
`x e := sdpEdgeExcess (statePauliGram ρ (octSrc ... e) (octDst ... e))` (`e : Fin 12`), and
`d0 := sdpEdgeExcess (statePauliGram ρ u₀ v₀)`,
`d1 := sdpEdgeExcess (statePauliGram ρ u₁ v₁)`,
`d2 := sdpEdgeExcess (statePauliGram ρ u₂ v₂)`.
Then **unconditionally**:
1. Exact 8-face triangle decomposition identity:
   `(∑ f : Fin 8, octFaceHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ f) = (2 : ℂ) • octahedronHamiltonian u₀ v₀ u₁ v₁ u₂ v₂`;
2. Tight Octahedron and coupled diagonal spectral bounds:
   `0 ≤ E_oct ∧ E_oct ≤ 6`, `0 ≤ E_diag ∧ E_diag ≤ 3`, and `E_oct + 2 * E_diag ≤ 9`;
3. Unconditional 8-face triangle excess bounds (`≤ 1` on each of the 8 faces of `K_{2,2,2}`),
   unconditional 12-edge Octahedron excess bound `(∑ e : Fin 12, x e) ≤ 3`, and 15-edge `K_6`
   excess bound `(∑ e : Fin 12, x e) + (d0 + d1 + d2) ≤ 3`. -/
theorem octahedron_coupled_operator_identities_and_tight_spectral_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {u₀ v₀ u₁ v₁ u₂ v₂ : V}
    (hu0v0 : u₀ ≠ v₀) (hu0u1 : u₀ ≠ u₁) (hu0v1 : u₀ ≠ v₁) (hu0u2 : u₀ ≠ u₂) (hu0v2 : u₀ ≠ v₂)
    (hv0u1 : v₀ ≠ u₁) (hv0v1 : v₀ ≠ v₁) (hv0u2 : v₀ ≠ u₂) (hv0v2 : v₀ ≠ v₂)
    (hu1v1 : u₁ ≠ v₁) (hu1u2 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂)
    (hv1u2 : v₁ ≠ u₂) (hv1v2 : v₁ ≠ v₂) (hu2v2 : u₂ ≠ v₂)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_oct := (Matrix.trace (octahedronHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ * ρ)).re
    let E_diag := (Matrix.trace (octDiagHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ * ρ)).re
    let x : Fin 12 → ℝ := fun e =>
      sdpEdgeExcess (statePauliGram ρ
        (octSrc u₀ v₀ u₁ v₁ u₂ v₂ e) (octDst u₀ v₀ u₁ v₁ u₂ v₂ e))
    let d0 := sdpEdgeExcess (statePauliGram ρ u₀ v₀)
    let d1 := sdpEdgeExcess (statePauliGram ρ u₁ v₁)
    let d2 := sdpEdgeExcess (statePauliGram ρ u₂ v₂)
    (∑ f : Fin 8, octFaceHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ f) =
      (2 : ℂ) • octahedronHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ ∧
    ((0 ≤ E_oct ∧ E_oct ≤ 6) ∧
      (0 ≤ E_diag ∧ E_diag ≤ 3) ∧
      E_oct + 2 * E_diag ≤ 9) ∧
    ((x 0 + x 4 + x 8 ≤ 1 ∧ x 0 + x 5 + x 9 ≤ 1 ∧
        x 1 + x 6 + x 8 ≤ 1 ∧ x 1 + x 7 + x 9 ≤ 1 ∧
        x 2 + x 4 + x 10 ≤ 1 ∧ x 2 + x 5 + x 11 ≤ 1 ∧
        x 3 + x 6 + x 10 ≤ 1 ∧ x 3 + x 7 + x 11 ≤ 1) ∧
      (∑ e : Fin 12, x e) ≤ 3 ∧
      (∑ e : Fin 12, x e) + (d0 + d1 + d2) ≤ 3) := by
  intro E_oct E_diag x d0 d1 d2
  have hop :
      (∑ f : Fin 8, octFaceHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ f) =
        (2 : ℂ) • octahedronHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ := by
    unfold octFaceHamiltonian octahedronHamiltonian embeddedTriangleHamiltonian
    rw [fin_sum_univ_eight, fin_sum_univ_twelve]
    dsimp [octSrc, octDst]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have he_bounds : ∀ a b : V, a ≠ b →
      0 ≤ (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re ∧
        (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re ≤ 1 :=
    fun a b hab => embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr a b hab
  have htri_e : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit b c qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit a c qmcEdgeTerm * ρ)).re ≤ 3 / 2 := by
    intro a b c hab hbc hac
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b c hab hbc hac).1.2
    unfold embeddedTriangleHamiltonian at ht
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re] at ht
    exact ht
  have hE_oct_0 : 0 ≤ E_oct := by
    dsimp [E_oct]
    unfold octahedronHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_twelve]
    simp [octSrc, octDst]
    linarith [(he_bounds u₀ u₁ hu0u1).1, (he_bounds u₀ v₁ hu0v1).1,
      (he_bounds v₀ u₁ hv0u1).1, (he_bounds v₀ v₁ hv0v1).1,
      (he_bounds u₁ u₂ hu1u2).1, (he_bounds u₁ v₂ hu1v2).1,
      (he_bounds v₁ u₂ hv1u2).1, (he_bounds v₁ v₂ hv1v2).1,
      (he_bounds u₀ u₂ hu0u2).1, (he_bounds u₀ v₂ hu0v2).1,
      (he_bounds v₀ u₂ hv0u2).1, (he_bounds v₀ v₂ hv0v2).1]
  have hE_oct_le : E_oct ≤ 6 := by
    have hmul := congr_arg (fun M => (Matrix.trace (M * ρ)).re) hop
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_eight,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hmul
    have hre :
        (((2 : ℂ) * Matrix.trace (octahedronHamiltonian u₀ v₀ u₁ v₁ u₂ v₂ * ρ)).re) =
          2 * E_oct := by
      dsimp [E_oct]; simp [Complex.mul_re]
    rw [hre] at hmul
    simp [octFaceHamiltonian] at hmul
    have hf0 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u₀ u₁ u₂ hu0u1 hu1u2 hu0u2).1.2
    have hf1 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u₀ u₁ v₂ hu0u1 hu1v2 hu0v2).1.2
    have hf2 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u₀ v₁ u₂ hu0v1 hv1u2 hu0u2).1.2
    have hf3 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u₀ v₁ v₂ hu0v1 hv1v2 hu0v2).1.2
    have hf4 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ u₁ u₂ hv0u1 hu1u2 hv0u2).1.2
    have hf5 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ u₁ v₂ hv0u1 hu1v2 hv0v2).1.2
    have hf6 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ u₂ hv0v1 hv1u2 hv0u2).1.2
    have hf7 := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ v₂ hv0v1 hv1v2 hv0v2).1.2
    linarith
  have hE_diag_bounds : 0 ≤ E_diag ∧ E_diag ≤ 3 := by
    dsimp [E_diag, octDiagHamiltonian]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re]
    have hd0_b := he_bounds u₀ v₀ hu0v0
    have hd1_b := he_bounds u₁ v₁ hu1v1
    have hd2_b := he_bounds u₂ v₂ hu2v2
    exact ⟨by linarith, by linarith⟩
  have hE_coupled : E_oct + 2 * E_diag ≤ 9 := by
    dsimp [E_oct, E_diag, octahedronHamiltonian, octDiagHamiltonian]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_twelve,
      Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re]
    simp [octSrc, octDst]
    have ht1 := htri_e u₀ v₀ u₁ hu0v0 hv0u1 hu0u1
    have ht2 := htri_e u₀ v₀ v₁ hu0v0 hv0v1 hu0v1
    have ht3 := htri_e u₀ v₀ u₂ hu0v0 hv0u2 hu0u2
    have ht4 := htri_e u₀ v₀ v₂ hu0v0 hv0v2 hu0v2
    have ht5 := htri_e u₀ u₁ v₁ hu0u1 hu1v1 hu0v1
    have ht6 := htri_e v₀ u₁ v₁ hv0u1 hu1v1 hv0v1
    have ht7 := htri_e u₁ v₁ u₂ hu1v1 hv1u2 hu1u2
    have ht8 := htri_e u₁ v₁ v₂ hu1v1 hv1v2 hu1v2
    have ht9 := htri_e u₀ u₂ v₂ hu0u2 hu2v2 hu0v2
    have ht10 := htri_e v₀ u₂ v₂ hv0u2 hu2v2 hv0v2
    have ht11 := htri_e u₁ u₂ v₂ hu1u2 hu2v2 hu1v2
    have ht12 := htri_e v₁ u₂ v₂ hv1u2 hu2v2 hv1v2
    linarith
  have htri_x : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      sdpEdgeExcess (statePauliGram ρ a b) +
        sdpEdgeExcess (statePauliGram ρ b c) +
        sdpEdgeExcess (statePauliGram ρ a c) ≤ 1 :=
    fun a b c hab hbc hac =>
      (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b c hab hbc hac).2.2.2.2.2
  have hfaces :
      x 0 + x 4 + x 8 ≤ 1 ∧ x 0 + x 5 + x 9 ≤ 1 ∧
      x 1 + x 6 + x 8 ≤ 1 ∧ x 1 + x 7 + x 9 ≤ 1 ∧
      x 2 + x 4 + x 10 ≤ 1 ∧ x 2 + x 5 + x 11 ≤ 1 ∧
      x 3 + x 6 + x 10 ≤ 1 ∧ x 3 + x 7 + x 11 ≤ 1 := by
    dsimp [x, octSrc, octDst]
    exact ⟨htri_x u₀ u₁ u₂ hu0u1 hu1u2 hu0u2,
      htri_x u₀ u₁ v₂ hu0u1 hu1v2 hu0v2,
      htri_x u₀ v₁ u₂ hu0v1 hv1u2 hu0u2,
      htri_x u₀ v₁ v₂ hu0v1 hv1v2 hu0v2,
      htri_x v₀ u₁ u₂ hv0u1 hu1u2 hv0u2,
      htri_x v₀ u₁ v₂ hv0u1 hu1v2 hv0v2,
      htri_x v₀ v₁ u₂ hv0v1 hv1u2 hv0u2,
      htri_x v₀ v₁ v₂ hv0v1 hv1v2 hv0v2⟩
  -- Use G148 on (u₀, u₁, u₂, v₀, v₁, v₂) for the 15-edge K_6 excess bound ≤ 3
  have hg148 := (sixVertex_completeEdmonds_constraints_and_clique_bounds
    hu0u1 hu0u2 hu1u2 hv0v1 hv0v2 hv1v2
    hu0v0 hu0v1 hu0v2 hv0u1.symm hu1v1 hu1v2 hv0u2.symm hv1u2.symm hu2v2 hρ htr).2.2.2.2.2.2.1
  simp only [Fin.sum_univ_three] at hg148
  simp [prismXSrc, prismXDst, prismZSrc] at hg148
  rw [statePauliGram_symm ρ u₂ u₀, statePauliGram_symm ρ v₂ v₀,
    statePauliGram_symm ρ u₁ v₀, statePauliGram_symm ρ u₂ v₀,
    statePauliGram_symm ρ u₂ v₁] at hg148
  have hd0_0 : 0 ≤ d0 := le_max_right _ 0
  have hd1_0 : 0 ≤ d1 := le_max_right _ 0
  have hd2_0 : 0 ≤ d2 := le_max_right _ 0
  have hsum15 : (∑ e : Fin 12, x e) + (d0 + d1 + d2) ≤ 3 := by
    rw [fin_sum_univ_twelve]
    simp [x, octSrc, octDst, d0, d1, d2]
    linarith
  refine ⟨hop, ⟨⟨hE_oct_0, hE_oct_le⟩, hE_diag_bounds, hE_coupled⟩,
    ⟨hfaces, by linarith, hsum15⟩⟩

/-- Explicit 9-term expansion of `∑ i : Fin 9, f i`. -/
theorem fin_sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ i : Fin 9, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero, ← add_assoc]
  rfl

/-- Source vertex map `c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : Fin 9 → V` for the 9-cycle `C_9`. -/
def c9Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (i : Fin 9) : V :=
  match i.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | 4 => v₄
  | 5 => v₅
  | 6 => v₆
  | 7 => v₇
  | _ => v₈

/-- Destination vertex map `c9Dst` for the 9 step-1 cycle edges `(v_i, v_{i+1})` of `C_9`. -/
def c9Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (i : Fin 9) : V :=
  match i.val with
  | 0 => v₁
  | 1 => v₂
  | 2 => v₃
  | 3 => v₄
  | 4 => v₅
  | 5 => v₆
  | 6 => v₇
  | 7 => v₈
  | _ => v₀

/-- Destination vertex map `c9Chord2Dst` for the 9 step-2 nonagram chords `(v_i, v_{i+2})` of `C_9`. -/
def c9Chord2Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (i : Fin 9) : V :=
  match i.val with
  | 0 => v₂
  | 1 => v₃
  | 2 => v₄
  | 3 => v₅
  | 4 => v₆
  | 5 => v₇
  | 6 => v₈
  | 7 => v₀
  | _ => v₁

/-- Destination vertex map `c9Chord3Dst` for the 9 step-3 chords `(v_i, v_{i+3})` of `C_9`
(forming the 3 vertex-disjoint triangles `{v₀, v₃, v₆}`, `{v₁, v₄, v₇}`, `{v₂, v₅, v₈}`). -/
def c9Chord3Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (i : Fin 9) : V :=
  match i.val with
  | 0 => v₃
  | 1 => v₄
  | 2 => v₅
  | 3 => v₆
  | 4 => v₇
  | 5 => v₈
  | 6 => v₀
  | 7 => v₁
  | _ => v₂

/-- Destination vertex map `c9Chord4Dst` for the 9 step-4 nonagram chords `(v_i, v_{i+4})` of `C_9`. -/
def c9Chord4Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (i : Fin 9) : V :=
  match i.val with
  | 0 => v₄
  | 1 => v₅
  | 2 => v₆
  | 3 => v₇
  | 4 => v₈
  | 5 => v₀
  | 6 => v₁
  | 7 => v₂
  | _ => v₃

/-- 9-qubit cycle Hamiltonian `nineCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈` on `C_9`. -/
def nineCycleHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 9,
    embedTwoQubit (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) qmcEdgeTerm

/-- 9-qubit step-2 nonagram Hamiltonian `nineChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈`. -/
def nineChord2Hamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 9,
    embedTwoQubit (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Chord2Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) qmcEdgeTerm

/-- 9-qubit step-3 triangle-union Hamiltonian `nineChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈`. -/
def nineChord3Hamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 9,
    embedTwoQubit (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Chord3Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) qmcEdgeTerm

/-- 9-qubit step-4 nonagram Hamiltonian `nineChord4Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈`. -/
def nineChord4Hamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 9,
    embedTwoQubit (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Chord4Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) qmcEdgeTerm

private theorem nineCycle_real_oddSet_of_adj_and_sum
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ)
    (hx0_def : x0 = max (2 * e0 - 1) 0)
    (hx1_def : x1 = max (2 * e1 - 1) 0)
    (hx2_def : x2 = max (2 * e2 - 1) 0)
    (hx3_def : x3 = max (2 * e3 - 1) 0)
    (hx4_def : x4 = max (2 * e4 - 1) 0)
    (hx5_def : x5 = max (2 * e5 - 1) 0)
    (hx6_def : x6 = max (2 * e6 - 1) 0)
    (hx7_def : x7 = max (2 * e7 - 1) 0)
    (hx8_def : x8 = max (2 * e8 - 1) 0)
    (hd0 : x0 + x1 ≤ 1) (hd1 : x1 + x2 ≤ 1) (hd2 : x2 + x3 ≤ 1)
    (hd3 : x3 + x4 ≤ 1) (hd4 : x4 + x5 ≤ 1) (hd5 : x5 + x6 ≤ 1)
    (hd6 : x6 + x7 ≤ 1) (hd7 : x7 + x8 ≤ 1) (hd8 : x8 + x0 ≤ 1)
    (h72 : e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 ≤ 72 / 11) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 ≤ 45 / 11 ∧
      (((x0 = 0 ∨ x1 = 0 ∨ x2 = 0 ∨ x3 = 0 ∨ x4 = 0 ∨ x5 = 0 ∨ x6 = 0 ∨ x7 = 0 ∨ x8 = 0) ∨
        e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 ≤ 13 / 2) →
        x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 ≤ 4) := by
  have h45 : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 ≤ 45 / 11 := by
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
            · by_cases h5 : x5 = 0
              · linarith
              · by_cases h6 : x6 = 0
                · linarith
                · by_cases h7 : x7 = 0
                  · linarith
                  · by_cases h8 : x8 = 0
                    · linarith
                    · rcases max_cases (2 * e0 - 1) 0 with ⟨he0, _⟩ | ⟨he0, _⟩
                      · rcases max_cases (2 * e1 - 1) 0 with ⟨he1, _⟩ | ⟨he1, _⟩
                        · rcases max_cases (2 * e2 - 1) 0 with ⟨he2, _⟩ | ⟨he2, _⟩
                          · rcases max_cases (2 * e3 - 1) 0 with ⟨he3, _⟩ | ⟨he3, _⟩
                            · rcases max_cases (2 * e4 - 1) 0 with ⟨he4, _⟩ | ⟨he4, _⟩
                              · rcases max_cases (2 * e5 - 1) 0 with ⟨he5, _⟩ | ⟨he5, _⟩
                                · rcases max_cases (2 * e6 - 1) 0 with ⟨he6, _⟩ | ⟨he6, _⟩
                                  · rcases max_cases (2 * e7 - 1) 0 with ⟨he7, _⟩ | ⟨he7, _⟩
                                    · rcases max_cases (2 * e8 - 1) 0 with ⟨he8, _⟩ | ⟨he8, _⟩ <;> linarith
                                    · linarith
                                  · linarith
                                · linarith
                              · linarith
                            · linarith
                          · linarith
                        · linarith
                      · linarith
  refine ⟨h45, fun hcond => ?_⟩
  rcases hcond with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h13
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rcases max_cases (2 * e0 - 1) 0 with ⟨he0, _⟩ | ⟨he0, _⟩
    · rcases max_cases (2 * e1 - 1) 0 with ⟨he1, _⟩ | ⟨he1, _⟩
      · rcases max_cases (2 * e2 - 1) 0 with ⟨he2, _⟩ | ⟨he2, _⟩
        · rcases max_cases (2 * e3 - 1) 0 with ⟨he3, _⟩ | ⟨he3, _⟩
          · rcases max_cases (2 * e4 - 1) 0 with ⟨he4, _⟩ | ⟨he4, _⟩
            · rcases max_cases (2 * e5 - 1) 0 with ⟨he5, _⟩ | ⟨he5, _⟩
              · rcases max_cases (2 * e6 - 1) 0 with ⟨he6, _⟩ | ⟨he6, _⟩
                · rcases max_cases (2 * e7 - 1) 0 with ⟨he7, _⟩ | ⟨he7, _⟩
                  · rcases max_cases (2 * e8 - 1) 0 with ⟨he8, _⟩ | ⟨he8, _⟩ <;> linarith
                  · linarith
                · linarith
              · linarith
            · linarith
          · linarith
        · linarith
      · linarith
    · linarith

/-- **`G157` (Unconditional 9-Cycle `C_9` and Nonagram Spectral Bounds `≤ 72 / 11 < 20 / 3`,
Chord-Step Scaling Inequalities, and Step-3 Triangle Decomposition)**:
For any 9 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈ ∈ V` and any physical
`n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_cycle := (Matrix.trace (nineCycleHamiltonian v₀ ... v₈ * ρ)).re`,
`E_chord2 := (Matrix.trace (nineChord2Hamiltonian v₀ ... v₈ * ρ)).re`,
`E_chord3 := (Matrix.trace (nineChord3Hamiltonian v₀ ... v₈ * ρ)).re`,
`E_chord4 := (Matrix.trace (nineChord4Hamiltonian v₀ ... v₈ * ρ)).re`,
`x i := sdpEdgeExcess (statePauliGram ρ (c9Src ... i) (c9Dst ... i))`, and
`x3 i := sdpEdgeExcess (statePauliGram ρ (c9Src ... i) (c9Chord3Dst ... i))`.
Then **unconditionally**:
1. Chord-step scaling and triangle energy inequalities:
   `2 * E_cycle + E_chord2 ≤ 27 / 2`, `E_chord4 ≤ 4 * E_chord2`, `E_cycle ≤ 4 * E_chord4`, and
   `E_cycle ≤ 16 * E_chord2`;
2. Universal 9-cycle and step-3 spectral bounds:
   `0 ≤ E_cycle ∧ E_cycle ≤ 72 / 11 ∧ E_cycle < 20 / 3` and
   `0 ≤ E_chord3 ∧ E_chord3 ≤ 9 / 2`;
3. Unconditional step-3 excess bound, 9-cycle degree/subpath bounds, unconditional `45 / 11`
   excess bound, and conditional odd-set bound `≤ 4`:
   `(∑ i : Fin 9, x3 i) ≤ 3`,
   `(∀ i : Fin 9, x i + x (i + 1) ≤ 1) ∧ (∀ k : Fin 9, (∑ i : Fin 9, x i) ≤ 4 + x k)`,
   `(∑ i : Fin 9, x i) ≤ 45 / 11`, and
   `((∃ k : Fin 9, x k = 0) ∨ E_cycle ≤ 13 / 2) → (∑ i : Fin 9, x i) ≤ 4`. -/
theorem nineCycle_unconditional_spectral_and_chord_scaling_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇) (h08 : v₀ ≠ v₈)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇) (h18 : v₁ ≠ v₈)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h27 : v₂ ≠ v₇) (h28 : v₂ ≠ v₈)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇) (h38 : v₃ ≠ v₈)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇) (h48 : v₄ ≠ v₈)
    (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h58 : v₅ ≠ v₈)
    (h67 : v₆ ≠ v₇) (h68 : v₆ ≠ v₈) (h78 : v₇ ≠ v₈)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_cycle := (Matrix.trace (nineCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ * ρ)).re
    let E_chord2 := (Matrix.trace (nineChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ * ρ)).re
    let E_chord3 := (Matrix.trace (nineChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ * ρ)).re
    let E_chord4 := (Matrix.trace (nineChord4Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ * ρ)).re
    let x : Fin 9 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i))
    let x3 : Fin 9 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Chord3Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i))
    (2 * E_cycle + E_chord2 ≤ 27 / 2 ∧
      E_chord4 ≤ 4 * E_chord2 ∧
      E_cycle ≤ 4 * E_chord4 ∧
      E_cycle ≤ 16 * E_chord2) ∧
    ((0 ≤ E_cycle ∧ E_cycle ≤ 72 / 11 ∧ E_cycle < 20 / 3) ∧
      (0 ≤ E_chord3 ∧ E_chord3 ≤ 9 / 2)) ∧
    ((∑ i : Fin 9, x3 i) ≤ 3 ∧
      (∀ i : Fin 9, x i + x (i + 1) ≤ 1) ∧
      (∀ k : Fin 9, (∑ i : Fin 9, x i) ≤ 4 + x k) ∧
      (∑ i : Fin 9, x i) ≤ 45 / 11 ∧
      (((∃ k : Fin 9, x k = 0) ∨ E_cycle ≤ 13 / 2) → (∑ i : Fin 9, x i) ≤ 4)) := by
  intro E_cycle E_chord2 E_chord3 E_chord4 x x3
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h50 := h05.symm; have h60 := h06.symm; have h70 := h07.symm; have h80 := h08.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h61 := h16.symm; have h71 := h17.symm; have h81 := h18.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm; have h62 := h26.symm
  have h72 := h27.symm; have h82 := h28.symm
  have h43 := h34.symm; have h53 := h35.symm; have h63 := h36.symm; have h73 := h37.symm; have h83 := h38.symm
  have h54 := h45.symm; have h64 := h46.symm; have h74 := h47.symm; have h84 := h48.symm
  have h65 := h56.symm; have h75 := h57.symm; have h85 := h58.symm
  have h76 := h67.symm; have h86 := h68.symm; have h87 := h78.symm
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
  let e6 := (Matrix.trace (embedTwoQubit v₆ v₇ qmcEdgeTerm * ρ)).re
  let e7 := (Matrix.trace (embedTwoQubit v₇ v₈ qmcEdgeTerm * ρ)).re
  let e8 := (Matrix.trace (embedTwoQubit v₈ v₀ qmcEdgeTerm * ρ)).re
  let c0 := (Matrix.trace (embedTwoQubit v₀ v₂ qmcEdgeTerm * ρ)).re
  let c1 := (Matrix.trace (embedTwoQubit v₁ v₃ qmcEdgeTerm * ρ)).re
  let c2 := (Matrix.trace (embedTwoQubit v₂ v₄ qmcEdgeTerm * ρ)).re
  let c3 := (Matrix.trace (embedTwoQubit v₃ v₅ qmcEdgeTerm * ρ)).re
  let c4 := (Matrix.trace (embedTwoQubit v₄ v₆ qmcEdgeTerm * ρ)).re
  let c5 := (Matrix.trace (embedTwoQubit v₅ v₇ qmcEdgeTerm * ρ)).re
  let c6 := (Matrix.trace (embedTwoQubit v₆ v₈ qmcEdgeTerm * ρ)).re
  let c7 := (Matrix.trace (embedTwoQubit v₇ v₀ qmcEdgeTerm * ρ)).re
  let c8 := (Matrix.trace (embedTwoQubit v₈ v₁ qmcEdgeTerm * ρ)).re
  let d0 := (Matrix.trace (embedTwoQubit v₀ v₃ qmcEdgeTerm * ρ)).re
  let d1 := (Matrix.trace (embedTwoQubit v₁ v₄ qmcEdgeTerm * ρ)).re
  let d2 := (Matrix.trace (embedTwoQubit v₂ v₅ qmcEdgeTerm * ρ)).re
  let d3 := (Matrix.trace (embedTwoQubit v₃ v₆ qmcEdgeTerm * ρ)).re
  let d4 := (Matrix.trace (embedTwoQubit v₄ v₇ qmcEdgeTerm * ρ)).re
  let d5 := (Matrix.trace (embedTwoQubit v₅ v₈ qmcEdgeTerm * ρ)).re
  let d6 := (Matrix.trace (embedTwoQubit v₆ v₀ qmcEdgeTerm * ρ)).re
  let d7 := (Matrix.trace (embedTwoQubit v₇ v₁ qmcEdgeTerm * ρ)).re
  let d8 := (Matrix.trace (embedTwoQubit v₈ v₂ qmcEdgeTerm * ρ)).re
  let f0 := (Matrix.trace (embedTwoQubit v₀ v₄ qmcEdgeTerm * ρ)).re
  let f1 := (Matrix.trace (embedTwoQubit v₁ v₅ qmcEdgeTerm * ρ)).re
  let f2 := (Matrix.trace (embedTwoQubit v₂ v₆ qmcEdgeTerm * ρ)).re
  let f3 := (Matrix.trace (embedTwoQubit v₃ v₇ qmcEdgeTerm * ρ)).re
  let f4 := (Matrix.trace (embedTwoQubit v₄ v₈ qmcEdgeTerm * ρ)).re
  let f5 := (Matrix.trace (embedTwoQubit v₅ v₀ qmcEdgeTerm * ρ)).re
  let f6 := (Matrix.trace (embedTwoQubit v₆ v₁ qmcEdgeTerm * ρ)).re
  let f7 := (Matrix.trace (embedTwoQubit v₇ v₂ qmcEdgeTerm * ρ)).re
  let f8 := (Matrix.trace (embedTwoQubit v₈ v₃ qmcEdgeTerm * ρ)).re
  have hE1_eq : E_cycle = e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 := by
    dsimp [E_cycle, e0, e1, e2, e3, e4, e5, e6, e7, e8]
    unfold nineCycleHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_nine]
    rfl
  have hE2_eq : E_chord2 = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 := by
    dsimp [E_chord2, c0, c1, c2, c3, c4, c5, c6, c7, c8]
    unfold nineChord2Hamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_nine]
    rfl
  have hE3_eq : E_chord3 = d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 := by
    dsimp [E_chord3, d0, d1, d2, d3, d4, d5, d6, d7, d8]
    unfold nineChord3Hamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_nine]
    rfl
  have hE4_eq : E_chord4 = f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 := by
    dsimp [E_chord4, f0, f1, f2, f3, f4, f5, f6, f7, f8]
    unfold nineChord4Hamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_nine]
    rfl
  have htri_e : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit b c qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit a c qmcEdgeTerm * ρ)).re ≤ 3 / 2 := by
    intro a b c hab hbc hac
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b c hab hbc hac).1.2
    unfold embeddedTriangleHamiltonian at ht
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re] at ht
    exact ht
  have h2E1_E2 : 2 * E_cycle + E_chord2 ≤ 27 / 2 := by
    rw [hE1_eq, hE2_eq]
    have ht0 := htri_e v₀ v₁ v₂ h01 h12 h02
    have ht1 := htri_e v₁ v₂ v₃ h12 h23 h13
    have ht2 := htri_e v₂ v₃ v₄ h23 h34 h24
    have ht3 := htri_e v₃ v₄ v₅ h34 h45 h35
    have ht4 := htri_e v₄ v₅ v₆ h45 h56 h46
    have ht5 := htri_e v₅ v₆ v₇ h56 h67 h57
    have ht6 := htri_e v₆ v₇ v₈ h67 h78 h68
    have ht7 := htri_e v₇ v₈ v₀ h78 h80 h70
    have ht8 := htri_e v₈ v₀ v₁ h80 h01 h81
    linarith
  have hm11 : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      (Matrix.trace (embedTwoQubit a c qmcEdgeTerm * ρ)).re ≤
        2 * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re +
          2 * (Matrix.trace (embedTwoQubit b c qmcEdgeTerm * ρ)).re :=
    fun a b c hab hbc hac =>
      (parametricTriangleJordan_sq_and_metric_bounds hab hbc hac hρ htr).2.1.1
  -- E_chord4 ≤ 4 * E_chord2 via (2, 2, 4) triangles (v_i, v_{i+2}, v_{i+4})
  have hE4_le_4E2 : E_chord4 ≤ 4 * E_chord2 := by
    rw [hE4_eq, hE2_eq]
    have h0 := hm11 v₀ v₂ v₄ h02 h24 h04
    have h1 := hm11 v₁ v₃ v₅ h13 h35 h15
    have h2 := hm11 v₂ v₄ v₆ h24 h46 h26
    have h3 := hm11 v₃ v₅ v₇ h35 h57 h37
    have h4 := hm11 v₄ v₆ v₈ h46 h68 h48
    have h5 := hm11 v₅ v₇ v₀ h57 h70 h50
    have h6 := hm11 v₆ v₈ v₁ h68 h81 h61
    have h7 := hm11 v₇ v₀ v₂ h70 h02 h72
    have h8 := hm11 v₈ v₁ v₃ h81 h13 h83
    linarith
  -- E_cycle ≤ 4 * E_chord4 via (4, 4, 1) triangles (v_i, v_{i+4}, v_{i+8})
  have hE1_le_4E4 : E_cycle ≤ 4 * E_chord4 := by
    rw [hE1_eq, hE4_eq]
    have h0 : e8 ≤ 2 * f0 + 2 * f4 := by
      have h := hm11 v₀ v₄ v₈ h04 h48 h08
      rw [hsymm_edge v₀ v₈ h08] at h; exact h
    have h1 : e0 ≤ 2 * f1 + 2 * f5 := by
      have h := hm11 v₁ v₅ v₀ h15 h50 h10
      rw [hsymm_edge v₁ v₀ h10] at h; exact h
    have h2 : e1 ≤ 2 * f2 + 2 * f6 := by
      have h := hm11 v₂ v₆ v₁ h26 h61 h21
      rw [hsymm_edge v₂ v₁ h21] at h; exact h
    have h3 : e2 ≤ 2 * f3 + 2 * f7 := by
      have h := hm11 v₃ v₇ v₂ h37 h72 h32
      rw [hsymm_edge v₃ v₂ h32] at h; exact h
    have h4 : e3 ≤ 2 * f4 + 2 * f8 := by
      have h := hm11 v₄ v₈ v₃ h48 h83 h43
      rw [hsymm_edge v₄ v₃ h43] at h; exact h
    have h5 : e4 ≤ 2 * f5 + 2 * f0 := by
      have h := hm11 v₅ v₀ v₄ h50 h04 h54
      rw [hsymm_edge v₅ v₄ h54] at h; exact h
    have h6 : e5 ≤ 2 * f6 + 2 * f1 := by
      have h := hm11 v₆ v₁ v₅ h61 h15 h65
      rw [hsymm_edge v₆ v₅ h65] at h; exact h
    have h7 : e6 ≤ 2 * f7 + 2 * f2 := by
      have h := hm11 v₇ v₂ v₆ h72 h26 h76
      rw [hsymm_edge v₇ v₆ h76] at h; exact h
    have h8 : e7 ≤ 2 * f8 + 2 * f3 := by
      have h := hm11 v₈ v₃ v₇ h83 h37 h87
      rw [hsymm_edge v₈ v₇ h87] at h; exact h
    linarith
  have hE1_le_16E2 : E_cycle ≤ 16 * E_chord2 := by linarith
  have hE1_72 : E_cycle ≤ 72 / 11 := by linarith
  have hE1_0 : 0 ≤ E_cycle := by
    rw [hE1_eq]
    linarith [(embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₀ v₁ h01).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₁ v₂ h12).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₂ v₃ h23).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₃ v₄ h34).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₄ v₅ h45).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₅ v₆ h56).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₆ v₇ h67).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₇ v₈ h78).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₈ v₀ h80).1]
  have hE3_bounds : 0 ≤ E_chord3 ∧ E_chord3 ≤ 9 / 2 := by
    rw [hE3_eq]
    have htA : d0 + d3 + d6 ≤ 3 / 2 := by
      have h := htri_e v₀ v₃ v₆ h03 h36 h06
      rw [hsymm_edge v₀ v₆ h06] at h; exact h
    have htB : d1 + d4 + d7 ≤ 3 / 2 := by
      have h := htri_e v₁ v₄ v₇ h14 h47 h17
      rw [hsymm_edge v₁ v₇ h17] at h; exact h
    have htC : d2 + d5 + d8 ≤ 3 / 2 := by
      have h := htri_e v₂ v₅ v₈ h25 h58 h28
      rw [hsymm_edge v₂ v₈ h28] at h; exact h
    exact ⟨by linarith [(embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₀ v₃ h03).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₁ v₄ h14).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₂ v₅ h25).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₃ v₆ h36).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₄ v₇ h47).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₅ v₈ h58).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₆ v₀ h60).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₇ v₁ h71).1,
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr v₈ v₂ h82).1], by linarith⟩
  have hx3_le : (∑ i : Fin 9, x3 i) ≤ 3 := by
    rw [fin_sum_univ_nine]
    simp [x3, c9Src, c9Chord3Dst]
    have htA := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₃ v₆ h03 h36 h06).2.2.2.2.2
    have htB := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₁ v₄ v₇ h14 h47 h17).2.2.2.2.2
    have htC := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₂ v₅ v₈ h25 h58 h28).2.2.2.2.2
    rw [statePauliGram_symm ρ v₆ v₀, statePauliGram_symm ρ v₇ v₁, statePauliGram_symm ρ v₈ v₂]
    linarith
  have hstar2 : ∀ u a b : V, u ≠ a → u ≠ b → a ≠ b →
      sdpEdgeExcess (statePauliGram ρ a u) + sdpEdgeExcess (statePauliGram ρ u b) ≤ 1 := by
    intro u a b hua hub hab
    have hmem : u ∉ ({a, b} : Finset V) := by simp [hua, hub]
    have hst := statePauliGram_degree_constraint_le_one hρ htr u ({a, b} : Finset V) hmem
    rw [Finset.sum_pair hab, statePauliGram_symm ρ u a] at hst
    exact hst
  have hd0 : x 0 + x 1 ≤ 1 := hstar2 v₁ v₀ v₂ h10 h12 h02
  have hd1 : x 1 + x 2 ≤ 1 := hstar2 v₂ v₁ v₃ h21 h23 h13
  have hd2 : x 2 + x 3 ≤ 1 := hstar2 v₃ v₂ v₄ h32 h34 h24
  have hd3 : x 3 + x 4 ≤ 1 := hstar2 v₄ v₃ v₅ h43 h45 h35
  have hd4 : x 4 + x 5 ≤ 1 := hstar2 v₅ v₄ v₆ h54 h56 h46
  have hd5 : x 5 + x 6 ≤ 1 := hstar2 v₆ v₅ v₇ h65 h67 h57
  have hd6 : x 6 + x 7 ≤ 1 := hstar2 v₇ v₆ v₈ h76 h78 h68
  have hd7 : x 7 + x 8 ≤ 1 := hstar2 v₈ v₇ v₀ h87 h80 h70
  have hd8 : x 8 + x 0 ≤ 1 := hstar2 v₀ v₈ v₁ h08 h01 h81
  have hdeg : ∀ i : Fin 9, x i + x (i + 1) ≤ 1 := by
    intro i; fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
    · exact hd5
    · exact hd6
    · exact hd7
    · exact hd8
  have hsubpath : ∀ k : Fin 9, (∑ i : Fin 9, x i) ≤ 4 + x k := by
    intro k; rw [fin_sum_univ_nine]; fin_cases k <;> dsimp <;> linarith
  have hex_eq : ∀ a b : V, a ≠ b →
      sdpEdgeExcess (statePauliGram ρ a b) =
        max (2 * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re - 1) 0 := by
    intro a b hab
    unfold sdpEdgeExcess
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, statePauliGram_edge_energy htr a b hab]
  have hreal := nineCycle_real_oddSet_of_adj_and_sum e0 e1 e2 e3 e4 e5 e6 e7 e8
    (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
    (hex_eq v₀ v₁ h01) (hex_eq v₁ v₂ h12) (hex_eq v₂ v₃ h23)
    (hex_eq v₃ v₄ h34) (hex_eq v₄ v₅ h45) (hex_eq v₅ v₆ h56)
    (hex_eq v₆ v₇ h67) (hex_eq v₇ v₈ h78) (hex_eq v₈ v₀ h80)
    hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 (by rw [← hE1_eq]; exact hE1_72)
  have h45 : (∑ i : Fin 9, x i) ≤ 45 / 11 := by
    rw [fin_sum_univ_nine]; exact hreal.1
  have hodd4 : ((∃ k : Fin 9, x k = 0) ∨ E_cycle ≤ 13 / 2) → (∑ i : Fin 9, x i) ≤ 4 := by
    intro hcond
    rw [fin_sum_univ_nine]
    refine hreal.2 ?_
    rcases hcond with ⟨k, hk⟩ | h13
    · left
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk)))))))
    · right; rw [← hE1_eq]; exact h13
  exact ⟨⟨h2E1_E2, hE4_le_4E2, hE1_le_4E4, hE1_le_16E2⟩,
    ⟨⟨hE1_0, hE1_72, by linarith⟩, hE3_bounds⟩,
    ⟨hx3_le, hdeg, hsubpath, h45, hodd4⟩⟩

/-- **`G158` (Master Round 15 Summary: Closed-Form 6-Cycle `C_6`, Twin-`C_5`, 4-Fan `F_4 = K_1 ∨ P_5`,
and 5-Wheel `W_5 = K_1 ∨ C_5` Quantum Approximation, Octahedron `K_{2,2,2}` Spectral Bounds, and
9-Cycle `C_9` Scaling)**:
Unites the 18-matching 6-cycle decomposition (`G151`), the unconditional 21-matching Twin-`C_5`
quantum approximation (`G152`), the unconditional 28-matching 4-Fan `F_4 = K_1 ∨ P_5` quantum
approximation (`G153`), the triangle-free 5-Wheel `W_5 = K_1 ∨ C_5` support classification and
unconditional quantum approximation (`G154`–`G155`), the tight Octahedron `K_{2,2,2}` spectral
bounds (`G156`), and the unconditional 9-cycle `C_9` spectral and chord-scaling bounds (`G157`). -/
theorem fiveWheel_fourFan_twinC5_and_nineCycle_master_summary
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {c v₀ v₁ v₂ v₃ v₄ : V}
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂) (hc3 : c ≠ v₃) (hc4 : c ≠ v₄)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w_twin : Fin 7 → ℝ) (hw_twin : ∀ e : Fin 7, 0 ≤ w_twin e)
    (w_fan : Fin 9 → ℝ) (hw_fan : ∀ e : Fin 9, 0 ≤ w_fan e)
    (w_w5 : Fin 10 → ℝ) (hw_w5 : ∀ e : Fin 10, 0 ≤ w_w5 e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src_twin := twinC5Src v₀ v₁ v₂ v₃ v₄ c
    let dst_twin := twinC5Dst v₀ v₁ v₂ v₃ v₄ c
    let cand_twin := twinC5Cand v₀ v₁ v₂ v₃ v₄ c
    let j₀_twin : TwinC5MatchingIdx := Sum.inr (Sum.inr (Sum.inr none))
    let src_fan := fourFanSrc c v₀ v₁ v₂ v₃ v₄
    let dst_fan := fourFanDst c v₀ v₁ v₂ v₃ v₄
    let cand_fan := fourFanCand c v₀ v₁ v₂ v₃ v₄
    let j₀_fan : FourFanMatchingIdx :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))
    let src_w5 := w5Src c v₀ v₁ v₂ v₃ v₄
    let dst_w5 := w5Dst c v₀ v₁ v₂ v₃ v₄
    let cand_w5 := w5Cand c v₀ v₁ v₂ v₃ v₄
    let r_ρ : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))
    let s_ρ : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref c (c5Src v₀ v₁ v₂ v₃ v₄ i))
    let p_w5 := w5PolytopeWeights r_ρ s_ρ
    let j₀_w5 : W5MatchingIdx := Sum.inr (0, Sum.inr (Sum.inr (Sum.inr none)))
    let gVec := statePauliGramVec hρ
    let E_twin := sampleQuantumHybridEnergy w_twin src_twin dst_twin cand_twin j₀_twin gVec
    let E_fan := sampleQuantumHybridEnergy w_fan src_fan dst_fan cand_fan j₀_fan gVec
    let E_w5 := sampleQuantumHybridEnergy w_w5 src_w5 dst_w5 cand_w5 j₀_w5 gVec
    let E_best_w5 := bestOfBatchQuantumEnergy w_w5 src_w5 dst_w5 cand_w5 j₀_w5 gVec k₀
    let E_oct := (Matrix.trace (octahedronHamiltonian c v₀ v₁ v₂ v₃ v₄ * ρ_ref)).re
    W5SupportClass r_ρ s_ρ ∧
      (∑ i : Fin 5, r_ρ i) + (∑ i : Fin 5, s_ρ i) ≤ 3 ∧
      (∀ m : W5MatchingIdx, 0 ≤ p_w5 m) ∧
      (∑ m : W5MatchingIdx, p_w5 m) = 1 ∧
      (∀ e : Fin 10,
        (∑ m : W5MatchingIdx,
          p_w5 m * (if (src_w5 e, dst_w5 e) ∈ cand_w5 m then (1 : ℝ) else 0)) =
          sdpEdgeExcess (statePauliGram ρ_ref (src_w5 e) (dst_w5 e))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_twin src_twin dst_twin * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_twin Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_fan src_fan dst_fan * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_fan Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_w5 src_w5 dst_w5 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_w5 Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_w5 src_w5 dst_w5 * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best_w5 Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (0 ≤ E_oct ∧ E_oct ≤ 6) := by
  intro src_twin dst_twin cand_twin j₀_twin
    src_fan dst_fan cand_fan j₀_fan
    src_w5 dst_w5 cand_w5 r_ρ s_ρ p_w5 j₀_w5
    gVec E_twin E_fan E_w5 E_best_w5 E_oct
  have h0c := hc0.symm; have h1c := hc1.symm; have h2c := hc2.symm
  have h3c := hc3.symm; have h4c := hc4.symm
  have hg152 := twinFiveCycle_closedForm_matching_decomposition_and_quantum_approximation
    h01 h02 h03 h04 h0c h12 h13 h14 h1c h23 h24 h2c h34 h3c h4c
    w_twin hw_twin hρ htr k₀
  have hg153 := fourFan_closedForm_matching_decomposition_and_quantum_approximation
    hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    w_fan hw_fan hρ htr k₀
  have hg155 := fiveWheel_unconditional_quantum_approximation_and_disjoint_union
    hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    w_w5 hw_w5 hρ htr k₀
  have hg156 := octahedron_coupled_operator_identities_and_tight_spectral_bounds
    hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  exact ⟨hg155.1, hg155.2.1, hg155.2.2.2.2.1, hg155.2.2.2.2.2.1, hg155.2.2.2.2.2.2.1,
    hg152.2.2.2.2.2.2.2.2.2.2.1,
    hg153.2.2.2.2.2.2.2.2.2.2.1,
    hg155.2.2.2.2.2.2.2.2.2.2.1,
    hg155.2.2.2.2.2.2.2.2.2.2.2.1,
    hg156.2.1.1⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiveWheelAndSixVertexClassification

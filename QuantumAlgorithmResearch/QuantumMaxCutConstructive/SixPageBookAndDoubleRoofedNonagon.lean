import QuantumAlgorithmResearch.QuantumMaxCutConstructive.NineCycleUnconditionalAndCutVertex
set_option backward.isDefEq.respectTransparency false
/-!
# Six-page book matching decomposition (G183)

For eight distinct vertices, the two spine degree bounds and page-triangle bounds
admit an exact finite matching distribution on `B₆ = K₂ ∨ K̄₆`. Merging either
pages 0/1 or pages 2/3 reduces to the existing five-page construction; splitting
that page preserves all thirteen edge marginals. The physical Pauli Gram
excesses satisfy these hypotheses, giving a state-to-state expectation bound.

The candidate index includes both regimes and can repeat matchings; its cardinality
is not a count of distinct graph matchings. The finite-precision conclusion still
requires its explicit aggregate error and reference-energy hypotheses. This does
not establish an efficient general-graph algorithm or settle the general case.

The inherited module FQN is preserved. Roofed-cycle extensions and improved
11/15-cycle spectral bounds are future work, not declarations of this module.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SixPageBookAndDoubleRoofedNonagon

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
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.OctahedronAndCompleteSixClassification
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.NineCycleUnconditionalAndCutVertex

noncomputable section

/-! ## Part I: Closed-Form Finite Matching Decomposition and Unconditional Quantum Approximation on the 8-Vertex, 13-Edge 6-Page Book Graph `B_6 = K_2 ∨ K̄_6` and `K_{2, 6}` (`G183`) -/

/-- Source vertex map `book6Src a b u₀ u₁ u₂ u₃ u₄ u₅ : Fin 13 → V` for the 13-edge 6-page book graph
`B_6(a, b; u₀, u₁, u₂, u₃, u₄, u₅) = K_2(a, b) ∨ K̄_6(u₀, u₁, u₂, u₃, u₄, u₅)`:
- Edge `0`: spine edge `(a, b)`;
- Edges `1..6`: star edges `(a, u₀), ..., (a, u₅)` centered at `a`;
- Edges `7..12`: star edges `(b, u₀), ..., (b, u₅)` centered at `b`. -/
def book6Src {V : Type*} (a b _u₀ _u₁ _u₂ _u₃ _u₄ _u₅ : V) (i : Fin 13) : V :=
  match i.val with
  | 0 => a
  | 1 => a
  | 2 => a
  | 3 => a
  | 4 => a
  | 5 => a
  | 6 => a
  | _ => b

/-- Destination vertex map `book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅ : Fin 13 → V` for the 13-edge 6-page book
graph `B_6(a, b; u₀, u₁, u₂, u₃, u₄, u₅)`. -/
def book6Dst {V : Type*} (_a b u₀ u₁ u₂ u₃ u₄ u₅ : V) (i : Fin 13) : V :=
  match i.val with
  | 0 => b
  | 1 => u₀
  | 2 => u₁
  | 3 => u₂
  | 4 => u₃
  | 5 => u₄
  | 6 => u₅
  | 7 => u₀
  | 8 => u₁
  | 9 => u₂
  | 10 => u₃
  | 11 => u₄
  | _ => u₅

/-- Assembled 13-edge weight/excess vector `book6EdgeVec eab p q : Fin 13 → ℝ` on
`B_6(a, b; u₀, u₁, u₂, u₃, u₄, u₅)`. -/
def book6EdgeVec (eab : ℝ) (p q : Fin 6 → ℝ) (i : Fin 13) : ℝ :=
  match i.val with
  | 0 => eab
  | 1 => p 0
  | 2 => p 1
  | 3 => p 2
  | 4 => p 3
  | 5 => p 4
  | 6 => p 5
  | 7 => q 0
  | 8 => q 1
  | 9 => q 2
  | 10 => q 3
  | 11 => q 4
  | _ => q 5

/-- Canonical `Fin 7` base matching family `book5BaseCand` for the 5-page book `B_5`. -/
def book5BaseCand (m : Book5MatchingIdx) : List (Fin 7 × Fin 7) :=
  book5Cand 0 1 2 3 4 5 6 m

/-- Retention ratio `book6SplitRatio p0 p1 q0 q1 m ∈ [0, 1]` for splitting merged page `0` of
`book5BaseCand m` into page `0` (`u₀`, `s = false`) and page `1` (`u₁`, `s = true`). -/
def book6SplitRatio (p0 p1 q0 q1 : ℝ) (m : Book5MatchingIdx) : ℝ :=
  if (0, 2) ∈ book5BaseCand m then
    if p0 + p1 = 0 then 0 else p0 / (p0 + p1)
  else if (1, 2) ∈ book5BaseCand m then
    if q0 + q1 = 0 then 0 else q0 / (q0 + q1)
  else 1

/-- Index type `Book6OrderedIdx := Book5MatchingIdx × Bool` for an ordered 6-page book (two split choices per five-page candidate). -/
abbrev Book6OrderedIdx : Type := Book5MatchingIdx × Bool

/-- Candidate matching family `book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ : Book6OrderedIdx → List (V × V)`
for an ordered 6-page book where pages `0` and `1` are merged and split. -/
def book6OrderedCand {V : Type*} (a b u₀ u₁ u₂ u₃ u₄ u₅ : V) (ms : Book6OrderedIdx) : List (V × V) :=
  if ms.2 then book5Cand a b u₁ u₂ u₃ u₄ u₅ ms.1
  else book5Cand a b u₀ u₂ u₃ u₄ u₅ ms.1

/-- Closed-form finite convex weight distribution `book6OrderedWeights eab p q : Book6OrderedIdx → ℝ`
for an ordered 6-page book where `(p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab`. -/
def book6OrderedWeights (eab : ℝ) (p q : Fin 6 → ℝ) (ms : Book6OrderedIdx) : ℝ :=
  let w5 := book5PolytopeWeights eab ![p 0 + p 1, p 2, p 3, p 4, p 5] ![q 0 + q 1, q 2, q 3, q 4, q 5] ms.1
  let θ := book6SplitRatio (p 0) (p 1) (q 0) (q 1) ms.1
  if ms.2 then w5 * (1 - θ) else w5 * θ

/-- Active 2-branch regime selector `book6Regime eab p q : Bool` on `B_6`:
returns `true` if `(p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab`, and `false` otherwise (in which case
`(p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab` by the two 7-leaf star bounds at `a` and `b`). -/
def book6Regime (eab : ℝ) (p q : Fin 6 → ℝ) : Bool :=
  decide ((p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab)

/-- Unified matching index type `Book6MatchingIdx := Bool × Book6OrderedIdx` (two ordered regimes)
for the 6-page book graph `B_6 = K_2 ∨ K̄_6`. -/
abbrev Book6MatchingIdx : Type := Bool × Book6OrderedIdx

/-- Candidate matching family `book6Cand a b u₀ u₁ u₂ u₃ u₄ u₅ : Book6MatchingIdx → List (V × V)`
across the 2 page-pair regimes of `B_6(a, b; u₀, u₁, u₂, u₃, u₄, u₅)`. -/
def book6Cand {V : Type*} (a b u₀ u₁ u₂ u₃ u₄ u₅ : V) (m : Book6MatchingIdx) : List (V × V) :=
  if m.1 then book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ m.2
  else book6OrderedCand a b u₂ u₃ u₀ u₁ u₄ u₅ m.2

/-- Closed-form convex weight distribution `book6PolytopeWeights eab p q : Book6MatchingIdx → ℝ`
on the 6-page book graph `B_6 = K_2 ∨ K̄_6`. -/
def book6PolytopeWeights (eab : ℝ) (p q : Fin 6 → ℝ) (m : Book6MatchingIdx) : ℝ :=
  if m.1 = book6Regime eab p q then
    if m.1 then book6OrderedWeights eab p q m.2
    else book6OrderedWeights eab ![p 2, p 3, p 0, p 1, p 4, p 5] ![q 2, q 3, q 0, q 1, q 4, q 5] m.2
  else 0

theorem book5Cand_map {α β : Type*} (f : α → β) (a b u₀ u₁ u₂ u₃ u₄ : α)
    (m : Book5MatchingIdx) :
    (book5Cand a b u₀ u₁ u₂ u₃ u₄ m).map (Prod.map f f) =
      book5Cand (f a) (f b) (f u₀) (f u₁) (f u₂) (f u₃) (f u₄) m := by
  rcases m with ⟨r, ms⟩
  cases r <;> exact book5OrderedCand_map f a b _ _ _ _ _ ms

theorem book6OrderedCand_map {α β : Type*} (f : α → β) (a b u₀ u₁ u₂ u₃ u₄ u₅ : α)
    (ms : Book6OrderedIdx) :
    (book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms).map (Prod.map f f) =
      book6OrderedCand (f a) (f b) (f u₀) (f u₁) (f u₂) (f u₃) (f u₄) (f u₅) ms := by
  rcases ms with ⟨m, b_flag⟩
  cases b_flag <;> exact book5Cand_map f a b _ _ _ _ _ m

theorem book6SplitRatio_bounds {p0 p1 q0 q1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (m : Book5MatchingIdx) :
    0 ≤ book6SplitRatio p0 p1 q0 q1 m ∧ book6SplitRatio p0 p1 q0 q1 m ≤ 1 := by
  unfold book6SplitRatio
  by_cases h1 : (0, 2) ∈ book5BaseCand m
  · rw [if_pos h1]
    exact ⟨(ratio_bounds_and_mul_add hp0 hp1).1, (ratio_bounds_and_mul_add hp0 hp1).2.1⟩
  · rw [if_neg h1]
    by_cases h2 : (1, 2) ∈ book5BaseCand m
    · rw [if_pos h2]
      exact ⟨(ratio_bounds_and_mul_add hq0 hq1).1, (ratio_bounds_and_mul_add hq0 hq1).2.1⟩
    · rw [if_neg h2]
      exact ⟨by norm_num, le_rfl⟩

theorem book6BaseOrderedCand_isValid (ms : Book6OrderedIdx) :
    IsValidMatching (book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 ms) := by
  rcases ms with ⟨⟨r5, ⟨⟨r4, j⟩, b5⟩⟩, b6⟩
  cases r5 <;> fin_cases r4 <;> cases b5 <;> cases b6 <;> revert j <;> decide

theorem book6BaseOrderedCand_orient (ms : Book6OrderedIdx) (e : Fin 13) :
    (book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e, book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e) ∉
      book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 ms := by
  rcases ms with ⟨⟨r5, ⟨⟨r4, j⟩, b5⟩⟩, b6⟩
  cases r5 <;> fin_cases r4 <;> cases b5 <;> cases b6 <;> revert j e <;> decide

/-- Map each of the 13 edges of `B_6` to the corresponding edge of the merged 5-page book `B_5`. -/
def book6ToBook5Edge (e : Fin 13) : Fin 11 :=
  match e.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 6
  | 9 => 7
  | 10 => 8
  | 11 => 9
  | _ => 10

private theorem book6Base_mem_false (m : Book5MatchingIdx) (e : Fin 13) :
    ((book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e, book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
      book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 (m, false)) ↔
    (e ≠ 2 ∧ e ≠ 8 ∧
      (book5Src (0 : Fin 7) 1 2 3 4 5 6 (book6ToBook5Edge e),
        book5Dst (0 : Fin 7) 1 2 3 4 5 6 (book6ToBook5Edge e)) ∈ book5BaseCand m) := by
  rcases m with ⟨r5, ⟨⟨r4, j⟩, b5⟩⟩
  cases r5 <;> fin_cases r4 <;> cases b5 <;> revert j e <;> decide

private theorem book6Base_mem_true (m : Book5MatchingIdx) (e : Fin 13) :
    ((book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e, book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
      book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 (m, true)) ↔
    (e ≠ 1 ∧ e ≠ 7 ∧
      (book5Src (0 : Fin 7) 1 2 3 4 5 6 (book6ToBook5Edge e),
        book5Dst (0 : Fin 7) 1 2 3 4 5 6 (book6ToBook5Edge e)) ∈ book5BaseCand m) := by
  rcases m with ⟨r5, ⟨⟨r4, j⟩, b5⟩⟩
  cases r5 <;> fin_cases r4 <;> cases b5 <;> revert j e <;> decide

private theorem book5BaseCand_not_both_page0 (m : Book5MatchingIdx) :
    ¬((0, 2) ∈ book5BaseCand m ∧ (1, 2) ∈ book5BaseCand m) := by
  rcases m with ⟨r5, ⟨⟨r4, j⟩, b5⟩⟩
  cases r5 <;> fin_cases r4 <;> cases b5 <;> revert j <;> decide

theorem book6Ordered_bool_edge_sum (p0 p1 q0 q1 : ℝ) (m : Book5MatchingIdx) (e : Fin 13) :
    let θ := book6SplitRatio p0 p1 q0 q1 m
    let ind6 (s : Bool) : ℝ :=
      if (book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e, book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
          book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 (m, s)
        then 1 else 0
    let ind5 (i : Fin 11) : ℝ :=
      if (book5Src (0 : Fin 7) 1 2 3 4 5 6 i, book5Dst (0 : Fin 7) 1 2 3 4 5 6 i) ∈ book5BaseCand m
        then 1 else 0
    let rp := if p0 + p1 = 0 then 0 else p0 / (p0 + p1)
    let rq := if q0 + q1 = 0 then 0 else q0 / (q0 + q1)
    θ * ind6 false + (1 - θ) * ind6 true =
      (match e.val with
        | 1 => rp
        | 2 => 1 - rp
        | 7 => rq
        | 8 => 1 - rq
        | _ => 1) * ind5 (book6ToBook5Edge e) := by
  intro θ ind6 ind5 rp rq
  have h0_f := book6Base_mem_false m e
  have h0_t := book6Base_mem_true m e
  have hnot_both := book5BaseCand_not_both_page0 m
  dsimp [ind6, ind5, θ, book6SplitRatio]
  rw [if_congr h0_f rfl rfl, if_congr h0_t rfl rfl]
  fin_cases e <;> dsimp [book6ToBook5Edge, book5Src, book5Dst]
  · by_cases h01 : ((0 : Fin 7), (1 : Fin 7)) ∈ book5BaseCand m <;> simp [h01]
  · by_cases h02 : ((0 : Fin 7), (2 : Fin 7)) ∈ book5BaseCand m <;> simp [h02, rp]
  · by_cases h02 : ((0 : Fin 7), (2 : Fin 7)) ∈ book5BaseCand m <;> simp [h02, rp]
  · by_cases h03 : ((0 : Fin 7), (3 : Fin 7)) ∈ book5BaseCand m <;> simp [h03]
  · by_cases h04 : ((0 : Fin 7), (4 : Fin 7)) ∈ book5BaseCand m <;> simp [h04]
  · by_cases h05 : ((0 : Fin 7), (5 : Fin 7)) ∈ book5BaseCand m <;> simp [h05]
  · by_cases h06 : ((0 : Fin 7), (6 : Fin 7)) ∈ book5BaseCand m <;> simp [h06]
  · by_cases h12 : ((1 : Fin 7), (2 : Fin 7)) ∈ book5BaseCand m
    · have h02 : ((0 : Fin 7), (2 : Fin 7)) ∉ book5BaseCand m := fun h => hnot_both ⟨h, h12⟩
      simp [h12, h02, rq]
    · simp [h12]
  · by_cases h12 : ((1 : Fin 7), (2 : Fin 7)) ∈ book5BaseCand m
    · have h02 : ((0 : Fin 7), (2 : Fin 7)) ∉ book5BaseCand m := fun h => hnot_both ⟨h, h12⟩
      simp [h12, h02, rq]
    · simp [h12]
  · by_cases h13 : ((1 : Fin 7), (3 : Fin 7)) ∈ book5BaseCand m <;> simp [h13]
  · by_cases h14 : ((1 : Fin 7), (4 : Fin 7)) ∈ book5BaseCand m <;> simp [h14]
  · by_cases h15 : ((1 : Fin 7), (5 : Fin 7)) ∈ book5BaseCand m <;> simp [h15]
  · by_cases h16 : ((1 : Fin 7), (6 : Fin 7)) ∈ book5BaseCand m <;> simp [h16]

theorem fin8Vec_injective {V : Type*} {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆) (h27 : v₂ ≠ v₇)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇)
    (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h67 : v₆ ≠ v₇) :
    Function.Injective (![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : Fin 8 → V) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h50 := h05.symm; have h60 := h06.symm; have h70 := h07.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h61 := h16.symm; have h71 := h17.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm; have h62 := h26.symm; have h72 := h27.symm
  have h43 := h34.symm; have h53 := h35.symm; have h63 := h36.symm; have h73 := h37.symm
  have h54 := h45.symm; have h64 := h46.symm; have h74 := h47.symm
  have h65 := h56.symm; have h75 := h57.symm; have h76 := h67.symm
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | contradiction

theorem book6Ordered_closedForm_matching_decomposition
    {V : Type*} [DecidableEq V] [Fintype V]
    {a b u₀ u₁ u₂ u₃ u₄ u₅ : V}
    (hab : a ≠ b)
    (hau0 : a ≠ u₀) (hau1 : a ≠ u₁) (hau2 : a ≠ u₂) (hau3 : a ≠ u₃) (hau4 : a ≠ u₄) (hau5 : a ≠ u₅)
    (hbu0 : b ≠ u₀) (hbu1 : b ≠ u₁) (hbu2 : b ≠ u₂) (hbu3 : b ≠ u₃) (hbu4 : b ≠ u₄) (hbu5 : b ≠ u₅)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃) (hu04 : u₀ ≠ u₄) (hu05 : u₀ ≠ u₅)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu14 : u₁ ≠ u₄) (hu15 : u₁ ≠ u₅)
    (hu23 : u₂ ≠ u₃) (hu24 : u₂ ≠ u₄) (hu25 : u₂ ≠ u₅)
    (hu34 : u₃ ≠ u₄) (hu35 : u₃ ≠ u₅) (hu45 : u₄ ≠ u₅)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (eab : ℝ) (p q : Fin 6 → ℝ)
    (heab : 0 ≤ eab) (hp : ∀ i : Fin 6, 0 ≤ p i) (hq : ∀ i : Fin 6, 0 ≤ q i)
    (hdeg_a : eab + p 0 + p 1 + p 2 + p 3 + p 4 + p 5 ≤ 1)
    (hdeg_b : eab + q 0 + q 1 + q 2 + q 3 + q 4 + q 5 ≤ 1)
    (htri : ∀ i : Fin 6, eab + p i + q i ≤ 1)
    (hpair01 : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab) :
    (∀ ms : Book6OrderedIdx, IsValidMatching (book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms)) ∧
      (∀ (ms : Book6OrderedIdx) (e : Fin 13),
        (book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅ e, book6Src a b u₀ u₁ u₂ u₃ u₄ u₅ e) ∉
          book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms) ∧
      (∀ ms : Book6OrderedIdx, 0 ≤ book6OrderedWeights eab p q ms) ∧
      (∑ ms : Book6OrderedIdx, book6OrderedWeights eab p q ms) = 1 ∧
      (∀ e : Fin 13,
        (∑ ms : Book6OrderedIdx,
          book6OrderedWeights eab p q ms *
            (if (book6Src a b u₀ u₁ u₂ u₃ u₄ u₅ e, book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅ e) ∈
                book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms
              then (1 : ℝ) else 0)) = book6EdgeVec eab p q e) := by
  let v8 : Fin 8 → V := ![a, b, u₀, u₁, u₂, u₃, u₄, u₅]
  have hv8 : Function.Injective v8 :=
    fin8Vec_injective hab hau0 hau1 hau2 hau3 hau4 hau5
      hbu0 hbu1 hbu2 hbu3 hbu4 hbu5
      hu01 hu02 hu03 hu04 hu05 hu12 hu13 hu14 hu15 hu23 hu24 hu25 hu34 hu35 hu45
  let v7 : Fin 7 → V := ![a, b, u₀, u₂, u₃, u₄, u₅]
  have hv7 : Function.Injective v7 :=
    fin7Vec_injective hab hau0 hau2 hau3 hau4 hau5
      hbu0 hbu2 hbu3 hbu4 hbu5
      hu02 hu03 hu04 hu05 hu23 hu24 hu25 hu34 hu35 hu45
  have hmap8 : ∀ ms : Book6OrderedIdx,
      book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms =
        (book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 ms).map (Prod.map v8 v8) :=
    fun ms => (book6OrderedCand_map v8 0 1 2 3 4 5 6 7 ms).symm
  have hs8 : ∀ e : Fin 13,
      book6Src a b u₀ u₁ u₂ u₃ u₄ u₅ e = v8 (book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e) := by
    intro e; fin_cases e <;> rfl
  have hd8 : ∀ e : Fin 13,
      book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅ e = v8 (book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) := by
    intro e; fin_cases e <;> rfl
  have hmap7 : ∀ m : Book5MatchingIdx,
      book5Cand a b u₀ u₂ u₃ u₄ u₅ m = (book5BaseCand m).map (Prod.map v7 v7) :=
    fun m => (book5Cand_map v7 0 1 2 3 4 5 6 m).symm
  have hs7 : ∀ i : Fin 11,
      book5Src a b u₀ u₂ u₃ u₄ u₅ i = v7 (book5Src (0 : Fin 7) 1 2 3 4 5 6 i) := by
    intro i; fin_cases i <;> rfl
  have hd7 : ∀ i : Fin 11,
      book5Dst a b u₀ u₂ u₃ u₄ u₅ i = v7 (book5Dst (0 : Fin 7) 1 2 3 4 5 6 i) := by
    intro i; fin_cases i <;> rfl
  have hvalid : ∀ ms : Book6OrderedIdx, IsValidMatching (book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms) := by
    intro ms
    rw [hmap8 ms]
    exact isValidMatching_map_of_injective hv8 (book6BaseOrderedCand_isValid ms)
  have horient : ∀ (ms : Book6OrderedIdx) (e : Fin 13),
      (book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅ e, book6Src a b u₀ u₁ u₂ u₃ u₄ u₅ e) ∉
        book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms := by
    intro ms e
    rw [hs8 e, hd8 e, hmap8 ms, mem_map_prod_of_injective hv8]
    exact book6BaseOrderedCand_orient ms e
  let p5 : Fin 5 → ℝ := ![p 0 + p 1, p 2, p 3, p 4, p 5]
  let q5 : Fin 5 → ℝ := ![q 0 + q 1, q 2, q 3, q 4, q 5]
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4; have hp5 := hp 5
  have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3; have hq4 := hq 4; have hq5 := hq 5
  have htr2 := htri 2; have htr3 := htri 3; have htr4 := htri 4; have htr5 := htri 5
  have hp5_0 : ∀ i : Fin 5, 0 ≤ p5 i := by
    intro i; fin_cases i <;> dsimp [p5] <;> linarith
  have hq5_0 : ∀ i : Fin 5, 0 ≤ q5 i := by
    intro i; fin_cases i <;> dsimp [q5] <;> linarith
  have htri5 : ∀ i : Fin 5, eab + p5 i + q5 i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [p5, q5] <;> linarith
  have hb5 := (fivePageBook_and_k25_closedForm_matching_and_quantum_approximation
    hab hau0 hau2 hau3 hau4 hau5 hbu0 hbu2 hbu3 hbu4 hbu5
    hu02 hu03 hu04 hu05 hu23 hu24 hu25 hu34 hu35 hu45
    (fun _ => 0) (fun _ => le_refl 0) hρ htr ()).2.2.1
    eab p5 q5 heab hp5_0 hq5_0 (by dsimp [p5]; linarith) (by dsimp [q5]; linarith) htri5
  rcases hb5 with ⟨_, _, hw5_0, hw5_sum, hw5_cov_V⟩
  let w5 := book5PolytopeWeights eab p5 q5
  have hw5_cov : ∀ i : Fin 11,
      (∑ m : Book5MatchingIdx,
        w5 m * (if (book5Src (0 : Fin 7) 1 2 3 4 5 6 i, book5Dst (0 : Fin 7) 1 2 3 4 5 6 i) ∈
            book5BaseCand m then (1 : ℝ) else 0)) = book5EdgeVec eab p5 q5 i := by
    intro i
    rw [← hw5_cov_V i]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hiff :
        ((book5Src (0 : Fin 7) 1 2 3 4 5 6 i, book5Dst (0 : Fin 7) 1 2 3 4 5 6 i) ∈ book5BaseCand m) ↔
        ((book5Src a b u₀ u₂ u₃ u₄ u₅ i, book5Dst a b u₀ u₂ u₃ u₄ u₅ i) ∈ book5Cand a b u₀ u₂ u₃ u₄ u₅ m) := by
      rw [hs7 i, hd7 i, hmap7 m, mem_map_prod_of_injective hv7]
    rw [if_congr hiff rfl rfl]
  have hw0 : ∀ ms : Book6OrderedIdx, 0 ≤ book6OrderedWeights eab p q ms := by
    rintro ⟨m, b_flag⟩
    have hm0 := hw5_0 m
    have hθ := book6SplitRatio_bounds hp0 hp1 hq0 hq1 m
    unfold book6OrderedWeights
    cases b_flag <;> dsimp
    · exact mul_nonneg hm0 hθ.1
    · exact mul_nonneg hm0 (by linarith [hθ.2])
  have hwsum : (∑ ms : Book6OrderedIdx, book6OrderedWeights eab p q ms) = 1 := by
    rw [Fintype.sum_prod_type]
    have hbool : ∀ m : Book5MatchingIdx,
        (∑ s : Bool, book6OrderedWeights eab p q (m, s)) = w5 m := by
      intro m
      rw [Fintype.sum_bool]
      dsimp [book6OrderedWeights, w5, p5, q5]
      ring
    simp_rw [hbool]
    exact hw5_sum
  have hcov : ∀ e : Fin 13,
      (∑ ms : Book6OrderedIdx,
        book6OrderedWeights eab p q ms *
          (if (book6Src a b u₀ u₁ u₂ u₃ u₄ u₅ e, book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅ e) ∈
              book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms
            then (1 : ℝ) else 0)) = book6EdgeVec eab p q e := by
    intro e
    have hmem_iff : ∀ ms : Book6OrderedIdx,
        ((book6Src a b u₀ u₁ u₂ u₃ u₄ u₅ e, book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅ e) ∈
          book6OrderedCand a b u₀ u₁ u₂ u₃ u₄ u₅ ms) ↔
        ((book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e, book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
          book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 ms) := by
      intro ms
      rw [hs8 e, hd8 e, hmap8 ms, mem_map_prod_of_injective hv8]
    simp_rw [if_congr (hmem_iff _) rfl rfl]
    rw [Fintype.sum_prod_type]
    let rp := if p 0 + p 1 = 0 then 0 else p 0 / (p 0 + p 1)
    let rq := if q 0 + q 1 = 0 then 0 else q 0 / (q 0 + q 1)
    let coeff : ℝ := match e.val with
      | 1 => rp
      | 2 => 1 - rp
      | 7 => rq
      | 8 => 1 - rq
      | _ => 1
    have hbool : ∀ m : Book5MatchingIdx,
        (∑ s : Bool,
          book6OrderedWeights eab p q (m, s) *
            (if (book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e, book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
                book6OrderedCand (0 : Fin 8) 1 2 3 4 5 6 7 (m, s)
              then (1 : ℝ) else 0)) =
        coeff * (w5 m *
          (if (book5Src (0 : Fin 7) 1 2 3 4 5 6 (book6ToBook5Edge e),
              book5Dst (0 : Fin 7) 1 2 3 4 5 6 (book6ToBook5Edge e)) ∈ book5BaseCand m
            then (1 : ℝ) else 0)) := by
      intro m
      rw [Fintype.sum_bool]
      have hstep := book6Ordered_bool_edge_sum (p 0) (p 1) (q 0) (q 1) m e
      dsimp [book6OrderedWeights, w5, p5, q5, coeff, rp, rq] at hstep ⊢
      linear_combination w5 m * hstep
    simp_rw [hbool]
    rw [← Finset.mul_sum, hw5_cov (book6ToBook5Edge e)]
    have hp_mul := (ratio_bounds_and_mul_add hp0 hp1).2.2
    have hq_mul := (ratio_bounds_and_mul_add hq0 hq1).2.2
    fin_cases e <;> simp [coeff, book6ToBook5Edge, book5EdgeVec, book6EdgeVec, p5, q5, rp, rq] <;>
      first | exact hp_mul.1 | exact hp_mul.2 | exact hq_mul.1 | exact hq_mul.2 | ring
    all_goals
      split_ifs with hz <;>
        first
        | have hp' := hp_mul.1
          simp only [hz, ite_true, ite_false] at hp'
          linear_combination hp'
        | have hq' := hq_mul.1
          simp only [hz, ite_true, ite_false] at hq'
          linear_combination hq'
  exact ⟨hvalid, horient, hw0, hwsum, hcov⟩

private theorem sum_book6MatchingIdx_ite (r₀ : Bool) (g : Bool → Book6OrderedIdx → ℝ) :
    (∑ m : Book6MatchingIdx, (if m.1 = r₀ then g m.1 m.2 else 0)) =
      ∑ j : Book6OrderedIdx, g r₀ j := by
  rw [Fintype.sum_prod_type]
  cases r₀ <;>
    { rw [Fintype.sum_bool]
      simp }

/-- **`G183` (Closed-Form Matching Decomposition and Unconditional Quantum Approximation on the
8-Vertex, 13-Edge 6-Page Book Graph `B_6 = K_2 ∨ K̄_6` and 12-Edge `K_{2, 6}`)**:
For any 8 pairwise distinct vertices `a, b, u₀, u₁, u₂, u₃, u₄, u₅ ∈ V`:
1. For any `eab : ℝ` and `p q : Fin 6 → ℝ` satisfying `0 ≤ eab`, `∀ i, 0 ≤ p i`, `∀ i, 0 ≤ q i`,
   the two 7-leaf star degree bounds `eab + ∑_{i=0}^5 p i ≤ 1` and `eab + ∑_{i=0}^5 q i ≤ 1`, and
   the six page-triangle bounds `∀ i, eab + p i + q i ≤ 1`:
   - `eab + (p 0 + p 1 + p 2 + p 3 + p 4 + p 5) + (q 0 + q 1 + q 2 + q 3 + q 4 + q 5) ≤ 2`,
   - `(p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab`,
   - every `book6Cand a b u₀ u₁ u₂ u₃ u₄ u₅ m` (`m : Book6MatchingIdx`) is a valid matching with no reversed edges,
   - `∀ m : Book6MatchingIdx, 0 ≤ book6PolytopeWeights eab p q m` and
     `(∑ m : Book6MatchingIdx, book6PolytopeWeights eab p q m) = 1`,
   - exact 13-edge marginal reconstruction:
     `∀ e : Fin 13, (∑ m : Book6MatchingIdx, book6PolytopeWeights eab p q m * 1_{(src e, dst e) ∈ book6Cand m}) = book6EdgeVec eab p q e`;
2. Consequently, for any non-negative edge weights `w : Fin 13 → ℝ` (`0 ≤ w e`) on `B_6` (including
   the 12-edge complete bipartite graph `K_{2, 6}` when `w 0 = 0`), any physical `n`-qubit reference
   density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch
   index `k₀ : K`, `(book6Cand, book6PolytopeWeights)` achieves the single-sample and
   Best-of-`N` expectation factor `idealRatio = 7679 / 12500` without an external
   matching-decomposition assumption. The single-sample finite-precision conclusion
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` additionally requires
   the displayed reference-energy baseline and aggregate error/loss hypotheses. -/
theorem sixPageBook_and_k26_closedForm_matching_and_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {a b u₀ u₁ u₂ u₃ u₄ u₅ : V}
    (hab : a ≠ b)
    (hau0 : a ≠ u₀) (hau1 : a ≠ u₁) (hau2 : a ≠ u₂) (hau3 : a ≠ u₃) (hau4 : a ≠ u₄) (hau5 : a ≠ u₅)
    (hbu0 : b ≠ u₀) (hbu1 : b ≠ u₁) (hbu2 : b ≠ u₂) (hbu3 : b ≠ u₃) (hbu4 : b ≠ u₄) (hbu5 : b ≠ u₅)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃) (hu04 : u₀ ≠ u₄) (hu05 : u₀ ≠ u₅)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu14 : u₁ ≠ u₄) (hu15 : u₁ ≠ u₅)
    (hu23 : u₂ ≠ u₃) (hu24 : u₂ ≠ u₄) (hu25 : u₂ ≠ u₅)
    (hu34 : u₃ ≠ u₄) (hu35 : u₃ ≠ u₅) (hu45 : u₄ ≠ u₅)
    (w : Fin 13 → ℝ) (hw : ∀ e : Fin 13, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := book6Src a b u₀ u₁ u₂ u₃ u₄ u₅
    let dst := book6Dst a b u₀ u₁ u₂ u₃ u₄ u₅
    let cand := book6Cand a b u₀ u₁ u₂ u₃ u₄ u₅
    let eab_ρ := sdpEdgeExcess (statePauliGram ρ_ref a b)
    let p_ρ : Fin 6 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref a u₀),
      sdpEdgeExcess (statePauliGram ρ_ref a u₁),
      sdpEdgeExcess (statePauliGram ρ_ref a u₂),
      sdpEdgeExcess (statePauliGram ρ_ref a u₃),
      sdpEdgeExcess (statePauliGram ρ_ref a u₄),
      sdpEdgeExcess (statePauliGram ρ_ref a u₅)]
    let q_ρ : Fin 6 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref b u₀),
      sdpEdgeExcess (statePauliGram ρ_ref b u₁),
      sdpEdgeExcess (statePauliGram ρ_ref b u₂),
      sdpEdgeExcess (statePauliGram ρ_ref b u₃),
      sdpEdgeExcess (statePauliGram ρ_ref b u₄),
      sdpEdgeExcess (statePauliGram ρ_ref b u₅)]
    let dist_ρ := book6PolytopeWeights eab_ρ p_ρ q_ρ
    let j₀ : Book6MatchingIdx := (true, ((true, ((0, Sum.inl ⟨13, by decide⟩), false)), false))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ m : Book6MatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : Book6MatchingIdx) (e : Fin 13), (dst e, src e) ∉ cand m) ∧
      (∀ (eab : ℝ) (p q : Fin 6 → ℝ),
        0 ≤ eab → (∀ i : Fin 6, 0 ≤ p i) → (∀ i : Fin 6, 0 ≤ q i) →
        eab + p 0 + p 1 + p 2 + p 3 + p 4 + p 5 ≤ 1 →
        eab + q 0 + q 1 + q 2 + q 3 + q 4 + q 5 ≤ 1 →
        (∀ i : Fin 6, eab + p i + q i ≤ 1) →
        eab + (p 0 + p 1 + p 2 + p 3 + p 4 + p 5) + (q 0 + q 1 + q 2 + q 3 + q 4 + q 5) ≤ 2 ∧
          ((p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab) ∧
          (∀ m : Book6MatchingIdx, 0 ≤ book6PolytopeWeights eab p q m) ∧
          (∑ m : Book6MatchingIdx, book6PolytopeWeights eab p q m) = 1 ∧
          (∀ e : Fin 13,
            (∑ m : Book6MatchingIdx,
              book6PolytopeWeights eab p q m *
                (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
              book6EdgeVec eab p q e)) ∧
      (eab_ρ + (p_ρ 0 + p_ρ 1 + p_ρ 2 + p_ρ 3 + p_ρ 4 + p_ρ 5) +
          (q_ρ 0 + q_ρ 1 + q_ρ 2 + q_ρ 3 + q_ρ 4 + q_ρ 5) ≤ 2 ∧
        (∀ m : Book6MatchingIdx, 0 ≤ dist_ρ m) ∧
        (∑ m : Book6MatchingIdx, dist_ρ m) = 1 ∧
        (∀ e : Fin 13,
          (∑ m : Book6MatchingIdx,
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
        (((1 / 4 : ℝ) * (∑ e : Fin 13, w e) ≤
            (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
          ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
            0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
            ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
            (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
              (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 13, w e) ≤ E_compiled →
            finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
              (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
                targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                  E_compiled))) := by
  intro src dst cand eab_ρ p_ρ q_ρ dist_ρ j₀ gVec E E_best
  have hu20 := hu02.symm; have hu21 := hu12.symm
  have hu30 := hu03.symm; have hu31 := hu13.symm
  have hord_true := book6Ordered_closedForm_matching_decomposition
    hab hau0 hau1 hau2 hau3 hau4 hau5 hbu0 hbu1 hbu2 hbu3 hbu4 hbu5
    hu01 hu02 hu03 hu04 hu05 hu12 hu13 hu14 hu15 hu23 hu24 hu25 hu34 hu35 hu45 hρ htr
  have hord_false := book6Ordered_closedForm_matching_decomposition
    hab hau2 hau3 hau0 hau1 hau4 hau5 hbu2 hbu3 hbu0 hbu1 hbu4 hbu5
    hu23 hu20 hu21 hu24 hu25 hu30 hu31 hu34 hu35 hu01 hu04 hu05 hu14 hu15 hu45 hρ htr
  have hzero6 : ∀ i : Fin 6, 0 ≤ (fun _ : Fin 6 => (0 : ℝ)) i := fun _ => le_refl 0
  have hvalid : ∀ m : Book6MatchingIdx, IsValidMatching (cand m) := by
    rintro ⟨r, ms⟩
    cases r <;> dsimp [cand, book6Cand]
    · exact (hord_false 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero6 hzero6
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).1 ms
    · exact (hord_true 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero6 hzero6
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).1 ms
  have horient : ∀ (m : Book6MatchingIdx) (e : Fin 13), (dst e, src e) ∉ cand m := by
    rintro ⟨r, ms⟩ e
    cases r <;> dsimp [cand, book6Cand]
    · have h0 := (hord_false 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero6 hzero6
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).2.1 ms
      fin_cases e <;>
        [ exact h0 0; exact h0 3; exact h0 4; exact h0 1; exact h0 2; exact h0 5; exact h0 6;
          exact h0 9; exact h0 10; exact h0 7; exact h0 8; exact h0 11; exact h0 12 ]
    · exact (hord_true 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero6 hzero6
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).2.1 ms e
  have hpoly : ∀ (eab : ℝ) (p q : Fin 6 → ℝ),
      0 ≤ eab → (∀ i : Fin 6, 0 ≤ p i) → (∀ i : Fin 6, 0 ≤ q i) →
      eab + p 0 + p 1 + p 2 + p 3 + p 4 + p 5 ≤ 1 →
      eab + q 0 + q 1 + q 2 + q 3 + q 4 + q 5 ≤ 1 →
      (∀ i : Fin 6, eab + p i + q i ≤ 1) →
      eab + (p 0 + p 1 + p 2 + p 3 + p 4 + p 5) + (q 0 + q 1 + q 2 + q 3 + q 4 + q 5) ≤ 2 ∧
        ((p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab) ∧
        (∀ m : Book6MatchingIdx, 0 ≤ book6PolytopeWeights eab p q m) ∧
        (∑ m : Book6MatchingIdx, book6PolytopeWeights eab p q m) = 1 ∧
        (∀ e : Fin 13,
          (∑ m : Book6MatchingIdx,
            book6PolytopeWeights eab p q m *
              (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            book6EdgeVec eab p q e) := by
    intro eab p q heab hp hq hdeg_a hdeg_b htri
    have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4; have hp5 := hp 5
    have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3; have hq4 := hq 4; have hq5 := hq 5
    have hsum2 : eab + (p 0 + p 1 + p 2 + p 3 + p 4 + p 5) + (q 0 + q 1 + q 2 + q 3 + q 4 + q 5) ≤ 2 := by linarith
    have hdich : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab := by
      by_cases h01 : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab
      · exact Or.inl h01
      · exact Or.inr (by linarith)
    by_cases h01 : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab
    · have hreg : book6Regime eab p q = true := decide_eq_true h01
      have hact := hord_true eab p q heab hp hq hdeg_a hdeg_b htri h01
      refine ⟨hsum2, hdich, ?_, ?_, ?_⟩
      · rintro ⟨r, ms⟩
        unfold book6PolytopeWeights
        rw [hreg]
        cases r <;> dsimp
        · exact le_refl 0
        · exact hact.2.2.1 ms
      · let g_sum : Bool → Book6OrderedIdx → ℝ := fun r ms =>
          if r then book6OrderedWeights eab p q ms
          else book6OrderedWeights eab ![p 2, p 3, p 0, p 1, p 4, p 5] ![q 2, q 3, q 0, q 1, q 4, q 5] ms
        change (∑ m : Book6MatchingIdx,
          if m.1 = book6Regime eab p q then g_sum m.1 m.2 else 0) = 1
        rw [sum_book6MatchingIdx_ite (book6Regime eab p q) g_sum, hreg]
        exact hact.2.2.2.1
      · intro e
        let g_cov : Bool → Book6OrderedIdx → ℝ := fun r ms =>
          (if r then book6OrderedWeights eab p q ms
           else book6OrderedWeights eab ![p 2, p 3, p 0, p 1, p 4, p 5] ![q 2, q 3, q 0, q 1, q 4, q 5] ms) *
            (if (src e, dst e) ∈ cand (r, ms) then (1 : ℝ) else 0)
        have hsum_eq :
            (∑ m : Book6MatchingIdx,
              book6PolytopeWeights eab p q m *
                (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            ∑ m : Book6MatchingIdx, (if m.1 = book6Regime eab p q then g_cov m.1 m.2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [book6PolytopeWeights, g_cov]
          split_ifs <;> ring
        rw [hsum_eq, sum_book6MatchingIdx_ite (book6Regime eab p q) g_cov, hreg]
        exact hact.2.2.2.2 e
    · have hreg : book6Regime eab p q = false := decide_eq_false h01
      have h23 : (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab := by linarith
      let p' : Fin 6 → ℝ := ![p 2, p 3, p 0, p 1, p 4, p 5]
      let q' : Fin 6 → ℝ := ![q 2, q 3, q 0, q 1, q 4, q 5]
      have hp'_0 : ∀ i : Fin 6, 0 ≤ p' i := by intro i; fin_cases i <;> dsimp [p'] <;> assumption
      have hq'_0 : ∀ i : Fin 6, 0 ≤ q' i := by intro i; fin_cases i <;> dsimp [q'] <;> assumption
      have htri' : ∀ i : Fin 6, eab + p' i + q' i ≤ 1 := by
        intro i; fin_cases i <;> dsimp [p', q']
        · exact htri 2
        · exact htri 3
        · exact htri 0
        · exact htri 1
        · exact htri 4
        · exact htri 5
      have hact := hord_false eab p' q' heab hp'_0 hq'_0
        (by dsimp [p']; linarith) (by dsimp [q']; linarith) htri' (by dsimp [p', q']; exact h23)
      refine ⟨hsum2, hdich, ?_, ?_, ?_⟩
      · rintro ⟨r, ms⟩
        unfold book6PolytopeWeights
        rw [hreg]
        cases r <;> dsimp
        · exact hact.2.2.1 ms
        · exact le_refl 0
      · let g_sum : Bool → Book6OrderedIdx → ℝ := fun r ms =>
          if r then book6OrderedWeights eab p q ms
          else book6OrderedWeights eab p' q' ms
        change (∑ m : Book6MatchingIdx,
          if m.1 = book6Regime eab p q then g_sum m.1 m.2 else 0) = 1
        rw [sum_book6MatchingIdx_ite (book6Regime eab p q) g_sum, hreg]
        exact hact.2.2.2.1
      · intro e
        let g_cov : Bool → Book6OrderedIdx → ℝ := fun r ms =>
          (if r then book6OrderedWeights eab p q ms
           else book6OrderedWeights eab p' q' ms) *
            (if (src e, dst e) ∈ cand (r, ms) then (1 : ℝ) else 0)
        have hsum_eq :
            (∑ m : Book6MatchingIdx,
              book6PolytopeWeights eab p q m *
                (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            ∑ m : Book6MatchingIdx, (if m.1 = book6Regime eab p q then g_cov m.1 m.2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [book6PolytopeWeights, g_cov, p', q']
          split_ifs <;> ring
        rw [hsum_eq, sum_book6MatchingIdx_ite (book6Regime eab p q) g_cov, hreg]
        dsimp [g_cov, cand, book6Cand]
        have hcov' := hact.2.2.2.2
        fin_cases e
        · exact hcov' 0
        · exact hcov' 3
        · exact hcov' 4
        · exact hcov' 1
        · exact hcov' 2
        · exact hcov' 5
        · exact hcov' 6
        · exact hcov' 9
        · exact hcov' 10
        · exact hcov' 7
        · exact hcov' 8
        · exact hcov' 11
        · exact hcov' 12
  refine ⟨hvalid, horient, hpoly, ?_⟩
  have heab_0 : 0 ≤ eab_ρ := le_max_right _ 0
  have hp_ρ0 : ∀ i : Fin 6, 0 ≤ p_ρ i := by
    intro i; fin_cases i <;> dsimp [p_ρ] <;> exact le_max_right _ 0
  have hq_ρ0 : ∀ i : Fin 6, 0 ≤ q_ρ i := by
    intro i; fin_cases i <;> dsimp [q_ρ] <;> exact le_max_right _ 0
  have hdeg_a_ρ : eab_ρ + p_ρ 0 + p_ρ 1 + p_ρ 2 + p_ρ 3 + p_ρ 4 + p_ρ 5 ≤ 1 := by
    have hmem : a ∉ ({b, u₀, u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [hab, hau0, hau1, hau2, hau3, hau4, hau5]
    have hst := statePauliGram_degree_constraint_le_one hρ htr a ({b, u₀, u₁, u₂, u₃, u₄, u₅} : Finset V) hmem
    have nb : b ∉ ({u₀, u₁, u₂, u₃, u₄, u₅} : Finset V) := by simp [hbu0, hbu1, hbu2, hbu3, hbu4, hbu5]
    have n0 : u₀ ∉ ({u₁, u₂, u₃, u₄, u₅} : Finset V) := by simp [hu01, hu02, hu03, hu04, hu05]
    have n1 : u₁ ∉ ({u₂, u₃, u₄, u₅} : Finset V) := by simp [hu12, hu13, hu14, hu15]
    have n2 : u₂ ∉ ({u₃, u₄, u₅} : Finset V) := by simp [hu23, hu24, hu25]
    have n3 : u₃ ∉ ({u₄, u₅} : Finset V) := by simp [hu34, hu35]
    rw [Finset.sum_insert nb, Finset.sum_insert n0, Finset.sum_insert n1,
      Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_pair hu45] at hst
    dsimp [eab_ρ, p_ρ]; linarith
  have hdeg_b_ρ : eab_ρ + q_ρ 0 + q_ρ 1 + q_ρ 2 + q_ρ 3 + q_ρ 4 + q_ρ 5 ≤ 1 := by
    have hmem : b ∉ ({a, u₀, u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [hab.symm, hbu0, hbu1, hbu2, hbu3, hbu4, hbu5]
    have hst := statePauliGram_degree_constraint_le_one hρ htr b ({a, u₀, u₁, u₂, u₃, u₄, u₅} : Finset V) hmem
    have na : a ∉ ({u₀, u₁, u₂, u₃, u₄, u₅} : Finset V) := by simp [hau0, hau1, hau2, hau3, hau4, hau5]
    have n0 : u₀ ∉ ({u₁, u₂, u₃, u₄, u₅} : Finset V) := by simp [hu01, hu02, hu03, hu04, hu05]
    have n1 : u₁ ∉ ({u₂, u₃, u₄, u₅} : Finset V) := by simp [hu12, hu13, hu14, hu15]
    have n2 : u₂ ∉ ({u₃, u₄, u₅} : Finset V) := by simp [hu23, hu24, hu25]
    have n3 : u₃ ∉ ({u₄, u₅} : Finset V) := by simp [hu34, hu35]
    rw [Finset.sum_insert na, Finset.sum_insert n0, Finset.sum_insert n1,
      Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_pair hu45,
      statePauliGram_symm ρ_ref b a] at hst
    dsimp [eab_ρ, q_ρ]; linarith
  have htri_ρ : ∀ i : Fin 6, eab_ρ + p_ρ i + q_ρ i ≤ 1 := by
    have htri_gen : ∀ u : V, a ≠ u → b ≠ u →
        eab_ρ + sdpEdgeExcess (statePauliGram ρ_ref a u) + sdpEdgeExcess (statePauliGram ρ_ref b u) ≤ 1 := by
      intro u hau hbu
      have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u hab hbu hau).2.2.2.2.2
      dsimp [eab_ρ]; linarith
    intro i; fin_cases i <;> dsimp [p_ρ, q_ρ]
    · exact htri_gen u₀ hau0 hbu0
    · exact htri_gen u₁ hau1 hbu1
    · exact htri_gen u₂ hau2 hbu2
    · exact htri_gen u₃ hau3 hbu3
    · exact htri_gen u₄ hau4 hbu4
    · exact htri_gen u₅ hau5 hbu5
  obtain ⟨hsum2_ρ, _, hdist0, hdist_sum, hcov_eq⟩ :=
    hpoly eab_ρ p_ρ q_ρ heab_0 hp_ρ0 hq_ρ0 hdeg_a_ρ hdeg_b_ρ htri_ρ
  have hcov_exact : ∀ e : Fin 13,
      (∑ m : Book6MatchingIdx,
        dist_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e; rw [hcov_eq e]; fin_cases e <;> rfl
  have hcov_le : ∀ e : Fin 13,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ m : Book6MatchingIdx,
          dist_ρ m * (if (src e, dst e) ∈ cand m then 1 else 0) :=
    fun e => le_of_eq (hcov_exact e).symm
  have hne : ∀ e : Fin 13, src e ≠ dst e := by
    intro e; fin_cases e <;> dsimp [src, dst, book6Src, book6Dst] <;> assumption
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient dist_ρ hdist0 hdist_sum hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient dist_ρ hdist0 hdist_sum hcov_le k₀
  exact ⟨hsum2_ρ, hdist0, hdist_sum, hcov_exact, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SixPageBookAndDoubleRoofedNonagon

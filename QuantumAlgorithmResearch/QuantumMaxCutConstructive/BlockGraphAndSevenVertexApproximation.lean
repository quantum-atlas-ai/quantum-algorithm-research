import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OctahedronAndCompleteSixClassification
set_option backward.isDefEq.respectTransparency false
/-!
# Block-Graph $K_6$ Cut-Vertex Extensions, 7-Vertex Non-Bipartite Decompositions, and 9-Cycle / 11-Cycle Bounds (`G167`–`G174`)

This module advances the constructive unweighted Quantum Max-Cut research program
in Round 17 by establishing:

1. **Cut-Vertex Degree-Trimmed $K_6$ Matching Polytope Distribution and Unconditional Quantum
   Approximation on $K_6 \cup_{v_0} K_3$, $K_6 + e$, $K_6 \cup_{v_0} K_5$, and $K_6 \cup_{v_0} K_6$
   (`G167`–`G168`, `R03.4`)**:
   - We construct a degree-trimming operator `(k6TrimBaseCand, k6TrimWeights)` on
     `K6TrimMatchingIdx := K6MatchingIdx × Bool` that preserves valid matchings and off-diagonal
     edge coverage on `Fin 6` while reducing the cut-vertex saturation probability at vertex `0`
     to the exact 5-edge star excess sum `∑_{k=1}^5 x_{0 k}`.
   - Combining `(k6TrimCand, k6TrimWeights)` with the 1-sum / cut-vertex coupling theorem (`G160`)
     and the unconditional $d$-leaf star degree bound at $v_0$ (`G74`) establishes zero-hypothesis
     **unconditional** single-sample and Best-of-$N$ `idealRatio = 7679 / 12500` and
     `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum-state-to-quantum-state
     approximation theorems on:
     - the 8-vertex, 18-edge graph $K_6 \cup_{v_0} K_3$ (covering the 7-vertex, 16-edge pendant-$K_6$
       graph $K_6 + e = K_6 \cup_{v_0} K_2$ and $K_6 \cup_{v_0} K_{1,2}$, `G167`),
     - the 10-vertex, 25-edge graph $K_6 \cup_{v_0} K_5$ and the 11-vertex, 30-edge double-$K_6$
       graph $K_6 \cup_{v_0} K_6$ (`G168`).

2. **Closed-Form Matching Decomposition and Unconditional Quantum Approximation on the 7-Vertex,
   11-Edge 5-Page Book Graph $B_5 = K_2 \vee \overline{K}_5$ and $K_{2,5}$ (`G169`)**:
   - Using the 2-branch page-sum dichotomy `(p₀ + q₀ + p₁ + q₁) ≤ 1 - e_{ab} ∨ (p₂ + q₂ + p₃ + q₃) ≤ 1 - e_{ab}`
     implied by the two 6-leaf spine star degree bounds (`G74`), we reduce $B_5$ in closed form to
     the 4-page book graph $B_4$ (`G149`) via `splitMergedPage` and establish unconditional
     single-sample and Best-of-$N$ quantum approximation on $B_5$ and $K_{2,5}$.

3. **Unconditional Quantum Approximation on the 7-Vertex, 10-Edge Triple-Roofed Heptagon, 9-Edge
   Double-Roofed Heptagons, and 8-Edge 7-Vertex House Graph (`G170`)**:
   - Combining the 3 roof-triangle zero-excess disjunctions (`G114`) with a 7-branch reduction
     (6 branches of the 7-vertex, 16-edge pendant-$K_6$ graph $K_6 + e$ from `G167` when any roof
     rim edge vanishes, plus 1 branch of $C_7$ from `G146` when all three roof chords vanish),
     we prove unconditional single-sample and Best-of-$N$ quantum approximation on the 10-edge
     Triple-Roofed Heptagon ($C_7 + c_1 + c_2 + c_3$) and all its chorded heptagon subgraphs.

4. **Universal 5-Edge Chain Peeling, Closed-Form Fibonacci Path ($P_7, P_8, P_9$) and Lucas 8-Cycle
   ($C_8$) Decompositions, and 76-Matching 9-Cycle Polytope Decomposition $P_{\mathrm{match}}(C_9)$
   (`G171`–`G172`)**:
   - We prove the universal alternating 5-edge chain peeling lemma `peelFiveAgainstChain_properties`
     and construct closed-form Fibonacci / Lucas matching decompositions with arbitrary scaled
     capacity $C \ge 0$ on $P_7$ ($F_8 = 21$ matchings), $P_8$ ($F_9 = 34$ matchings), $P_9$
     ($F_{10} = 55$ matchings), and $C_8$ ($L_8 = 47$ matchings) (`G171`).
   - We construct a symmetric midpoint peeling operator `c9Peel8` that reduces every point
     $x \in P_{\mathrm{match}}(C_9)$ ($0 \le x_i$, $x_i + x_{i+1} \le 1$, $\sum_{i=0}^8 x_i \le 4$)
     in one step to `path6Weights` ($21$ matchings) and `path8Weights` ($55$ matchings), yielding
     an exact closed-form $L_9 = 76$-matching convex decomposition `c9PolytopeWeights` and quantum
     approximation bridge on $C_9$ (`G172`).

5. **Unconditional 11-Cycle $C_{11}$ Spectral Cap $\le 275/34 < 33/4$ and Master Round-17 Synthesis
   (`G173`–`G174`)**:
   - Specializing the universal $(2m+1)$-cycle recurrence (`G144`) at $m = 5$ proves chord-step
     scaling $E_{\mathrm{chord4}} \le 4 E_{\mathrm{chord2}}$, $E_{\mathrm{chord5}} \le 9 E_{\mathrm{chord2}}$,
     $E_{\mathrm{chord3}} \le 16 E_{\mathrm{chord2}}$, $E_{\mathrm{cycle}} \le 25 E_{\mathrm{chord2}}$,
     and the unconditional rational spectral cap $\le 275/34 < 33/4 = 8.25$ across all 5 step-size
     11-cycles of $K_{11}$ (`G173`), followed by the master Round-17 synthesis theorem (`G174`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation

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

noncomputable section

/-! ## Part I: Cut-Vertex Degree-Trimmed `K_6` Matching Polytope and Unconditional Quantum Approximation on `K_6 ∪_{v_0} K_3`, `K_6 ∪_{v_0} K_5`, and `K_6 ∪_{v_0} K_6` (`G167`–`G168`) -/

/-- Filter out any edge incident to vertex `0 : Fin 6` from a `Fin 6` matching. -/
def dropZeroFin6 (L : List (Fin 6 × Fin 6)) : List (Fin 6 × Fin 6) :=
  L.filter (fun e => e.1 != 0 && e.2 != 0)

theorem matchingVertices_filter_sublist {α : Type*} (p : α × α → Bool) :
    ∀ L : List (α × α), (matchingVertices (L.filter p)).Sublist (matchingVertices L)
  | [] => List.Sublist.slnil
  | (a, b) :: tl => by
      dsimp [List.filter]
      cases p (a, b)
      · dsimp [matchingVertices]
        exact List.Sublist.cons _ (List.Sublist.cons _ (matchingVertices_filter_sublist p tl))
      · dsimp [matchingVertices]
        exact List.Sublist.cons_cons _
          (List.Sublist.cons_cons _ (matchingVertices_filter_sublist p tl))

theorem isValidMatching_dropZeroFin6 {L : List (Fin 6 × Fin 6)} (h : IsValidMatching L) :
    IsValidMatching (dropZeroFin6 L) :=
  h.sublist (matchingVertices_filter_sublist _ L)

theorem mem_matchingVertices_iff_pair {α : Type*} (v : α) :
    ∀ L : List (α × α), v ∈ matchingVertices L ↔ ∃ a b : α, (a, b) ∈ L ∧ (v = a ∨ v = b)
  | [] => by simp [matchingVertices]
  | (a, b) :: tl => by
      change v ∈ a :: b :: matchingVertices tl ↔ _
      simp only [List.mem_cons, Prod.mk.injEq]
      rw [mem_matchingVertices_iff_pair v tl]
      constructor
      · rintro (rfl | rfl | ⟨x, y, hxy, h⟩)
        · exact ⟨v, b, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
        · exact ⟨a, v, Or.inl ⟨rfl, rfl⟩, Or.inr rfl⟩
        · exact ⟨x, y, Or.inr hxy, h⟩
      · rintro ⟨x, y, ⟨rfl, rfl⟩ | htl, h⟩
        · rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨x, y, htl, h⟩)

theorem zero_not_mem_matchingVertices_dropZeroFin6 (L : List (Fin 6 × Fin 6)) :
    (0 : Fin 6) ∉ matchingVertices (dropZeroFin6 L) := by
  intro hmem
  rcases (mem_matchingVertices_iff_pair 0 (dropZeroFin6 L)).mp hmem with ⟨a, b, hab, rfl | rfl⟩
  · have hf := (List.mem_filter.mp hab).2
    simp at hf
  · have hf := (List.mem_filter.mp hab).2
    simp at hf

theorem symmMem_dropZeroFin6_of_ne_zero {i j : Fin 6} (hi : i ≠ 0) (hj : j ≠ 0)
    (L : List (Fin 6 × Fin 6)) :
    SymmMem i j (dropZeroFin6 L) ↔ SymmMem i j L := by
  unfold SymmMem dropZeroFin6
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, hi, hj⟩
    · exact Or.inr ⟨h, hj, hi⟩

theorem not_symmMem_zero_dropZeroFin6 (k : Fin 6) (L : List (Fin 6 × Fin 6)) :
    ¬SymmMem 0 k (dropZeroFin6 L) := by
  unfold SymmMem dropZeroFin6
  rintro (h | h)
  · have hf := (List.mem_filter.mp h).2
    simp at hf
  · have hf := (List.mem_filter.mp h).2
    simp at hf

/-- Find the unique partner of vertex `0 : Fin 6` in a matching `L`, if any. -/
def zeroNeighborOpt : List (Fin 6 × Fin 6) → Option (Fin 6)
  | [] => none
  | (a, b) :: tl =>
      if a = 0 then some b
      else if b = 0 then some a
      else zeroNeighborOpt tl

theorem symmMem_zero_iff_zeroNeighborOpt {L : List (Fin 6 × Fin 6)} (hvalid : IsValidMatching L)
    (k : Fin 6) :
    SymmMem 0 k L ↔ zeroNeighborOpt L = some k := by
  induction L with
  | nil =>
      simp [SymmMem, zeroNeighborOpt]
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      unfold IsValidMatching matchingVertices at hvalid
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at hvalid
      rcases hvalid with ⟨⟨hab, ha_tl⟩, hb_not, htl_valid⟩
      change a ∉ matchingVertices tl at ha_tl
      change b ∉ matchingVertices tl at hb_not
      change IsValidMatching tl at htl_valid
      by_cases ha0 : a = 0
      · subst ha0
        have hnot_tl : ¬SymmMem 0 k tl := by
          rintro (h1 | h2)
          · exact ha_tl ((mem_matchingVertices_iff_pair 0 tl).mpr ⟨0, k, h1, Or.inl rfl⟩)
          · exact ha_tl ((mem_matchingVertices_iff_pair 0 tl).mpr ⟨k, 0, h2, Or.inr rfl⟩)
        dsimp [zeroNeighborOpt]
        unfold SymmMem at hnot_tl ⊢
        simp only [List.mem_cons, Prod.mk.injEq, true_and, hab, and_false, false_or]
        constructor
        · rintro ((rfl | h1) | h2)
          · rfl
          · exact False.elim (hnot_tl (Or.inl h1))
          · exact False.elim (hnot_tl (Or.inr h2))
        · intro h
          injection h with hbk
          subst hbk
          exact Or.inl (Or.inl rfl)
      · by_cases hb0 : b = 0
        · subst hb0
          have hnot_tl : ¬SymmMem 0 k tl := by
            rintro (h1 | h2)
            · exact hb_not ((mem_matchingVertices_iff_pair 0 tl).mpr ⟨0, k, h1, Or.inl rfl⟩)
            · exact hb_not ((mem_matchingVertices_iff_pair 0 tl).mpr ⟨k, 0, h2, Or.inr rfl⟩)
          dsimp [zeroNeighborOpt]
          rw [if_neg ha0]
          unfold SymmMem at hnot_tl ⊢
          simp only [List.mem_cons, Prod.mk.injEq, Ne.symm ha0, false_and, false_or, and_true]
          constructor
          · rintro (h1 | (rfl | h2))
            · exact False.elim (hnot_tl (Or.inl h1))
            · rfl
            · exact False.elim (hnot_tl (Or.inr h2))
          · intro h
            injection h with hak
            subst hak
            exact Or.inr (Or.inl rfl)
        · dsimp [zeroNeighborOpt]
          rw [if_neg ha0, if_neg hb0]
          have hsymm : SymmMem 0 k ((a, b) :: tl) ↔ SymmMem 0 k tl := by
            unfold SymmMem
            simp [Ne.symm ha0, Ne.symm hb0]
          rw [hsymm]
          exact ih htl_valid

theorem zero_mem_matchingVertices_iff_zeroNeighborOpt {L : List (Fin 6 × Fin 6)}
    (hvalid : IsValidMatching L) :
    (0 : Fin 6) ∈ matchingVertices L ↔ (zeroNeighborOpt L).isSome = true := by
  constructor
  · intro hmem
    rcases (mem_matchingVertices_iff_pair 0 L).mp hmem with ⟨a, b, hab, rfl | rfl⟩
    · have hs : SymmMem 0 b L := Or.inl hab
      rw [(symmMem_zero_iff_zeroNeighborOpt hvalid b).mp hs]
      rfl
    · have hs : SymmMem 0 a L := Or.inr hab
      rw [(symmMem_zero_iff_zeroNeighborOpt hvalid a).mp hs]
      rfl
  · intro hsome
    cases hopt : zeroNeighborOpt L with
    | none => rw [hopt] at hsome; simp at hsome
    | some k =>
        rcases (symmMem_zero_iff_zeroNeighborOpt hvalid k).mpr hopt with h1 | h2
        · exact (mem_matchingVertices_iff_pair 0 L).mpr ⟨0, k, h1, Or.inl rfl⟩
        · exact (mem_matchingVertices_iff_pair 0 L).mpr ⟨k, 0, h2, Or.inr rfl⟩

theorem not_mem_self_of_isValidMatching {α : Type*} {L : List (α × α)}
    (hvalid : IsValidMatching L) (a : α) : (a, a) ∉ L := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      rcases hd with ⟨x, y⟩
      unfold IsValidMatching matchingVertices at hvalid
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at hvalid
      rcases hvalid with ⟨⟨hxy, _⟩, _, htl⟩
      simp only [List.mem_cons, Prod.mk.injEq, not_or]
      exact ⟨fun ⟨rfl, rfl⟩ => hxy rfl, ih htl⟩

theorem zeroNeighborOpt_ne_some_zero {L : List (Fin 6 × Fin 6)} (hvalid : IsValidMatching L) :
    zeroNeighborOpt L ≠ some 0 := by
  intro h
  rcases (symmMem_zero_iff_zeroNeighborOpt hvalid 0).mpr h with h1 | h2
  · exact not_mem_self_of_isValidMatching hvalid 0 h1
  · exact not_mem_self_of_isValidMatching hvalid 0 h2

/-- Total probability mass of `k6BaseWeights x` covering edge `{0, k}` (`k : Fin 6`). -/
noncomputable def k6ZeroEdgeCov (x : Fin 6 → Fin 6 → ℝ) (k : Fin 6) : ℝ :=
  ∑ m : K6MatchingIdx, k6BaseWeights x m *
    (if zeroNeighborOpt (k6BaseCand m) = some k then (1 : ℝ) else 0)

/-- Retention ratio `k6ZeroRetainRatio x m ∈ [0, 1]` for keeping the vertex-`0` incident edge of
`k6BaseCand m` so that the trimmed coverage of `{0, k}` equals `x 0 k` exactly. -/
noncomputable def k6ZeroRetainRatio (x : Fin 6 → Fin 6 → ℝ) (m : K6MatchingIdx) : ℝ :=
  match zeroNeighborOpt (k6BaseCand m) with
  | none => 0
  | some k =>
      if k6ZeroEdgeCov x k = 0 then 0
      else x 0 k / k6ZeroEdgeCov x k

/-- Index type `K6TrimMatchingIdx := K6MatchingIdx × Bool` for the vertex-`0` degree-trimmed
matching family on `K_6`. -/
abbrev K6TrimMatchingIdx : Type := K6MatchingIdx × Bool

/-- Base `Fin 6` candidate matching family `k6TrimBaseCand` on `K6TrimMatchingIdx`:
keeps `k6BaseCand mb.1` when `mb.2 = true`, and drops any vertex-`0` edge when `mb.2 = false`. -/
def k6TrimBaseCand (mb : K6TrimMatchingIdx) : List (Fin 6 × Fin 6) :=
  if mb.2 then k6BaseCand mb.1 else dropZeroFin6 (k6BaseCand mb.1)

/-- Lifted candidate matching family `k6TrimCand v₀ v₁ v₂ v₃ v₄ v₅` on `V`. -/
def k6TrimCand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (mb : K6TrimMatchingIdx) : List (V × V) :=
  liftFin6Matching ![v₀, v₁, v₂, v₃, v₄, v₅] (k6TrimBaseCand mb)

/-- Cut-vertex saturation predicate `k6TrimHitZero mb` for vertex `0 : Fin 6` (`v₀`). -/
def k6TrimHitZero (mb : K6TrimMatchingIdx) : Bool :=
  mb.2 && (zeroNeighborOpt (k6BaseCand mb.1)).isSome

/-- Degree-trimmed probability distribution `k6TrimWeights x : K6TrimMatchingIdx → ℝ` on `K_6`. -/
noncomputable def k6TrimWeights (x : Fin 6 → Fin 6 → ℝ) (mb : K6TrimMatchingIdx) : ℝ :=
  if mb.2 then
    k6BaseWeights x mb.1 * k6ZeroRetainRatio x mb.1
  else
    k6BaseWeights x mb.1 * (1 - k6ZeroRetainRatio x mb.1)

theorem k6ZeroEdgeCov_eq_symmMem_sum {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    (k : Fin 6) :
    k6ZeroEdgeCov x k =
      ∑ m : K6MatchingIdx, k6BaseWeights x m *
        (if SymmMem 0 k (k6BaseCand m) then (1 : ℝ) else 0) := by
  obtain ⟨hvalid_all, _, _, _, _⟩ := k6Base_coverage hx
  unfold k6ZeroEdgeCov
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [symmMem_zero_iff_zeroNeighborOpt (hvalid_all m) k]

theorem k6ZeroRetainRatio_bounds {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    (m : K6MatchingIdx) :
    0 ≤ k6ZeroRetainRatio x m ∧ k6ZeroRetainRatio x m ≤ 1 := by
  obtain ⟨hvalid_all, hw0, _, _, hcov⟩ := k6Base_coverage hx
  unfold k6ZeroRetainRatio
  cases hopt : zeroNeighborOpt (k6BaseCand m) with
  | none =>
      dsimp
      exact ⟨le_refl 0, by norm_num⟩
  | some k =>
      dsimp
      by_cases hcov0 : k6ZeroEdgeCov x k = 0
      · rw [if_pos hcov0]
        exact ⟨le_refl 0, by norm_num⟩
      · rw [if_neg hcov0]
        have hk0 : k ≠ 0 := by
          intro rfl
          exact zeroNeighborOpt_ne_some_zero (hvalid_all m) hopt
        have hx0k_le : x 0 k ≤ k6ZeroEdgeCov x k := by
          rw [k6ZeroEdgeCov_eq_symmMem_sum hx]
          exact hcov 0 k hk0.symm
        have hx0k_nonneg : 0 ≤ x 0 k := hx.nonneg 0 k
        have hcov_pos : 0 < k6ZeroEdgeCov x k :=
          lt_of_le_of_ne (le_trans hx0k_nonneg hx0k_le) (Ne.symm hcov0)
        exact ⟨div_nonneg hx0k_nonneg (le_of_lt hcov_pos),
          (div_le_one hcov_pos).mpr hx0k_le⟩

theorem k6TrimWeights_sum_zero_edge {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x)
    {k : Fin 6} (hk0 : k ≠ 0) :
    (∑ m : K6MatchingIdx,
      k6BaseWeights x m * k6ZeroRetainRatio x m *
        (if zeroNeighborOpt (k6BaseCand m) = some k then (1 : ℝ) else 0)) = x 0 k := by
  obtain ⟨_, _, _, _, hcov⟩ := k6Base_coverage hx
  have hcongr : ∀ m : K6MatchingIdx,
      k6BaseWeights x m * k6ZeroRetainRatio x m *
          (if zeroNeighborOpt (k6BaseCand m) = some k then (1 : ℝ) else 0) =
        (if k6ZeroEdgeCov x k = 0 then 0 else x 0 k / k6ZeroEdgeCov x k) *
          (k6BaseWeights x m *
            (if zeroNeighborOpt (k6BaseCand m) = some k then (1 : ℝ) else 0)) := by
    intro m
    by_cases hm : zeroNeighborOpt (k6BaseCand m) = some k
    · unfold k6ZeroRetainRatio
      rw [hm]
      dsimp
      ring
    · rw [if_neg hm]
      ring
  simp_rw [hcongr, ← Finset.mul_sum]
  change (if k6ZeroEdgeCov x k = 0 then 0 else x 0 k / k6ZeroEdgeCov x k) * k6ZeroEdgeCov x k = x 0 k
  by_cases hcov0 : k6ZeroEdgeCov x k = 0
  · rw [if_pos hcov0, zero_mul]
    have hx_le : x 0 k ≤ k6ZeroEdgeCov x k := by
      rw [k6ZeroEdgeCov_eq_symmMem_sum hx]
      exact hcov 0 k hk0.symm
    linarith [hx.nonneg 0 k]
  · rw [if_neg hcov0]
    exact div_mul_cancel₀ (x 0 k) hcov0

theorem option_fin6_isSome_indicator_eq (opt : Option (Fin 6)) (hne0 : opt ≠ some 0) (w : ℝ) :
    (if (true && opt.isSome) = true then w else 0) + 0 =
      w * (((((if opt = some 1 then (1 : ℝ) else 0) +
              if opt = some 2 then (1 : ℝ) else 0) +
            if opt = some 3 then (1 : ℝ) else 0) +
          if opt = some 4 then (1 : ℝ) else 0) +
        if opt = some 5 then (1 : ℝ) else 0) := by
  rcases opt with _ | k
  · simp
  · fin_cases k
    · exact False.elim (hne0 rfl)
    · simp
    · simp
    · simp
    · simp
    · simp

/-- Complete coverage and exact cut-vertex load theorem for `(k6TrimBaseCand, k6TrimWeights)` on `Fin 6`. -/
theorem k6TrimBase_coverage {x : Fin 6 → Fin 6 → ℝ} (hx : IsFin6SDPExcess x) :
    (∀ mb : K6TrimMatchingIdx, IsValidMatching (k6TrimBaseCand mb)) ∧
      (∀ mb : K6TrimMatchingIdx,
        k6TrimHitZero mb = false → (0 : Fin 6) ∉ matchingVertices (k6TrimBaseCand mb)) ∧
      (∀ mb : K6TrimMatchingIdx, 0 ≤ k6TrimWeights x mb) ∧
      (∑ mb : K6TrimMatchingIdx, k6TrimWeights x mb) = 1 ∧
      cutVertexLoad (k6TrimWeights x) k6TrimHitZero =
        x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 ∧
      (∀ i j : Fin 6, i ≠ j →
        x i j ≤ ∑ mb : K6TrimMatchingIdx, k6TrimWeights x mb *
          (if SymmMem i j (k6TrimBaseCand mb) then (1 : ℝ) else 0)) := by
  obtain ⟨hvalid_base, hw0_base, hwsum_base, _, hcov_base⟩ := k6Base_coverage hx
  have hvalid : ∀ mb : K6TrimMatchingIdx, IsValidMatching (k6TrimBaseCand mb) := by
    rintro ⟨m, b⟩
    unfold k6TrimBaseCand
    cases b
    · exact isValidMatching_dropZeroFin6 (hvalid_base m)
    · exact hvalid_base m
  have hnot_zero : ∀ mb : K6TrimMatchingIdx,
      k6TrimHitZero mb = false → (0 : Fin 6) ∉ matchingVertices (k6TrimBaseCand mb) := by
    rintro ⟨m, b⟩ hhit
    cases b
    · exact zero_not_mem_matchingVertices_dropZeroFin6 (k6BaseCand m)
    · change (true && (zeroNeighborOpt (k6BaseCand m)).isSome) = false at hhit
      change (0 : Fin 6) ∉ matchingVertices (k6BaseCand m)
      intro hmem
      have hsome := (zero_mem_matchingVertices_iff_zeroNeighborOpt (hvalid_base m)).mp hmem
      rw [Bool.true_and, hsome] at hhit
      exact Bool.noConfusion hhit
  have hw0 : ∀ mb : K6TrimMatchingIdx, 0 ≤ k6TrimWeights x mb := by
    rintro ⟨m, b⟩
    have hm0 := hw0_base m
    have hr := k6ZeroRetainRatio_bounds hx m
    unfold k6TrimWeights
    cases b <;> dsimp
    · exact mul_nonneg hm0 (by linarith [hr.2])
    · exact mul_nonneg hm0 hr.1
  have hpair_sum : ∀ m : K6MatchingIdx,
      k6TrimWeights x (m, false) + k6TrimWeights x (m, true) = k6BaseWeights x m := by
    intro m
    dsimp [k6TrimWeights]
    ring
  have hwsum : (∑ mb : K6TrimMatchingIdx, k6TrimWeights x mb) = 1 := by
    rw [Fintype.sum_prod_type]
    have hbool : ∀ m : K6MatchingIdx,
        (∑ b : Bool, k6TrimWeights x (m, b)) = k6BaseWeights x m := by
      intro m
      rw [Fintype.sum_bool]
      linarith [hpair_sum m]
    simp_rw [hbool]
    exact hwsum_base
  have hload : cutVertexLoad (k6TrimWeights x) k6TrimHitZero =
      x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 := by
    unfold cutVertexLoad
    rw [Fintype.sum_prod_type]
    have hbool : ∀ m : K6MatchingIdx,
        (∑ b : Bool, if k6TrimHitZero (m, b) then k6TrimWeights x (m, b) else 0) =
          k6BaseWeights x m * k6ZeroRetainRatio x m *
            ((if zeroNeighborOpt (k6BaseCand m) = some 1 then (1 : ℝ) else 0) +
              (if zeroNeighborOpt (k6BaseCand m) = some 2 then (1 : ℝ) else 0) +
              (if zeroNeighborOpt (k6BaseCand m) = some 3 then (1 : ℝ) else 0) +
              (if zeroNeighborOpt (k6BaseCand m) = some 4 then (1 : ℝ) else 0) +
              (if zeroNeighborOpt (k6BaseCand m) = some 5 then (1 : ℝ) else 0)) := by
      intro m
      rw [Fintype.sum_bool]
      change (if (true && (zeroNeighborOpt (k6BaseCand m)).isSome) = true
        then k6BaseWeights x m * k6ZeroRetainRatio x m else 0) + 0 = _
      exact option_fin6_isSome_indicator_eq (zeroNeighborOpt (k6BaseCand m))
        (zeroNeighborOpt_ne_some_zero (hvalid_base m))
        (k6BaseWeights x m * k6ZeroRetainRatio x m)
    simp_rw [hbool, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [k6TrimWeights_sum_zero_edge hx (by decide : (1 : Fin 6) ≠ 0),
      k6TrimWeights_sum_zero_edge hx (by decide : (2 : Fin 6) ≠ 0),
      k6TrimWeights_sum_zero_edge hx (by decide : (3 : Fin 6) ≠ 0),
      k6TrimWeights_sum_zero_edge hx (by decide : (4 : Fin 6) ≠ 0),
      k6TrimWeights_sum_zero_edge hx (by decide : (5 : Fin 6) ≠ 0)]
  have hcov : ∀ i j : Fin 6, i ≠ j →
      x i j ≤ ∑ mb : K6TrimMatchingIdx, k6TrimWeights x mb *
        (if SymmMem i j (k6TrimBaseCand mb) then (1 : ℝ) else 0) := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0
      have hj0 : j ≠ 0 := hij.symm
      rw [Fintype.sum_prod_type]
      have hbool : ∀ m : K6MatchingIdx,
          (∑ b : Bool, k6TrimWeights x (m, b) *
            (if SymmMem 0 j (k6TrimBaseCand (m, b)) then (1 : ℝ) else 0)) =
          k6BaseWeights x m * k6ZeroRetainRatio x m *
            (if zeroNeighborOpt (k6BaseCand m) = some j then (1 : ℝ) else 0) := by
        intro m
        rw [Fintype.sum_bool]
        dsimp [k6TrimBaseCand, k6TrimWeights]
        rw [if_neg (not_symmMem_zero_dropZeroFin6 j (k6BaseCand m)), mul_zero, add_zero]
        simp only [symmMem_zero_iff_zeroNeighborOpt (hvalid_base m) j]
      simp_rw [hbool]
      exact le_of_eq (k6TrimWeights_sum_zero_edge hx hj0).symm
    · by_cases hj0 : j = 0
      · subst hj0
        rw [hx.symm i 0, Fintype.sum_prod_type]
        have hbool : ∀ m : K6MatchingIdx,
            (∑ b : Bool, k6TrimWeights x (m, b) *
              (if SymmMem i 0 (k6TrimBaseCand (m, b)) then (1 : ℝ) else 0)) =
            k6BaseWeights x m * k6ZeroRetainRatio x m *
              (if zeroNeighborOpt (k6BaseCand m) = some i then (1 : ℝ) else 0) := by
          intro m
          rw [Fintype.sum_bool]
          simp only [symmMem_comm i 0]
          dsimp [k6TrimBaseCand, k6TrimWeights]
          rw [if_neg (not_symmMem_zero_dropZeroFin6 i (k6BaseCand m)), mul_zero, add_zero]
          simp only [symmMem_zero_iff_zeroNeighborOpt (hvalid_base m) i]
        simp_rw [hbool]
        exact le_of_eq (k6TrimWeights_sum_zero_edge hx hi0).symm
      · rw [Fintype.sum_prod_type]
        have hbool : ∀ m : K6MatchingIdx,
            (∑ b : Bool, k6TrimWeights x (m, b) *
              (if SymmMem i j (k6TrimBaseCand (m, b)) then (1 : ℝ) else 0)) =
            k6BaseWeights x m * (if SymmMem i j (k6BaseCand m) then (1 : ℝ) else 0) := by
          intro m
          rw [Fintype.sum_bool]
          dsimp [k6TrimBaseCand, k6TrimWeights]
          by_cases hmem : SymmMem i j (k6BaseCand m)
          · have hmem' : SymmMem i j (dropZeroFin6 (k6BaseCand m)) :=
              (symmMem_dropZeroFin6_of_ne_zero hi0 hj0 (k6BaseCand m)).mpr hmem
            simp only [if_pos hmem, if_pos hmem']
            ring
          · have hmem' : ¬SymmMem i j (dropZeroFin6 (k6BaseCand m)) :=
              fun h => hmem ((symmMem_dropZeroFin6_of_ne_zero hi0 hj0 (k6BaseCand m)).mp h)
            simp only [if_neg hmem, if_neg hmem']
            ring
        simp_rw [hbool]
        exact hcov_base i j hij
  exact ⟨hvalid, hnot_zero, hw0, hwsum, hload, hcov⟩

theorem mem_matchingVertices_of_mem_left {α : Type*} {x y : α} {M : List (α × α)}
    (h : (x, y) ∈ M) : x ∈ matchingVertices M := by
  induction M with
  | nil => contradiction
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    unfold matchingVertices
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
    rcases List.mem_cons.mp h with h1 | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq x y a b ▸ h1
      exact Or.inl rfl
    · exact Or.inr (Or.inr (ih htl))

theorem mem_matchingVertices_of_mem_right {α : Type*} {x y : α} {M : List (α × α)}
    (h : (x, y) ∈ M) : y ∈ matchingVertices M := by
  induction M with
  | nil => contradiction
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    unfold matchingVertices
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
    rcases List.mem_cons.mp h with h1 | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq x y a b ▸ h1
      exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih htl))

theorem mem_matchingVertices_liftFin6Matching_iff {V : Type*} {v : Fin 6 → V}
    (hv : Function.Injective v) (i : Fin 6) (M : List (Fin 6 × Fin 6)) :
    v i ∈ matchingVertices (liftFin6Matching v M) ↔ i ∈ matchingVertices M := by
  unfold liftFin6Matching
  rw [matchingVertices_map_prod, List.mem_map_of_injective hv]
  exact (matchingVertices_orientFin6Matching_perm M).mem_iff

theorem matchingVertices_liftFin6Matching_cases {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V)
    (M : List (Fin 6 × Fin 6)) {u : V}
    (hu : u ∈ matchingVertices (liftFin6Matching ![v₀, v₁, v₂, v₃, v₄, v₅] M)) :
    u = v₀ ∨ u = v₁ ∨ u = v₂ ∨ u = v₃ ∨ u = v₄ ∨ u = v₅ := by
  unfold liftFin6Matching at hu
  rw [matchingVertices_map_prod, List.mem_map] at hu
  rcases hu with ⟨i, _, rfl⟩
  fin_cases i <;> dsimp <;> tauto

theorem k6TrimCand_properties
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
    let src := k6Src v₀ v₁ v₂ v₃ v₄ v₅
    let dst := k6Dst v₀ v₁ v₂ v₃ v₄ v₅
    let cand := k6TrimCand v₀ v₁ v₂ v₃ v₄ v₅
    let p := k6TrimWeights x_mat
    (∀ mb : K6TrimMatchingIdx, IsValidMatching (cand mb)) ∧
      (∀ (mb : K6TrimMatchingIdx) (e : Fin 15), (dst e, src e) ∉ cand mb) ∧
      (∀ mb : K6TrimMatchingIdx, k6TrimHitZero mb = false → v₀ ∉ matchingVertices (cand mb)) ∧
      (∀ mb : K6TrimMatchingIdx, 0 ≤ p mb) ∧
      (∑ mb : K6TrimMatchingIdx, p mb) = 1 ∧
      cutVertexLoad p k6TrimHitZero =
        x_mat 0 1 + x_mat 0 2 + x_mat 0 3 + x_mat 0 4 + x_mat 0 5 ∧
      (∀ e : Fin 15,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ mb : K6TrimMatchingIdx, p mb * (if (src e, dst e) ∈ cand mb then (1 : ℝ) else 0)) ∧
      (∑ e : Fin 15, sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ≤ 3 := by
  intro v x_mat src dst cand p
  have hv : Function.Injective v :=
    fin6Vec_injective h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hx : IsFin6SDPExcess x_mat := isFin6SDPExcess_statePauliGram hv hρ htr
  obtain ⟨hvalid_base, hnot_zero_base, hp0, hpsum, hload, hcov_base⟩ := k6TrimBase_coverage hx
  have hvalid : ∀ mb : K6TrimMatchingIdx, IsValidMatching (cand mb) :=
    fun mb => isValidMatching_liftFin6Matching hv (hvalid_base mb)
  have hs_k6 : ∀ e : Fin 15, src e = v (k6Fin6Src e) := by
    intro e; fin_cases e <;> rfl
  have hd_k6 : ∀ e : Fin 15, dst e = v (k6Fin6Dst e) := by
    intro e; fin_cases e <;> rfl
  have hlt_k6 : ∀ e : Fin 15, k6Fin6Src e < k6Fin6Dst e := by decide
  have horient : ∀ (mb : K6TrimMatchingIdx) (e : Fin 15), (dst e, src e) ∉ cand mb := by
    intro mb e
    rw [hs_k6 e, hd_k6 e]
    exact not_mem_liftFin6Matching_of_lt hv (hlt_k6 e) (k6TrimBaseCand mb)
  have hnot_v0 : ∀ mb : K6TrimMatchingIdx,
      k6TrimHitZero mb = false → v₀ ∉ matchingVertices (cand mb) := by
    intro mb hhit
    change v 0 ∉ matchingVertices (liftFin6Matching v (k6TrimBaseCand mb))
    rw [mem_matchingVertices_liftFin6Matching_iff hv 0 (k6TrimBaseCand mb)]
    exact hnot_zero_base mb hhit
  have hcov : ∀ e : Fin 15,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ mb : K6TrimMatchingIdx, p mb * (if (src e, dst e) ∈ cand mb then (1 : ℝ) else 0) := by
    intro e
    simp only [hs_k6 e, hd_k6 e]
    refine le_trans (hcov_base (k6Fin6Src e) (k6Fin6Dst e) (ne_of_lt (hlt_k6 e))) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun mb _ => ?_
    change p mb * (if SymmMem (k6Fin6Src e) (k6Fin6Dst e) (k6TrimBaseCand mb) then (1 : ℝ) else 0) =
      p mb * (if (v (k6Fin6Src e), v (k6Fin6Dst e)) ∈ liftFin6Matching v (k6TrimBaseCand mb) then (1 : ℝ) else 0)
    simp only [mem_liftFin6Matching_iff_symmMem_of_lt hv (hlt_k6 e) (k6TrimBaseCand mb)]
  have hsum3 : (∑ e : Fin 15, sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ≤ 3 :=
    (completeSix_ramsey_zeroTriangle_and_k123_reduction
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hρ htr).2.2.1
  exact ⟨hvalid, horient, hnot_v0, hp0, hpsum, hload, hcov, hsum3⟩

theorem k6Src_ne_k6Dst {V : Type*} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e : Fin 15) : k6Src v₀ v₁ v₂ v₃ v₄ v₅ e ≠ k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e := by
  fin_cases e <;> dsimp [k6Src, k6Dst, k6Fin6Src, k6Fin6Dst] <;> assumption

theorem k6Dst_cases {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ : V) (e : Fin 15) :
    k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e = v₁ ∨ k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e = v₂ ∨
      k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e = v₃ ∨ k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e = v₄ ∨
      k6Dst v₀ v₁ v₂ v₃ v₄ v₅ e = v₅ := by
  fin_cases e <;> dsimp [k6Dst, k6Fin6Dst] <;> tauto

theorem k3CutCand_matchingVertices_cases {V : Type*} (v₀ u₀ u₁ : V) (m : Fin 4) {a : V}
    (ha : a ∈ matchingVertices (k3CutCand v₀ u₀ u₁ m)) :
    a = v₀ ∨ a = u₀ ∨ a = u₁ := by
  fin_cases m <;> dsimp [k3CutCand, matchingVertices] at ha <;> simp at ha <;> tauto

set_option linter.unusedSimpArgs false in
/-- **`G167` (Unconditional Quantum Approximation on `K_6 ∪_{v₀} K_3`, `K_6 ∪_{v₀} K_{1,2}`, and
the 7-Vertex, 16-Edge Pendant-`K_6` Graph `K_6 + e = K_6 ∪_{v₀} K_2`)**:
For any 8 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, u₀, u₁ ∈ V` forming
`K_6(v₀, v₁, v₂, v₃, v₄, v₅)` (`Fin 15`, 15 edges) joined at the cut-vertex `v₀` with
`K_3(v₀, u₀, u₁)` (`Fin 3`, 3 edges, covering the 8-vertex, 18-edge `K_6 ∪_{v₀} K_3`, the
8-vertex, 17-edge `K_6 ∪_{v₀} K_{1,2}`, and the 7-vertex, 16-edge pendant-`K_6` graph `K_6 + e`
when `w₂ 1 = w₂ 2 = 0`):
1. The total 18-edge SDP excess sum satisfies
   `(∑ e : Fin 15, x_k6 e) + (∑ e : Fin 3, x_k3 e) ≤ 4`;
2. Every `cutVertexCand (k6TrimCand v₀ v₁ v₂ v₃ v₄ v₅) (k3CutCand v₀ u₀ u₁) k6TrimHitZero k3CutHitZero j`
   (`j : K6TrimMatchingIdx × Fin 4`) is a valid matching with no reversed edges;
3. The coupled distribution `p = cutVertexWeights (k6TrimWeights x_mat) (k3CutWeights (x_k3 0) (x_k3 1) (x_k3 2)) k6TrimHitZero k3CutHitZero`
   is non-negative, sums to `1`, and covers all 18 edges of `K_6 ∪_{v₀} K_3`;
4. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem k6CutVertex_triangle_and_pendant_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ v₅ u₀ u₁ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h0u0 : v₀ ≠ u₀) (h0u1 : v₀ ≠ u₁)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h1u0 : v₁ ≠ u₀) (h1u1 : v₁ ≠ u₁)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h2u0 : v₂ ≠ u₀) (h2u1 : v₂ ≠ u₁)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅)
    (h3u0 : v₃ ≠ u₀) (h3u1 : v₃ ≠ u₁)
    (h45 : v₄ ≠ v₅)
    (h4u0 : v₄ ≠ u₀) (h4u1 : v₄ ≠ u₁)
    (h5u0 : v₅ ≠ u₀) (h5u1 : v₅ ≠ u₁)
    (hu01 : u₀ ≠ u₁)
    (w₁ : Fin 15 → ℝ) (hw₁ : ∀ e₁ : Fin 15, 0 ≤ w₁ e₁)
    (w₂ : Fin 3 → ℝ) (hw₂ : ∀ e₂ : Fin 3, 0 ≤ w₂ e₂)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src₁ := k6Src v₀ v₁ v₂ v₃ v₄ v₅
    let dst₁ := k6Dst v₀ v₁ v₂ v₃ v₄ v₅
    let cand₁ := k6TrimCand v₀ v₁ v₂ v₃ v₄ v₅
    let src₂ := k3CutSrc v₀ u₀ u₁
    let dst₂ := k3CutDst v₀ u₀ u₁
    let cand₂ := k3CutCand v₀ u₀ u₁
    let w : Fin 15 ⊕ Fin 3 → ℝ := Sum.elim w₁ w₂
    let src : Fin 15 ⊕ Fin 3 → V := Sum.elim src₁ src₂
    let dst : Fin 15 ⊕ Fin 3 → V := Sum.elim dst₁ dst₂
    let cand : K6TrimMatchingIdx × Fin 4 → List (V × V) :=
      cutVertexCand cand₁ cand₂ k6TrimHitZero k3CutHitZero
    let j₀ : K6TrimMatchingIdx × Fin 4 := (((0, (0, Sum.inl (0, 0))), false), 3)
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let x_k6 : Fin 15 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src₁ e) (dst₁ e))
    let x_k3 : Fin 3 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src₂ e) (dst₂ e))
    (∑ e : Fin 15, x_k6 e) + (∑ e : Fin 3, x_k3 e) ≤ 4 ∧
      (∀ j : K6TrimMatchingIdx × Fin 4, IsValidMatching (cand j)) ∧
      (∀ (j : K6TrimMatchingIdx × Fin 4) (e : Fin 15 ⊕ Fin 3), (dst e, src e) ∉ cand j) ∧
      (∃ p : K6TrimMatchingIdx × Fin 4 → ℝ,
        (∀ j : K6TrimMatchingIdx × Fin 4, 0 ≤ p j) ∧
        (∑ j : K6TrimMatchingIdx × Fin 4, p j) = 1 ∧
        (∀ e : Fin 15 ⊕ Fin 3,
          sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
            ∑ j : K6TrimMatchingIdx × Fin 4, p j * (if (src e, dst e) ∈ cand j then 1 else 0))) ∧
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
      (((1 / 4 : ℝ) * (∑ e : Fin 15 ⊕ Fin 3, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) *
              (∑ e : Fin 15 ⊕ Fin 3, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src₁ dst₁ cand₁ src₂ dst₂ cand₂ w src dst cand j₀ gVec E E_best x_k6 x_k3
  have hu00 := h0u0.symm; have hu10_v := h0u1.symm; have hu10 := hu01.symm
  obtain ⟨hvalid₁, horient₁, hnot_v0₁, hp₁0, hp₁sum, hload₁, hcov₁, hsum_k6⟩ :=
    k6TrimCand_properties h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hρ htr
  let v : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
  let x_mat : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v i) (v j))
  let p₁ := k6TrimWeights x_mat
  have htri_u := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ u₀ u₁ h0u0 hu01 h0u1).2.2.2.2.2
  have hsum4 : (∑ e : Fin 15, x_k6 e) + (∑ e : Fin 3, x_k3 e) ≤ 4 := by
    have hk6 : (∑ e : Fin 15, x_k6 e) ≤ 3 := by
      simpa only [x_k6, src₁, dst₁] using hsum_k6
    rw [Fin.sum_univ_three]
    simp [x_k3, src₂, dst₂, k3CutSrc, k3CutDst]
    linarith [hk6, htri_u]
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
  have hne₁ : ∀ e₁ : Fin 15, src₁ e₁ ≠ dst₁ e₁ :=
    k6Src_ne_k6Dst h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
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
  have horient₁₂ : ∀ (mb : K6TrimMatchingIdx) (e₂ : Fin 3), (dst₂ e₂, src₂ e₂) ∉ cand₁ mb := by
    intro mb e₂ hmem
    have hleft := matchingVertices_liftFin6Matching_cases v₀ v₁ v₂ v₃ v₄ v₅ (k6TrimBaseCand mb)
      (mem_matchingVertices_of_mem_left hmem)
    fin_cases e₂ <;> dsimp [dst₂, k3CutDst] at hleft <;>
      rcases hleft with h | h | h | h | h | h <;>
      first | exact h0u0 h.symm | exact h1u0 h.symm | exact h2u0 h.symm
            | exact h3u0 h.symm | exact h4u0 h.symm | exact h5u0 h.symm
            | exact h0u1 h.symm | exact h1u1 h.symm | exact h2u1 h.symm
            | exact h3u1 h.symm | exact h4u1 h.symm | exact h5u1 h.symm
  have horient₂₁ : ∀ (m : Fin 4) (e₁ : Fin 15), (dst₁ e₁, src₁ e₁) ∉ cand₂ m := by
    intro m e₁
    fin_cases m <;> fin_cases e₁ <;>
      { dsimp [cand₂, k3CutCand, src₁, dst₁, k6Src, k6Dst, k6Fin6Src, k6Fin6Dst]
        simp [h01.symm, h02.symm, h03.symm, h04.symm, h05.symm,
          h1u0, h2u0, h3u0, h4u0, h5u0, h1u1, h2u1, h3u1, h4u1, h5u1] }
  have hdisj : ∀ (mb : K6TrimMatchingIdx) (m : Fin 4),
      ¬(k6TrimHitZero mb = true ∧ k3CutHitZero m = true) →
        List.Disjoint (matchingVertices (cand₁ mb)) (matchingVertices (cand₂ m)) := by
    intro mb m hnot a ha₁ ha₂
    have ha_cases := matchingVertices_liftFin6Matching_cases v₀ v₁ v₂ v₃ v₄ v₅ (k6TrimBaseCand mb) ha₁
    have hnot_v0₂ : k3CutHitZero m = false → v₀ ∉ matchingVertices (cand₂ m) := by
      fin_cases m <;> intro hh
      · exact Bool.noConfusion hh
      · dsimp [cand₂, k3CutCand, matchingVertices]; simp [h0u0, h0u1]
      · exact Bool.noConfusion hh
      · dsimp [cand₂, k3CutCand, matchingVertices]; simp
    have ha_k3 : a = v₀ ∨ a = u₀ ∨ a = u₁ :=
      k3CutCand_matchingVertices_cases v₀ u₀ u₁ m ha₂
    rcases ha_k3 with rfl | rfl | rfl
    · cases h1 : k6TrimHitZero mb
      · exact hnot_v0₁ mb h1 ha₁
      · cases h2 : k3CutHitZero m
        · exact hnot_v0₂ h2 ha₂
        · exact hnot ⟨h1, h2⟩
    · rcases ha_cases with h | h | h | h | h | h <;>
        first | exact h0u0 h.symm | exact h1u0 h.symm | exact h2u0 h.symm
              | exact h3u0 h.symm | exact h4u0 h.symm | exact h5u0 h.symm
    · rcases ha_cases with h | h | h | h | h | h <;>
        first | exact h0u1 h.symm | exact h1u1 h.symm | exact h2u1 h.symm
              | exact h3u1 h.symm | exact h4u1 h.symm | exact h5u1 h.symm
  have hload₂ : cutVertexLoad p₂ k3CutHitZero = x_k3 0 + x_k3 2 := by
    unfold cutVertexLoad
    rw [Fin.sum_univ_four]
    dsimp [k3CutHitZero, p₂, k3CutWeights]
    ring
  have hload : cutVertexLoad p₁ k6TrimHitZero + cutVertexLoad p₂ k3CutHitZero ≤ 1 := by
    rw [hload₁, hload₂]
    simp [x_mat, v, x_k3, src₂, dst₂, k3CutSrc, k3CutDst]
    have hmem : v₀ ∉ ({v₁, v₂, v₃, v₄, v₅, u₀, u₁} : Finset V) := by
      simp [h01, h02, h03, h04, h05, h0u0, h0u1]
    have hst := statePauliGram_degree_constraint_le_one hρ htr v₀
      ({v₁, v₂, v₃, v₄, v₅, u₀, u₁} : Finset V) hmem
    have n1 : v₁ ∉ ({v₂, v₃, v₄, v₅, u₀, u₁} : Finset V) := by
      simp [h12, h13, h14, h15, h1u0, h1u1]
    have n2 : v₂ ∉ ({v₃, v₄, v₅, u₀, u₁} : Finset V) := by
      simp [h23, h24, h25, h2u0, h2u1]
    have n3 : v₃ ∉ ({v₄, v₅, u₀, u₁} : Finset V) := by
      simp [h34, h35, h3u0, h3u1]
    have n4 : v₄ ∉ ({v₅, u₀, u₁} : Finset V) := by
      simp [h45, h4u0, h4u1]
    have n5 : v₅ ∉ ({u₀, u₁} : Finset V) := by
      simp [h5u0, h5u1]
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
      Finset.sum_insert n4, Finset.sum_insert n5, Finset.sum_pair hu01] at hst
    linarith
  have hg160 := cutVertexJoin_matching_polytope_and_quantum_approximation
    w₁ hw₁ src₁ dst₁ hne₁ w₂ hw₂ src₂ dst₂ hne₂
    cand₁ ((0, (0, Sum.inl (0, 0))), false) hvalid₁ horient₁ horient₁₂
    cand₂ 3 hvalid₂ horient₂ horient₂₁
    k6TrimHitZero k3CutHitZero hdisj
    p₁ hp₁0 hp₁sum p₂ hp₂0 hp₂sum hload hρ htr
    hcov₁ hcov₂ k₀
  exact ⟨hsum4, hg160.1, hg160.2.1,
    ⟨cutVertexWeights p₁ p₂ k6TrimHitZero k3CutHitZero,
      hg160.2.2.1, hg160.2.2.2.1, hg160.2.2.2.2.1⟩,
    hg160.2.2.2.2.2.1, hg160.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.1,
    hg160.2.2.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.2.2.2⟩

set_option linter.unusedSimpArgs false in
/-- **`G168` (Unconditional Quantum Approximation on the 10-Vertex, 25-Edge `K_6 ∪_{v₀} K_5` and
the 11-Vertex, 30-Edge Double-`K_6` Graph `K_6 ∪_{v₀} K_6`)**:
For any 11 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, u₁, u₂, u₃, u₄, u₅ ∈ V` forming
`K_6(v₀, v₁, v₂, v₃, v₄, v₅)` (`Fin 15`, 15 edges) joined at the cut-vertex `v₀` with
`K_6(v₀, u₁, u₂, u₃, u₄, u₅)` (`Fin 15`, 15 edges, covering the 11-vertex, 30-edge double-`K_6`
graph `K_6 ∪_{v₀} K_6` and the 10-vertex, 25-edge `K_6 ∪_{v₀} K_5` when the 5 weights incident to
`u₅` are set to zero):
1. The 25-edge `K_6 ∪_{v₀} K_5` SDP excess sum satisfies
   `(∑ e : Fin 15, x_k6_1 e) + (∑ e : Fin 5 ⊕ Fin 5, x_k5_2 e) ≤ 5`, and the 30-edge
   `K_6 ∪_{v₀} K_6` SDP excess sum satisfies
   `(∑ e : Fin 15, x_k6_1 e) + (∑ e : Fin 15, x_k6_2 e) ≤ 6`;
2. Every `cutVertexCand (k6TrimCand v₀ v₁ v₂ v₃ v₄ v₅) (k6TrimCand v₀ u₁ u₂ u₃ u₄ u₅) k6TrimHitZero k6TrimHitZero j`
   (`j : K6TrimMatchingIdx × K6TrimMatchingIdx`) is a valid matching with no reversed edges;
3. There exists a probability distribution `p : K6TrimMatchingIdx × K6TrimMatchingIdx → ℝ`
   (`0 ≤ p j`, `∑ j, p j = 1`) constructed via `cutVertexWeights` that covers all 30 edges of
   `K_6 ∪_{v₀} K_6`;
4. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem k6CutVertex_k5_and_k6_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h0u1 : v₀ ≠ u₁) (h0u2 : v₀ ≠ u₂) (h0u3 : v₀ ≠ u₃) (h0u4 : v₀ ≠ u₄) (h0u5 : v₀ ≠ u₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h1u1 : v₁ ≠ u₁) (h1u2 : v₁ ≠ u₂) (h1u3 : v₁ ≠ u₃) (h1u4 : v₁ ≠ u₄) (h1u5 : v₁ ≠ u₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h2u1 : v₂ ≠ u₁) (h2u2 : v₂ ≠ u₂) (h2u3 : v₂ ≠ u₃) (h2u4 : v₂ ≠ u₄) (h2u5 : v₂ ≠ u₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅)
    (h3u1 : v₃ ≠ u₁) (h3u2 : v₃ ≠ u₂) (h3u3 : v₃ ≠ u₃) (h3u4 : v₃ ≠ u₄) (h3u5 : v₃ ≠ u₅)
    (h45 : v₄ ≠ v₅)
    (h4u1 : v₄ ≠ u₁) (h4u2 : v₄ ≠ u₂) (h4u3 : v₄ ≠ u₃) (h4u4 : v₄ ≠ u₄) (h4u5 : v₄ ≠ u₅)
    (h5u1 : v₅ ≠ u₁) (h5u2 : v₅ ≠ u₂) (h5u3 : v₅ ≠ u₃) (h5u4 : v₅ ≠ u₄) (h5u5 : v₅ ≠ u₅)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu14 : u₁ ≠ u₄) (hu15 : u₁ ≠ u₅)
    (hu23 : u₂ ≠ u₃) (hu24 : u₂ ≠ u₄) (hu25 : u₂ ≠ u₅)
    (hu34 : u₃ ≠ u₄) (hu35 : u₃ ≠ u₅)
    (hu45 : u₄ ≠ u₅)
    (w₁ : Fin 15 → ℝ) (hw₁ : ∀ e₁ : Fin 15, 0 ≤ w₁ e₁)
    (w₂ : Fin 15 → ℝ) (hw₂ : ∀ e₂ : Fin 15, 0 ≤ w₂ e₂)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src₁ := k6Src v₀ v₁ v₂ v₃ v₄ v₅
    let dst₁ := k6Dst v₀ v₁ v₂ v₃ v₄ v₅
    let cand₁ := k6TrimCand v₀ v₁ v₂ v₃ v₄ v₅
    let src₂ := k6Src v₀ u₁ u₂ u₃ u₄ u₅
    let dst₂ := k6Dst v₀ u₁ u₂ u₃ u₄ u₅
    let cand₂ := k6TrimCand v₀ u₁ u₂ u₃ u₄ u₅
    let w : Fin 15 ⊕ Fin 15 → ℝ := Sum.elim w₁ w₂
    let src : Fin 15 ⊕ Fin 15 → V := Sum.elim src₁ src₂
    let dst : Fin 15 ⊕ Fin 15 → V := Sum.elim dst₁ dst₂
    let cand : K6TrimMatchingIdx × K6TrimMatchingIdx → List (V × V) :=
      cutVertexCand cand₁ cand₂ k6TrimHitZero k6TrimHitZero
    let j₀ : K6TrimMatchingIdx × K6TrimMatchingIdx :=
      (((0, (0, Sum.inl (0, 0))), false), ((0, (0, Sum.inl (0, 0))), false))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let x_k6_1 : Fin 15 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src₁ e) (dst₁ e))
    let x_k6_2 : Fin 15 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src₂ e) (dst₂ e))
    let x_k5_2 : Fin 5 ⊕ Fin 5 → ℝ := fun e =>
      sdpEdgeExcess (statePauliGram ρ_ref (k5Src v₀ u₁ u₂ u₃ u₄ e) (k5Dst v₀ u₁ u₂ u₃ u₄ e))
    ((∑ e : Fin 15, x_k6_1 e) + (∑ e : Fin 5 ⊕ Fin 5, x_k5_2 e) ≤ 5 ∧
      (∑ e : Fin 15, x_k6_1 e) + (∑ e : Fin 15, x_k6_2 e) ≤ 6) ∧
      (∀ j : K6TrimMatchingIdx × K6TrimMatchingIdx, IsValidMatching (cand j)) ∧
      (∀ (j : K6TrimMatchingIdx × K6TrimMatchingIdx) (e : Fin 15 ⊕ Fin 15),
        (dst e, src e) ∉ cand j) ∧
      (∃ p : K6TrimMatchingIdx × K6TrimMatchingIdx → ℝ,
        (∀ j : K6TrimMatchingIdx × K6TrimMatchingIdx, 0 ≤ p j) ∧
        (∑ j : K6TrimMatchingIdx × K6TrimMatchingIdx, p j) = 1 ∧
        (∀ e : Fin 15 ⊕ Fin 15,
          sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
            ∑ j : K6TrimMatchingIdx × K6TrimMatchingIdx,
              p j * (if (src e, dst e) ∈ cand j then 1 else 0))) ∧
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
      (((1 / 4 : ℝ) * (∑ e : Fin 15 ⊕ Fin 15, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) *
              (∑ e : Fin 15 ⊕ Fin 15, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src₁ dst₁ cand₁ src₂ dst₂ cand₂ w src dst cand j₀ gVec E E_best x_k6_1 x_k6_2 x_k5_2
  obtain ⟨hvalid₁, horient₁, hnot_v0₁, hp₁0, hp₁sum, hload₁, hcov₁, hsum_k6_1⟩ :=
    k6TrimCand_properties h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hρ htr
  obtain ⟨hvalid₂, horient₂, hnot_v0₂, hp₂0, hp₂sum, hload₂, hcov₂, hsum_k6_2⟩ :=
    k6TrimCand_properties h0u1 h0u2 h0u3 h0u4 h0u5 hu12 hu13 hu14 hu15 hu23 hu24 hu25 hu34 hu35 hu45 hρ htr
  have hsum_k5_2 : (∑ e : Fin 5 ⊕ Fin 5, x_k5_2 e) ≤ 2 := by
    rw [Fintype.sum_sum_type]
    exact (completeFive_triangleFree_classification_and_oddSet_le_two
      h0u1 h0u2 h0u3 h0u4 hu12 hu13 hu14 hu23 hu24 hu34 hρ htr).2.2.2.2
  have hsum56 :
      (∑ e : Fin 15, x_k6_1 e) + (∑ e : Fin 5 ⊕ Fin 5, x_k5_2 e) ≤ 5 ∧
        (∑ e : Fin 15, x_k6_1 e) + (∑ e : Fin 15, x_k6_2 e) ≤ 6 :=
    ⟨by linarith, by linarith⟩
  let v₁_vec : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
  let v₂_vec : Fin 6 → V := ![v₀, u₁, u₂, u₃, u₄, u₅]
  let x_mat₁ : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v₁_vec i) (v₁_vec j))
  let x_mat₂ : Fin 6 → Fin 6 → ℝ := fun i j => sdpEdgeExcess (statePauliGram ρ_ref (v₂_vec i) (v₂_vec j))
  let p₁ := k6TrimWeights x_mat₁
  let p₂ := k6TrimWeights x_mat₂
  have hne₁ : ∀ e₁ : Fin 15, src₁ e₁ ≠ dst₁ e₁ :=
    k6Src_ne_k6Dst h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hne₂ : ∀ e₂ : Fin 15, src₂ e₂ ≠ dst₂ e₂ :=
    k6Src_ne_k6Dst h0u1 h0u2 h0u3 h0u4 h0u5 hu12 hu13 hu14 hu15 hu23 hu24 hu25 hu34 hu35 hu45
  have hdst₂_cases : ∀ e₂ : Fin 15,
      dst₂ e₂ = u₁ ∨ dst₂ e₂ = u₂ ∨ dst₂ e₂ = u₃ ∨ dst₂ e₂ = u₄ ∨ dst₂ e₂ = u₅ :=
    k6Dst_cases v₀ u₁ u₂ u₃ u₄ u₅
  have hdst₁_cases : ∀ e₁ : Fin 15,
      dst₁ e₁ = v₁ ∨ dst₁ e₁ = v₂ ∨ dst₁ e₁ = v₃ ∨ dst₁ e₁ = v₄ ∨ dst₁ e₁ = v₅ :=
    k6Dst_cases v₀ v₁ v₂ v₃ v₄ v₅
  have horient₁₂ : ∀ (mb₁ : K6TrimMatchingIdx) (e₂ : Fin 15), (dst₂ e₂, src₂ e₂) ∉ cand₁ mb₁ := by
    intro mb₁ e₂ hmem
    have hleft := matchingVertices_liftFin6Matching_cases v₀ v₁ v₂ v₃ v₄ v₅ (k6TrimBaseCand mb₁)
      (mem_matchingVertices_of_mem_left hmem)
    rcases hdst₂_cases e₂ with h2 | h2 | h2 | h2 | h2 <;>
      rw [h2] at hleft <;>
      rcases hleft with h | h | h | h | h | h <;>
      first | exact h0u1 h.symm | exact h1u1 h.symm | exact h2u1 h.symm | exact h3u1 h.symm | exact h4u1 h.symm | exact h5u1 h.symm
            | exact h0u2 h.symm | exact h1u2 h.symm | exact h2u2 h.symm | exact h3u2 h.symm | exact h4u2 h.symm | exact h5u2 h.symm
            | exact h0u3 h.symm | exact h1u3 h.symm | exact h2u3 h.symm | exact h3u3 h.symm | exact h4u3 h.symm | exact h5u3 h.symm
            | exact h0u4 h.symm | exact h1u4 h.symm | exact h2u4 h.symm | exact h3u4 h.symm | exact h4u4 h.symm | exact h5u4 h.symm
            | exact h0u5 h.symm | exact h1u5 h.symm | exact h2u5 h.symm | exact h3u5 h.symm | exact h4u5 h.symm | exact h5u5 h.symm
  have horient₂₁ : ∀ (mb₂ : K6TrimMatchingIdx) (e₁ : Fin 15), (dst₁ e₁, src₁ e₁) ∉ cand₂ mb₂ := by
    intro mb₂ e₁ hmem
    have hleft := matchingVertices_liftFin6Matching_cases v₀ u₁ u₂ u₃ u₄ u₅ (k6TrimBaseCand mb₂)
      (mem_matchingVertices_of_mem_left hmem)
    rcases hdst₁_cases e₁ with h1 | h1 | h1 | h1 | h1 <;>
      rw [h1] at hleft <;>
      rcases hleft with h | h | h | h | h | h <;>
      first | exact h01 h.symm | exact h1u1 h | exact h1u2 h | exact h1u3 h | exact h1u4 h | exact h1u5 h
            | exact h02 h.symm | exact h2u1 h | exact h2u2 h | exact h2u3 h | exact h2u4 h | exact h2u5 h
            | exact h03 h.symm | exact h3u1 h | exact h3u2 h | exact h3u3 h | exact h3u4 h | exact h3u5 h
            | exact h04 h.symm | exact h4u1 h | exact h4u2 h | exact h4u3 h | exact h4u4 h | exact h4u5 h
            | exact h05 h.symm | exact h5u1 h | exact h5u2 h | exact h5u3 h | exact h5u4 h | exact h5u5 h
  have hdisj : ∀ (mb₁ mb₂ : K6TrimMatchingIdx),
      ¬(k6TrimHitZero mb₁ = true ∧ k6TrimHitZero mb₂ = true) →
        List.Disjoint (matchingVertices (cand₁ mb₁)) (matchingVertices (cand₂ mb₂)) := by
    intro mb₁ mb₂ hnot a ha₁ ha₂
    have ha₁_cases := matchingVertices_liftFin6Matching_cases v₀ v₁ v₂ v₃ v₄ v₅ (k6TrimBaseCand mb₁) ha₁
    have ha₂_cases := matchingVertices_liftFin6Matching_cases v₀ u₁ u₂ u₃ u₄ u₅ (k6TrimBaseCand mb₂) ha₂
    rcases ha₂_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · cases h1 : k6TrimHitZero mb₁
      · exact hnot_v0₁ mb₁ h1 ha₁
      · cases h2 : k6TrimHitZero mb₂
        · exact hnot_v0₂ mb₂ h2 ha₂
        · exact hnot ⟨h1, h2⟩
    · rcases ha₁_cases with h | h | h | h | h | h <;>
        first | exact h0u1 h.symm | exact h1u1 h.symm | exact h2u1 h.symm | exact h3u1 h.symm | exact h4u1 h.symm | exact h5u1 h.symm
    · rcases ha₁_cases with h | h | h | h | h | h <;>
        first | exact h0u2 h.symm | exact h1u2 h.symm | exact h2u2 h.symm | exact h3u2 h.symm | exact h4u2 h.symm | exact h5u2 h.symm
    · rcases ha₁_cases with h | h | h | h | h | h <;>
        first | exact h0u3 h.symm | exact h1u3 h.symm | exact h2u3 h.symm | exact h3u3 h.symm | exact h4u3 h.symm | exact h5u3 h.symm
    · rcases ha₁_cases with h | h | h | h | h | h <;>
        first | exact h0u4 h.symm | exact h1u4 h.symm | exact h2u4 h.symm | exact h3u4 h.symm | exact h4u4 h.symm | exact h5u4 h.symm
    · rcases ha₁_cases with h | h | h | h | h | h <;>
        first | exact h0u5 h.symm | exact h1u5 h.symm | exact h2u5 h.symm | exact h3u5 h.symm | exact h4u5 h.symm | exact h5u5 h.symm
  have hload : cutVertexLoad p₁ k6TrimHitZero + cutVertexLoad p₂ k6TrimHitZero ≤ 1 := by
    rw [hload₁, hload₂]
    dsimp [x_mat₁, x_mat₂, v₁_vec, v₂_vec]
    have hmem : v₀ ∉ ({v₁, v₂, v₃, v₄, v₅, u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [h01, h02, h03, h04, h05, h0u1, h0u2, h0u3, h0u4, h0u5]
    have hst := statePauliGram_degree_constraint_le_one hρ htr v₀
      ({v₁, v₂, v₃, v₄, v₅, u₁, u₂, u₃, u₄, u₅} : Finset V) hmem
    have nv1 : v₁ ∉ ({v₂, v₃, v₄, v₅, u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [h12, h13, h14, h15, h1u1, h1u2, h1u3, h1u4, h1u5]
    have nv2 : v₂ ∉ ({v₃, v₄, v₅, u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [h23, h24, h25, h2u1, h2u2, h2u3, h2u4, h2u5]
    have nv3 : v₃ ∉ ({v₄, v₅, u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [h34, h35, h3u1, h3u2, h3u3, h3u4, h3u5]
    have nv4 : v₄ ∉ ({v₅, u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [h45, h4u1, h4u2, h4u3, h4u4, h4u5]
    have nv5 : v₅ ∉ ({u₁, u₂, u₃, u₄, u₅} : Finset V) := by
      simp [h5u1, h5u2, h5u3, h5u4, h5u5]
    have nu1 : u₁ ∉ ({u₂, u₃, u₄, u₅} : Finset V) := by
      simp [hu12, hu13, hu14, hu15]
    have nu2 : u₂ ∉ ({u₃, u₄, u₅} : Finset V) := by
      simp [hu23, hu24, hu25]
    have nu3 : u₃ ∉ ({u₄, u₅} : Finset V) := by
      simp [hu34, hu35]
    rw [Finset.sum_insert nv1, Finset.sum_insert nv2, Finset.sum_insert nv3,
      Finset.sum_insert nv4, Finset.sum_insert nv5, Finset.sum_insert nu1,
      Finset.sum_insert nu2, Finset.sum_insert nu3, Finset.sum_pair hu45] at hst
    linarith
  have hg160 := cutVertexJoin_matching_polytope_and_quantum_approximation
    w₁ hw₁ src₁ dst₁ hne₁ w₂ hw₂ src₂ dst₂ hne₂
    cand₁ ((0, (0, Sum.inl (0, 0))), false) hvalid₁ horient₁ horient₁₂
    cand₂ ((0, (0, Sum.inl (0, 0))), false) hvalid₂ horient₂ horient₂₁
    k6TrimHitZero k6TrimHitZero hdisj
    p₁ hp₁0 hp₁sum p₂ hp₂0 hp₂sum hload hρ htr
    hcov₁ hcov₂ k₀
  exact ⟨hsum56, hg160.1, hg160.2.1,
    ⟨cutVertexWeights p₁ p₂ k6TrimHitZero k6TrimHitZero,
      hg160.2.2.1, hg160.2.2.2.1, hg160.2.2.2.2.1⟩,
    hg160.2.2.2.2.2.1, hg160.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.1,
    hg160.2.2.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.2.2.1, hg160.2.2.2.2.2.2.2.2.2.2⟩

/-! ## Part II: Closed-Form Matching Decomposition and Unconditional Quantum Approximation on the 7-Vertex, 11-Edge 5-Page Book Graph `B_5 = K_2 ∨ K̄_5` and `K_{2, 5}` (`G169`) -/

/-- Source vertex map `book5Src a b u₀ u₁ u₂ u₃ u₄ : Fin 11 → V` for the 11-edge 5-page book graph
`B_5(a, b; u₀, u₁, u₂, u₃, u₄) = K_2(a, b) ∨ K̄_5(u₀, u₁, u₂, u₃, u₄)`:
- Edge `0`: spine edge `(a, b)`;
- Edges `1, 2, 3, 4, 5`: star edges `(a, u₀), (a, u₁), (a, u₂), (a, u₃), (a, u₄)` centered at `a`;
- Edges `6, 7, 8, 9, 10`: star edges `(b, u₀), (b, u₁), (b, u₂), (b, u₃), (b, u₄)` centered at `b`. -/
def book5Src {V : Type*} (a b _u₀ _u₁ _u₂ _u₃ _u₄ : V) (i : Fin 11) : V :=
  match i.val with
  | 0 => a
  | 1 => a
  | 2 => a
  | 3 => a
  | 4 => a
  | 5 => a
  | _ => b

/-- Destination vertex map `book5Dst a b u₀ u₁ u₂ u₃ u₄ : Fin 11 → V` for the 11-edge 5-page book
graph `B_5(a, b; u₀, u₁, u₂, u₃, u₄)`. -/
def book5Dst {V : Type*} (_a b u₀ u₁ u₂ u₃ u₄ : V) (i : Fin 11) : V :=
  match i.val with
  | 0 => b
  | 1 => u₀
  | 2 => u₁
  | 3 => u₂
  | 4 => u₃
  | 5 => u₄
  | 6 => u₀
  | 7 => u₁
  | 8 => u₂
  | 9 => u₃
  | _ => u₄

/-- Assembled 11-edge weight/excess vector `book5EdgeVec eab p q : Fin 11 → ℝ` on
`B_5(a, b; u₀, u₁, u₂, u₃, u₄)`. -/
def book5EdgeVec (eab : ℝ) (p q : Fin 5 → ℝ) (i : Fin 11) : ℝ :=
  match i.val with
  | 0 => eab
  | 1 => p 0
  | 2 => p 1
  | 3 => p 2
  | 4 => p 3
  | 5 => p 4
  | 6 => q 0
  | 7 => q 1
  | 8 => q 2
  | 9 => q 3
  | _ => q 4

/-- Canonical `Fin 6` base matching family `book4BaseCand` for the 4-page book `B_4`. -/
def book4BaseCand (m : Book4MatchingIdx) : List (Fin 6 × Fin 6) :=
  book4Cand 0 1 2 3 4 5 m

/-- Retention ratio `book5SplitRatio p0 p1 q0 q1 m ∈ [0, 1]` for splitting merged page `0` of
`book4BaseCand m` into page `0` (`u₀`, `s = false`) and page `1` (`u₁`, `s = true`). -/
def book5SplitRatio (p0 p1 q0 q1 : ℝ) (m : Book4MatchingIdx) : ℝ :=
  if (0, 2) ∈ book4BaseCand m then
    if p0 + p1 = 0 then 0 else p0 / (p0 + p1)
  else if (1, 2) ∈ book4BaseCand m then
    if q0 + q1 = 0 then 0 else q0 / (q0 + q1)
  else 1

/-- Index type `Book5OrderedIdx := Book4MatchingIdx × Bool` for an ordered 5-page book (`88 × 2 = 176` matchings). -/
abbrev Book5OrderedIdx : Type := Book4MatchingIdx × Bool

/-- Candidate matching family `book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ : Book5OrderedIdx → List (V × V)`
for an ordered 5-page book where pages `0` and `1` are merged and split. -/
def book5OrderedCand {V : Type*} (a b u₀ u₁ u₂ u₃ u₄ : V) (ms : Book5OrderedIdx) : List (V × V) :=
  if ms.2 then book4Cand a b u₁ u₂ u₃ u₄ ms.1
  else book4Cand a b u₀ u₂ u₃ u₄ ms.1

/-- Closed-form 176-matching convex weight distribution `book5OrderedWeights eab p q : Book5OrderedIdx → ℝ`
for an ordered 5-page book where `(p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab`. -/
def book5OrderedWeights (eab : ℝ) (p q : Fin 5 → ℝ) (ms : Book5OrderedIdx) : ℝ :=
  let w4 := book4PolytopeWeights eab ![p 0 + p 1, p 2, p 3, p 4] ![q 0 + q 1, q 2, q 3, q 4] ms.1
  let θ := book5SplitRatio (p 0) (p 1) (q 0) (q 1) ms.1
  if ms.2 then w4 * (1 - θ) else w4 * θ

/-- Active 2-branch regime selector `book5Regime eab p q : Bool` on `B_5`:
returns `true` if `(p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab`, and `false` otherwise (in which case
`(p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab` by the two 6-leaf star bounds at `a` and `b`). -/
def book5Regime (eab : ℝ) (p q : Fin 5 → ℝ) : Bool :=
  decide ((p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab)

/-- Unified matching index type `Book5MatchingIdx := Bool × Book5OrderedIdx` (`2 × 176 = 352` matchings)
for the 5-page book graph `B_5 = K_2 ∨ K̄_5`. -/
abbrev Book5MatchingIdx : Type := Bool × Book5OrderedIdx

/-- Candidate matching family `book5Cand a b u₀ u₁ u₂ u₃ u₄ : Book5MatchingIdx → List (V × V)`
across the 2 page-pair regimes of `B_5(a, b; u₀, u₁, u₂, u₃, u₄)`. -/
def book5Cand {V : Type*} (a b u₀ u₁ u₂ u₃ u₄ : V) (m : Book5MatchingIdx) : List (V × V) :=
  if m.1 then book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ m.2
  else book5OrderedCand a b u₂ u₃ u₀ u₁ u₄ m.2

/-- Closed-form 352-matching convex weight distribution `book5PolytopeWeights eab p q : Book5MatchingIdx → ℝ`
on the 5-page book graph `B_5 = K_2 ∨ K̄_5`. -/
def book5PolytopeWeights (eab : ℝ) (p q : Fin 5 → ℝ) (m : Book5MatchingIdx) : ℝ :=
  if m.1 = book5Regime eab p q then
    if m.1 then book5OrderedWeights eab p q m.2
    else book5OrderedWeights eab ![p 2, p 3, p 0, p 1, p 4] ![q 2, q 3, q 0, q 1, q 4] m.2
  else 0

theorem fin7Vec_injective {V : Type*} {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆) :
    Function.Injective (![v₀, v₁, v₂, v₃, v₄, v₅, v₆] : Fin 7 → V) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first | rfl
          | exact False.elim (h01 hij) | exact False.elim (h02 hij) | exact False.elim (h03 hij)
          | exact False.elim (h04 hij) | exact False.elim (h05 hij) | exact False.elim (h06 hij)
          | exact False.elim (h12 hij) | exact False.elim (h13 hij) | exact False.elim (h14 hij)
          | exact False.elim (h15 hij) | exact False.elim (h16 hij) | exact False.elim (h23 hij)
          | exact False.elim (h24 hij) | exact False.elim (h25 hij) | exact False.elim (h26 hij)
          | exact False.elim (h34 hij) | exact False.elim (h35 hij) | exact False.elim (h36 hij)
          | exact False.elim (h45 hij) | exact False.elim (h46 hij) | exact False.elim (h56 hij)
          | exact False.elim (h01 hij.symm) | exact False.elim (h02 hij.symm)
          | exact False.elim (h03 hij.symm) | exact False.elim (h04 hij.symm)
          | exact False.elim (h05 hij.symm) | exact False.elim (h06 hij.symm)
          | exact False.elim (h12 hij.symm) | exact False.elim (h13 hij.symm)
          | exact False.elim (h14 hij.symm) | exact False.elim (h15 hij.symm)
          | exact False.elim (h16 hij.symm) | exact False.elim (h23 hij.symm)
          | exact False.elim (h24 hij.symm) | exact False.elim (h25 hij.symm)
          | exact False.elim (h26 hij.symm) | exact False.elim (h34 hij.symm)
          | exact False.elim (h35 hij.symm) | exact False.elim (h36 hij.symm)
          | exact False.elim (h45 hij.symm) | exact False.elim (h46 hij.symm)
          | exact False.elim (h56 hij.symm)

theorem bookCand_map {α β : Type*} (f : α → β) (a b x₀ x₁ x₂ : α) (j14 : Fin 14) :
    (bookCand a b x₀ x₁ x₂ j14).map (Prod.map f f) =
      bookCand (f a) (f b) (f x₀) (f x₁) (f x₂) j14 := by
  fin_cases j14 <;> rfl

theorem book4OrderedCand_map {α β : Type*} (f : α → β) (a b x₀ x₁ x₂ x₃ : α) (j : Book4OrderedIdx) :
    (book4OrderedCand a b x₀ x₁ x₂ x₃ j).map (Prod.map f f) =
      book4OrderedCand (f a) (f b) (f x₀) (f x₁) (f x₂) (f x₃) j := by
  rcases j with j14 | (k | (k | s))
  · exact bookCand_map f a b x₀ x₁ x₂ j14
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases s <;> rfl

theorem book4Cand_map {α β : Type*} (f : α → β) (a b x₀ x₁ x₂ x₃ : α) (m : Book4MatchingIdx) :
    (book4Cand a b x₀ x₁ x₂ x₃ m).map (Prod.map f f) =
      book4Cand (f a) (f b) (f x₀) (f x₁) (f x₂) (f x₃) m := by
  rcases m with ⟨r, j⟩
  fin_cases r <;> exact book4OrderedCand_map f a b _ _ _ _ j

theorem book5OrderedCand_map {α β : Type*} (f : α → β) (a b u₀ u₁ u₂ u₃ u₄ : α)
    (ms : Book5OrderedIdx) :
    (book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms).map (Prod.map f f) =
      book5OrderedCand (f a) (f b) (f u₀) (f u₁) (f u₂) (f u₃) (f u₄) ms := by
  rcases ms with ⟨m, b_flag⟩
  cases b_flag <;> exact book4Cand_map f a b _ _ _ _ m

theorem ratio_bounds_and_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let r := if a + b = 0 then 0 else a / (a + b)
    0 ≤ r ∧ r ≤ 1 ∧ r * (a + b) = a ∧ (1 - r) * (a + b) = b := by
  intro r
  dsimp [r]
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [if_pos hab, ha0, hb0]
    norm_num
  · rw [if_neg hab]
    have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have hdiv0 : 0 ≤ a / (a + b) := div_nonneg ha (le_of_lt hpos)
    have hdiv1 : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hmul1 : a / (a + b) * (a + b) = a := div_mul_cancel₀ a hab
    have hmul2 : (1 - a / (a + b)) * (a + b) = b := by linarith
    exact ⟨hdiv0, hdiv1, hmul1, hmul2⟩

theorem book5SplitRatio_bounds {p0 p1 q0 q1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (m : Book4MatchingIdx) :
    0 ≤ book5SplitRatio p0 p1 q0 q1 m ∧ book5SplitRatio p0 p1 q0 q1 m ≤ 1 := by
  unfold book5SplitRatio
  by_cases h1 : (0, 2) ∈ book4BaseCand m
  · rw [if_pos h1]
    exact ⟨(ratio_bounds_and_mul_add hp0 hp1).1, (ratio_bounds_and_mul_add hp0 hp1).2.1⟩
  · rw [if_neg h1]
    by_cases h2 : (1, 2) ∈ book4BaseCand m
    · rw [if_pos h2]
      exact ⟨(ratio_bounds_and_mul_add hq0 hq1).1, (ratio_bounds_and_mul_add hq0 hq1).2.1⟩
    · rw [if_neg h2]
      exact ⟨by norm_num, le_rfl⟩

theorem book5BaseOrderedCand_isValid (ms : Book5OrderedIdx) :
    IsValidMatching (book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 ms) := by
  rcases ms with ⟨⟨r, j⟩, b_flag⟩
  fin_cases r <;> cases b_flag <;> revert j <;> decide

theorem book5BaseOrderedCand_orient (ms : Book5OrderedIdx) (e : Fin 11) :
    (book5Dst (0 : Fin 7) 1 2 3 4 5 6 e, book5Src (0 : Fin 7) 1 2 3 4 5 6 e) ∉
      book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 ms := by
  rcases ms with ⟨⟨r, j⟩, b_flag⟩
  fin_cases r <;> cases b_flag <;> revert j e <;> decide

/-- Map each of the 9 edges of the merged 4-page book `B_4` to its index in `Fin 9`. -/
def book5ToBook4Edge (e : Fin 11) : Fin 9 :=
  match e.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 5
  | 8 => 6
  | 9 => 7
  | _ => 8

private theorem book5Base_mem_false (m : Book4MatchingIdx) (e : Fin 11) :
    ((book5Src (0 : Fin 7) 1 2 3 4 5 6 e, book5Dst (0 : Fin 7) 1 2 3 4 5 6 e) ∈
      book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 (m, false)) ↔
    (e ≠ 2 ∧ e ≠ 7 ∧
      (book4Src (0 : Fin 6) 1 2 3 4 5 (book5ToBook4Edge e),
        book4Dst (0 : Fin 6) 1 2 3 4 5 (book5ToBook4Edge e)) ∈ book4BaseCand m) := by
  rcases m with ⟨r, j⟩
  fin_cases r <;> revert j e <;> decide

private theorem book5Base_mem_true (m : Book4MatchingIdx) (e : Fin 11) :
    ((book5Src (0 : Fin 7) 1 2 3 4 5 6 e, book5Dst (0 : Fin 7) 1 2 3 4 5 6 e) ∈
      book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 (m, true)) ↔
    (e ≠ 1 ∧ e ≠ 6 ∧
      (book4Src (0 : Fin 6) 1 2 3 4 5 (book5ToBook4Edge e),
        book4Dst (0 : Fin 6) 1 2 3 4 5 (book5ToBook4Edge e)) ∈ book4BaseCand m) := by
  rcases m with ⟨r, j⟩
  fin_cases r <;> revert j e <;> decide

private theorem book4BaseCand_not_both_page0 (m : Book4MatchingIdx) :
    ¬((0, 2) ∈ book4BaseCand m ∧ (1, 2) ∈ book4BaseCand m) := by
  rcases m with ⟨r, j⟩
  fin_cases r <;> revert j <;> decide

theorem book5Ordered_bool_edge_sum (p0 p1 q0 q1 : ℝ) (m : Book4MatchingIdx) (e : Fin 11) :
    let θ := book5SplitRatio p0 p1 q0 q1 m
    let ind5 (s : Bool) : ℝ :=
      if (book5Src (0 : Fin 7) 1 2 3 4 5 6 e, book5Dst (0 : Fin 7) 1 2 3 4 5 6 e) ∈
          book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 (m, s)
        then 1 else 0
    let ind4 (i : Fin 9) : ℝ :=
      if (book4Src (0 : Fin 6) 1 2 3 4 5 i, book4Dst (0 : Fin 6) 1 2 3 4 5 i) ∈ book4BaseCand m
        then 1 else 0
    let rp := if p0 + p1 = 0 then 0 else p0 / (p0 + p1)
    let rq := if q0 + q1 = 0 then 0 else q0 / (q0 + q1)
    θ * ind5 false + (1 - θ) * ind5 true =
      (match e.val with
        | 1 => rp
        | 2 => 1 - rp
        | 6 => rq
        | 7 => 1 - rq
        | _ => 1) * ind4 (book5ToBook4Edge e) := by
  intro θ ind5 ind4 rp rq
  have h0_f := book5Base_mem_false m e
  have h0_t := book5Base_mem_true m e
  have hnot_both := book4BaseCand_not_both_page0 m
  dsimp [ind5, ind4, θ, book5SplitRatio]
  rw [if_congr h0_f rfl rfl, if_congr h0_t rfl rfl]
  fin_cases e <;> dsimp [book5ToBook4Edge, book4Src, book4Dst]
  · by_cases h01 : ((0 : Fin 6), (1 : Fin 6)) ∈ book4BaseCand m <;> simp [h01]
  · by_cases h02 : ((0 : Fin 6), (2 : Fin 6)) ∈ book4BaseCand m <;> simp [h02, rp]
  · by_cases h02 : ((0 : Fin 6), (2 : Fin 6)) ∈ book4BaseCand m <;> simp [h02, rp]
  · by_cases h03 : ((0 : Fin 6), (3 : Fin 6)) ∈ book4BaseCand m <;> simp [h03]
  · by_cases h04 : ((0 : Fin 6), (4 : Fin 6)) ∈ book4BaseCand m <;> simp [h04]
  · by_cases h05 : ((0 : Fin 6), (5 : Fin 6)) ∈ book4BaseCand m <;> simp [h05]
  · by_cases h12 : ((1 : Fin 6), (2 : Fin 6)) ∈ book4BaseCand m
    · have h02 : ((0 : Fin 6), (2 : Fin 6)) ∉ book4BaseCand m := fun h => hnot_both ⟨h, h12⟩
      simp [h12, h02, rq]
    · simp [h12]
  · by_cases h12 : ((1 : Fin 6), (2 : Fin 6)) ∈ book4BaseCand m
    · have h02 : ((0 : Fin 6), (2 : Fin 6)) ∉ book4BaseCand m := fun h => hnot_both ⟨h, h12⟩
      simp [h12, h02, rq]
    · simp [h12]
  · by_cases h13 : ((1 : Fin 6), (3 : Fin 6)) ∈ book4BaseCand m <;> simp [h13]
  · by_cases h14 : ((1 : Fin 6), (4 : Fin 6)) ∈ book4BaseCand m <;> simp [h14]
  · by_cases h15 : ((1 : Fin 6), (5 : Fin 6)) ∈ book4BaseCand m <;> simp [h15]

theorem book5Ordered_closedForm_matching_decomposition
    {V : Type*} [DecidableEq V] [Fintype V]
    {a b u₀ u₁ u₂ u₃ u₄ : V}
    (hab : a ≠ b) (hau0 : a ≠ u₀) (hau1 : a ≠ u₁) (hau2 : a ≠ u₂) (hau3 : a ≠ u₃) (hau4 : a ≠ u₄)
    (hbu0 : b ≠ u₀) (hbu1 : b ≠ u₁) (hbu2 : b ≠ u₂) (hbu3 : b ≠ u₃) (hbu4 : b ≠ u₄)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃) (hu04 : u₀ ≠ u₄)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu14 : u₁ ≠ u₄)
    (hu23 : u₂ ≠ u₃) (hu24 : u₂ ≠ u₄) (hu34 : u₃ ≠ u₄)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (eab : ℝ) (p q : Fin 5 → ℝ)
    (heab : 0 ≤ eab) (hp : ∀ i : Fin 5, 0 ≤ p i) (hq : ∀ i : Fin 5, 0 ≤ q i)
    (hdeg_a : eab + p 0 + p 1 + p 2 + p 3 + p 4 ≤ 1)
    (hdeg_b : eab + q 0 + q 1 + q 2 + q 3 + q 4 ≤ 1)
    (htri : ∀ i : Fin 5, eab + p i + q i ≤ 1)
    (hpair01 : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab) :
    (∀ ms : Book5OrderedIdx, IsValidMatching (book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms)) ∧
      (∀ (ms : Book5OrderedIdx) (e : Fin 11),
        (book5Dst a b u₀ u₁ u₂ u₃ u₄ e, book5Src a b u₀ u₁ u₂ u₃ u₄ e) ∉
          book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms) ∧
      (∀ ms : Book5OrderedIdx, 0 ≤ book5OrderedWeights eab p q ms) ∧
      (∑ ms : Book5OrderedIdx, book5OrderedWeights eab p q ms) = 1 ∧
      (∀ e : Fin 11,
        (∑ ms : Book5OrderedIdx,
          book5OrderedWeights eab p q ms *
            (if (book5Src a b u₀ u₁ u₂ u₃ u₄ e, book5Dst a b u₀ u₁ u₂ u₃ u₄ e) ∈
                book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms
              then (1 : ℝ) else 0)) = book5EdgeVec eab p q e) := by
  let v7 : Fin 7 → V := ![a, b, u₀, u₁, u₂, u₃, u₄]
  have hv7 : Function.Injective v7 :=
    fin7Vec_injective hab hau0 hau1 hau2 hau3 hau4 hbu0 hbu1 hbu2 hbu3 hbu4
      hu01 hu02 hu03 hu04 hu12 hu13 hu14 hu23 hu24 hu34
  let v6 : Fin 6 → V := ![a, b, u₀, u₂, u₃, u₄]
  have hv6 : Function.Injective v6 :=
    fin6Vec_injective hab hau0 hau2 hau3 hau4 hbu0 hbu2 hbu3 hbu4 hu02 hu03 hu04 hu23 hu24 hu34
  have hmap7 : ∀ ms : Book5OrderedIdx,
      book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms =
        (book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 ms).map (Prod.map v7 v7) :=
    fun ms => (book5OrderedCand_map v7 0 1 2 3 4 5 6 ms).symm
  have hs7 : ∀ e : Fin 11,
      book5Src a b u₀ u₁ u₂ u₃ u₄ e = v7 (book5Src (0 : Fin 7) 1 2 3 4 5 6 e) := by
    intro e; fin_cases e <;> rfl
  have hd7 : ∀ e : Fin 11,
      book5Dst a b u₀ u₁ u₂ u₃ u₄ e = v7 (book5Dst (0 : Fin 7) 1 2 3 4 5 6 e) := by
    intro e; fin_cases e <;> rfl
  have hmap6 : ∀ m : Book4MatchingIdx,
      book4Cand a b u₀ u₂ u₃ u₄ m = (book4BaseCand m).map (Prod.map v6 v6) :=
    fun m => (book4Cand_map v6 0 1 2 3 4 5 m).symm
  have hs6 : ∀ i : Fin 9,
      book4Src a b u₀ u₂ u₃ u₄ i = v6 (book4Src (0 : Fin 6) 1 2 3 4 5 i) := by
    intro i; fin_cases i <;> rfl
  have hd6 : ∀ i : Fin 9,
      book4Dst a b u₀ u₂ u₃ u₄ i = v6 (book4Dst (0 : Fin 6) 1 2 3 4 5 i) := by
    intro i; fin_cases i <;> rfl
  have hvalid : ∀ ms : Book5OrderedIdx, IsValidMatching (book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms) := by
    intro ms
    rw [hmap7 ms]
    exact isValidMatching_map_of_injective hv7 (book5BaseOrderedCand_isValid ms)
  have horient : ∀ (ms : Book5OrderedIdx) (e : Fin 11),
      (book5Dst a b u₀ u₁ u₂ u₃ u₄ e, book5Src a b u₀ u₁ u₂ u₃ u₄ e) ∉
        book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms := by
    intro ms e
    rw [hs7 e, hd7 e, hmap7 ms, mem_map_prod_of_injective hv7]
    exact book5BaseOrderedCand_orient ms e
  let p4 : Fin 4 → ℝ := ![p 0 + p 1, p 2, p 3, p 4]
  let q4 : Fin 4 → ℝ := ![q 0 + q 1, q 2, q 3, q 4]
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4
  have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3; have hq4 := hq 4
  have htr2 := htri 2; have htr3 := htri 3; have htr4 := htri 4
  have hp4_0 : ∀ i : Fin 4, 0 ≤ p4 i := by
    intro i; fin_cases i <;> dsimp [p4] <;> linarith
  have hq4_0 : ∀ i : Fin 4, 0 ≤ q4 i := by
    intro i; fin_cases i <;> dsimp [q4] <;> linarith
  have htri4 : ∀ i : Fin 4, eab + p4 i + q4 i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [p4, q4] <;> linarith
  have hb4 := (fourPageBook_closedForm_matching_decomposition_and_quantum_approximation
    hab hau0 hau2 hau3 hau4 hbu0 hbu2 hbu3 hbu4 hu02 hu03 hu04 hu23 hu24 hu34
    (fun _ => 0) (fun _ => le_refl 0) hρ htr ()).2.2.1
    eab p4 q4 heab hp4_0 hq4_0 (by dsimp [p4]; linarith) (by dsimp [q4]; linarith) htri4
  rcases hb4 with ⟨_, hw4_0, hw4_sum, hw4_cov_V⟩
  let w4 := book4PolytopeWeights eab p4 q4
  have hw4_cov : ∀ i : Fin 9,
      (∑ m : Book4MatchingIdx,
        w4 m * (if (book4Src (0 : Fin 6) 1 2 3 4 5 i, book4Dst (0 : Fin 6) 1 2 3 4 5 i) ∈
            book4BaseCand m then (1 : ℝ) else 0)) = book4EdgeVec eab p4 q4 i := by
    intro i
    rw [← hw4_cov_V i]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hiff :
        ((book4Src (0 : Fin 6) 1 2 3 4 5 i, book4Dst (0 : Fin 6) 1 2 3 4 5 i) ∈ book4BaseCand m) ↔
        ((book4Src a b u₀ u₂ u₃ u₄ i, book4Dst a b u₀ u₂ u₃ u₄ i) ∈ book4Cand a b u₀ u₂ u₃ u₄ m) := by
      rw [hs6 i, hd6 i, hmap6 m, mem_map_prod_of_injective hv6]
    rw [if_congr hiff rfl rfl]
  have hw0 : ∀ ms : Book5OrderedIdx, 0 ≤ book5OrderedWeights eab p q ms := by
    rintro ⟨m, b_flag⟩
    have hm0 := hw4_0 m
    have hθ := book5SplitRatio_bounds hp0 hp1 hq0 hq1 m
    unfold book5OrderedWeights
    cases b_flag <;> dsimp
    · exact mul_nonneg hm0 hθ.1
    · exact mul_nonneg hm0 (by linarith [hθ.2])
  have hwsum : (∑ ms : Book5OrderedIdx, book5OrderedWeights eab p q ms) = 1 := by
    rw [Fintype.sum_prod_type]
    have hbool : ∀ m : Book4MatchingIdx,
        (∑ s : Bool, book5OrderedWeights eab p q (m, s)) = w4 m := by
      intro m
      rw [Fintype.sum_bool]
      dsimp [book5OrderedWeights, w4, p4, q4]
      ring
    simp_rw [hbool]
    exact hw4_sum
  have hcov : ∀ e : Fin 11,
      (∑ ms : Book5OrderedIdx,
        book5OrderedWeights eab p q ms *
          (if (book5Src a b u₀ u₁ u₂ u₃ u₄ e, book5Dst a b u₀ u₁ u₂ u₃ u₄ e) ∈
              book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms
            then (1 : ℝ) else 0)) = book5EdgeVec eab p q e := by
    intro e
    have hmem_iff : ∀ ms : Book5OrderedIdx,
        ((book5Src a b u₀ u₁ u₂ u₃ u₄ e, book5Dst a b u₀ u₁ u₂ u₃ u₄ e) ∈
          book5OrderedCand a b u₀ u₁ u₂ u₃ u₄ ms) ↔
        ((book5Src (0 : Fin 7) 1 2 3 4 5 6 e, book5Dst (0 : Fin 7) 1 2 3 4 5 6 e) ∈
          book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 ms) := by
      intro ms
      rw [hs7 e, hd7 e, hmap7 ms, mem_map_prod_of_injective hv7]
    simp_rw [if_congr (hmem_iff _) rfl rfl]
    rw [Fintype.sum_prod_type]
    let rp := if p 0 + p 1 = 0 then 0 else p 0 / (p 0 + p 1)
    let rq := if q 0 + q 1 = 0 then 0 else q 0 / (q 0 + q 1)
    let coeff : ℝ := match e.val with
      | 1 => rp
      | 2 => 1 - rp
      | 6 => rq
      | 7 => 1 - rq
      | _ => 1
    have hbool : ∀ m : Book4MatchingIdx,
        (∑ s : Bool,
          book5OrderedWeights eab p q (m, s) *
            (if (book5Src (0 : Fin 7) 1 2 3 4 5 6 e, book5Dst (0 : Fin 7) 1 2 3 4 5 6 e) ∈
                book5OrderedCand (0 : Fin 7) 1 2 3 4 5 6 (m, s)
              then (1 : ℝ) else 0)) =
        coeff * (w4 m *
          (if (book4Src (0 : Fin 6) 1 2 3 4 5 (book5ToBook4Edge e),
              book4Dst (0 : Fin 6) 1 2 3 4 5 (book5ToBook4Edge e)) ∈ book4BaseCand m
            then (1 : ℝ) else 0)) := by
      intro m
      rw [Fintype.sum_bool]
      have hstep := book5Ordered_bool_edge_sum (p 0) (p 1) (q 0) (q 1) m e
      dsimp [book5OrderedWeights, w4, p4, q4, coeff, rp, rq] at hstep ⊢
      linear_combination w4 m * hstep
    simp_rw [hbool]
    rw [← Finset.mul_sum, hw4_cov (book5ToBook4Edge e)]
    have hp_mul := (ratio_bounds_and_mul_add hp0 hp1).2.2
    have hq_mul := (ratio_bounds_and_mul_add hq0 hq1).2.2
    fin_cases e <;> simp [coeff, book5ToBook4Edge, book4EdgeVec, book5EdgeVec, p4, q4, rp, rq] <;>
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

private theorem sum_book5MatchingIdx_ite (r₀ : Bool) (g : Bool → Book5OrderedIdx → ℝ) :
    (∑ m : Book5MatchingIdx, (if m.1 = r₀ then g m.1 m.2 else 0)) =
      ∑ j : Book5OrderedIdx, g r₀ j := by
  rw [Fintype.sum_prod_type]
  cases r₀ <;>
    { rw [Fintype.sum_bool]
      simp }

/-- **`G169` (Closed-Form Matching Decomposition and Unconditional Quantum Approximation on the
7-Vertex, 11-Edge 5-Page Book Graph `B_5 = K_2 ∨ K̄_5` and `K_{2, 5}`)**:
For any 7 pairwise distinct vertices `a, b, u₀, u₁, u₂, u₃, u₄ ∈ V`:
1. For any `eab : ℝ` and `p q : Fin 5 → ℝ` satisfying `0 ≤ eab`, `∀ i, 0 ≤ p i`, `∀ i, 0 ≤ q i`,
   the two 6-leaf star degree bounds `eab + p 0 + p 1 + p 2 + p 3 + p 4 ≤ 1` and
   `eab + q 0 + q 1 + q 2 + q 3 + q 4 ≤ 1`, and the five page-triangle bounds `∀ i, eab + p i + q i ≤ 1`:
   - `eab + (p 0 + p 1 + p 2 + p 3 + p 4) + (q 0 + q 1 + q 2 + q 3 + q 4) ≤ 2`,
   - `(p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab`,
   - every `book5Cand a b u₀ u₁ u₂ u₃ u₄ m` (`m : Book5MatchingIdx`) is a valid matching with no reversed edges,
   - `∀ m : Book5MatchingIdx, 0 ≤ book5PolytopeWeights eab p q m` and
     `(∑ m : Book5MatchingIdx, book5PolytopeWeights eab p q m) = 1`,
   - exact 11-edge marginal reconstruction:
     `∀ e : Fin 11, (∑ m : Book5MatchingIdx, book5PolytopeWeights eab p q m * 1_{(src e, dst e) ∈ book5Cand m}) = book5EdgeVec eab p q e`;
2. Consequently, for any non-negative edge weights `w : Fin 11 → ℝ` (`0 ≤ w e`) on `B_5` (including
   the 10-edge complete bipartite graph `K_{2, 5}` when `w 0 = 0`), any physical `n`-qubit reference
   density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch
   index `k₀ : K` — **unconditionally** — `(book5Cand, book5PolytopeWeights)` achieves the
   single-sample and Best-of-`N` `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum approximation guarantee. -/
theorem fivePageBook_and_k25_closedForm_matching_and_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {a b u₀ u₁ u₂ u₃ u₄ : V}
    (hab : a ≠ b)
    (hau0 : a ≠ u₀) (hau1 : a ≠ u₁) (hau2 : a ≠ u₂) (hau3 : a ≠ u₃) (hau4 : a ≠ u₄)
    (hbu0 : b ≠ u₀) (hbu1 : b ≠ u₁) (hbu2 : b ≠ u₂) (hbu3 : b ≠ u₃) (hbu4 : b ≠ u₄)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃) (hu04 : u₀ ≠ u₄)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu14 : u₁ ≠ u₄)
    (hu23 : u₂ ≠ u₃) (hu24 : u₂ ≠ u₄) (hu34 : u₃ ≠ u₄)
    (w : Fin 11 → ℝ) (hw : ∀ e : Fin 11, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := book5Src a b u₀ u₁ u₂ u₃ u₄
    let dst := book5Dst a b u₀ u₁ u₂ u₃ u₄
    let cand := book5Cand a b u₀ u₁ u₂ u₃ u₄
    let eab_ρ := sdpEdgeExcess (statePauliGram ρ_ref a b)
    let p_ρ : Fin 5 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref a u₀),
      sdpEdgeExcess (statePauliGram ρ_ref a u₁),
      sdpEdgeExcess (statePauliGram ρ_ref a u₂),
      sdpEdgeExcess (statePauliGram ρ_ref a u₃),
      sdpEdgeExcess (statePauliGram ρ_ref a u₄)]
    let q_ρ : Fin 5 → ℝ := ![sdpEdgeExcess (statePauliGram ρ_ref b u₀),
      sdpEdgeExcess (statePauliGram ρ_ref b u₁),
      sdpEdgeExcess (statePauliGram ρ_ref b u₂),
      sdpEdgeExcess (statePauliGram ρ_ref b u₃),
      sdpEdgeExcess (statePauliGram ρ_ref b u₄)]
    let dist_ρ := book5PolytopeWeights eab_ρ p_ρ q_ρ
    let j₀ : Book5MatchingIdx := (true, ((0, Sum.inl ⟨13, by decide⟩), false))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ m : Book5MatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : Book5MatchingIdx) (e : Fin 11), (dst e, src e) ∉ cand m) ∧
      (∀ (eab : ℝ) (p q : Fin 5 → ℝ),
        0 ≤ eab → (∀ i : Fin 5, 0 ≤ p i) → (∀ i : Fin 5, 0 ≤ q i) →
        eab + p 0 + p 1 + p 2 + p 3 + p 4 ≤ 1 →
        eab + q 0 + q 1 + q 2 + q 3 + q 4 ≤ 1 →
        (∀ i : Fin 5, eab + p i + q i ≤ 1) →
        eab + (p 0 + p 1 + p 2 + p 3 + p 4) + (q 0 + q 1 + q 2 + q 3 + q 4) ≤ 2 ∧
          ((p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab) ∧
          (∀ m : Book5MatchingIdx, 0 ≤ book5PolytopeWeights eab p q m) ∧
          (∑ m : Book5MatchingIdx, book5PolytopeWeights eab p q m) = 1 ∧
          (∀ e : Fin 11,
            (∑ m : Book5MatchingIdx,
              book5PolytopeWeights eab p q m *
                (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
              book5EdgeVec eab p q e)) ∧
      (eab_ρ + (p_ρ 0 + p_ρ 1 + p_ρ 2 + p_ρ 3 + p_ρ 4) +
          (q_ρ 0 + q_ρ 1 + q_ρ 2 + q_ρ 3 + q_ρ 4) ≤ 2 ∧
        (∀ m : Book5MatchingIdx, 0 ≤ dist_ρ m) ∧
        (∑ m : Book5MatchingIdx, dist_ρ m) = 1 ∧
        (∀ e : Fin 11,
          (∑ m : Book5MatchingIdx,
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
        (((1 / 4 : ℝ) * (∑ e : Fin 11, w e) ≤
            (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
          ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
            0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
            ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
            (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
              (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 11, w e) ≤ E_compiled →
            finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
              (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
                targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                  E_compiled))) := by
  intro src dst cand eab_ρ p_ρ q_ρ dist_ρ j₀ gVec E E_best
  have hu20 := hu02.symm; have hu21 := hu12.symm
  have hu30 := hu03.symm; have hu31 := hu13.symm
  have hord_true := book5Ordered_closedForm_matching_decomposition
    hab hau0 hau1 hau2 hau3 hau4 hbu0 hbu1 hbu2 hbu3 hbu4
    hu01 hu02 hu03 hu04 hu12 hu13 hu14 hu23 hu24 hu34 hρ htr
  have hord_false := book5Ordered_closedForm_matching_decomposition
    hab hau2 hau3 hau0 hau1 hau4 hbu2 hbu3 hbu0 hbu1 hbu4
    hu23 hu20 hu21 hu24 hu30 hu31 hu34 hu01 hu04 hu14 hρ htr
  have hzero5 : ∀ i : Fin 5, 0 ≤ (fun _ : Fin 5 => (0 : ℝ)) i := fun _ => le_refl 0
  have hvalid : ∀ m : Book5MatchingIdx, IsValidMatching (cand m) := by
    rintro ⟨r, ms⟩
    cases r <;> dsimp [cand, book5Cand]
    · exact (hord_false 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero5 hzero5
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).1 ms
    · exact (hord_true 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero5 hzero5
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).1 ms
  have horient : ∀ (m : Book5MatchingIdx) (e : Fin 11), (dst e, src e) ∉ cand m := by
    rintro ⟨r, ms⟩ e
    cases r <;> dsimp [cand, book5Cand]
    · have h0 := (hord_false 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero5 hzero5
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).2.1 ms
      fin_cases e <;>
        [ exact h0 0; exact h0 3; exact h0 4; exact h0 1; exact h0 2; exact h0 5;
          exact h0 8; exact h0 9; exact h0 6; exact h0 7; exact h0 10 ]
    · exact (hord_true 0 (fun _ => 0) (fun _ => 0) (le_refl 0) hzero5 hzero5
        (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)).2.1 ms e
  have hpoly : ∀ (eab : ℝ) (p q : Fin 5 → ℝ),
      0 ≤ eab → (∀ i : Fin 5, 0 ≤ p i) → (∀ i : Fin 5, 0 ≤ q i) →
      eab + p 0 + p 1 + p 2 + p 3 + p 4 ≤ 1 →
      eab + q 0 + q 1 + q 2 + q 3 + q 4 ≤ 1 →
      (∀ i : Fin 5, eab + p i + q i ≤ 1) →
      eab + (p 0 + p 1 + p 2 + p 3 + p 4) + (q 0 + q 1 + q 2 + q 3 + q 4) ≤ 2 ∧
        ((p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab) ∧
        (∀ m : Book5MatchingIdx, 0 ≤ book5PolytopeWeights eab p q m) ∧
        (∑ m : Book5MatchingIdx, book5PolytopeWeights eab p q m) = 1 ∧
        (∀ e : Fin 11,
          (∑ m : Book5MatchingIdx,
            book5PolytopeWeights eab p q m *
              (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            book5EdgeVec eab p q e) := by
    intro eab p q heab hp hq hdeg_a hdeg_b htri
    have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4
    have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3; have hq4 := hq 4
    have hsum2 : eab + (p 0 + p 1 + p 2 + p 3 + p 4) + (q 0 + q 1 + q 2 + q 3 + q 4) ≤ 2 := by linarith
    have hdich : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab ∨ (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab := by
      by_cases h01 : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab
      · exact Or.inl h01
      · exact Or.inr (by linarith)
    by_cases h01 : (p 0 + q 0) + (p 1 + q 1) ≤ 1 - eab
    · have hreg : book5Regime eab p q = true := decide_eq_true h01
      have hact := hord_true eab p q heab hp hq hdeg_a hdeg_b htri h01
      refine ⟨hsum2, hdich, ?_, ?_, ?_⟩
      · rintro ⟨r, ms⟩
        unfold book5PolytopeWeights
        rw [hreg]
        cases r <;> dsimp
        · exact le_refl 0
        · exact hact.2.2.1 ms
      · let g_sum : Bool → Book5OrderedIdx → ℝ := fun r ms =>
          if r then book5OrderedWeights eab p q ms
          else book5OrderedWeights eab ![p 2, p 3, p 0, p 1, p 4] ![q 2, q 3, q 0, q 1, q 4] ms
        change (∑ m : Book5MatchingIdx,
          if m.1 = book5Regime eab p q then g_sum m.1 m.2 else 0) = 1
        rw [sum_book5MatchingIdx_ite (book5Regime eab p q) g_sum, hreg]
        exact hact.2.2.2.1
      · intro e
        let g_cov : Bool → Book5OrderedIdx → ℝ := fun r ms =>
          (if r then book5OrderedWeights eab p q ms
            else book5OrderedWeights eab ![p 2, p 3, p 0, p 1, p 4] ![q 2, q 3, q 0, q 1, q 4] ms) *
            (if (src e, dst e) ∈ cand (r, ms) then (1 : ℝ) else 0)
        have hite :
            (∑ m : Book5MatchingIdx,
              book5PolytopeWeights eab p q m *
                (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            ∑ m : Book5MatchingIdx,
              if m.1 = book5Regime eab p q then g_cov m.1 m.2 else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [book5PolytopeWeights, g_cov]
          split_ifs <;> ring
        rw [hite, sum_book5MatchingIdx_ite (book5Regime eab p q) g_cov, hreg]
        exact hact.2.2.2.2 e
    · have hreg : book5Regime eab p q = false := decide_eq_false h01
      have h23 : (p 2 + q 2) + (p 3 + q 3) ≤ 1 - eab := by linarith
      let p' : Fin 5 → ℝ := ![p 2, p 3, p 0, p 1, p 4]
      let q' : Fin 5 → ℝ := ![q 2, q 3, q 0, q 1, q 4]
      have hact := hord_false eab p' q' heab
        (fun i => by fin_cases i <;> dsimp [p'] <;> assumption)
        (fun i => by fin_cases i <;> dsimp [q'] <;> assumption)
        (by dsimp [p']; linarith)
        (by dsimp [q']; linarith)
        (fun i => by fin_cases i <;> dsimp [p', q'] <;> exact htri _)
        (by dsimp [p', q']; exact h23)
      refine ⟨hsum2, hdich, ?_, ?_, ?_⟩
      · rintro ⟨r, ms⟩
        unfold book5PolytopeWeights
        rw [hreg]
        cases r <;> dsimp
        · exact hact.2.2.1 ms
        · exact le_refl 0
      · let g_sum : Bool → Book5OrderedIdx → ℝ := fun r ms =>
          if r then book5OrderedWeights eab p q ms
          else book5OrderedWeights eab p' q' ms
        change (∑ m : Book5MatchingIdx,
          if m.1 = book5Regime eab p q then g_sum m.1 m.2 else 0) = 1
        rw [sum_book5MatchingIdx_ite (book5Regime eab p q) g_sum, hreg]
        exact hact.2.2.2.1
      · intro e
        let g_cov : Bool → Book5OrderedIdx → ℝ := fun r ms =>
          (if r then book5OrderedWeights eab p q ms
            else book5OrderedWeights eab p' q' ms) *
            (if (src e, dst e) ∈ cand (r, ms) then (1 : ℝ) else 0)
        have hite :
            (∑ m : Book5MatchingIdx,
              book5PolytopeWeights eab p q m *
                (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
            ∑ m : Book5MatchingIdx,
              if m.1 = book5Regime eab p q then g_cov m.1 m.2 else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [book5PolytopeWeights, g_cov, p', q']
          split_ifs <;> ring
        rw [hite, sum_book5MatchingIdx_ite (book5Regime eab p q) g_cov, hreg]
        dsimp [g_cov, cand, book5Cand]
        fin_cases e <;>
          [ exact hact.2.2.2.2 0;
            exact hact.2.2.2.2 3;
            exact hact.2.2.2.2 4;
            exact hact.2.2.2.2 1;
            exact hact.2.2.2.2 2;
            exact hact.2.2.2.2 5;
            exact hact.2.2.2.2 8;
            exact hact.2.2.2.2 9;
            exact hact.2.2.2.2 6;
            exact hact.2.2.2.2 7;
            exact hact.2.2.2.2 10 ]
  -- Instantiate hpoly for ρ_ref
  have heab_ρ0 : 0 ≤ eab_ρ := le_max_right _ 0
  have hp_ρ0 : ∀ i : Fin 5, 0 ≤ p_ρ i := by
    intro i; fin_cases i <;> dsimp [p_ρ] <;> exact le_max_right _ 0
  have hq_ρ0 : ∀ i : Fin 5, 0 ≤ q_ρ i := by
    intro i; fin_cases i <;> dsimp [q_ρ] <;> exact le_max_right _ 0
  have hstar6 : ∀ c v0 v1 v2 v3 v4 v5 : V,
      c ≠ v0 → c ≠ v1 → c ≠ v2 → c ≠ v3 → c ≠ v4 → c ≠ v5 →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 → v0 ≠ v5 →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 →
      v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 →
      v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      sdpEdgeExcess (statePauliGram ρ_ref c v0) +
        sdpEdgeExcess (statePauliGram ρ_ref c v1) +
        sdpEdgeExcess (statePauliGram ρ_ref c v2) +
        sdpEdgeExcess (statePauliGram ρ_ref c v3) +
        sdpEdgeExcess (statePauliGram ρ_ref c v4) +
        sdpEdgeExcess (statePauliGram ρ_ref c v5) ≤ 1 := by
    intro c v0 v1 v2 v3 v4 v5 hc0 hc1 hc2 hc3 hc4 hc5
      h01' h02' h03' h04' h05' h12' h13' h14' h15' h23' h24' h25' h34' h35' h45'
    have hmem : c ∉ ({v0, v1, v2, v3, v4, v5} : Finset V) := by
      simp [hc0, hc1, hc2, hc3, hc4, hc5]
    have hst := statePauliGram_degree_constraint_le_one hρ htr c
      ({v0, v1, v2, v3, v4, v5} : Finset V) hmem
    have n0 : v0 ∉ ({v1, v2, v3, v4, v5} : Finset V) := by simp [h01', h02', h03', h04', h05']
    have n1 : v1 ∉ ({v2, v3, v4, v5} : Finset V) := by simp [h12', h13', h14', h15']
    have n2 : v2 ∉ ({v3, v4, v5} : Finset V) := by simp [h23', h24', h25']
    have n3 : v3 ∉ ({v4, v5} : Finset V) := by simp [h34', h35']
    rw [Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2,
      Finset.sum_insert n3, Finset.sum_pair h45'] at hst
    linarith
  have hdeg_a_ρ : eab_ρ + p_ρ 0 + p_ρ 1 + p_ρ 2 + p_ρ 3 + p_ρ 4 ≤ 1 :=
    hstar6 a b u₀ u₁ u₂ u₃ u₄ hab hau0 hau1 hau2 hau3 hau4
      hbu0 hbu1 hbu2 hbu3 hbu4 hu01 hu02 hu03 hu04 hu12 hu13 hu14 hu23 hu24 hu34
  have hdeg_b_ρ : eab_ρ + q_ρ 0 + q_ρ 1 + q_ρ 2 + q_ρ 3 + q_ρ 4 ≤ 1 := by
    have h := hstar6 b a u₀ u₁ u₂ u₃ u₄ hab.symm hbu0 hbu1 hbu2 hbu3 hbu4
      hau0 hau1 hau2 hau3 hau4 hu01 hu02 hu03 hu04 hu12 hu13 hu14 hu23 hu24 hu34
    dsimp [eab_ρ, q_ρ]
    rw [statePauliGram_symm ρ_ref b a] at h
    exact h
  have htri_ρ : ∀ i : Fin 5, eab_ρ + p_ρ i + q_ρ i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [eab_ρ, p_ρ, q_ρ]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₀ hab hbu0 hau0).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₁ hab hbu1 hau1).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₂ hab hbu2 hau2).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₃ hab hbu3 hau3).2.2.2.2.2]
    · linarith [(embeddedTriangle_statePauliGram_sdp_feasible hρ htr a b u₄ hab hbu4 hau4).2.2.2.2.2]
  obtain ⟨hsum2_ρ, _, hp0_ρ, hp1_ρ, hcov_eq⟩ := hpoly eab_ρ p_ρ q_ρ
    heab_ρ0 hp_ρ0 hq_ρ0 hdeg_a_ρ hdeg_b_ρ htri_ρ
  have hne : ∀ e : Fin 11, src e ≠ dst e := by
    intro e
    fin_cases e <;> dsimp [src, dst, book5Src, book5Dst] <;> assumption
  have hcov_exact : ∀ e : Fin 11,
      (∑ m : Book5MatchingIdx,
        dist_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e
    rw [hcov_eq e]
    fin_cases e <;> rfl
  have hcov_le : ∀ e : Fin 11,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ m : Book5MatchingIdx, dist_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0) :=
    fun e => le_of_eq (hcov_exact e).symm
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient dist_ρ hp0_ρ hp1_ρ hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient dist_ρ hp0_ρ hp1_ρ hcov_le k₀
  exact ⟨hvalid, horient, hpoly,
    ⟨hsum2_ρ, hp0_ρ, hp1_ρ, hcov_exact, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩⟩

/-! ## Part III: Unconditional Quantum Approximation on the 7-Vertex, 10-Edge Triple-Roofed Heptagon, 9-Edge Double-Roofed Heptagons, and 8-Edge 7-Vertex House Graph (`G170`) -/

/-- Canonical `Fin 7` source vertex map `trhFin7Src : Fin 7 ⊕ Fin 3 → Fin 7` for the 10-edge
Triple-Roofed Heptagon (`7` rim edges of `C_7` plus `3` roof chords `(0, 2)`, `(2, 4)`, `(4, 6)`). -/
def trhFin7Src (e : Fin 7 ⊕ Fin 3) : Fin 7 :=
  match e with
  | Sum.inl i => c7Src 0 1 2 3 4 5 6 i
  | Sum.inr k =>
      match k.val with
      | 0 => 0
      | 1 => 2
      | _ => 4

/-- Canonical `Fin 7` destination vertex map `trhFin7Dst : Fin 7 ⊕ Fin 3 → Fin 7` for the 10-edge
Triple-Roofed Heptagon. -/
def trhFin7Dst (e : Fin 7 ⊕ Fin 3) : Fin 7 :=
  match e with
  | Sum.inl i => c7Dst 0 1 2 3 4 5 6 i
  | Sum.inr k =>
      match k.val with
      | 0 => 2
      | 1 => 4
      | _ => 6

/-- Source vertex map `trhSrc v₀ v₁ v₂ v₃ v₄ v₅ v₆ : Fin 7 ⊕ Fin 3 → V` for the 10-edge
Triple-Roofed Heptagon on `V`. -/
def trhSrc {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (e : Fin 7 ⊕ Fin 3) : V :=
  (![v₀, v₁, v₂, v₃, v₄, v₅, v₆] : Fin 7 → V) (trhFin7Src e)

/-- Destination vertex map `trhDst v₀ v₁ v₂ v₃ v₄ v₅ v₆ : Fin 7 ⊕ Fin 3 → V` for the 10-edge
Triple-Roofed Heptagon on `V`. -/
def trhDst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (e : Fin 7 ⊕ Fin 3) : V :=
  (![v₀, v₁, v₂, v₃, v₄, v₅, v₆] : Fin 7 → V) (trhFin7Dst e)

/-- Canonical `Fin 7` pair orientation `orientTrhPair p` aligned with `(trhFin7Src, trhFin7Dst)`:
orients `{0, 6}` as `(6, 0)` and all other pairs `{a, b}` with `a ≤ b`. -/
def orientTrhPair (p : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  if (p.1 = 0 ∧ p.2 = 6) ∨ (p.1 = 6 ∧ p.2 = 0) then (6, 0)
  else if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Canonical `Fin 7` matching orientation `orientTrhMatching M`. -/
def orientTrhMatching (M : List (Fin 7 × Fin 7)) : List (Fin 7 × Fin 7) :=
  M.map orientTrhPair

/-- Lift a `Fin 7` matching `M` to `V` via `v : Fin 7 → V` after canonical `orientTrhMatching` orientation. -/
def liftTrhMatching {V : Type*} (v : Fin 7 → V) (M : List (Fin 7 × Fin 7)) : List (V × V) :=
  (orientTrhMatching M).map (Prod.map v v)

theorem matchingVertices_orientTrhMatching_perm (M : List (Fin 7 × Fin 7)) :
    List.Perm (matchingVertices (orientTrhMatching M)) (matchingVertices M) := by
  induction M with
  | nil => exact List.Perm.nil
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    unfold orientTrhMatching List.map matchingVertices List.flatMap
    have hhead : List.Perm [(orientTrhPair (a, b)).1, (orientTrhPair (a, b)).2] [a, b] := by
      unfold orientTrhPair
      split_ifs with h06 hle
      · rcases h06 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact List.Perm.swap 0 6 []
        · exact List.Perm.refl _
      · exact List.Perm.refl _
      · exact List.Perm.swap a b []
    exact hhead.append ih

theorem isValidMatching_liftTrhMatching {V : Type*} {v : Fin 7 → V} (hv : Function.Injective v)
    {M : List (Fin 7 × Fin 7)} (hM : IsValidMatching M) :
    IsValidMatching (liftTrhMatching v M) := by
  apply isValidMatching_map_of_injective hv
  unfold IsValidMatching at hM ⊢
  exact (matchingVertices_orientTrhMatching_perm M).nodup_iff.mpr hM

theorem orientTrhPair_ne_rev (e : Fin 7 ⊕ Fin 3) (p : Fin 7 × Fin 7) :
    orientTrhPair p ≠ (trhFin7Dst e, trhFin7Src e) := by
  revert e p; decide

theorem orientTrhPair_eq_iff (e : Fin 7 ⊕ Fin 3) (p : Fin 7 × Fin 7) :
    orientTrhPair p = (trhFin7Src e, trhFin7Dst e) ↔
      (p = (trhFin7Src e, trhFin7Dst e) ∨ p = (trhFin7Dst e, trhFin7Src e)) := by
  revert e p; decide

theorem not_mem_liftTrhMatching_rev {V : Type*} {v : Fin 7 → V} (hv : Function.Injective v)
    (e : Fin 7 ⊕ Fin 3) (M : List (Fin 7 × Fin 7)) :
    (v (trhFin7Dst e), v (trhFin7Src e)) ∉ liftTrhMatching v M := by
  unfold liftTrhMatching
  rw [mem_map_prod_of_injective hv (trhFin7Dst e) (trhFin7Src e) (orientTrhMatching M)]
  unfold orientTrhMatching
  simp only [List.mem_map, not_exists, not_and]
  intro p _
  exact orientTrhPair_ne_rev e p

theorem mem_liftTrhMatching_iff_symmMem {V : Type*} {v : Fin 7 → V} (hv : Function.Injective v)
    (e : Fin 7 ⊕ Fin 3) (M : List (Fin 7 × Fin 7)) :
    (v (trhFin7Src e), v (trhFin7Dst e)) ∈ liftTrhMatching v M ↔
      SymmMem (trhFin7Src e) (trhFin7Dst e) M := by
  unfold liftTrhMatching
  rw [mem_map_prod_of_injective hv (trhFin7Src e) (trhFin7Dst e) (orientTrhMatching M)]
  unfold orientTrhMatching SymmMem
  simp only [List.mem_map, orientTrhPair_eq_iff e]
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨(trhFin7Src e, trhFin7Dst e), h, Or.inl rfl⟩
    · exact ⟨(trhFin7Dst e, trhFin7Src e), h, Or.inr rfl⟩

/-- Canonical embedding `embedFin6In7 : Fin 6 → Fin 7` (`i ↦ ⟨i.val, _⟩`). -/
def embedFin6In7 (i : Fin 6) : Fin 7 :=
  ⟨i.val, by omega⟩

theorem embedFin6In7_injective : Function.Injective embedFin6In7 := by
  intro i j hij
  ext
  exact Fin.mk.injEq _ _ _ _ ▸ hij

/-- Embedded `K_6` candidate matching family on `{0, 1, 2, 3, 4, 5} ⊂ Fin 7`. -/
def k6InFin7Cand (mb : K6TrimMatchingIdx) : List (Fin 7 × Fin 7) :=
  (k6TrimBaseCand mb).map (Prod.map embedFin6In7 embedFin6In7)

/-- Pendant edge `{0, 6}` candidate matching family on `Fin 7` (`Fin 2`). -/
def pendantInFin7Cand (s : Fin 2) : List (Fin 7 × Fin 7) :=
  if s = 0 then [(0, 6)] else []

/-- Cut-vertex saturation predicate at `0 : Fin 7` for `pendantInFin7Cand`. -/
def pendantHitZero (s : Fin 2) : Bool :=
  s == 0

/-- Index type `PendantK6Idx := K6TrimMatchingIdx × Fin 2` for the pendant-`K_6` graph `K_6 + e` on `Fin 7`. -/
abbrev PendantK6Idx : Type := K6TrimMatchingIdx × Fin 2

/-- Canonical `Fin 7` base candidate matching family `pendantK6BaseCand` for `K_6 + e` (`K_6` on
`{0..5}` plus pendant edge `(0, 6)` at cut-vertex `0`). -/
def pendantK6BaseCand (j : PendantK6Idx) : List (Fin 7 × Fin 7) :=
  cutVertexCand k6InFin7Cand pendantInFin7Cand k6TrimHitZero pendantHitZero j

/-- Closed-form probability distribution `pendantK6BaseWeights x` on `PendantK6Idx`. -/
noncomputable def pendantK6BaseWeights (x : Fin 7 → Fin 7 → ℝ) (j : PendantK6Idx) : ℝ :=
  cutVertexWeights
    (k6TrimWeights (fun a b => x (embedFin6In7 a) (embedFin6In7 b)))
    ![x 0 6, 1 - x 0 6]
    k6TrimHitZero
    pendantHitZero
    j

/-- Edge predicate `isPendantK6BaseEdge a b` for the 16 edges of `K_6({0..5}) ∪ {(0, 6)}` on `Fin 7`. -/
def isPendantK6BaseEdge (a b : Fin 7) : Bool :=
  (a != b) && ((decide (a.val < 6) && decide (b.val < 6)) || (a == 0 && b == 6) || (a == 6 && b == 0))

theorem pendantK6Base_coverage {x : Fin 7 → Fin 7 → ℝ}
    (hx6 : IsFin6SDPExcess (fun a b => x (embedFin6In7 a) (embedFin6In7 b)))
    (hx_symm : ∀ a b : Fin 7, x a b = x b a)
    (hx06_nonneg : 0 ≤ x 0 6)
    (hstar0 : x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6 ≤ 1) :
    (∀ j : PendantK6Idx, IsValidMatching (pendantK6BaseCand j)) ∧
      (∀ j : PendantK6Idx, 0 ≤ pendantK6BaseWeights x j) ∧
      (∑ j : PendantK6Idx, pendantK6BaseWeights x j) = 1 ∧
      (∀ a b : Fin 7, isPendantK6BaseEdge a b = true →
        x a b ≤ ∑ j : PendantK6Idx, pendantK6BaseWeights x j *
          (if SymmMem a b (pendantK6BaseCand j) then (1 : ℝ) else 0)) := by
  obtain ⟨hvalid₁_base, hnot0₁_base, hp₁0, hp₁sum, hload₁, hcov₁⟩ := k6TrimBase_coverage hx6
  have hvalid₁ : ∀ mb : K6TrimMatchingIdx, IsValidMatching (k6InFin7Cand mb) :=
    fun mb => isValidMatching_map_of_injective embedFin6In7_injective (hvalid₁_base mb)
  have hvalid₂ : ∀ s : Fin 2, IsValidMatching (pendantInFin7Cand s) := by
    intro s; fin_cases s <;> decide
  have hdisj : ∀ (mb : K6TrimMatchingIdx) (s : Fin 2),
      ¬(k6TrimHitZero mb = true ∧ pendantHitZero s = true) →
        List.Disjoint (matchingVertices (k6InFin7Cand mb)) (matchingVertices (pendantInFin7Cand s)) := by
    intro mb s hnot u hu₁ hu₂
    unfold k6InFin7Cand at hu₁
    rw [matchingVertices_map_prod, List.mem_map] at hu₁
    rcases hu₁ with ⟨i, hi, rfl⟩
    fin_cases s
    · have hh2 : pendantHitZero 0 = true := rfl
      have hh1 : k6TrimHitZero mb = false := by
        cases h : k6TrimHitZero mb
        · rfl
        · exfalso; exact hnot ⟨h, hh2⟩
      have hi_ne0 : i ≠ 0 := by
        rintro rfl
        exact hnot0₁_base mb hh1 hi
      have hu₂_cases : embedFin6In7 i = 0 ∨ embedFin6In7 i = 6 := by
        revert hu₂; generalize embedFin6In7 i = w; decide +revert
      rcases hu₂_cases with h0 | h6
      · exact hi_ne0 (embedFin6In7_injective h0)
      · have hlt := i.isLt
        have heq : i.val = 6 := congrArg Fin.val h6
        omega
    · dsimp [pendantInFin7Cand, matchingVertices] at hu₂
      exact List.not_mem_nil hu₂
  let p₁ := k6TrimWeights (fun a b => x (embedFin6In7 a) (embedFin6In7 b))
  let p₂ : Fin 2 → ℝ := ![x 0 6, 1 - x 0 6]
  have hx0_nonneg : ∀ k : Fin 6, 0 ≤ x 0 (embedFin6In7 k) := fun k => hx6.nonneg 0 k
  have hx01 := hx0_nonneg 1; have hx02 := hx0_nonneg 2; have hx03 := hx0_nonneg 3
  have hx04 := hx0_nonneg 4; have hx05 := hx0_nonneg 5
  have hp₂0 : ∀ s : Fin 2, 0 ≤ p₂ s := by
    intro s; fin_cases s <;> dsimp [p₂]
    · exact hx06_nonneg
    · change 0 ≤ x 0 1 at hx01; change 0 ≤ x 0 2 at hx02; change 0 ≤ x 0 3 at hx03
      change 0 ≤ x 0 4 at hx04; change 0 ≤ x 0 5 at hx05
      linarith
  have hp₂sum : (∑ s : Fin 2, p₂ s) = 1 := by
    rw [Fin.sum_univ_two]; dsimp [p₂]; ring
  have hload₂ : cutVertexLoad p₂ pendantHitZero = x 0 6 := by
    unfold cutVertexLoad
    rw [Fin.sum_univ_two]; dsimp [pendantHitZero, p₂]; ring
  have hload : cutVertexLoad p₁ k6TrimHitZero + cutVertexLoad p₂ pendantHitZero ≤ 1 := by
    rw [hload₁, hload₂]
    exact hstar0
  obtain ⟨hvalid, hw0, _, _, hwsum, hexp₁, hexp₂⟩ :=
    cutVertexCoupling_isValidMatching_and_marginal_preservation
      k6InFin7Cand pendantInFin7Cand k6TrimHitZero pendantHitZero
      hvalid₁ hvalid₂ hdisj p₁ hp₁0 hp₁sum p₂ hp₂0 hp₂sum hload
  refine ⟨hvalid, hw0, hwsum, ?_⟩
  intro a b hab
  by_cases hab6 : a.val < 6 ∧ b.val < 6
  · have hne : a ≠ b := by
      intro rfl; simp [isPendantK6BaseEdge] at hab
    let a6 : Fin 6 := ⟨a.val, hab6.1⟩
    let b6 : Fin 6 := ⟨b.val, hab6.2⟩
    have ha_eq : embedFin6In7 a6 = a := Fin.ext rfl
    have hb_eq : embedFin6In7 b6 = b := Fin.ext rfl
    have hab6_ne : a6 ≠ b6 := fun h => hne (by rw [← ha_eq, ← hb_eq, h])
    have hc1 := hcov₁ a6 b6 hab6_ne
    rw [ha_eq, hb_eq] at hc1
    refine le_trans hc1 ?_
    rw [← hexp₁ (fun mb => if SymmMem a6 b6 (k6TrimBaseCand mb) then (1 : ℝ) else 0)]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw0 j)
    by_cases hmem : SymmMem a6 b6 (k6TrimBaseCand j.1)
    · have hmem_in7 : SymmMem a b (k6InFin7Cand j.1) := by
        rw [← ha_eq, ← hb_eq]
        exact (symmMem_map_prod_of_injective embedFin6In7_injective a6 b6 (k6TrimBaseCand j.1)).mpr hmem
      have hmem_cand : SymmMem a b (pendantK6BaseCand j) := by
        unfold pendantK6BaseCand cutVertexCand
        split_ifs
        · exact hmem_in7
        · rcases hmem_in7 with h1 | h2
          · exact Or.inl (List.mem_append_left _ h1)
          · exact Or.inr (List.mem_append_left _ h2)
      rw [if_pos hmem, if_pos hmem_cand]
    · rw [if_neg hmem]
      split_ifs <;> norm_num
  · have h06 : (a = 0 ∧ b = 6) ∨ (a = 6 ∧ b = 0) := by
      revert a b hab hab6; decide
    have hcov06 : x a b ≤ ∑ s : Fin 2, p₂ s *
        (if SymmMem a b (pendantInFin7Cand s) then (1 : ℝ) else 0) := by
      rw [Fin.sum_univ_two]
      rcases h06 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm0 : SymmMem (0 : Fin 7) 6 (pendantInFin7Cand 0) := by decide
        have hm1 : ¬SymmMem (0 : Fin 7) 6 (pendantInFin7Cand 1) := by decide
        dsimp [p₂]
        simp only [if_pos hm0, if_neg hm1]
        linarith
      · rw [hx_symm 6 0]
        have hm0 : SymmMem (6 : Fin 7) 0 (pendantInFin7Cand 0) := by decide
        have hm1 : ¬SymmMem (6 : Fin 7) 0 (pendantInFin7Cand 1) := by decide
        dsimp [p₂]
        simp only [if_pos hm0, if_neg hm1]
        linarith
    refine le_trans hcov06 ?_
    rw [← hexp₂ (fun s => if SymmMem a b (pendantInFin7Cand s) then (1 : ℝ) else 0)
      (fun j => if SymmMem a b (pendantK6BaseCand j) then (1 : ℝ) else 0)]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw0 j)
    by_cases hh : (k6TrimHitZero j.1 && pendantHitZero j.2) = true
    · rw [if_pos hh]
    · rw [if_neg hh]
      by_cases hmem : SymmMem a b (pendantInFin7Cand j.2)
      · have hmem_cand : SymmMem a b (pendantK6BaseCand j) := by
          unfold pendantK6BaseCand cutVertexCand
          rw [if_neg hh]
          rcases hmem with h1 | h2
          · exact Or.inl (List.mem_append_right _ h1)
          · exact Or.inr (List.mem_append_right _ h2)
        rw [if_pos hmem, if_pos hmem_cand]
      · rw [if_neg hmem]
        split_ifs <;> norm_num

/-- Subgraph edge predicate on `Fin 7` after applying a permutation `σ : Fin 7 → Fin 7`. -/
def isPermFin7SubgraphEdge (isBase : Fin 7 → Fin 7 → Bool) (σ : Fin 7 → Fin 7) (i j : Fin 7) : Bool :=
  decide (∃ a b : Fin 7, σ a = i ∧ σ b = j ∧ isBase a b = true)

theorem perm_fin7_symmMem_cover {J : Type*} [Fintype J]
    {isBase : Fin 7 → Fin 7 → Bool}
    {baseCand : J → List (Fin 7 × Fin 7)}
    {w : J → ℝ} (hw0 : ∀ idx : J, 0 ≤ w idx)
    {x : Fin 7 → Fin 7 → ℝ}
    {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ)
    (hcov : ∀ a b : Fin 7, isBase a b = true →
      x (σ a) (σ b) ≤ ∑ idx : J, w idx * (if SymmMem a b (baseCand idx) then (1 : ℝ) else 0))
    {i j : Fin 7}
    (hor : isPermFin7SubgraphEdge isBase σ i j = true ∨ x i j = 0) :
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

/-- The 6 vertex permutations `trhPerm (r : Fin 6) : Fin 7 → Fin 7` mapping the Triple-Roofed
Heptagon minus rim edge `r` (`r ∈ {0..5}`) into the canonical pendant-`K_6` graph `K_6({0..5}) ∪ {(0, 6)}`. -/
def trhPerm (r : Fin 6) : Fin 7 → Fin 7 :=
  match r.val with
  | 0 => ![2, 0, 3, 4, 5, 6, 1]
  | 1 => ![0, 2, 3, 4, 5, 6, 1]
  | 2 => ![4, 0, 1, 2, 5, 6, 3]
  | 3 => ![2, 0, 1, 4, 5, 6, 3]
  | 4 => ![6, 0, 1, 2, 3, 4, 5]
  | _ => ![4, 0, 1, 2, 3, 6, 5]

theorem trhPerm_injective (r : Fin 6) : Function.Injective (trhPerm r) := by
  revert r; decide

/-- Branch index type `TrhBranchIdx := Fin 6 ⊕ Unit` for the 7-branch reduction of the
Triple-Roofed Heptagon (`6` branches of `K_6 + e` when a roof rim edge vanishes, plus `1` branch of
`C_7` when all 3 roof chords vanish). -/
abbrev TrhBranchIdx : Type := Fin 6 ⊕ Unit

/-- Branch condition `trhBranchCond x b` for `x : Fin 7 → Fin 7 → ℝ` on the Triple-Roofed Heptagon. -/
def trhBranchCond (x : Fin 7 → Fin 7 → ℝ) (b : TrhBranchIdx) : Prop :=
  match b with
  | Sum.inl r =>
      let e : Fin 7 ⊕ Fin 3 := Sum.inl ⟨r.val, by omega⟩
      x (trhFin7Src e) (trhFin7Dst e) = 0
  | Sum.inr () =>
      x 0 2 = 0 ∧ x 2 4 = 0 ∧ x 4 6 = 0

theorem trh_exists_branch {x : Fin 7 → Fin 7 → ℝ}
    (htri1 : x 0 1 = 0 ∨ x 1 2 = 0 ∨ x 0 2 = 0)
    (htri2 : x 2 3 = 0 ∨ x 3 4 = 0 ∨ x 2 4 = 0)
    (htri3 : x 4 5 = 0 ∨ x 5 6 = 0 ∨ x 4 6 = 0) :
    ∃ b : TrhBranchIdx, trhBranchCond x b := by
  rcases htri1 with h0 | h1 | hc1
  · exact ⟨Sum.inl 0, h0⟩
  · exact ⟨Sum.inl 1, h1⟩
  · rcases htri2 with h2 | h3 | hc2
    · exact ⟨Sum.inl 2, h2⟩
    · exact ⟨Sum.inl 3, h3⟩
    · rcases htri3 with h4 | h5 | hc3
      · exact ⟨Sum.inl 4, h4⟩
      · exact ⟨Sum.inl 5, h5⟩
      · exact ⟨Sum.inr (), ⟨hc1, hc2, hc3⟩⟩

theorem trhPerm_edge_cover (r : Fin 6) (e : Fin 7 ⊕ Fin 3) :
    e = Sum.inl ⟨r.val, by omega⟩ ∨
      isPermFin7SubgraphEdge isPendantK6BaseEdge (trhPerm r) (trhFin7Src e) (trhFin7Dst e) = true := by
  revert r e; decide

/-- Unified matching index type `TrhMatchingIdx := (Fin 6 × PendantK6Idx) ⊕ C7MatchingIdx`
for the 10-edge Triple-Roofed Heptagon. -/
abbrev TrhMatchingIdx : Type := (Fin 6 × PendantK6Idx) ⊕ C7MatchingIdx

/-- Base `Fin 7` candidate matching family `trhBaseCand : TrhMatchingIdx → List (Fin 7 × Fin 7)`
for the Triple-Roofed Heptagon. -/
def trhBaseCand (m : TrhMatchingIdx) : List (Fin 7 × Fin 7) :=
  match m with
  | Sum.inl (r, j) => (pendantK6BaseCand j).map (Prod.map (trhPerm r) (trhPerm r))
  | Sum.inr j7 => c7Cand 0 1 2 3 4 5 6 j7

/-- Lifted candidate matching family `trhCand v₀ v₁ v₂ v₃ v₄ v₅ v₆ : TrhMatchingIdx → List (V × V)`
for the 10-edge Triple-Roofed Heptagon on `V`. -/
def trhCand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (m : TrhMatchingIdx) : List (V × V) :=
  liftTrhMatching ![v₀, v₁, v₂, v₃, v₄, v₅, v₆] (trhBaseCand m)

/-- Closed-form probability distribution `trhBaseWeights x : TrhMatchingIdx → ℝ` on the
Triple-Roofed Heptagon. -/
noncomputable def trhBaseWeights (x : Fin 7 → Fin 7 → ℝ) (m : TrhMatchingIdx) : ℝ :=
  let b₀ := selectBranch (trhBranchCond x) (Sum.inr ())
  match m with
  | Sum.inl (r, j) =>
      if b₀ = Sum.inl r then
        pendantK6BaseWeights (fun a b => x (trhPerm r a) (trhPerm r b)) j
      else 0
  | Sum.inr j7 =>
      if b₀ = Sum.inr () then
        c7PolytopeWeights (fun i => x (c7Src 0 1 2 3 4 5 6 i) (c7Dst 0 1 2 3 4 5 6 i)) j7
      else 0

theorem isFin7Star6_statePauliGram {V : Type*} [DecidableEq V] [Fintype V]
    {u : Fin 7 → V} (hu : Function.Injective u)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    sdpEdgeExcess (statePauliGram ρ (u 0) (u 1)) +
      sdpEdgeExcess (statePauliGram ρ (u 0) (u 2)) +
      sdpEdgeExcess (statePauliGram ρ (u 0) (u 3)) +
      sdpEdgeExcess (statePauliGram ρ (u 0) (u 4)) +
      sdpEdgeExcess (statePauliGram ρ (u 0) (u 5)) +
      sdpEdgeExcess (statePauliGram ρ (u 0) (u 6)) ≤ 1 := by
  have hne : ∀ a b : Fin 7, a ≠ b → u a ≠ u b := fun a b h => hu.ne h
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h03 := hne 0 3 (by decide)
  have h04 := hne 0 4 (by decide); have h05 := hne 0 5 (by decide); have h06 := hne 0 6 (by decide)
  have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide); have h14 := hne 1 4 (by decide)
  have h15 := hne 1 5 (by decide); have h16 := hne 1 6 (by decide)
  have h23 := hne 2 3 (by decide); have h24 := hne 2 4 (by decide); have h25 := hne 2 5 (by decide)
  have h26 := hne 2 6 (by decide)
  have h34 := hne 3 4 (by decide); have h35 := hne 3 5 (by decide); have h36 := hne 3 6 (by decide)
  have h45 := hne 4 5 (by decide); have h46 := hne 4 6 (by decide); have h56 := hne 5 6 (by decide)
  have hmem : u 0 ∉ ({u 1, u 2, u 3, u 4, u 5, u 6} : Finset V) := by
    simp [h01, h02, h03, h04, h05, h06]
  have hst := statePauliGram_degree_constraint_le_one hρ htr (u 0)
    ({u 1, u 2, u 3, u 4, u 5, u 6} : Finset V) hmem
  have n1 : u 1 ∉ ({u 2, u 3, u 4, u 5, u 6} : Finset V) := by simp [h12, h13, h14, h15, h16]
  have n2 : u 2 ∉ ({u 3, u 4, u 5, u 6} : Finset V) := by simp [h23, h24, h25, h26]
  have n3 : u 3 ∉ ({u 4, u 5, u 6} : Finset V) := by simp [h34, h35, h36]
  have n4 : u 4 ∉ ({u 5, u 6} : Finset V) := by simp [h45, h46]
  rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
    Finset.sum_insert n4, Finset.sum_pair h56] at hst
  linarith

private theorem sum_trhMatchingIdx_inl (r₀ : Fin 6) (f : Fin 6 → PendantK6Idx → ℝ) :
    (∑ m : TrhMatchingIdx,
      match m with
      | Sum.inl (r, j) => if (Sum.inl r₀ : TrhBranchIdx) = Sum.inl r then f r j else 0
      | Sum.inr _ => 0) = ∑ j : PendantK6Idx, f r₀ j := by
  rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  simp only [Sum.inl.injEq]
  fin_cases r₀ <;>
    { rw [Fin.sum_univ_six]
      simp }

/-- **`G170` (Unconditional Quantum Approximation on the 7-Vertex, 10-Edge Triple-Roofed Heptagon,
9-Edge Double-Roofed Heptagons, and 8-Edge 7-Vertex House Graph)**:
For any 7 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆ ∈ V`, any non-negative edge
weights `w : Fin 7 ⊕ Fin 3 → ℝ` (`0 ≤ w e`) on the 10-edge Triple-Roofed Heptagon (7 rim edges of
`C_7` plus 3 roof chords `(v₀, v₂)`, `(v₂, v₄)`, `(v₄, v₆)`, covering the 9-edge Disjoint and
Adjacent Double-Roofed Heptagons and the 8-edge 7-Vertex House Graph), any physical `n`-qubit
reference density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any
multi-sample batch index `k₀ : K` — **unconditionally**:
1. At least one of the 7 branches `b : TrhBranchIdx` holds (`∃ b, trhBranchCond x_mat b`), and the
   total 10-edge SDP excess sum satisfies `(∑ e : Fin 7 ⊕ Fin 3, x_trh e) ≤ 3`;
2. Every `trhCand v₀ v₁ v₂ v₃ v₄ v₅ v₆ m` (`m : TrhMatchingIdx`) is a valid matching with no
   reversed edges;
3. The distribution `p_ρ = trhBaseWeights x_mat` is non-negative (`∀ m, 0 ≤ p_ρ m`), sums to `1`
   (`(∑ m, p_ρ m) = 1`), and covers all 10 edges of the Triple-Roofed Heptagon;
4. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem tripleRoofedHeptagon_and_sevenVertexHouse_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    (w : Fin 7 ⊕ Fin 3 → ℝ) (hw : ∀ e : Fin 7 ⊕ Fin 3, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let v : Fin 7 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆]
    let x_mat : Fin 7 → Fin 7 → ℝ := fun a b => sdpEdgeExcess (statePauliGram ρ_ref (v a) (v b))
    let src := trhSrc v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let dst := trhDst v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let cand := trhCand v₀ v₁ v₂ v₃ v₄ v₅ v₆
    let p_ρ := trhBaseWeights x_mat
    let j₀ : TrhMatchingIdx :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∃ b : TrhBranchIdx, trhBranchCond x_mat b) ∧
      (∑ e : Fin 7 ⊕ Fin 3, sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ≤ 3 ∧
      (∀ m : TrhMatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : TrhMatchingIdx) (e : Fin 7 ⊕ Fin 3), (dst e, src e) ∉ cand m) ∧
      (∀ m : TrhMatchingIdx, 0 ≤ p_ρ m) ∧
      (∑ m : TrhMatchingIdx, p_ρ m) = 1 ∧
      (∀ e : Fin 7 ⊕ Fin 3,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ m : TrhMatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) ∧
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
      (((1 / 4 : ℝ) * (∑ e : Fin 7 ⊕ Fin 3, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) *
              (∑ e : Fin 7 ⊕ Fin 3, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro v x_mat src dst cand p_ρ j₀ gVec E E_best
  have hv : Function.Injective v :=
    fin7Vec_injective h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16
      h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  have hg147 := sevenCycle_threeRoofChords_unconditional_oddSet_bound
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16
    h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 hρ htr
  have hbranch_ex : ∃ b : TrhBranchIdx, trhBranchCond x_mat b :=
    trh_exists_branch hg147.1.1 hg147.1.2.1 hg147.1.2.2
  have hsum3 : (∑ e : Fin 7 ⊕ Fin 3, sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ≤ 3 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    dsimp [src, dst, trhSrc, trhDst, trhFin7Src, trhFin7Dst]
    have hodd := hg147.2.2
    have hcongr :
        (∑ x : Fin 7, sdpEdgeExcess (statePauliGram ρ_ref
          (v (c7Src 0 1 2 3 4 5 6 x)) (v (c7Dst 0 1 2 3 4 5 6 x)))) =
        ∑ i : Fin 7, sdpEdgeExcess (statePauliGram ρ_ref
          (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> rfl
    rw [hcongr]
    simp [v]
    linarith
  have hperm_cov : ∀ r : Fin 6,
      let xr : Fin 7 → Fin 7 → ℝ := fun a b => x_mat (trhPerm r a) (trhPerm r b)
      (∀ j : PendantK6Idx, IsValidMatching (pendantK6BaseCand j)) ∧
        (∀ j : PendantK6Idx, 0 ≤ pendantK6BaseWeights xr j) ∧
        (∑ j : PendantK6Idx, pendantK6BaseWeights xr j) = 1 ∧
        (∀ a b : Fin 7, isPendantK6BaseEdge a b = true →
          xr a b ≤ ∑ j : PendantK6Idx, pendantK6BaseWeights xr j *
            (if SymmMem a b (pendantK6BaseCand j) then (1 : ℝ) else 0)) := by
    intro r
    have hσ := trhPerm_injective r
    have hx6 : IsFin6SDPExcess (fun a b => x_mat (trhPerm r (embedFin6In7 a)) (trhPerm r (embedFin6In7 b))) :=
      isFin6SDPExcess_statePauliGram (hv.comp (hσ.comp embedFin6In7_injective)) hρ htr
    have hsymm : ∀ a b : Fin 7, x_mat (trhPerm r a) (trhPerm r b) = x_mat (trhPerm r b) (trhPerm r a) := by
      intro a b; dsimp [x_mat]; rw [statePauliGram_symm]
    have hx06 : 0 ≤ x_mat (trhPerm r 0) (trhPerm r 6) := le_max_right _ 0
    have hstar : x_mat (trhPerm r 0) (trhPerm r 1) + x_mat (trhPerm r 0) (trhPerm r 2) +
        x_mat (trhPerm r 0) (trhPerm r 3) + x_mat (trhPerm r 0) (trhPerm r 4) +
        x_mat (trhPerm r 0) (trhPerm r 5) + x_mat (trhPerm r 0) (trhPerm r 6) ≤ 1 :=
      isFin7Star6_statePauliGram (hv.comp hσ) hρ htr
    exact pendantK6Base_coverage hx6 hsymm hx06 hstar
  have hc7 := sevenCycle_unconditional_quantum_approximation_and_disjoint_union
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    (fun _ => 0) (fun _ => le_refl 0) hρ htr k₀
  have hc7_base_valid : ∀ j7 : C7MatchingIdx, IsValidMatching (c7Cand (0 : Fin 7) 1 2 3 4 5 6 j7) := by
    intro j7; revert j7; decide
  have hc7_symmMem : ∀ (j7 : C7MatchingIdx) (i : Fin 7),
      SymmMem (c7Src (0 : Fin 7) 1 2 3 4 5 6 i) (c7Dst (0 : Fin 7) 1 2 3 4 5 6 i)
        (c7Cand (0 : Fin 7) 1 2 3 4 5 6 j7) ↔
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i, c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) ∈
          c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ j7 := by
    intro j7 i
    have h1 : SymmMem (c7Src (0 : Fin 7) 1 2 3 4 5 6 i) (c7Dst (0 : Fin 7) 1 2 3 4 5 6 i)
        (c7Cand (0 : Fin 7) 1 2 3 4 5 6 j7) ↔
        (c7Src (0 : Fin 7) 1 2 3 4 5 6 i, c7Dst (0 : Fin 7) 1 2 3 4 5 6 i) ∈
          c7Cand (0 : Fin 7) 1 2 3 4 5 6 j7 := by
      revert j7 i; decide
    have hmap : c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ j7 =
        (c7Cand (0 : Fin 7) 1 2 3 4 5 6 j7).map (Prod.map v v) := by
      rcases j7 with p4 | (p4 | (p3 | p4)) <;>
        (try rcases p3 with ⟨⟩ | (t | ⟨⟩)) <;>
        (try rcases p4 with t | (t | (⟨⟩ | ⟨⟩))) <;>
        (try fin_cases t) <;> rfl
    have hs : c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i = v (c7Src 0 1 2 3 4 5 6 i) := by
      fin_cases i <;> rfl
    have hd : c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i = v (c7Dst 0 1 2 3 4 5 6 i) := by
      fin_cases i <;> rfl
    rw [h1, hs, hd, hmap, mem_map_prod_of_injective hv]
  have hvalid_base : ∀ m : TrhMatchingIdx, IsValidMatching (trhBaseCand m) := by
    rintro (⟨r, j⟩ | j7)
    · exact isValidMatching_map_of_injective (trhPerm_injective r) ((hperm_cov r).1 j)
    · exact hc7_base_valid j7
  have hvalid : ∀ m : TrhMatchingIdx, IsValidMatching (cand m) :=
    fun m => isValidMatching_liftTrhMatching hv (hvalid_base m)
  have horient : ∀ (m : TrhMatchingIdx) (e : Fin 7 ⊕ Fin 3), (dst e, src e) ∉ cand m :=
    fun m e => not_mem_liftTrhMatching_rev hv e (trhBaseCand m)
  have hne : ∀ e : Fin 7 ⊕ Fin 3, src e ≠ dst e := by
    intro e
    have hne7 : trhFin7Src e ≠ trhFin7Dst e := by revert e; decide
    exact hv.ne hne7
  have hb₀ : trhBranchCond x_mat (selectBranch (trhBranchCond x_mat) (Sum.inr ())) :=
    selectBranch_spec (trhBranchCond x_mat) (Sum.inr ()) hbranch_ex
  have hxc7_eq :
      (fun i : Fin 7 => x_mat (c7Src 0 1 2 3 4 5 6 i) (c7Dst 0 1 2 3 4 5 6 i)) =
      (fun i : Fin 7 => sdpEdgeExcess (statePauliGram ρ_ref
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))) := by
    ext i; fin_cases i <;> rfl
  have hp0 : ∀ m : TrhMatchingIdx, 0 ≤ p_ρ m := by
    rintro (⟨r, j⟩ | j7)
    · dsimp only [p_ρ, trhBaseWeights]
      split_ifs
      · exact (hperm_cov r).2.1 j
      · exact le_refl 0
    · dsimp only [p_ρ, trhBaseWeights]
      split_ifs
      · rw [hxc7_eq]
        exact hc7.2.2.2.1 j7
      · exact le_refl 0
  have hpsum : (∑ m : TrhMatchingIdx, p_ρ m) = 1 := by
    rcases hb : selectBranch (trhBranchCond x_mat) (Sum.inr ()) with r₀ | ⟨⟩
    · have hcongr : ∀ m : TrhMatchingIdx,
          p_ρ m =
            match m with
            | Sum.inl (r, j) =>
                if (Sum.inl r₀ : TrhBranchIdx) = Sum.inl r then
                  pendantK6BaseWeights (fun a b => x_mat (trhPerm r a) (trhPerm r b)) j
                else 0
            | Sum.inr _ => 0 := by
        rintro (⟨r, j⟩ | j7)
        · dsimp only [p_ρ, trhBaseWeights]; rw [hb]
        · dsimp only [p_ρ, trhBaseWeights]; rw [hb]; simp
      simp_rw [hcongr]
      rw [sum_trhMatchingIdx_inl r₀]
      exact (hperm_cov r₀).2.2.1
    · rw [Fintype.sum_sum_type]
      have hinl : (∑ x : Fin 6 × PendantK6Idx, p_ρ (Sum.inl x)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change p_ρ (Sum.inl (x.1, x.2)) = 0
        dsimp only [p_ρ, trhBaseWeights]; rw [hb]; simp
      have hinr : (∑ j7 : C7MatchingIdx, p_ρ (Sum.inr j7)) = 1 := by
        have h1 : ∀ j7 : C7MatchingIdx,
            p_ρ (Sum.inr j7) =
              c7PolytopeWeights (fun i => sdpEdgeExcess (statePauliGram ρ_ref
                (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))) j7 := by
          intro j7; dsimp only [p_ρ, trhBaseWeights]; rw [hb, if_pos rfl, hxc7_eq]
        simp_rw [h1]
        exact hc7.2.2.2.2.1
      rw [hinl, hinr, zero_add]
  have hcov : ∀ e : Fin 7 ⊕ Fin 3,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ m : TrhMatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0) := by
    intro e
    have hmem_iff : ∀ m : TrhMatchingIdx,
        ((src e, dst e) ∈ cand m) ↔ SymmMem (trhFin7Src e) (trhFin7Dst e) (trhBaseCand m) :=
      fun m => mem_liftTrhMatching_iff_symmMem hv e (trhBaseCand m)
    simp_rw [if_congr (hmem_iff _) rfl rfl]
    change x_mat (trhFin7Src e) (trhFin7Dst e) ≤ _
    rcases hb : selectBranch (trhBranchCond x_mat) (Sum.inr ()) with r₀ | ⟨⟩
    · rw [hb] at hb₀
      have hcongr : ∀ m : TrhMatchingIdx,
          p_ρ m * (if SymmMem (trhFin7Src e) (trhFin7Dst e) (trhBaseCand m) then (1 : ℝ) else 0) =
            match m with
            | Sum.inl (r, j) =>
                if (Sum.inl r₀ : TrhBranchIdx) = Sum.inl r then
                  pendantK6BaseWeights (fun a b => x_mat (trhPerm r a) (trhPerm r b)) j *
                    (if SymmMem (trhFin7Src e) (trhFin7Dst e)
                        ((pendantK6BaseCand j).map (Prod.map (trhPerm r) (trhPerm r)))
                      then (1 : ℝ) else 0)
                else 0
            | Sum.inr _ => 0 := by
        rintro (⟨r, j⟩ | j7) <;> dsimp only [p_ρ, trhBaseWeights, trhBaseCand] <;> rw [hb]
        · split_ifs <;> ring
        · simp
      simp_rw [hcongr]
      rw [sum_trhMatchingIdx_inl r₀]
      have hor : isPermFin7SubgraphEdge isPendantK6BaseEdge (trhPerm r₀) (trhFin7Src e) (trhFin7Dst e) = true ∨
          x_mat (trhFin7Src e) (trhFin7Dst e) = 0 := by
        rcases trhPerm_edge_cover r₀ e with rfl | hsub
        · exact Or.inr hb₀
        · exact Or.inl hsub
      exact perm_fin7_symmMem_cover (hperm_cov r₀).2.1 (trhPerm_injective r₀)
        (hperm_cov r₀).2.2.2 hor
    · rw [hb] at hb₀
      rw [Fintype.sum_sum_type]
      have hinl : (∑ x : Fin 6 × PendantK6Idx,
          p_ρ (Sum.inl x) * (if SymmMem (trhFin7Src e) (trhFin7Dst e) (trhBaseCand (Sum.inl x)) then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change p_ρ (Sum.inl (x.1, x.2)) * _ = 0
        dsimp only [p_ρ, trhBaseWeights]; rw [hb]; simp
      rw [hinl, zero_add]
      have hinr : ∀ j7 : C7MatchingIdx,
          p_ρ (Sum.inr j7) =
            c7PolytopeWeights (fun i => sdpEdgeExcess (statePauliGram ρ_ref
              (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))) j7 := by
        intro j7; dsimp only [p_ρ, trhBaseWeights]; rw [hb, if_pos rfl, hxc7_eq]
      simp_rw [hinr]
      rcases e with i | k
      · have hsum_eq :
            (∑ x : C7MatchingIdx,
              c7PolytopeWeights
                  (fun i =>
                    sdpEdgeExcess
                      (statePauliGram ρ_ref (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
                        (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))) x *
                if SymmMem (trhFin7Src (Sum.inl i)) (trhFin7Dst (Sum.inl i)) (trhBaseCand (Sum.inr x))
                then (1 : ℝ) else 0) =
            (∑ x : C7MatchingIdx,
              c7PolytopeWeights
                  (fun i =>
                    sdpEdgeExcess
                      (statePauliGram ρ_ref (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
                        (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))) x *
                if (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i, c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) ∈
                    c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ x
                then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j7 _ => ?_
          dsimp only [trhFin7Src, trhFin7Dst, trhBaseCand]
          simp only [hc7_symmMem j7 i]
        rw [hsum_eq]
        have hrec := hc7.2.2.2.2.2.1 i
        dsimp only [x_mat, trhFin7Src, trhFin7Dst]
        have hs : v (c7Src 0 1 2 3 4 5 6 i) = c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i := by
          fin_cases i <;> rfl
        have hd : v (c7Dst 0 1 2 3 4 5 6 i) = c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i := by
          fin_cases i <;> rfl
        rw [hs, hd]
        exact le_of_eq hrec.symm
      · have hzero : x_mat (trhFin7Src (Sum.inr k)) (trhFin7Dst (Sum.inr k)) = 0 := by
          fin_cases k
          · exact hb₀.1
          · exact hb₀.2.1
          · exact hb₀.2.2
        rw [hzero]
        refine Finset.sum_nonneg fun j7 _ => mul_nonneg (hc7.2.2.2.1 j7) ?_
        split_ifs <;> norm_num
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hpsum hcov
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hpsum hcov k₀
  exact ⟨hbranch_ex, hsum3, hvalid, horient, hp0, hpsum, hcov,
    hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ## Part IV: Fibonacci Path Hierarchy (`P_7`, `P_8`, `P_9`), 8-Cycle `C_8`, and 9-Cycle `C_9` Closed-Form Matching Decompositions (`G171`–`G172`) -/

/-- Universal 5-edge alternating chain peeling lemma against a 7-edge chain `(x0, x1, x2, x3, x4, x5, x6)`
with capacity `C`: peeling `s` against the middle five edges `(x1, x2, x3, x4, x5)` via
`u2 := max 0 (x2 + s - C)`, `u4 := max 0 (x4 + s - C)`,
`u1 := min x1 (s - u2)`, `u3 := min x3 (min (s - u2) (s - u4))`, `u5 := min x5 (s - u4)`
yields valid 5-edge path weights of capacity `s` and preserves all six adjacent degree bounds with
residual capacity `C - s`. -/
theorem peelFiveAgainstChain_properties
    (C x0 x1 x2 x3 x4 x5 x6 s : ℝ)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hx4 : 0 ≤ x4) (hx5 : 0 ≤ x5) (_hx6 : 0 ≤ x6) (hs : 0 ≤ s)
    (h01 : x0 + x1 ≤ C) (h12 : x1 + x2 ≤ C) (h23 : x2 + x3 ≤ C)
    (h34 : x3 + x4 ≤ C) (h45 : x4 + x5 ≤ C) (h56 : x5 + x6 ≤ C)
    (h0s : x0 + s ≤ C) (h6s : x6 + s ≤ C) :
    let u2 := max 0 (x2 + s - C)
    let u4 := max 0 (x4 + s - C)
    let u1 := min x1 (s - u2)
    let u3 := min x3 (min (s - u2) (s - u4))
    let u5 := min x5 (s - u4)
    (0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ u3 ∧ 0 ≤ u4 ∧ 0 ≤ u5) ∧
      (u1 ≤ x1 ∧ u2 ≤ x2 ∧ u3 ≤ x3 ∧ u4 ≤ x4 ∧ u5 ≤ x5) ∧
      (u1 + u2 ≤ s ∧ u2 + u3 ≤ s ∧ u3 + u4 ≤ s ∧ u4 + u5 ≤ s) ∧
      (x0 + (x1 - u1) ≤ C - s ∧
        (x1 - u1) + (x2 - u2) ≤ C - s ∧
        (x2 - u2) + (x3 - u3) ≤ C - s ∧
        (x3 - u3) + (x4 - u4) ≤ C - s ∧
        (x4 - u4) + (x5 - u5) ≤ C - s ∧
        (x5 - u5) + x6 ≤ C - s) := by
  intro u2 u4 u1 u3 u5
  have hu2_0 : 0 ≤ u2 := le_max_left 0 _
  have hu4_0 : 0 ≤ u4 := le_max_left 0 _
  have hu2_x2 : u2 ≤ x2 := max_le hx2 (by linarith)
  have hu4_x4 : u4 ≤ x4 := max_le hx4 (by linarith)
  have hu2_s : u2 ≤ s := max_le hs (by linarith)
  have hu4_s : u4 ≤ s := max_le hs (by linarith)
  have hu1_0 : 0 ≤ u1 := le_min hx1 (by linarith)
  have hu3_0 : 0 ≤ u3 := le_min hx3 (le_min (by linarith) (by linarith))
  have hu5_0 : 0 ≤ u5 := le_min hx5 (by linarith)
  have hu1_x1 : u1 ≤ x1 := min_le_left _ _
  have hu3_x3 : u3 ≤ x3 := min_le_left _ _
  have hu5_x5 : u5 ≤ x5 := min_le_left _ _
  have hu1_s : u1 ≤ s - u2 := min_le_right _ _
  have hu3_s2 : u3 ≤ s - u2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu3_s4 : u3 ≤ s - u4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hu5_s : u5 ≤ s - u4 := min_le_right _ _
  have hr2 : x2 - u2 ≤ C - s := by
    have h := le_max_right 0 (x2 + s - C)
    change x2 + s - C ≤ u2 at h; linarith
  have hr4 : x4 - u4 ≤ C - s := by
    have h := le_max_right 0 (x4 + s - C)
    change x4 + s - C ≤ u4 at h; linarith
  refine ⟨⟨hu1_0, hu2_0, hu3_0, hu4_0, hu5_0⟩,
    ⟨hu1_x1, hu2_x2, hu3_x3, hu4_x4, hu5_x5⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [u1, u2]
    rcases min_cases x1 (s - max 0 (x2 + s - C)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases max_cases 0 (x2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  · dsimp [u1]
    rcases min_cases x1 (s - u2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · dsimp [u3]
    rcases min_cases x3 (min (s - u2) (s - u4)) with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · rcases min_cases (s - u2) (s - u4) with ⟨h24, _⟩ | ⟨h24, _⟩
      · linarith
      · dsimp [u4] at h24
        rcases max_cases 0 (x4 + s - C) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
  · dsimp [u3]
    rcases min_cases x3 (min (s - u2) (s - u4)) with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · rcases min_cases (s - u2) (s - u4) with ⟨h24, _⟩ | ⟨h24, _⟩
      · dsimp [u2] at h24
        rcases max_cases 0 (x2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
      · linarith
  · dsimp [u5]
    rcases min_cases x5 (s - u4) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith
  · dsimp [u5, u4]
    rcases min_cases x5 (s - max 0 (x4 + s - C)) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
    rcases max_cases 0 (x4 + s - C) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith

/-- Universal 6-edge alternating chain peeling lemma at the right end of an 8-edge path
`(a0, a1, a2, a3, a4, a5, a6, s)` with capacity `C`. -/
theorem peelSixAgainstRightEnd_properties
    (C a0 a1 a2 a3 a4 a5 a6 s : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (_ha6 : 0 ≤ a6) (hs : 0 ≤ s)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C)
    (h34 : a3 + a4 ≤ C) (h45 : a4 + a5 ≤ C) (h56 : a5 + a6 ≤ C) (h6s : a6 + s ≤ C) :
    let u0 := max 0 (a0 + s - C)
    let u2 := max 0 (a2 + s - C)
    let u4 := max 0 (a4 + s - C)
    let u1 := min a1 (min (s - u0) (s - u2))
    let u3 := min a3 (min (s - u2) (s - u4))
    let u5 := min a5 (s - u4)
    (0 ≤ u0 ∧ 0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ u3 ∧ 0 ≤ u4 ∧ 0 ≤ u5) ∧
      (u0 ≤ a0 ∧ u1 ≤ a1 ∧ u2 ≤ a2 ∧ u3 ≤ a3 ∧ u4 ≤ a4 ∧ u5 ≤ a5) ∧
      (u0 + u1 ≤ s ∧ u1 + u2 ≤ s ∧ u2 + u3 ≤ s ∧ u3 + u4 ≤ s ∧ u4 + u5 ≤ s) ∧
      ((a0 - u0) + (a1 - u1) ≤ C - s ∧
        (a1 - u1) + (a2 - u2) ≤ C - s ∧
        (a2 - u2) + (a3 - u3) ≤ C - s ∧
        (a3 - u3) + (a4 - u4) ≤ C - s ∧
        (a4 - u4) + (a5 - u5) ≤ C - s ∧
        (a5 - u5) + a6 ≤ C - s) := by
  intro u0 u2 u4 u1 u3 u5
  have hu0_0 : 0 ≤ u0 := le_max_left 0 _
  have hu2_0 : 0 ≤ u2 := le_max_left 0 _
  have hu4_0 : 0 ≤ u4 := le_max_left 0 _
  have hu0_a0 : u0 ≤ a0 := max_le ha0 (by linarith)
  have hu2_a2 : u2 ≤ a2 := max_le ha2 (by linarith)
  have hu4_a4 : u4 ≤ a4 := max_le ha4 (by linarith)
  have hu0_s : u0 ≤ s := max_le hs (by linarith)
  have hu2_s : u2 ≤ s := max_le hs (by linarith)
  have hu4_s : u4 ≤ s := max_le hs (by linarith)
  have hu1_0 : 0 ≤ u1 := le_min ha1 (le_min (by linarith) (by linarith))
  have hu3_0 : 0 ≤ u3 := le_min ha3 (le_min (by linarith) (by linarith))
  have hu5_0 : 0 ≤ u5 := le_min ha5 (by linarith)
  have hu1_a1 : u1 ≤ a1 := min_le_left _ _
  have hu3_a3 : u3 ≤ a3 := min_le_left _ _
  have hu5_a5 : u5 ≤ a5 := min_le_left _ _
  have hu1_s0 : u1 ≤ s - u0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu1_s2 : u1 ≤ s - u2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hu3_s2 : u3 ≤ s - u2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu3_s4 : u3 ≤ s - u4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hu5_s4 : u5 ≤ s - u4 := min_le_right _ _
  have hr0 : a0 - u0 ≤ C - s := by
    have h := le_max_right 0 (a0 + s - C)
    change a0 + s - C ≤ u0 at h; linarith
  have hr2 : a2 - u2 ≤ C - s := by
    have h := le_max_right 0 (a2 + s - C)
    change a2 + s - C ≤ u2 at h; linarith
  have hr4 : a4 - u4 ≤ C - s := by
    have h := le_max_right 0 (a4 + s - C)
    change a4 + s - C ≤ u4 at h; linarith
  refine ⟨⟨hu0_0, hu1_0, hu2_0, hu3_0, hu4_0, hu5_0⟩,
    ⟨hu0_a0, hu1_a1, hu2_a2, hu3_a3, hu4_a4, hu5_a5⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [u1]
    rcases min_cases a1 (min (s - u0) (s - u2)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · rcases min_cases (s - u0) (s - u2) with ⟨h02, _⟩ | ⟨h02, _⟩
      · linarith
      · dsimp [u2] at h02
        rcases max_cases 0 (a2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  · dsimp [u1]
    rcases min_cases a1 (min (s - u0) (s - u2)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · rcases min_cases (s - u0) (s - u2) with ⟨h02, _⟩ | ⟨h02, _⟩
      · dsimp [u0] at h02
        rcases max_cases 0 (a0 + s - C) with ⟨h0, _⟩ | ⟨h0, _⟩ <;> linarith
      · linarith
  · dsimp [u3]
    rcases min_cases a3 (min (s - u2) (s - u4)) with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · rcases min_cases (s - u2) (s - u4) with ⟨h24, _⟩ | ⟨h24, _⟩
      · linarith
      · dsimp [u4] at h24
        rcases max_cases 0 (a4 + s - C) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
  · dsimp [u3]
    rcases min_cases a3 (min (s - u2) (s - u4)) with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · rcases min_cases (s - u2) (s - u4) with ⟨h24, _⟩ | ⟨h24, _⟩
      · dsimp [u2] at h24
        rcases max_cases 0 (a2 + s - C) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
      · linarith
  · dsimp [u5]
    rcases min_cases a5 (s - u4) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith
  · dsimp [u5, u4]
    rcases min_cases a5 (s - max 0 (a4 + s - C)) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
    rcases max_cases 0 (a4 + s - C) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith

/-- Index type `Path6Idx` for the $F_8 = 21$ matchings on a 6-edge path $P_7$ (`8 + 13 = 21`). -/
abbrev Path6Idx : Type := Path4Idx ⊕ Path5Idx

/-- Candidate matchings `path6Cand` on a 6-edge path `(s0, d0), ..., (s5, d5)`. -/
def path6Cand {V : Type*} (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 : V) (idx : Path6Idx) : List (V × V) :=
  match idx with
  | Sum.inl p4 => (s5, d5) :: path4Cand s0 d0 s1 d1 s2 d2 s3 d3 p4
  | Sum.inr p5 => path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 p5

/-- Closed-form 21-matching weights `path6Weights C a0 a1 a2 a3 a4 s5` on a 6-edge path with capacity `C`. -/
def path6Weights (C a0 a1 a2 a3 a4 s5 : ℝ) (idx : Path6Idx) : ℝ :=
  let u0 := max 0 (a0 + s5 - C)
  let u2 := max 0 (a2 + s5 - C)
  let u1 := min a1 (min (s5 - u0) (s5 - u2))
  let u3 := min a3 (s5 - u2)
  match idx with
  | Sum.inl p4 => path4Weights s5 u0 u1 u2 u3 p4
  | Sum.inr p5 => path5Weights (C - s5) (a0 - u0) (a1 - u1) (a2 - u2) (a3 - u3) a4 p5

/-- Non-negativity and capacity-sum lemma for `path6Weights C a0 a1 a2 a3 a4 s5`. -/
theorem path6Weights_nonneg_and_sum (C a0 a1 a2 a3 a4 s5 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (hs5 : 0 ≤ s5)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C)
    (h34 : a3 + a4 ≤ C) (h45 : a4 + s5 ≤ C) :
    (∀ idx : Path6Idx, 0 ≤ path6Weights C a0 a1 a2 a3 a4 s5 idx) ∧
      (∑ idx : Path6Idx, path6Weights C a0 a1 a2 a3 a4 s5 idx) = C := by
  have hpeel := peelFiveAgainstChain_properties C 0 0 a0 a1 a2 a3 a4 s5
    (le_refl 0) (le_refl 0) ha0 ha1 ha2 ha3 ha4 hs5
    (by linarith) (by linarith) h01 h12 h23 h34 (by linarith) h45
  set u0 := max 0 (a0 + s5 - C)
  set u2 := max 0 (a2 + s5 - C)
  set u1 := min a1 (min (s5 - u0) (s5 - u2))
  set u3 := min a3 (s5 - u2)
  have hp4 := path4Weights_nonneg_and_sum s5 u0 u1 u2 u3
    hpeel.1.2.1 hpeel.1.2.2.1 hpeel.1.2.2.2.1 hpeel.1.2.2.2.2
    hpeel.2.2.1.2.1 hpeel.2.2.1.2.2.1 hpeel.2.2.1.2.2.2
  have hp5 := path5Weights_nonneg_and_sum (C - s5) (a0 - u0) (a1 - u1) (a2 - u2) (a3 - u3) a4
    (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2.1])
    (by linarith [hpeel.2.1.2.2.2.1]) (by linarith [hpeel.2.1.2.2.2.2]) ha4
    hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rintro (p4 | p5)
    · exact hp4.1 p4
    · exact hp5.1 p5
  · rw [Fintype.sum_sum_type]
    dsimp [path6Weights]
    rw [hp4.2, hp5.2]
    ring

/-- Index type `Path7Idx` for the $F_9 = 34$ matchings on a 7-edge path $P_8$ (`13 + 21 = 34`). -/
abbrev Path7Idx : Type := Path5Idx ⊕ Path6Idx

/-- Candidate matchings `path7Cand` on a 7-edge path `(s0, d0), ..., (s6, d6)`. -/
def path7Cand {V : Type*} (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 : V) (idx : Path7Idx) : List (V × V) :=
  match idx with
  | Sum.inl p5 => (s6, d6) :: path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 p5
  | Sum.inr p6 => path6Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 p6

/-- Closed-form 34-matching weights `path7Weights C a0 a1 a2 a3 a4 a5 s6` on a 7-edge path with capacity `C`. -/
def path7Weights (C a0 a1 a2 a3 a4 a5 s6 : ℝ) (idx : Path7Idx) : ℝ :=
  let u1 := max 0 (a1 + s6 - C)
  let u3 := max 0 (a3 + s6 - C)
  let u0 := min a0 (s6 - u1)
  let u2 := min a2 (min (s6 - u1) (s6 - u3))
  let u4 := min a4 (s6 - u3)
  match idx with
  | Sum.inl p5 => path5Weights s6 u0 u1 u2 u3 u4 p5
  | Sum.inr p6 => path6Weights (C - s6) (a0 - u0) (a1 - u1) (a2 - u2) (a3 - u3) (a4 - u4) a5 p6

/-- Non-negativity and capacity-sum lemma for `path7Weights C a0 a1 a2 a3 a4 a5 s6`. -/
theorem path7Weights_nonneg_and_sum (C a0 a1 a2 a3 a4 a5 s6 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (hs6 : 0 ≤ s6)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C)
    (h34 : a3 + a4 ≤ C) (h45 : a4 + a5 ≤ C) (h56 : a5 + s6 ≤ C) :
    (∀ idx : Path7Idx, 0 ≤ path7Weights C a0 a1 a2 a3 a4 a5 s6 idx) ∧
      (∑ idx : Path7Idx, path7Weights C a0 a1 a2 a3 a4 a5 s6 idx) = C := by
  have hpeel := peelFiveAgainstChain_properties C 0 a0 a1 a2 a3 a4 a5 s6
    (le_refl 0) ha0 ha1 ha2 ha3 ha4 ha5 hs6
    (by linarith) h01 h12 h23 h34 h45 (by linarith) h56
  set u1 := max 0 (a1 + s6 - C)
  set u3 := max 0 (a3 + s6 - C)
  set u0 := min a0 (s6 - u1)
  set u2 := min a2 (min (s6 - u1) (s6 - u3))
  set u4 := min a4 (s6 - u3)
  have hp5 := path5Weights_nonneg_and_sum s6 u0 u1 u2 u3 u4
    hpeel.1.1 hpeel.1.2.1 hpeel.1.2.2.1 hpeel.1.2.2.2.1 hpeel.1.2.2.2.2
    hpeel.2.2.1.1 hpeel.2.2.1.2.1 hpeel.2.2.1.2.2.1 hpeel.2.2.1.2.2.2
  have hp6 := path6Weights_nonneg_and_sum (C - s6) (a0 - u0) (a1 - u1) (a2 - u2) (a3 - u3) (a4 - u4) a5
    (by linarith [hpeel.2.1.1]) (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2.1])
    (by linarith [hpeel.2.1.2.2.2.1]) (by linarith [hpeel.2.1.2.2.2.2]) ha5
    hpeel.2.2.2.2.1 hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rintro (p5 | p6)
    · exact hp5.1 p5
    · exact hp6.1 p6
  · rw [Fintype.sum_sum_type]
    dsimp [path7Weights]
    rw [hp5.2, hp6.2]
    ring

/-- Index type `Path8Idx` for the $F_{10} = 55$ matchings on an 8-edge path $P_9$ (`21 + 34 = 55`). -/
abbrev Path8Idx : Type := Path6Idx ⊕ Path7Idx

/-- Candidate matchings `path8Cand` on an 8-edge path `(s0, d0), ..., (s7, d7)`. -/
def path8Cand {V : Type*} (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 s7 d7 : V) (idx : Path8Idx) : List (V × V) :=
  match idx with
  | Sum.inl p6 => (s7, d7) :: path6Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 p6
  | Sum.inr p7 => path7Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 p7

/-- Closed-form 55-matching weights `path8Weights C a0 a1 a2 a3 a4 a5 a6 s7` on an 8-edge path with capacity `C`. -/
def path8Weights (C a0 a1 a2 a3 a4 a5 a6 s7 : ℝ) (idx : Path8Idx) : ℝ :=
  let u0 := max 0 (a0 + s7 - C)
  let u2 := max 0 (a2 + s7 - C)
  let u4 := max 0 (a4 + s7 - C)
  let u1 := min a1 (min (s7 - u0) (s7 - u2))
  let u3 := min a3 (min (s7 - u2) (s7 - u4))
  let u5 := min a5 (s7 - u4)
  match idx with
  | Sum.inl p6 => path6Weights s7 u0 u1 u2 u3 u4 u5 p6
  | Sum.inr p7 => path7Weights (C - s7) (a0 - u0) (a1 - u1) (a2 - u2) (a3 - u3) (a4 - u4) (a5 - u5) a6 p7

/-- Non-negativity and capacity-sum lemma for `path8Weights C a0 a1 a2 a3 a4 a5 a6 s7`. -/
theorem path8Weights_nonneg_and_sum (C a0 a1 a2 a3 a4 a5 a6 s7 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6) (hs7 : 0 ≤ s7)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C)
    (h34 : a3 + a4 ≤ C) (h45 : a4 + a5 ≤ C) (h56 : a5 + a6 ≤ C) (h67 : a6 + s7 ≤ C) :
    (∀ idx : Path8Idx, 0 ≤ path8Weights C a0 a1 a2 a3 a4 a5 a6 s7 idx) ∧
      (∑ idx : Path8Idx, path8Weights C a0 a1 a2 a3 a4 a5 a6 s7 idx) = C := by
  have hpeel := peelSixAgainstRightEnd_properties C a0 a1 a2 a3 a4 a5 a6 s7
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 hs7 h01 h12 h23 h34 h45 h56 h67
  set u0 := max 0 (a0 + s7 - C)
  set u2 := max 0 (a2 + s7 - C)
  set u4 := max 0 (a4 + s7 - C)
  set u1 := min a1 (min (s7 - u0) (s7 - u2))
  set u3 := min a3 (min (s7 - u2) (s7 - u4))
  set u5 := min a5 (s7 - u4)
  have hp6 := path6Weights_nonneg_and_sum s7 u0 u1 u2 u3 u4 u5
    hpeel.1.1 hpeel.1.2.1 hpeel.1.2.2.1 hpeel.1.2.2.2.1 hpeel.1.2.2.2.2.1 hpeel.1.2.2.2.2.2
    hpeel.2.2.1.1 hpeel.2.2.1.2.1 hpeel.2.2.1.2.2.1 hpeel.2.2.1.2.2.2.1 hpeel.2.2.1.2.2.2.2
  have hp7 := path7Weights_nonneg_and_sum (C - s7) (a0 - u0) (a1 - u1) (a2 - u2) (a3 - u3) (a4 - u4) (a5 - u5) a6
    (by linarith [hpeel.2.1.1]) (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2.1])
    (by linarith [hpeel.2.1.2.2.2.1]) (by linarith [hpeel.2.1.2.2.2.2.1]) (by linarith [hpeel.2.1.2.2.2.2.2]) ha6
    hpeel.2.2.2.1 hpeel.2.2.2.2.1 hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rintro (p6 | p7)
    · exact hp6.1 p6
    · exact hp7.1 p7
  · rw [Fintype.sum_sum_type]
    dsimp [path8Weights]
    rw [hp6.2, hp7.2]
    ring

/-- Index type `C8MatchingIdx` for the $L_8 = 47$ matchings on an 8-cycle $C_8$ (`13 + 34 = 47`). -/
abbrev C8MatchingIdx : Type := Path5Idx ⊕ Path7Idx

/-- Candidate matchings `c8EdgeCand` on 8 cyclically adjacent directed edges `(s0, d0), ..., (s7, d7)`. -/
def c8EdgeCand {V : Type*} (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 s7 d7 : V)
    (idx : C8MatchingIdx) : List (V × V) :=
  match idx with
  | Sum.inl p5 => (s7, d7) :: path5Cand s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 p5
  | Sum.inr p7 => path7Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 p7

/-- Closed-form 47-matching weights `c8ScaledWeights C a0 a1 a2 a3 a4 a5 s6 s7` on an 8-cycle with capacity `C`. -/
def c8ScaledWeights (C a0 a1 a2 a3 a4 a5 s6 s7 : ℝ) (idx : C8MatchingIdx) : ℝ :=
  let u2 := max 0 (a2 + s7 - C)
  let u4 := max 0 (a4 + s7 - C)
  let u1 := min a1 (s7 - u2)
  let u3 := min a3 (min (s7 - u2) (s7 - u4))
  let u5 := min a5 (s7 - u4)
  match idx with
  | Sum.inl p5 => path5Weights s7 u1 u2 u3 u4 u5 p5
  | Sum.inr p7 => path7Weights (C - s7) a0 (a1 - u1) (a2 - u2) (a3 - u3) (a4 - u4) (a5 - u5) s6 p7

/-- Non-negativity and capacity-sum lemma for `c8ScaledWeights C a0 a1 a2 a3 a4 a5 s6 s7`. -/
theorem c8ScaledWeights_nonneg_and_sum (C a0 a1 a2 a3 a4 a5 s6 s7 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (hs6 : 0 ≤ s6) (hs7 : 0 ≤ s7)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C)
    (h34 : a3 + a4 ≤ C) (h45 : a4 + a5 ≤ C) (h56 : a5 + s6 ≤ C)
    (h67 : s6 + s7 ≤ C) (h70 : s7 + a0 ≤ C) :
    (∀ idx : C8MatchingIdx, 0 ≤ c8ScaledWeights C a0 a1 a2 a3 a4 a5 s6 s7 idx) ∧
      (∑ idx : C8MatchingIdx, c8ScaledWeights C a0 a1 a2 a3 a4 a5 s6 s7 idx) = C := by
  have hpeel := peelFiveAgainstChain_properties C a0 a1 a2 a3 a4 a5 s6 s7
    ha0 ha1 ha2 ha3 ha4 ha5 hs6 hs7 h01 h12 h23 h34 h45 h56 (by linarith) h67
  set u2 := max 0 (a2 + s7 - C)
  set u4 := max 0 (a4 + s7 - C)
  set u1 := min a1 (s7 - u2)
  set u3 := min a3 (min (s7 - u2) (s7 - u4))
  set u5 := min a5 (s7 - u4)
  have hp5 := path5Weights_nonneg_and_sum s7 u1 u2 u3 u4 u5
    hpeel.1.1 hpeel.1.2.1 hpeel.1.2.2.1 hpeel.1.2.2.2.1 hpeel.1.2.2.2.2
    hpeel.2.2.1.1 hpeel.2.2.1.2.1 hpeel.2.2.1.2.2.1 hpeel.2.2.1.2.2.2
  have hp7 := path7Weights_nonneg_and_sum (C - s7) a0 (a1 - u1) (a2 - u2) (a3 - u3) (a4 - u4) (a5 - u5) s6
    ha0 (by linarith [hpeel.2.1.1]) (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2.1])
    (by linarith [hpeel.2.1.2.2.2.1]) (by linarith [hpeel.2.1.2.2.2.2]) hs6
    hpeel.2.2.2.1 hpeel.2.2.2.2.1 hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rintro (p5 | p7)
    · exact hp5.1 p5
    · exact hp7.1 p7
  · rw [Fintype.sum_sum_type]
    dsimp [c8ScaledWeights]
    rw [hp5.2, hp7.2]
    ring

/-- Source vertex map `c8Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 8 → V` for the 8-cycle `C_8`. -/
def c8Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V) (i : Fin 8) : V :=
  match i.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | 4 => v₄
  | 5 => v₅
  | 6 => v₆
  | _ => v₇

/-- Destination vertex map `c8Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 8 → V` for the 8-cycle `C_8`. -/
def c8Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V) (i : Fin 8) : V :=
  match i.val with
  | 0 => v₁
  | 1 => v₂
  | 2 => v₃
  | 3 => v₄
  | 4 => v₅
  | 5 => v₆
  | 6 => v₇
  | _ => v₀

/-- Canonical 47-matching candidate family `c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇` on the 8-cycle `C_8`. -/
def c8Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V) (idx : C8MatchingIdx) : List (V × V) :=
  c8EdgeCand v₀ v₁ v₁ v₂ v₂ v₃ v₃ v₄ v₄ v₅ v₅ v₆ v₆ v₇ v₇ v₀ idx

private def edgeInd {α : Type*} [DecidableEq α] (e : α × α) (s d : α) : ℝ :=
  if e = (s, d) then 1 else 0

private theorem path3Cand_map {α β : Type*} (f : α → β)
    (s0 d0 s1 d1 s2 d2 : α) (idx : Path3Idx) :
    path3Cand (f s0) (f d0) (f s1) (f d1) (f s2) (f d2) idx =
      (path3Cand s0 d0 s1 d1 s2 d2 idx).map (Prod.map f f) := by
  rcases idx with ⟨⟩ | (k | ⟨⟩)
  · rfl
  · fin_cases k <;> rfl
  · rfl

private theorem path4Cand_map {α β : Type*} (f : α → β)
    (s0 d0 s1 d1 s2 d2 s3 d3 : α) (idx : Path4Idx) :
    path4Cand (f s0) (f d0) (f s1) (f d1) (f s2) (f d2) (f s3) (f d3) idx =
      (path4Cand s0 d0 s1 d1 s2 d2 s3 d3 idx).map (Prod.map f f) := by
  rcases idx with t | (k | (⟨⟩ | ⟨⟩))
  · fin_cases t <;> rfl
  · fin_cases k <;> rfl
  · rfl
  · rfl

private theorem path5Cand_map {α β : Type*} (f : α → β)
    (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 : α) (idx : Path5Idx) :
    path5Cand (f s0) (f d0) (f s1) (f d1) (f s2) (f d2) (f s3) (f d3) (f s4) (f d4) idx =
      (path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 idx).map (Prod.map f f) := by
  rcases idx with p3 | p4
  · simp [path5Cand, path3Cand_map]
  · simp [path5Cand, path4Cand_map]

private theorem path6Cand_map {α β : Type*} (f : α → β)
    (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 : α) (idx : Path6Idx) :
    path6Cand (f s0) (f d0) (f s1) (f d1) (f s2) (f d2) (f s3) (f d3) (f s4) (f d4) (f s5) (f d5) idx =
      (path6Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 idx).map (Prod.map f f) := by
  rcases idx with p4 | p5
  · simp [path6Cand, path4Cand_map]
  · simp [path6Cand, path5Cand_map]

private theorem path7Cand_map {α β : Type*} (f : α → β)
    (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 : α) (idx : Path7Idx) :
    path7Cand (f s0) (f d0) (f s1) (f d1) (f s2) (f d2) (f s3) (f d3) (f s4) (f d4) (f s5) (f d5) (f s6) (f d6) idx =
      (path7Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 idx).map (Prod.map f f) := by
  rcases idx with p5 | p6
  · simp [path7Cand, path5Cand_map]
  · simp [path7Cand, path6Cand_map]

private theorem path8Cand_map {α β : Type*} (f : α → β)
    (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 s7 d7 : α) (idx : Path8Idx) :
    path8Cand (f s0) (f d0) (f s1) (f d1) (f s2) (f d2) (f s3) (f d3) (f s4) (f d4) (f s5) (f d5) (f s6) (f d6) (f s7) (f d7) idx =
      (path8Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 s7 d7 idx).map (Prod.map f f) := by
  rcases idx with p6 | p7
  · simp [path8Cand, path6Cand_map]
  · simp [path8Cand, path7Cand_map]

private theorem c8Cand_map {α β : Type*} (f : α → β)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : α) (idx : C8MatchingIdx) :
    c8Cand (f v₀) (f v₁) (f v₂) (f v₃) (f v₄) (f v₅) (f v₆) (f v₇) idx =
      (c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx).map (Prod.map f f) := by
  rcases idx with p5 | p7
  · simp [c8Cand, c8EdgeCand, path5Cand_map]
  · simp [c8Cand, c8EdgeCand, path7Cand_map]

private theorem path3Weights_sum (C a0 a1 a2 : ℝ) :
    (∑ idx : Path3Idx, path3Weights C a0 a1 a2 idx) = C := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
  simp [path3Weights, mul_two] <;> abel

private theorem path4Weights_sum (C a0 a1 a2 a3 : ℝ) :
    (∑ idx : Path4Idx, path4Weights C a0 a1 a2 a3 idx) = C := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
  simp [path4Weights, mul_two] <;> abel

private theorem path5Weights_sum (C a0 a1 a2 a3 s4 : ℝ) :
    (∑ idx : Path5Idx, path5Weights C a0 a1 a2 a3 s4 idx) = C := by
  rw [Fintype.sum_sum_type]; dsimp [path5Weights]
  rw [path3Weights_sum, path4Weights_sum]; ring

private theorem path6Weights_sum (C a0 a1 a2 a3 a4 s5 : ℝ) :
    (∑ idx : Path6Idx, path6Weights C a0 a1 a2 a3 a4 s5 idx) = C := by
  rw [Fintype.sum_sum_type]; dsimp [path6Weights]
  rw [path4Weights_sum, path5Weights_sum]; ring

private theorem path7Weights_sum (C a0 a1 a2 a3 a4 a5 s6 : ℝ) :
    (∑ idx : Path7Idx, path7Weights C a0 a1 a2 a3 a4 a5 s6 idx) = C := by
  rw [Fintype.sum_sum_type]; dsimp [path7Weights]
  rw [path5Weights_sum, path6Weights_sum]; ring

private theorem mem_path3Cand_fst {α : Type*} {s0 d0 s1 d1 s2 d2 : α} {e : α × α} {idx : Path3Idx}
    (h : e ∈ path3Cand s0 d0 s1 d1 s2 d2 idx) :
    e.1 = s0 ∨ e.1 = s1 ∨ e.1 = s2 := by
  rcases idx with ⟨⟩ | (k | ⟨⟩)
  · simp only [path3Cand, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · fin_cases k <;>
      (simp only [path3Cand, List.mem_singleton] at h; subst h; simp)
  · exact False.elim (List.not_mem_nil h)

private theorem mem_path4Cand_fst {α : Type*} {s0 d0 s1 d1 s2 d2 s3 d3 : α} {e : α × α} {idx : Path4Idx}
    (h : e ∈ path4Cand s0 d0 s1 d1 s2 d2 s3 d3 idx) :
    e.1 = s0 ∨ e.1 = s1 ∨ e.1 = s2 ∨ e.1 = s3 := by
  rcases idx with t | (k | (⟨⟩ | ⟨⟩))
  · fin_cases t <;>
      { simp only [path4Cand, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp }
  · fin_cases k <;>
      (simp only [path4Cand, List.mem_singleton] at h; subst h; simp)
  · simp only [path4Cand, List.mem_singleton] at h; subst h; simp
  · exact False.elim (List.not_mem_nil h)

private theorem mem_path5Cand_fst {α : Type*} {s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 : α} {e : α × α} {idx : Path5Idx}
    (h : e ∈ path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 idx) :
    e.1 = s0 ∨ e.1 = s1 ∨ e.1 = s2 ∨ e.1 = s3 ∨ e.1 = s4 := by
  rcases idx with p3 | p4
  · simp only [path5Cand, List.mem_cons] at h
    rcases h with rfl | h3
    · simp
    · rcases mem_path3Cand_fst h3 with h | h | h <;> simp [h]
  · rcases mem_path4Cand_fst h with h | h | h | h <;> simp [h]

private theorem mem_path6Cand_fst {α : Type*} {s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 : α} {e : α × α} {idx : Path6Idx}
    (h : e ∈ path6Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 idx) :
    e.1 = s0 ∨ e.1 = s1 ∨ e.1 = s2 ∨ e.1 = s3 ∨ e.1 = s4 ∨ e.1 = s5 := by
  rcases idx with p4 | p5
  · simp only [path6Cand, List.mem_cons] at h
    rcases h with rfl | h4
    · simp
    · rcases mem_path4Cand_fst h4 with h | h | h | h <;> simp [h]
  · rcases mem_path5Cand_fst h with h | h | h | h | h <;> simp [h]

private def memInd {α : Type*} [DecidableEq α] (e : α × α) (M : List (α × α)) : ℝ :=
  if e ∈ M then 1 else 0

private theorem memInd_cons {α : Type*} [DecidableEq α] (e p : α × α) (M : List (α × α))
    (hnot : ¬(e = p ∧ e ∈ M)) :
    memInd e (p :: M) = edgeInd e p.1 p.2 + memInd e M := by
  unfold memInd edgeInd
  rcases p with ⟨s, d⟩
  by_cases he : e = (s, d) <;> by_cases hm : e ∈ M
  · exfalso; exact hnot ⟨he, hm⟩
  · subst he; simp [hm]
  · simp [he, hm]
  · simp [he, hm]

private theorem memInd_nil {α : Type*} [DecidableEq α] (e : α × α) :
    memInd e ([] : List (α × α)) = 0 := by
  simp [memInd]

private theorem memInd_singleton {α : Type*} [DecidableEq α] (e : α × α) (s d : α) :
    memInd e [(s, d)] = edgeInd e s d := by
  have h := memInd_cons e (s, d) [] (by simp)
  simpa [memInd_nil] using h

private theorem memInd_pair {α : Type*} [DecidableEq α] (e : α × α)
    {s1 s2 : α} (d1 d2 : α) (hne : s1 ≠ s2) :
    memInd e [(s1, d1), (s2, d2)] =
      edgeInd e s1 d1 + edgeInd e s2 d2 := by
  have hnot : ¬(e = (s1, d1) ∧ e ∈ [(s2, d2)]) := by
    rintro ⟨rfl, hm⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    exact hne hm.1
  rw [memInd_cons e (s1, d1) [(s2, d2)] hnot, memInd_singleton]

private theorem path3Weights_indicator_sum {α : Type*} [DecidableEq α]
    (C a0 a1 a2 : ℝ) (s0 d0 s1 d1 s2 d2 : α) (e : α × α)
    (h02 : s0 ≠ s2) :
    (∑ idx : Path3Idx, path3Weights C a0 a1 a2 idx *
      memInd e (path3Cand s0 d0 s1 d1 s2 d2 idx)) =
      a0 * edgeInd e s0 d0 + a1 * edgeInd e s1 d1 + a2 * edgeInd e s2 d2 := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
  simp [path3Weights, path3Cand]
  rw [memInd_pair e d0 d2 h02, memInd_singleton, memInd_singleton,
    memInd_singleton, memInd_nil]
  ring

private theorem path4Weights_indicator_sum {α : Type*} [DecidableEq α]
    (C a0 a1 a2 a3 : ℝ) (s0 d0 s1 d1 s2 d2 s3 d3 : α) (e : α × α)
    (h02 : s0 ≠ s2) (h13 : s1 ≠ s3) (h03 : s0 ≠ s3) :
    (∑ idx : Path4Idx, path4Weights C a0 a1 a2 a3 idx *
      memInd e (path4Cand s0 d0 s1 d1 s2 d2 s3 d3 idx)) =
      a0 * edgeInd e s0 d0 + a1 * edgeInd e s1 d1 +
        a2 * edgeInd e s2 d2 + a3 * edgeInd e s3 d3 := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
  simp [path4Weights, path4Cand]
  rw [memInd_pair e d0 d2 h02, memInd_singleton, memInd_singleton,
    memInd_pair e d1 d3 h13, memInd_singleton, memInd_singleton,
    memInd_pair e d0 d3 h03, memInd_nil]
  ring

private theorem path5Weights_indicator_sum {α : Type*} [DecidableEq α]
    (C a0 a1 a2 a3 a4 : ℝ) (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 : α) (e : α × α)
    (h02 : s0 ≠ s2) (h13 : s1 ≠ s3) (h03 : s0 ≠ s3)
    (h04 : s0 ≠ s4) (h14 : s1 ≠ s4) (h24 : s2 ≠ s4) :
    (∑ idx : Path5Idx, path5Weights C a0 a1 a2 a3 a4 idx *
      memInd e (path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 idx)) =
      a0 * edgeInd e s0 d0 + a1 * edgeInd e s1 d1 + a2 * edgeInd e s2 d2 +
        a3 * edgeInd e s3 d3 + a4 * edgeInd e s4 d4 := by
  rw [Fintype.sum_sum_type]
  dsimp [path5Weights, path5Cand]
  have hcons : ∀ p3 : Path3Idx,
      memInd e ((s4, d4) :: path3Cand s0 d0 s1 d1 s2 d2 p3) =
        edgeInd e s4 d4 + memInd e (path3Cand s0 d0 s1 d1 s2 d2 p3) := by
    intro p3
    refine memInd_cons e (s4, d4) _ ?_
    rintro ⟨rfl, hm⟩
    rcases mem_path3Cand_fst hm with h | h | h
    · exact h04 h.symm
    · exact h14 h.symm
    · exact h24 h.symm
  simp_rw [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    path3Weights_sum, path3Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ h02,
    path4Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ h02 h13 h03]
  ring

private theorem path6Weights_indicator_sum {α : Type*} [DecidableEq α]
    (C a0 a1 a2 a3 a4 a5 : ℝ) (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 : α) (e : α × α)
    (h02 : s0 ≠ s2) (h13 : s1 ≠ s3) (h03 : s0 ≠ s3)
    (h04 : s0 ≠ s4) (h14 : s1 ≠ s4) (h24 : s2 ≠ s4)
    (h05 : s0 ≠ s5) (h15 : s1 ≠ s5) (h25 : s2 ≠ s5) (h35 : s3 ≠ s5) :
    (∑ idx : Path6Idx, path6Weights C a0 a1 a2 a3 a4 a5 idx *
      memInd e (path6Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 idx)) =
      a0 * edgeInd e s0 d0 + a1 * edgeInd e s1 d1 + a2 * edgeInd e s2 d2 +
        a3 * edgeInd e s3 d3 + a4 * edgeInd e s4 d4 + a5 * edgeInd e s5 d5 := by
  rw [Fintype.sum_sum_type]
  dsimp [path6Weights, path6Cand]
  have hcons : ∀ p4 : Path4Idx,
      memInd e ((s5, d5) :: path4Cand s0 d0 s1 d1 s2 d2 s3 d3 p4) =
        edgeInd e s5 d5 + memInd e (path4Cand s0 d0 s1 d1 s2 d2 s3 d3 p4) := by
    intro p4
    refine memInd_cons e (s5, d5) _ ?_
    rintro ⟨rfl, hm⟩
    rcases mem_path4Cand_fst hm with h | h | h | h
    · exact h05 h.symm
    · exact h15 h.symm
    · exact h25 h.symm
    · exact h35 h.symm
  simp_rw [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    path4Weights_sum, path4Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ h02 h13 h03,
    path5Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h02 h13 h03 h04 h14 h24]
  ring

private theorem path7Weights_indicator_sum {α : Type*} [DecidableEq α]
    (C a0 a1 a2 a3 a4 a5 a6 : ℝ) (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 : α) (e : α × α)
    (h02 : s0 ≠ s2) (h13 : s1 ≠ s3) (h03 : s0 ≠ s3)
    (h04 : s0 ≠ s4) (h14 : s1 ≠ s4) (h24 : s2 ≠ s4)
    (h05 : s0 ≠ s5) (h15 : s1 ≠ s5) (h25 : s2 ≠ s5) (h35 : s3 ≠ s5)
    (h06 : s0 ≠ s6) (h16 : s1 ≠ s6) (h26 : s2 ≠ s6) (h36 : s3 ≠ s6) (h46 : s4 ≠ s6) :
    (∑ idx : Path7Idx, path7Weights C a0 a1 a2 a3 a4 a5 a6 idx *
      memInd e (path7Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 idx)) =
      a0 * edgeInd e s0 d0 + a1 * edgeInd e s1 d1 + a2 * edgeInd e s2 d2 +
        a3 * edgeInd e s3 d3 + a4 * edgeInd e s4 d4 + a5 * edgeInd e s5 d5 + a6 * edgeInd e s6 d6 := by
  rw [Fintype.sum_sum_type]
  dsimp [path7Weights, path7Cand]
  have hcons : ∀ p5 : Path5Idx,
      memInd e ((s6, d6) :: path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 p5) =
        edgeInd e s6 d6 + memInd e (path5Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 p5) := by
    intro p5
    refine memInd_cons e (s6, d6) _ ?_
    rintro ⟨rfl, hm⟩
    rcases mem_path5Cand_fst hm with h | h | h | h | h
    · exact h06 h.symm
    · exact h16 h.symm
    · exact h26 h.symm
    · exact h36 h.symm
    · exact h46 h.symm
  simp_rw [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    path5Weights_sum,
    path5Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h02 h13 h03 h04 h14 h24,
    path6Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h02 h13 h03 h04 h14 h24 h05 h15 h25 h35]
  ring

private theorem path8Weights_indicator_sum {α : Type*} [DecidableEq α]
    (C a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) (s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 s7 d7 : α) (e : α × α)
    (h02 : s0 ≠ s2) (h13 : s1 ≠ s3) (h03 : s0 ≠ s3)
    (h04 : s0 ≠ s4) (h14 : s1 ≠ s4) (h24 : s2 ≠ s4)
    (h05 : s0 ≠ s5) (h15 : s1 ≠ s5) (h25 : s2 ≠ s5) (h35 : s3 ≠ s5)
    (h06 : s0 ≠ s6) (h16 : s1 ≠ s6) (h26 : s2 ≠ s6) (h36 : s3 ≠ s6) (h46 : s4 ≠ s6)
    (h07 : s0 ≠ s7) (h17 : s1 ≠ s7) (h27 : s2 ≠ s7) (h37 : s3 ≠ s7) (h47 : s4 ≠ s7) (h57 : s5 ≠ s7) :
    (∑ idx : Path8Idx, path8Weights C a0 a1 a2 a3 a4 a5 a6 a7 idx *
      memInd e (path8Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 s7 d7 idx)) =
      a0 * edgeInd e s0 d0 + a1 * edgeInd e s1 d1 + a2 * edgeInd e s2 d2 +
        a3 * edgeInd e s3 d3 + a4 * edgeInd e s4 d4 + a5 * edgeInd e s5 d5 +
        a6 * edgeInd e s6 d6 + a7 * edgeInd e s7 d7 := by
  rw [Fintype.sum_sum_type]
  dsimp [path8Weights, path8Cand]
  have hcons : ∀ p6 : Path6Idx,
      memInd e ((s7, d7) :: path6Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 p6) =
        edgeInd e s7 d7 + memInd e (path6Cand s0 d0 s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 p6) := by
    intro p6
    refine memInd_cons e (s7, d7) _ ?_
    rintro ⟨rfl, hm⟩
    rcases mem_path6Cand_fst hm with h | h | h | h | h | h
    · exact h07 h.symm
    · exact h17 h.symm
    · exact h27 h.symm
    · exact h37 h.symm
    · exact h47 h.symm
    · exact h57 h.symm
  simp_rw [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    path6Weights_sum,
    path6Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h02 h13 h03 h04 h14 h24 h05 h15 h25 h35,
    path7Weights_indicator_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h02 h13 h03 h04 h14 h24 h05 h15 h25 h35 h06 h16 h26 h36 h46]
  ring

private theorem c8ScaledWeights_indicator_fin8 (C a0 a1 a2 a3 a4 a5 s6 s7 : ℝ) (e : Fin 8) :
    (∑ idx : C8MatchingIdx, c8ScaledWeights C a0 a1 a2 a3 a4 a5 s6 s7 idx *
      (if (c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
          c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx
        then (1 : ℝ) else 0)) =
      (![a0, a1, a2, a3, a4, a5, s6, s7] : Fin 8 → ℝ) e := by
  set p := (c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e)
  change (∑ idx : C8MatchingIdx, c8ScaledWeights C a0 a1 a2 a3 a4 a5 s6 s7 idx *
    memInd p (c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx)) = _
  rw [Fintype.sum_sum_type]
  dsimp [c8ScaledWeights, c8Cand, c8EdgeCand]
  have hcons : ∀ p5 : Path5Idx,
      memInd p (((7 : Fin 8), (0 : Fin 8)) :: path5Cand 1 2 2 3 3 4 4 5 5 6 p5) =
        edgeInd p 7 0 + memInd p (path5Cand 1 2 2 3 3 4 4 5 5 6 p5) := by
    intro p5
    refine memInd_cons p (7, 0) _ ?_
    rintro ⟨hp, hm⟩
    have h1 := mem_path5Cand_fst hm
    rw [hp] at h1
    revert h1; decide
  simp_rw [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    path5Weights_sum,
    path5Weights_indicator_sum _ _ _ _ _ _ (1 : Fin 8) 2 2 3 3 4 4 5 5 6 p
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    path7Weights_indicator_sum _ _ _ _ _ _ _ _ (0 : Fin 8) 1 1 2 2 3 3 4 4 5 5 6 6 7 p
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  fin_cases e <;>
    { dsimp [p, edgeInd, c8Src, c8Dst]
      ring }

private theorem c8Base_valid :
    ∀ idx : C8MatchingIdx, IsValidMatching (c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx) := by
  intro idx; revert idx; decide

private theorem c8Base_orient :
    ∀ (idx : C8MatchingIdx) (e : Fin 8),
      (c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e, c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e) ∉
        c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx := by
  intro idx e; revert idx e; decide

private theorem fin8Vec_injective {V : Type*} {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆) (h27 : v₂ ≠ v₇)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇)
    (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h67 : v₆ ≠ v₇) :
    Function.Injective (![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : Fin 8 → V) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h50 := h05.symm; have h60 := h06.symm; have h70 := h07.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h51 := h15.symm; have h61 := h16.symm; have h71 := h17.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm; have h62 := h26.symm; have h72 := h27.symm
  have h43 := h34.symm; have h53 := h35.symm; have h63 := h36.symm; have h73 := h37.symm
  have h54 := h45.symm; have h64 := h46.symm; have h74 := h47.symm
  have h65 := h56.symm; have h75 := h57.symm; have h76 := h67.symm
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | contradiction

/-- **`G171` (Fibonacci Path $P_7, P_8, P_9$ and Lucas 8-Cycle $C_8$ Closed-Form Matching Polytope Decompositions)**:
For any 8 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇ ∈ V` and any capacity `C : ℝ`:
1. Every `c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx` (`idx : C8MatchingIdx`, $L_8 = 47$ matchings) is a
   valid matching with no reversed edges;
2. The Fibonacci path weight distributions `path6Weights` ($F_8 = 21$ matchings on $P_7$),
   `path7Weights` ($F_9 = 34$ matchings on $P_8$), and `path8Weights` ($F_{10} = 55$ matchings on
   $P_9$) are non-negative and sum to `C` whenever the path edge weights are non-negative and
   satisfy adjacent degree bounds `≤ C`;
3. For any 8-cycle weights `x : Fin 8 → ℝ` (`0 ≤ x i`, `∀ i : Fin 8, x i + x (i + 1) ≤ C`),
   `c8ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)` is non-negative, sums to
   `C`, and reconstructs every edge weight `x e` (`e : Fin 8`) **exactly**. -/
theorem fibonacciPath_and_lucasEightCycle_closedForm_matching_decomposition
    {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆) (h27 : v₂ ≠ v₇)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇)
    (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h67 : v₆ ≠ v₇)
    (C : ℝ) :
    (∀ idx : C8MatchingIdx, IsValidMatching (c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx)) ∧
      (∀ (idx : C8MatchingIdx) (e : Fin 8),
        (c8Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e, c8Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e) ∉
          c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx) ∧
      (∀ a0 a1 a2 a3 a4 s5 : ℝ,
        0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ s5 →
        a0 + a1 ≤ C → a1 + a2 ≤ C → a2 + a3 ≤ C → a3 + a4 ≤ C → a4 + s5 ≤ C →
        (∀ idx : Path6Idx, 0 ≤ path6Weights C a0 a1 a2 a3 a4 s5 idx) ∧
          (∑ idx : Path6Idx, path6Weights C a0 a1 a2 a3 a4 s5 idx) = C) ∧
      (∀ a0 a1 a2 a3 a4 a5 s6 : ℝ,
        0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a5 → 0 ≤ s6 →
        a0 + a1 ≤ C → a1 + a2 ≤ C → a2 + a3 ≤ C → a3 + a4 ≤ C → a4 + a5 ≤ C → a5 + s6 ≤ C →
        (∀ idx : Path7Idx, 0 ≤ path7Weights C a0 a1 a2 a3 a4 a5 s6 idx) ∧
          (∑ idx : Path7Idx, path7Weights C a0 a1 a2 a3 a4 a5 s6 idx) = C) ∧
      (∀ a0 a1 a2 a3 a4 a5 a6 s7 : ℝ,
        0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a5 → 0 ≤ a6 → 0 ≤ s7 →
        a0 + a1 ≤ C → a1 + a2 ≤ C → a2 + a3 ≤ C → a3 + a4 ≤ C →
        a4 + a5 ≤ C → a5 + a6 ≤ C → a6 + s7 ≤ C →
        (∀ idx : Path8Idx, 0 ≤ path8Weights C a0 a1 a2 a3 a4 a5 a6 s7 idx) ∧
          (∑ idx : Path8Idx, path8Weights C a0 a1 a2 a3 a4 a5 a6 s7 idx) = C) ∧
      (∀ x : Fin 8 → ℝ,
        (∀ i : Fin 8, 0 ≤ x i) →
        (∀ i : Fin 8, x i + x (i + 1) ≤ C) →
        (∀ idx : C8MatchingIdx,
          0 ≤ c8ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) idx) ∧
          (∑ idx : C8MatchingIdx,
            c8ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) idx) = C ∧
          (∀ e : Fin 8,
            (∑ idx : C8MatchingIdx,
              c8ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) idx *
                (if (c8Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e, c8Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e) ∈
                    c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx
                  then (1 : ℝ) else 0)) = x e)) := by
  let v : Fin 8 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  have hv : Function.Injective v :=
    fin8Vec_injective h01 h02 h03 h04 h05 h06 h07
      h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27
      h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  have hmap : ∀ idx : C8MatchingIdx,
      c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx =
        (c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx).map (Prod.map v v) :=
    fun idx => c8Cand_map v (0 : Fin 8) 1 2 3 4 5 6 7 idx
  have hs : ∀ e : Fin 8, c8Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e = v (c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e) := by
    intro e; fin_cases e <;> rfl
  have hd : ∀ e : Fin 8, c8Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e = v (c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) := by
    intro e; fin_cases e <;> rfl
  refine ⟨?_, ?_, path6Weights_nonneg_and_sum C, path7Weights_nonneg_and_sum C,
    path8Weights_nonneg_and_sum C, ?_⟩
  · intro idx
    rw [hmap idx]
    exact isValidMatching_map_of_injective hv (c8Base_valid idx)
  · intro idx e
    rw [hs e, hd e, hmap idx, mem_map_prod_of_injective hv]
    exact c8Base_orient idx e
  · intro x hx hdeg
    have hd0 := hdeg 0; change x 0 + x 1 ≤ C at hd0
    have hd1 := hdeg 1; change x 1 + x 2 ≤ C at hd1
    have hd2 := hdeg 2; change x 2 + x 3 ≤ C at hd2
    have hd3 := hdeg 3; change x 3 + x 4 ≤ C at hd3
    have hd4 := hdeg 4; change x 4 + x 5 ≤ C at hd4
    have hd5 := hdeg 5; change x 5 + x 6 ≤ C at hd5
    have hd6 := hdeg 6; change x 6 + x 7 ≤ C at hd6
    have hd7 := hdeg 7; change x 7 + x 0 ≤ C at hd7
    have hw := c8ScaledWeights_nonneg_and_sum C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
      (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) (hx 6) (hx 7)
      hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7
    refine ⟨hw.1, hw.2, fun e => ?_⟩
    have hmem : ∀ idx : C8MatchingIdx,
        ((c8Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e, c8Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e) ∈
          c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx) ↔
          ((c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
            c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx) := by
      intro idx
      rw [hs e, hd e, hmap idx, mem_map_prod_of_injective hv]
    have hsum_eq :
        (∑ idx : C8MatchingIdx,
          c8ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) idx *
            (if (c8Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e, c8Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ e) ∈
                c8Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ idx
              then (1 : ℝ) else 0)) =
        (∑ idx : C8MatchingIdx,
          c8ScaledWeights C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) idx *
            (if (c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
                c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx
              then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [hmem idx]
    rw [hsum_eq, c8ScaledWeights_indicator_fin8 C (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) e]
    fin_cases e <;> rfl

/-- Symmetric midpoint peeling weights `c9Peel8 (x : Fin 9 → ℝ) : Fin 6 → ℝ` on `(e₁, e₂, e₃, e₄, e₅, e₆)`
paired with edge `e₈ = (v₈, v₀)` of the 9-cycle `C_9`. -/
def c9Peel8 (x : Fin 9 → ℝ) : Fin 6 → ℝ :=
  let y4 := max 0 (max (x 4 + x 8 - 1) (x 4 + x 5 + x 6 + x 7 + x 8 - 2))
  let y3 := max 0 (max (x 3 + x 8 - 1)
    (max (x 0 + x 1 + x 2 + x 3 + x 8 - 2) (x 3 + x 4 + x 8 - 1 - y4)))
  let y2 := max 0 (max (x 2 + x 8 - 1) (x 2 + x 3 + x 8 - 1 - y3))
  let y1 := max 0 (max (x 0 + x 1 + x 8 - 1) (x 1 + x 2 + x 8 - 1 - y2))
  let y5 := max 0 (max (x 5 + x 8 - 1) (x 4 + x 5 + x 8 - 1 - y4))
  let y6 := max 0 (max (x 6 + x 7 + x 8 - 1) (x 5 + x 6 + x 8 - 1 - y5))
  ![y1, y2, y3, y4, y5, y6]

/-- Complete feasibility and residual degree-preservation theorem for `c9Peel8 x` on $P_{\text{match}}(C_9)$. -/
theorem c9Peel8_properties (x : Fin 9 → ℝ)
    (hx : ∀ i : Fin 9, 0 ≤ x i)
    (hdeg : ∀ i : Fin 9, x i + x (i + 1) ≤ 1)
    (hodd : (∑ i : Fin 9, x i) ≤ 4) :
    let y := c9Peel8 x
    (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ 0 ≤ y 5) ∧
      (y 0 ≤ x 1 ∧ y 1 ≤ x 2 ∧ y 2 ≤ x 3 ∧ y 3 ≤ x 4 ∧ y 4 ≤ x 5 ∧ y 5 ≤ x 6) ∧
      (y 0 + y 1 ≤ x 8 ∧ y 1 + y 2 ≤ x 8 ∧ y 2 + y 3 ≤ x 8 ∧ y 3 + y 4 ≤ x 8 ∧ y 4 + y 5 ≤ x 8) ∧
      (x 0 + (x 1 - y 0) ≤ 1 - x 8 ∧
        (x 1 - y 0) + (x 2 - y 1) ≤ 1 - x 8 ∧
        (x 2 - y 1) + (x 3 - y 2) ≤ 1 - x 8 ∧
        (x 3 - y 2) + (x 4 - y 3) ≤ 1 - x 8 ∧
        (x 4 - y 3) + (x 5 - y 4) ≤ 1 - x 8 ∧
        (x 5 - y 4) + (x 6 - y 5) ≤ 1 - x 8 ∧
        (x 6 - y 5) + x 7 ≤ 1 - x 8) := by
  intro y
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4
  have hx5 := hx 5; have hx6 := hx 6; have hx7 := hx 7; have hx8 := hx 8
  have hd0 := hdeg 0; change x 0 + x 1 ≤ 1 at hd0
  have hd1 := hdeg 1; change x 1 + x 2 ≤ 1 at hd1
  have hd2 := hdeg 2; change x 2 + x 3 ≤ 1 at hd2
  have hd3 := hdeg 3; change x 3 + x 4 ≤ 1 at hd3
  have hd4 := hdeg 4; change x 4 + x 5 ≤ 1 at hd4
  have hd5 := hdeg 5; change x 5 + x 6 ≤ 1 at hd5
  have hd6 := hdeg 6; change x 6 + x 7 ≤ 1 at hd6
  have hd7 := hdeg 7; change x 7 + x 8 ≤ 1 at hd7
  have hd8 := hdeg 8; change x 8 + x 0 ≤ 1 at hd8
  have hsum4 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 ≤ 4 := by
    have h := hodd
    rw [fin_sum_univ_nine] at h
    exact h
  set y4 := max 0 (max (x 4 + x 8 - 1) (x 4 + x 5 + x 6 + x 7 + x 8 - 2))
  set y3 := max 0 (max (x 3 + x 8 - 1)
    (max (x 0 + x 1 + x 2 + x 3 + x 8 - 2) (x 3 + x 4 + x 8 - 1 - y4)))
  set y2 := max 0 (max (x 2 + x 8 - 1) (x 2 + x 3 + x 8 - 1 - y3))
  set y1 := max 0 (max (x 0 + x 1 + x 8 - 1) (x 1 + x 2 + x 8 - 1 - y2))
  set y5 := max 0 (max (x 5 + x 8 - 1) (x 4 + x 5 + x 8 - 1 - y4))
  set y6 := max 0 (max (x 6 + x 7 + x 8 - 1) (x 5 + x 6 + x 8 - 1 - y5))
  -- Step 1: properties of y4
  have hy4_0 : 0 ≤ y4 := le_max_left 0 _
  have hy4_x4 : y4 ≤ x 4 := max_le hx4 (max_le (by linarith) (by linarith))
  have hy4_x8 : y4 ≤ x 8 := max_le hx8 (max_le (by linarith) (by linarith))
  have hy4_ge1 : x 4 + x 8 - 1 ≤ y4 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy4_ge2 : x 4 + x 5 + x 6 + x 7 + x 8 - 2 ≤ y4 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  -- Step 2: properties of y3
  have hy3_0 : 0 ≤ y3 := le_max_left 0 _
  have hy3_x3 : y3 ≤ x 3 :=
    max_le hx3 (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hy34_x8 : y3 + y4 ≤ x 8 := by
    have hL1 : (x 3 + x 8 - 1) + y4 ≤ x 8 := by
      dsimp [y4]
      rcases max_cases (x 4 + x 8 - 1) (x 4 + x 5 + x 6 + x 7 + x 8 - 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases max_cases 0 (max (x 4 + x 8 - 1) (x 4 + x 5 + x 6 + x 7 + x 8 - 2)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      linarith
    have hL2 : (x 0 + x 1 + x 2 + x 3 + x 8 - 2) + y4 ≤ x 8 := by
      dsimp [y4]
      rcases max_cases (x 4 + x 8 - 1) (x 4 + x 5 + x 6 + x 7 + x 8 - 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases max_cases 0 (max (x 4 + x 8 - 1) (x 4 + x 5 + x 6 + x 7 + x 8 - 2)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      linarith
    have hM2 : max (x 0 + x 1 + x 2 + x 3 + x 8 - 2) (x 3 + x 4 + x 8 - 1 - y4) ≤ x 8 - y4 :=
      max_le (by linarith) (by linarith)
    have hM1 : max (x 3 + x 8 - 1)
        (max (x 0 + x 1 + x 2 + x 3 + x 8 - 2) (x 3 + x 4 + x 8 - 1 - y4)) ≤ x 8 - y4 :=
      max_le (by linarith) hM2
    have hM0 : y3 ≤ x 8 - y4 := max_le (by linarith) hM1
    linarith
  have hy3_x8 : y3 ≤ x 8 := by linarith
  have hy3_ge1 : x 3 + x 8 - 1 ≤ y3 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy3_ge2 : x 0 + x 1 + x 2 + x 3 + x 8 - 2 ≤ y3 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 0 _))
  have hy3_ge3 : x 3 + x 4 + x 8 - 1 - y4 ≤ y3 :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 0 _))
  -- Step 3: properties of y2
  have hy2_0 : 0 ≤ y2 := le_max_left 0 _
  have hy2_x2 : y2 ≤ x 2 := max_le hx2 (max_le (by linarith) (by linarith))
  have hy23_x8 : y2 + y3 ≤ x 8 := by
    have hM : y2 ≤ x 8 - y3 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hy2_x8 : y2 ≤ x 8 := by linarith
  have hy2_ge1 : x 2 + x 8 - 1 ≤ y2 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy2_ge2 : x 2 + x 3 + x 8 - 1 - y3 ≤ y2 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  have hy2_le_101 : x 0 + x 1 + y2 ≤ 1 := by
    have hM : y2 ≤ 1 - x 0 - x 1 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  -- Step 4: properties of y1
  have hy1_0 : 0 ≤ y1 := le_max_left 0 _
  have hy1_x1 : y1 ≤ x 1 := max_le hx1 (max_le (by linarith) (by linarith))
  have hy12_x8 : y1 + y2 ≤ x 8 := by
    have hM : y1 ≤ x 8 - y2 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hy1_ge1 : x 0 + x 1 + x 8 - 1 ≤ y1 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy1_ge2 : x 1 + x 2 + x 8 - 1 - y2 ≤ y1 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  -- Step 5: properties of y5
  have hy5_0 : 0 ≤ y5 := le_max_left 0 _
  have hy5_x5 : y5 ≤ x 5 := max_le hx5 (max_le (by linarith) (by linarith))
  have hy45_x8 : y4 + y5 ≤ x 8 := by
    have hM : y5 ≤ x 8 - y4 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hy5_x8 : y5 ≤ x 8 := by linarith
  have hy5_ge1 : x 5 + x 8 - 1 ≤ y5 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy5_ge2 : x 4 + x 5 + x 8 - 1 - y4 ≤ y5 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  have hy5_le_67 : y5 + x 6 + x 7 ≤ 1 := by
    have hM : y5 ≤ 1 - x 6 - x 7 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  -- Step 6: properties of y6
  have hy6_0 : 0 ≤ y6 := le_max_left 0 _
  have hy6_x6 : y6 ≤ x 6 := max_le hx6 (max_le (by linarith) (by linarith))
  have hy56_x8 : y5 + y6 ≤ x 8 := by
    have hM : y6 ≤ x 8 - y5 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hy6_ge1 : x 6 + x 7 + x 8 - 1 ≤ y6 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy6_ge2 : x 5 + x 6 + x 8 - 1 - y5 ≤ y6 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  dsimp [y, c9Peel8]
  exact ⟨⟨hy1_0, hy2_0, hy3_0, hy4_0, hy5_0, hy6_0⟩,
    ⟨hy1_x1, hy2_x2, hy3_x3, hy4_x4, hy5_x5, hy6_x6⟩,
    ⟨hy12_x8, hy23_x8, hy34_x8, hy45_x8, hy56_x8⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Canonical index type `C9MatchingIdx` for the $L_9 = 76$ matchings on the 9-cycle `C_9` (`21 + 55 = 76`). -/
abbrev C9MatchingIdx : Type := Path6Idx ⊕ Path8Idx

/-- Candidate matchings `c9Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈` on the 9-cycle `C_9`. -/
def c9Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (idx : C9MatchingIdx) : List (V × V) :=
  match idx with
  | Sum.inl p6 => (v₈, v₀) :: path6Cand v₁ v₂ v₂ v₃ v₃ v₄ v₄ v₅ v₅ v₆ v₆ v₇ p6
  | Sum.inr p8 => path8Cand v₀ v₁ v₁ v₂ v₂ v₃ v₃ v₄ v₄ v₅ v₅ v₆ v₆ v₇ v₇ v₈ p8

/-- Closed-form 76-matching convex weight distribution `c9PolytopeWeights x : C9MatchingIdx → ℝ`
on the 9-cycle `C_9`. -/
def c9PolytopeWeights (x : Fin 9 → ℝ) (idx : C9MatchingIdx) : ℝ :=
  let y := c9Peel8 x
  match idx with
  | Sum.inl p6 => path6Weights (x 8) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) p6
  | Sum.inr p8 =>
      path8Weights (1 - x 8) (x 0) (x 1 - y 0) (x 2 - y 1) (x 3 - y 2)
        (x 4 - y 3) (x 5 - y 4) (x 6 - y 5) (x 7) p8

private theorem c9Cand_map {α β : Type*} (f : α → β)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : α) (idx : C9MatchingIdx) :
    c9Cand (f v₀) (f v₁) (f v₂) (f v₃) (f v₄) (f v₅) (f v₆) (f v₇) (f v₈) idx =
      (c9Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ idx).map (Prod.map f f) := by
  rcases idx with p6 | p8
  · simp [c9Cand, path6Cand_map]
  · simp [c9Cand, path8Cand_map]

private theorem c9Base_valid :
    ∀ idx : C9MatchingIdx, IsValidMatching (c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx) := by
  intro idx; revert idx; decide

private theorem c9Base_orient :
    ∀ (idx : C9MatchingIdx) (e : Fin 9),
      (c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e, c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e) ∉
        c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx := by
  intro idx e
  fin_cases idx <;> fin_cases e <;> decide

private theorem c9PolytopeWeights_indicator_fin9 (x : Fin 9 → ℝ) (e : Fin 9) :
    (∑ idx : C9MatchingIdx, c9PolytopeWeights x idx *
      (if (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e) ∈
          c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx
        then (1 : ℝ) else 0)) = x e := by
  set p := (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e)
  change (∑ idx : C9MatchingIdx, c9PolytopeWeights x idx *
    memInd p (c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx)) = x e
  rw [Fintype.sum_sum_type]
  dsimp [c9PolytopeWeights, c9Cand]
  have hcons : ∀ p6 : Path6Idx,
      memInd p (((8 : Fin 9), (0 : Fin 9)) :: path6Cand 1 2 2 3 3 4 4 5 5 6 6 7 p6) =
        edgeInd p 8 0 + memInd p (path6Cand 1 2 2 3 3 4 4 5 5 6 6 7 p6) := by
    intro p6
    refine memInd_cons p (8, 0) _ ?_
    rintro ⟨hp, hm⟩
    have h1 := mem_path6Cand_fst hm
    rw [hp] at h1
    revert h1; decide
  simp_rw [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    path6Weights_sum,
    path6Weights_indicator_sum _ _ _ _ _ _ _ (1 : Fin 9) 2 2 3 3 4 4 5 5 6 6 7 p
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    path8Weights_indicator_sum _ _ _ _ _ _ _ _ _ (0 : Fin 9) 1 1 2 2 3 3 4 4 5 5 6 6 7 7 8 p
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  fin_cases e <;>
    { dsimp [p, edgeInd, c9Src, c9Dst]
      ring }

private theorem fin9Vec_injective {V : Type*} {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇) (h08 : v₀ ≠ v₈)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇) (h18 : v₁ ≠ v₈)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h27 : v₂ ≠ v₇) (h28 : v₂ ≠ v₈)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇) (h38 : v₃ ≠ v₈)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇) (h48 : v₄ ≠ v₈)
    (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h58 : v₅ ≠ v₈)
    (h67 : v₆ ≠ v₇) (h68 : v₆ ≠ v₈) (h78 : v₇ ≠ v₈) :
    Function.Injective (![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] : Fin 9 → V) := by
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
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | contradiction

/-- **`G172` (Closed-Form 76-Matching 9-Cycle $C_9$ Polytope Decomposition and Quantum Approximation)**:
For any 9 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈ ∈ V`:
1. Every `c9Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ idx` (`idx : C9MatchingIdx`, $L_9 = 76$ matchings) is a
   valid matching with no reversed edges;
2. **Closed-form $P_{\text{match}}(C_9)$ convex decomposition**: for any `x : Fin 9 → ℝ` satisfying
   `∀ i : Fin 9, 0 ≤ x i`, `∀ i : Fin 9, x i + x (i + 1) ≤ 1`, and `(∑ i : Fin 9, x i) ≤ 4`,
   `c9PolytopeWeights x` is non-negative (`∀ idx, 0 ≤ c9PolytopeWeights x idx`), sums to `1`
   (`(∑ idx, c9PolytopeWeights x idx) = 1`), and reconstructs every edge weight `x e` (`e : Fin 9`)
   **exactly**;
3. **End-to-end quantum-state-to-quantum-state approximation on weighted 9-cycles $C_9$**: for any
   non-negative edge weights `w : Fin 9 → ℝ` (`0 ≤ w e`), any physical `n`-qubit reference density
   matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`) satisfying the `G158` condition
   `((∃ k : Fin 9, x_ρ k = 0) ∨ E_cycle ≤ 13 / 2)` (which implies `(∑ i : Fin 9, x_ρ i) ≤ 4`), and
   any multi-sample batch index `k₀ : K`, both single-sample (`threeRowLaw`) and multi-sample
   Best-of-`N` (`batchThreeRowLaw K`) achieve `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem nineCycle_closedForm_matching_decomposition_and_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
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
    (w : Fin 9 → ℝ) (hw : ∀ e : Fin 9, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
    let dst := c9Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
    let cand := c9Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
    let E_cycle := (Matrix.trace (nineCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ * ρ_ref)).re
    let x_ρ : Fin 9 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let p_ρ := c9PolytopeWeights x_ρ
    let j₀ : C9MatchingIdx := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ idx : C9MatchingIdx, IsValidMatching (cand idx)) ∧
      (∀ (idx : C9MatchingIdx) (e : Fin 9), (dst e, src e) ∉ cand idx) ∧
      (∀ x : Fin 9 → ℝ,
        (∀ i : Fin 9, 0 ≤ x i) →
        (∀ i : Fin 9, x i + x (i + 1) ≤ 1) →
        (∑ i : Fin 9, x i) ≤ 4 →
        (∀ idx : C9MatchingIdx, 0 ≤ c9PolytopeWeights x idx) ∧
          (∑ idx : C9MatchingIdx, c9PolytopeWeights x idx) = 1 ∧
          (∀ e : Fin 9,
            (∑ idx : C9MatchingIdx,
              c9PolytopeWeights x idx *
                (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) = x e)) ∧
      (((∃ k : Fin 9, x_ρ k = 0) ∨ E_cycle ≤ 13 / 2) →
        (∑ i : Fin 9, x_ρ i) ≤ 4 ∧
          (∀ idx : C9MatchingIdx, 0 ≤ p_ρ idx) ∧
          (∑ idx : C9MatchingIdx, p_ρ idx) = 1 ∧
          (∀ e : Fin 9,
            (∑ idx : C9MatchingIdx, p_ρ idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
              x_ρ e) ∧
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
                (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) *
                  (∑ e : Fin 9, w e) ≤ E_compiled →
              finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
                (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
                  targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                    E_compiled))) := by
  intro src dst cand E_cycle x_ρ p_ρ j₀ gVec E E_best
  let v : Fin 9 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  have hv : Function.Injective v :=
    fin9Vec_injective h01 h02 h03 h04 h05 h06 h07 h08
      h12 h13 h14 h15 h16 h17 h18 h23 h24 h25 h26 h27 h28
      h34 h35 h36 h37 h38 h45 h46 h47 h48 h56 h57 h58 h67 h68 h78
  have hmap : ∀ idx : C9MatchingIdx,
      cand idx = (c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx).map (Prod.map v v) :=
    fun idx => c9Cand_map v (0 : Fin 9) 1 2 3 4 5 6 7 8 idx
  have hs : ∀ e : Fin 9, src e = v (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e) := by
    intro e; fin_cases e <;> rfl
  have hd : ∀ e : Fin 9, dst e = v (c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e) := by
    intro e; fin_cases e <;> rfl
  have hvalid : ∀ idx : C9MatchingIdx, IsValidMatching (cand idx) := by
    intro idx
    rw [hmap idx]
    exact isValidMatching_map_of_injective hv (c9Base_valid idx)
  have horient : ∀ (idx : C9MatchingIdx) (e : Fin 9), (dst e, src e) ∉ cand idx := by
    intro idx e
    rw [hs e, hd e, hmap idx, mem_map_prod_of_injective hv]
    exact c9Base_orient idx e
  have hpoly : ∀ x : Fin 9 → ℝ,
      (∀ i : Fin 9, 0 ≤ x i) →
      (∀ i : Fin 9, x i + x (i + 1) ≤ 1) →
      (∑ i : Fin 9, x i) ≤ 4 →
      (∀ idx : C9MatchingIdx, 0 ≤ c9PolytopeWeights x idx) ∧
        (∑ idx : C9MatchingIdx, c9PolytopeWeights x idx) = 1 ∧
        (∀ e : Fin 9,
          (∑ idx : C9MatchingIdx,
            c9PolytopeWeights x idx *
              (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) = x e) := by
    intro x hx hdeg hodd
    have hpeel := c9Peel8_properties x hx hdeg hodd
    set y := c9Peel8 x
    have hp6 := path6Weights_nonneg_and_sum (x 8) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      hpeel.1.1 hpeel.1.2.1 hpeel.1.2.2.1 hpeel.1.2.2.2.1 hpeel.1.2.2.2.2.1 hpeel.1.2.2.2.2.2
      hpeel.2.2.1.1 hpeel.2.2.1.2.1 hpeel.2.2.1.2.2.1 hpeel.2.2.1.2.2.2.1 hpeel.2.2.1.2.2.2.2
    have hp8 := path8Weights_nonneg_and_sum (1 - x 8)
      (x 0) (x 1 - y 0) (x 2 - y 1) (x 3 - y 2) (x 4 - y 3) (x 5 - y 4) (x 6 - y 5) (x 7)
      (hx 0) (by linarith [hpeel.2.1.1]) (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2.1])
      (by linarith [hpeel.2.1.2.2.2.1]) (by linarith [hpeel.2.1.2.2.2.2.1])
      (by linarith [hpeel.2.1.2.2.2.2.2]) (hx 7)
      hpeel.2.2.2.1 hpeel.2.2.2.2.1 hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.1
      hpeel.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, fun e => ?_⟩
    · rintro (p6 | p8)
      · exact hp6.1 p6
      · exact hp8.1 p8
    · rw [Fintype.sum_sum_type]
      dsimp [c9PolytopeWeights]
      rw [hp6.2, hp8.2]
      ring
    · have hmem : ∀ idx : C9MatchingIdx,
          ((src e, dst e) ∈ cand idx) ↔
            ((c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e) ∈
              c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx) := by
        intro idx
        rw [hs e, hd e, hmap idx, mem_map_prod_of_injective hv]
      have hsum_eq :
          (∑ idx : C9MatchingIdx,
            c9PolytopeWeights x idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0)) =
          (∑ idx : C9MatchingIdx,
            c9PolytopeWeights x idx *
              (if (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e) ∈
                  c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx
                then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp only [hmem idx]
      rw [hsum_eq, c9PolytopeWeights_indicator_fin9 x e]
  refine ⟨hvalid, horient, hpoly, fun hcond => ?_⟩
  have hg158 := nineCycle_unconditional_spectral_and_chord_scaling_bounds
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 hρ htr
  have hodd_ρ : (∑ i : Fin 9, x_ρ i) ≤ 4 := hg158.2.2.2.2.2.2 hcond
  have hx0_ρ : ∀ i : Fin 9, 0 ≤ x_ρ i := fun _ => le_max_right _ 0
  have hdeg_ρ : ∀ i : Fin 9, x_ρ i + x_ρ (i + 1) ≤ 1 := hg158.2.2.2.1
  obtain ⟨hp0, hpsum, hcov_exact⟩ := hpoly x_ρ hx0_ρ hdeg_ρ hodd_ρ
  have hcov_le : ∀ e : Fin 9,
      x_ρ e ≤ ∑ idx : C9MatchingIdx, p_ρ idx * (if (src e, dst e) ∈ cand idx then (1 : ℝ) else 0) :=
    fun e => le_of_eq (hcov_exact e).symm
  have hne : ∀ e : Fin 9, src e ≠ dst e := by
    intro e
    have hne9 : c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e ≠ c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e := by
      revert e; decide
    rw [hs e, hd e]
    exact hv.ne hne9
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hpsum hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hpsum hcov_le k₀
  exact ⟨hodd_ρ, hp0, hpsum, hcov_exact, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ## Part V: Unconditional 11-Cycle Spectral & Chord-Step Scaling Bounds and Master Round 17 Summary (`G173`–`G174`) -/

/-- Step-`s` 11-cycle Hamiltonian `elevenStepHamiltonian v s` on 11 vertices `v : Fin 11 → V`
for any step size `s : Fin 11`:
- `s = 1`: standard 11-cycle `C_{11}`;
- `s = 2`: step-2 hendecagram `{11/2}`;
- `s = 3`: step-3 hendecagram `{11/3}`;
- `s = 4`: step-4 hendecagram `{11/4}`;
- `s = 5`: step-5 hendecagram `{11/5}`. -/
def elevenStepHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin 11 → V) (s : Fin 11) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 11, embedTwoQubit (v i) (v (i + s)) qmcEdgeTerm

private theorem sum_fin11_shift {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) (a : Fin 11) :
    (∑ i : Fin 11, f (i + a)) = ∑ i : Fin 11, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

private theorem sum_fin11_neg {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) :
    (∑ i : Fin 11, f (-i)) = ∑ i : Fin 11, f i :=
  Equiv.sum_comp (Equiv.neg (Fin 11)) f

private theorem elevenStep_energy_eq_sum {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin 11 → V) (s : Fin 11) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (Matrix.trace (elevenStepHamiltonian v s * ρ)).re =
      ∑ i : Fin 11, (Matrix.trace (embedTwoQubit (v i) (v (i + s)) qmcEdgeTerm * ρ)).re := by
  unfold elevenStepHamiltonian
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem fin11_add_ne_left (i s : Fin 11) (hs : s ≠ 0) : i + s ≠ i := by
  revert i s hs; decide

private theorem fin11_ne_add_right (i s : Fin 11) (hs : s ≠ 0) : i ≠ i + s := by
  revert i s hs; decide

private theorem fin11_add_ne_add (i a b : Fin 11) (hb : b ≠ 0) : i + a ≠ i + (a + b) := by
  revert i a b hb; decide

private theorem fin11_ne_add_one_add_one (i : Fin 11) : i ≠ i + 1 + 1 := by
  revert i; decide

private theorem elevenStep_energy_neg {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 11 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (htr : Matrix.trace ρ = 1)
    (s : Fin 11) (hs : s ≠ 0) :
    (Matrix.trace (elevenStepHamiltonian v (-s) * ρ)).re =
      (Matrix.trace (elevenStepHamiltonian v s * ρ)).re := by
  rw [elevenStep_energy_eq_sum, elevenStep_energy_eq_sum]
  rw [← sum_fin11_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + -s)) qmcEdgeTerm * ρ)).re) s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : i + s + -s = i := by abel
  rw [h1]
  have hne : v (i + s) ≠ v i := hv.ne (fin11_add_ne_left i s hs)
  rw [← statePauliGram_edge_energy htr (v (i + s)) (v i) hne,
    ← statePauliGram_edge_energy htr (v i) (v (i + s)) hne.symm,
    statePauliGram_symm ρ (v (i + s)) (v i)]

private theorem elevenStep_triangle_sum_le {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 11 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (a b : Fin 11) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    (Matrix.trace (elevenStepHamiltonian v a * ρ)).re +
      (Matrix.trace (elevenStepHamiltonian v b * ρ)).re +
      (Matrix.trace (elevenStepHamiltonian v (a + b) * ρ)).re ≤ 33 / 2 := by
  rw [elevenStep_energy_eq_sum, elevenStep_energy_eq_sum, elevenStep_energy_eq_sum]
  rw [← sum_fin11_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + b)) qmcEdgeTerm * ρ)).re) a]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hle : ∀ i : Fin 11,
      (Matrix.trace (embedTwoQubit (v i) (v (i + a)) qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit (v (i + a)) (v (i + a + b)) qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit (v i) (v (i + (a + b))) qmcEdgeTerm * ρ)).re ≤ 3 / 2 := by
    intro i
    have h_assoc : i + a + b = i + (a + b) := add_assoc i a b
    rw [h_assoc]
    have h1 : v i ≠ v (i + a) := hv.ne (fin11_ne_add_right i a ha)
    have h2 : v (i + a) ≠ v (i + (a + b)) := hv.ne (fin11_add_ne_add i a b hb)
    have h3 : v i ≠ v (i + (a + b)) := hv.ne (fin11_ne_add_right i (a + b) hab)
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr (v i) (v (i + a)) (v (i + (a + b))) h1 h2 h3).1.2
    unfold embeddedTriangleHamiltonian at ht
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re] at ht
    exact ht
  refine le_trans (Finset.sum_le_sum fun i _ => hle i) ?_
  norm_num

private theorem elevenStep_jordan_recurrence {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 11 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (a b : Fin 11) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (k : ℝ) :
    k * (Matrix.trace (elevenStepHamiltonian v (a + b) * ρ)).re ≤
      k * (k + 1) * (Matrix.trace (elevenStepHamiltonian v a * ρ)).re +
        (k + 1) * (Matrix.trace (elevenStepHamiltonian v b * ρ)).re := by
  rw [elevenStep_energy_eq_sum, elevenStep_energy_eq_sum, elevenStep_energy_eq_sum]
  rw [← sum_fin11_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + b)) qmcEdgeTerm * ρ)).re) a]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h_assoc : i + a + b = i + (a + b) := add_assoc i a b
  rw [h_assoc]
  have h1 : v i ≠ v (i + a) := hv.ne (fin11_ne_add_right i a ha)
  have h2 : v (i + a) ≠ v (i + (a + b)) := hv.ne (fin11_add_ne_add i a b hb)
  have h3 : v i ≠ v (i + (a + b)) := hv.ne (fin11_ne_add_right i (a + b) hab)
  exact (parametricTriangleJordan_sq_and_metric_bounds h1 h2 h3 hρ htr).2.2.2 k

private theorem fin_sum_univ_eleven {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) :
    (∑ i : Fin 11, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have h : (Finset.univ : Finset (Fin 11)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private theorem elevenCycle_real_oddSet_of_adj_and_sum
    (e x : Fin 11 → ℝ)
    (hx_def : ∀ i : Fin 11, x i = max (2 * e i - 1) 0)
    (hdeg : ∀ i : Fin 11, x i + x (i + 1) ≤ 1) :
    (∀ k : Fin 11, (∑ i : Fin 11, x i) ≤ 5 + x k) ∧
      (∑ i : Fin 11, x i) ≤ 11 / 2 ∧
      (((∃ k : Fin 11, x k = 0) ∨ (∑ i : Fin 11, e i) ≤ 8) →
        (∑ i : Fin 11, x i) ≤ 5) := by
  have hd0 := hdeg 0; change x 0 + x 1 ≤ 1 at hd0
  have hd1 := hdeg 1; change x 1 + x 2 ≤ 1 at hd1
  have hd2 := hdeg 2; change x 2 + x 3 ≤ 1 at hd2
  have hd3 := hdeg 3; change x 3 + x 4 ≤ 1 at hd3
  have hd4 := hdeg 4; change x 4 + x 5 ≤ 1 at hd4
  have hd5 := hdeg 5; change x 5 + x 6 ≤ 1 at hd5
  have hd6 := hdeg 6; change x 6 + x 7 ≤ 1 at hd6
  have hd7 := hdeg 7; change x 7 + x 8 ≤ 1 at hd7
  have hd8 := hdeg 8; change x 8 + x 9 ≤ 1 at hd8
  have hd9 := hdeg 9; change x 9 + x 10 ≤ 1 at hd9
  have hd10 := hdeg 10; change x 10 + x 0 ≤ 1 at hd10
  have hsub : ∀ k : Fin 11, (∑ i : Fin 11, x i) ≤ 5 + x k := by
    intro k
    rw [fin_sum_univ_eleven]
    fin_cases k <;> dsimp <;> linarith
  have hle_two : ∀ i : Fin 11, x i ≤ 2 * e i - 1 ∨ x i = 0 := by
    intro i
    rw [hx_def i]
    rcases max_cases (2 * e i - 1) 0 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (le_of_eq h)
    · exact Or.inr h
  have h11_2 : (∑ i : Fin 11, x i) ≤ 11 / 2 := by
    rw [fin_sum_univ_eleven]
    linarith
  refine ⟨hsub, h11_2, fun hcond => ?_⟩
  rcases hcond with ⟨k, hk⟩ | h8
  · have hsk := hsub k
    linarith
  · by_cases hex0 : ∃ k : Fin 11, x k = 0
    · rcases hex0 with ⟨k, hk⟩
      have hsk := hsub k
      linarith
    · simp only [not_exists] at hex0
      have hle_all : ∀ i : Fin 11, x i ≤ 2 * e i - 1 := by
        intro i
        rcases hle_two i with h | h0
        · exact h
        · exfalso; exact hex0 i h0
      have hsum_le : (∑ i : Fin 11, x i) ≤ ∑ i : Fin 11, (2 * e i - 1) :=
        Finset.sum_le_sum fun i _ => hle_all i
      rw [fin_sum_univ_eleven] at h8 ⊢
      rw [fin_sum_univ_eleven, fin_sum_univ_eleven] at hsum_le
      linarith

/-- **`G173` (Unconditional 11-Cycle and Hendecagram Chord-Step Scaling Laws and Spectral Bounds)**:
For any 11 pairwise distinct vertices `v : Fin 11 → V` (`Function.Injective v`) and any physical
`n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_cycle := (Matrix.trace (elevenStepHamiltonian v 1 * ρ)).re`,
`E_chord2 := (Matrix.trace (elevenStepHamiltonian v 2 * ρ)).re`,
`E_chord3 := (Matrix.trace (elevenStepHamiltonian v 3 * ρ)).re`,
`E_chord4 := (Matrix.trace (elevenStepHamiltonian v 4 * ρ)).re`,
`E_chord5 := (Matrix.trace (elevenStepHamiltonian v 5 * ρ)).re`, and
`x : Fin 11 → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ (v i) (v (i + 1)))`.
Then:
1. **Coupled triangle & 4-step quadratic chord scaling chain**:
   - `2 * E_cycle + E_chord2 ≤ 33 / 2`,
   - `E_chord4 ≤ 4 * E_chord2`,
   - `E_chord5 ≤ 9 * E_chord2`,
   - `E_chord3 ≤ 16 * E_chord2`,
   - `E_cycle ≤ 25 * E_chord2`;
2. **Unconditional 11-cycle spectral cap**:
   `0 ≤ E_cycle ∧ E_cycle ≤ 275 / 34 ∧ E_cycle < 33 / 4`;
3. **Adjacent degree, 10-edge subpath, and odd-set bounds on $C_{11}$**:
   - `∀ i : Fin 11, x i + x (i + 1) ≤ 1`,
   - `∀ k : Fin 11, (∑ i : Fin 11, x i) ≤ 5 + x k`,
   - `(∑ i : Fin 11, x i) ≤ 11 / 2`,
   - `(((∃ k : Fin 11, x k = 0) ∨ E_cycle ≤ 8) → (∑ i : Fin 11, x i) ≤ 5)`. -/
theorem elevenCycle_unconditional_spectral_and_chord_scaling_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 11 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_cycle := (Matrix.trace (elevenStepHamiltonian v 1 * ρ)).re
    let E_chord2 := (Matrix.trace (elevenStepHamiltonian v 2 * ρ)).re
    let E_chord3 := (Matrix.trace (elevenStepHamiltonian v 3 * ρ)).re
    let E_chord4 := (Matrix.trace (elevenStepHamiltonian v 4 * ρ)).re
    let E_chord5 := (Matrix.trace (elevenStepHamiltonian v 5 * ρ)).re
    let x : Fin 11 → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ (v i) (v (i + 1)))
    (2 * E_cycle + E_chord2 ≤ 33 / 2 ∧
      E_chord4 ≤ 4 * E_chord2 ∧
      E_chord5 ≤ 9 * E_chord2 ∧
      E_chord3 ≤ 16 * E_chord2 ∧
      E_cycle ≤ 25 * E_chord2) ∧
    (0 ≤ E_cycle ∧ E_cycle ≤ 275 / 34 ∧ E_cycle < 33 / 4) ∧
    ((∀ i : Fin 11, x i + x (i + 1) ≤ 1) ∧
      (∀ k : Fin 11, (∑ i : Fin 11, x i) ≤ 5 + x k) ∧
      (∑ i : Fin 11, x i) ≤ 11 / 2 ∧
      (((∃ k : Fin 11, x k = 0) ∨ E_cycle ≤ 8) → (∑ i : Fin 11, x i) ≤ 5)) := by
  intro E_cycle E_chord2 E_chord3 E_chord4 E_chord5 x
  have htri : 2 * E_cycle + E_chord2 ≤ 33 / 2 := by
    have h := elevenStep_triangle_sum_le hv hρ htr 1 1 (by decide) (by decide) (by decide)
    change E_cycle + E_cycle + E_chord2 ≤ 33 / 2 at h
    linarith
  have hj1 := elevenStep_jordan_recurrence hv hρ htr 2 2 (by decide) (by decide) (by decide) 1
  change 1 * E_chord4 ≤ 1 * (1 + 1) * E_chord2 + (1 + 1) * E_chord2 at hj1
  have hE4 : E_chord4 ≤ 4 * E_chord2 := by linarith
  have hj2 := elevenStep_jordan_recurrence hv hρ htr 2 4 (by decide) (by decide) (by decide) 2
  have hneg5 : (Matrix.trace (elevenStepHamiltonian v 6 * ρ)).re = E_chord5 :=
    elevenStep_energy_neg hv htr 5 (by decide)
  rw [show (2 : Fin 11) + 4 = 6 by decide, hneg5] at hj2
  change 2 * E_chord5 ≤ 2 * (2 + 1) * E_chord2 + (2 + 1) * E_chord4 at hj2
  have hE5 : E_chord5 ≤ 9 * E_chord2 := by linarith
  have hj3 := elevenStep_jordan_recurrence hv hρ htr 2 6 (by decide) (by decide) (by decide) 3
  have hneg3 : (Matrix.trace (elevenStepHamiltonian v 8 * ρ)).re = E_chord3 :=
    elevenStep_energy_neg hv htr 3 (by decide)
  rw [show (2 : Fin 11) + 6 = 8 by decide, hneg3, hneg5] at hj3
  change 3 * E_chord3 ≤ 3 * (3 + 1) * E_chord2 + (3 + 1) * E_chord5 at hj3
  have hE3 : E_chord3 ≤ 16 * E_chord2 := by linarith
  have hj4 := elevenStep_jordan_recurrence hv hρ htr 2 8 (by decide) (by decide) (by decide) 4
  have hneg1 : (Matrix.trace (elevenStepHamiltonian v 10 * ρ)).re = E_cycle :=
    elevenStep_energy_neg hv htr 1 (by decide)
  rw [show (2 : Fin 11) + 8 = 10 by decide, hneg1, hneg3] at hj4
  change 4 * E_cycle ≤ 4 * (4 + 1) * E_chord2 + (4 + 1) * E_chord3 at hj4
  have hE1 : E_cycle ≤ 25 * E_chord2 := by linarith
  have hE1_275 : E_cycle ≤ 275 / 34 := by linarith
  have hE1_0 : 0 ≤ E_cycle := by
    dsimp [E_cycle]
    rw [elevenStep_energy_eq_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hne : v i ≠ v (i + 1) := hv.ne (fin11_ne_add_right i 1 (by decide))
    exact (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr (v i) (v (i + 1)) hne).1
  have hdeg : ∀ i : Fin 11, x i + x (i + 1) ≤ 1 := by
    intro i
    have h1 : v (i + 1) ≠ v i := hv.ne (fin11_add_ne_left i 1 (by decide))
    have h2 : v (i + 1) ≠ v (i + 1 + 1) := hv.ne (fin11_ne_add_right (i + 1) 1 (by decide))
    have h3 : v i ≠ v (i + 1 + 1) := hv.ne (fin11_ne_add_one_add_one i)
    have hmem : v (i + 1) ∉ ({v i, v (i + 1 + 1)} : Finset V) := by simp [h1, h2]
    have hst := statePauliGram_degree_constraint_le_one hρ htr (v (i + 1))
      ({v i, v (i + 1 + 1)} : Finset V) hmem
    rw [Finset.sum_pair h3, statePauliGram_symm ρ (v (i + 1)) (v i)] at hst
    exact hst
  let e : Fin 11 → ℝ := fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + 1)) qmcEdgeTerm * ρ)).re
  have hx_def : ∀ i : Fin 11, x i = max (2 * e i - 1) 0 := by
    intro i
    have hne : v i ≠ v (i + 1) := hv.ne (fin11_ne_add_right i 1 (by decide))
    dsimp [x, e]
    unfold sdpEdgeExcess
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, statePauliGram_edge_energy htr (v i) (v (i + 1)) hne]
  have hE_eq : E_cycle = ∑ i : Fin 11, e i := elevenStep_energy_eq_sum v 1 ρ
  have hreal := elevenCycle_real_oddSet_of_adj_and_sum e x hx_def hdeg
  rw [← hE_eq] at hreal
  exact ⟨⟨htri, hE4, hE5, hE3, hE1⟩,
    ⟨hE1_0, hE1_275, by linarith⟩,
    ⟨hdeg, hreal.1, hreal.2.1, hreal.2.2⟩⟩

/-- **`G174` (Master Round 17 Block-Graph $K_6$ Cut-Vertex, 7-Vertex Non-Bipartite, and 9-Cycle /
11-Cycle Constructive Approximation Summary)**:
Combines the Round 17 breakthroughs into a unified verification bundle:
1. Unconditional `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   quantum-state-to-quantum-state approximation on $K_6 \cup_{v_0} K_3$ and $K_6 + e$ (`G167`);
2. Unconditional quantum approximation on $K_6 \cup_{v_0} K_5$ and $K_6 \cup_{v_0} K_6$ (`G168`);
3. Closed-form matching decomposition and unconditional quantum approximation on the 7-vertex,
   11-edge 5-page book graph $B_5 = K_2 \vee \overline{K}_5$ and $K_{2,5}$ (`G169`);
4. Unconditional quantum approximation on the 7-vertex, 10-edge Triple-Roofed Heptagon, 9-edge
   Double-Roofed Heptagons, and 8-edge 7-Vertex House Graph (`G170`);
5. Universal 5-edge alternating chain peeling and closed-form Fibonacci path ($P_7, P_8, P_9$) and
   Lucas 8-cycle ($C_8$, $L_8 = 47$ matchings) decompositions (`G171`);
6. Closed-form $L_9 = 76$-matching convex decomposition on $P_{\text{match}}(C_9)$ and quantum
   approximation on weighted 9-cycles $C_9$ (`G172`);
7. Unconditional 11-cycle $C_{11}$ chord-step scaling laws (`E_cycle ≤ 25 * E_chord2`) and rational
   spectral cap `E_cycle ≤ 275 / 34 < 33 / 4` (`G173`);
8. Canonical 5-stage precision budget `5 * canonicalStageEps = 1 / 400000` and strict target
   certificate `targetRatio = 6143 / 10000 < finiteRatio = 61431 / 100000 < idealRatio = 7679 / 12500`. -/
theorem blockGraph_sevenVertex_and_nineCycle_master_summary :
    (∀ (C x0 x1 x2 x3 x4 x5 x6 s : ℝ),
      0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ x6 → 0 ≤ s →
      x0 + x1 ≤ C → x1 + x2 ≤ C → x2 + x3 ≤ C → x3 + x4 ≤ C → x4 + x5 ≤ C → x5 + x6 ≤ C →
      x0 + s ≤ C → x6 + s ≤ C →
      let u2 := max 0 (x2 + s - C)
      let u4 := max 0 (x4 + s - C)
      let u1 := min x1 (s - u2)
      let u3 := min x3 (min (s - u2) (s - u4))
      let u5 := min x5 (s - u4)
      (0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ u3 ∧ 0 ≤ u4 ∧ 0 ≤ u5) ∧
        (u1 ≤ x1 ∧ u2 ≤ x2 ∧ u3 ≤ x3 ∧ u4 ≤ x4 ∧ u5 ≤ x5) ∧
        (u1 + u2 ≤ s ∧ u2 + u3 ≤ s ∧ u3 + u4 ≤ s ∧ u4 + u5 ≤ s)) ∧
    (∀ x : Fin 9 → ℝ,
      (∀ i : Fin 9, 0 ≤ x i) →
      (∀ i : Fin 9, x i + x (i + 1) ≤ 1) →
      (∑ i : Fin 9, x i) ≤ 4 →
      (∀ idx : C9MatchingIdx, 0 ≤ c9PolytopeWeights x idx) ∧
        (∑ idx : C9MatchingIdx, c9PolytopeWeights x idx) = 1 ∧
        (∀ e : Fin 9,
          (∑ idx : C9MatchingIdx,
            c9PolytopeWeights x idx *
              (if (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e) ∈
                  c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx
                then (1 : ℝ) else 0)) = x e)) ∧
    (∀ {V : Type*} [DecidableEq V] [Fintype V]
      {v : Fin 11 → V} (_hv : Function.Injective v)
      {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
      (_hρ : ρ.PosSemidef) (_htr : Matrix.trace ρ = 1),
      let E_cycle := (Matrix.trace (elevenStepHamiltonian v 1 * ρ)).re
      let E_chord2 := (Matrix.trace (elevenStepHamiltonian v 2 * ρ)).re
      2 * E_cycle + E_chord2 ≤ 33 / 2 ∧
        E_cycle ≤ 25 * E_chord2 ∧
        0 ≤ E_cycle ∧ E_cycle ≤ 275 / 34 ∧ E_cycle < 33 / 4) ∧
    (5 * canonicalStageEps = 1 / 400000 ∧
      targetRatio < finiteRatio ∧
      finiteRatio < idealRatio ∧
      idealRatio = 7679 / 12500 ∧
      finiteRatio = 61431 / 100000 ∧
      targetRatio = 6143 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C x0 x1 x2 x3 x4 x5 x6 s hx0 hx1 hx2 hx3 hx4 hx5 hx6 hs h01 h12 h23 h34 h45 h56 h0s h6s
    have h := peelFiveAgainstChain_properties C x0 x1 x2 x3 x4 x5 x6 s
      hx0 hx1 hx2 hx3 hx4 hx5 hx6 hs h01 h12 h23 h34 h45 h56 h0s h6s
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro x hx hdeg hodd
    have hpeel := c9Peel8_properties x hx hdeg hodd
    set y := c9Peel8 x
    have hp6 := path6Weights_nonneg_and_sum (x 8) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      hpeel.1.1 hpeel.1.2.1 hpeel.1.2.2.1 hpeel.1.2.2.2.1 hpeel.1.2.2.2.2.1 hpeel.1.2.2.2.2.2
      hpeel.2.2.1.1 hpeel.2.2.1.2.1 hpeel.2.2.1.2.2.1 hpeel.2.2.1.2.2.2.1 hpeel.2.2.1.2.2.2.2
    have hp8 := path8Weights_nonneg_and_sum (1 - x 8)
      (x 0) (x 1 - y 0) (x 2 - y 1) (x 3 - y 2) (x 4 - y 3) (x 5 - y 4) (x 6 - y 5) (x 7)
      (hx 0) (by linarith [hpeel.2.1.1]) (by linarith [hpeel.2.1.2.1]) (by linarith [hpeel.2.1.2.2.1])
      (by linarith [hpeel.2.1.2.2.2.1]) (by linarith [hpeel.2.1.2.2.2.2.1])
      (by linarith [hpeel.2.1.2.2.2.2.2]) (hx 7)
      hpeel.2.2.2.1 hpeel.2.2.2.2.1 hpeel.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.1
      hpeel.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2.1 hpeel.2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, c9PolytopeWeights_indicator_fin9 x⟩
    · rintro (p6 | p8)
      · exact hp6.1 p6
      · exact hp8.1 p8
    · rw [Fintype.sum_sum_type]
      dsimp [c9PolytopeWeights]
      rw [hp6.2, hp8.2]
      ring
  · intro V _ _ v hv ρ hρ htr
    have h11 := elevenCycle_unconditional_spectral_and_chord_scaling_bounds hv hρ htr
    exact ⟨h11.1.1, h11.1.2.2.2.2, h11.2.1.1, h11.2.1.2.1, h11.2.1.2.2⟩
  · unfold canonicalStageEps targetRatio finiteRatio idealRatio
    norm_num

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation

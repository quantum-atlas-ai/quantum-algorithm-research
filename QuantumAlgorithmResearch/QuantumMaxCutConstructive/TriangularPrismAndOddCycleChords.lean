import QuantumAlgorithmResearch.QuantumMaxCutConstructive.BipartiteBirkhoffAndRoundingPerturbation
set_option backward.isDefEq.respectTransparency false
/-!
# Closed-Form 32-Matching Decomposition on the Triangular Prism `K_3 □ K_2`, 29-Matching Decomposition of `P_match(C_7)`, Even-Rim Wheel Bounds, and Componentwise Bloch Perturbation (`G135`–`G142`)

This module advances the constructive Quantum Max-Cut research program (Round 13)
across three tightly coupled fronts:

1. **Closed-Form 32-Matching Convex Decomposition and Unconditional Quantum Approximation on the
   6-Vertex, 9-Edge Triangular Prism `K_3 □ K_2` (`G135`–`G136`, `R03.4`)**:
   - The 6-vertex, 9-edge triangular prism `K_3 □ K_2` (complement of `C_6` in `K_6`, consisting of
     two vertex-disjoint triangles `T_u = {u₀, u₁, u₂}` and `T_v = {v₀, v₁, v₂}` connected by three
     rung edges `(u_k, v_k)`) is the canonical non-bipartite 3-regular 6-vertex graph complementing
     `K_{3, 3}` (`G127`–`G128`).
   - Deleting any single vertex of `K_3 □ K_2` leaves a 5-vertex, 6-edge House Graph whose odd-set
     inequality `≤ 2` holds unconditionally by `G114`. Combining the 2 triangle odd-set bounds
     (`G72`), the 6 cubic vertex degree bounds (`G74`), and the 6 five-vertex House Graph bounds
     (`G114`), we construct an explicit closed-form convex distribution
     `prismPolytopeWeights x y z : PrismMatchingIdx → ℝ` over the 32 matchings `prismCand` of
     `K_3 □ K_2` (3 size-3 parallel matchings, 15 size-2 matchings, 13 size-1 matchings, and 1
     empty matching) and prove non-negativity, unit sum, matching validity, and exact 9-edge
     marginal reconstruction (`triangularPrism_closedForm_matching_decomposition`, `G135`).
   - Together with `G91` and `G118`, this establishes the **unconditional** single-sample and
     Best-of-`N` `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
     quantum-state-to-quantum-state approximation guarantee on **all weighted triangular prisms
     `K_3 □ K_2` and all their subgraphs** (`triangularPrism_unconditional_quantum_approximation`, `G136`).

2. **7-Cycle `C_7` Coupled Operator Identities, Closed-Form 29-Matching Polytope Decomposition of
   `P_match(C_7)`, Even-Rim Wheel `W_{2m}`, and Double-Roofed Heptagon (`G137`–`G140`, `R03.3`–`R03.4`)**:
   - On any 7 pairwise distinct vertices `v₀, …, v₆ ∈ V`, we prove exact 7-qubit coupled triangle
     and 2-leaf star operator identities linking `sevenCycleHamiltonian` and `sevenChord2Hamiltonian`,
     unconditional quadratic density-matrix energy bounds `(4 / 7) * E_cycle^2 + (1 / 2) * E_chord2 ≤ 3 * E_cycle`,
     6-edge subpath bounds `(∑ i : Fin 7, x i) ≤ 3 + x k`, and the 7-cycle odd-set inequality
     `(∑ i : Fin 7, x i) ≤ 3` whenever `∃ k, x k = 0` or `E_cycle ≤ 5`
     (`sevenCycle_coupled_operator_and_excess_bounds`, `G137`).
   - For **every** point `x : Fin 7 → ℝ` in the 7-cycle matching polytope `P_match(C_7)`
     (`0 ≤ x i`, `x i + x (i + 1) ≤ 1`, `∑ i, x i ≤ 3`), we construct an explicit 4-stage closed-form
     peeling decomposition `c7PolytopeWeights x : C7MatchingIdx → ℝ` over 29 valid matchings
     `c7Cand` of `C_7`, proving exact edge reconstruction and end-to-end `idealRatio` / `finiteRatio`
     quantum approximation on weighted 7-cycles (`sevenCycle_closedForm_matching_decomposition_and_quantum_approximation`, `G138`).
   - For any even-rim wheel `W_{2m} = K_1 ∨ C_{2m}` (`m ≥ 1`), we prove unconditional half-spoked
     wheel odd-set bounds `≤ m`, weighted wheel bounds `2 * ∑ r_i + ∑ s_i ≤ 2m` and
     `∑ r_i + 2 * ∑ s_i ≤ 2m`, and full-wheel bound `∑ r_i + ∑ s_i ≤ m + 1 / 2`
     (`evenWheel_halfSpoke_and_weighted_oddSet_bounds`, `G139`), plus the unconditional 9-edge
     double-roofed heptagon odd-set bound `≤ 3` (`sevenCycle_twoDisjointRoofChords_oddSet_bound`, `G140`).

3. **Componentwise Unit Bloch Vector Perturbation and Master Round 13 Summary (`G141`–`G142`, `R03.8`, `R05`)**:
   - We prove that componentwise coordinate tolerance `|vBloch' v c - vBloch v c| ≤ δ_vec` (`c : Fin 3`)
     on unit Bloch vectors implies inner-product stability `|blochInner (vBloch' u) (vBloch' w) - blochInner (vBloch u) (vBloch w)| ≤ 6 * δ_vec`
     and bounds the global `n`-qubit hybrid state energy loss by
     `((1056 / 625) * δ_vec + (22 / 25) * η_match) * W`, with concrete threshold
     `δ_vec ≤ 1 / 6000000` achieving `canonicalStageEps = 1 / 2000000`
     (`unitBloch_componentwise_perturbation_and_globalHybrid_bound`, `G141`), culminating in the
     master Round 13 summary theorem (`triangularPrism_sevenCycle_and_perturbation_master_summary`, `G142`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangularPrismAndOddCycleChords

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

noncomputable section

/-! ## Part I: Closed-Form 32-Matching Polytope Decomposition and Unconditional Quantum Approximation on the 6-Vertex, 9-Edge Triangular Prism `K_3 □ K_2` (`G135`–`G136`) -/

/-- Edge index type `PrismEdgeIdx` for the 9 edges of the triangular prism `K_3 □ K_2`:
- `Sum.inl i` (`i : Fin 3`): the 3 edges of triangle `T_u = {u₀, u₁, u₂}` in opposite-vertex indexing
  (`0 ↦ (u₁, u₂)`, `1 ↦ (u₂, u₀)`, `2 ↦ (u₀, u₁)`);
- `Sum.inr (Sum.inl j)` (`j : Fin 3`): the 3 edges of triangle `T_v = {v₀, v₁, v₂}` in opposite-vertex
  indexing (`0 ↦ (v₁, v₂)`, `1 ↦ (v₂, v₀)`, `2 ↦ (v₀, v₁)`);
- `Sum.inr (Sum.inr k)` (`k : Fin 3`): the 3 rung edges (`0 ↦ (u₀, v₀)`, `1 ↦ (u₁, v₁)`, `2 ↦ (u₂, v₂)`). -/
abbrev PrismEdgeIdx : Type := Fin 3 ⊕ Fin 3 ⊕ Fin 3

/-- Index type `PrismRungIdx` for the 7 non-empty matchings on the 3 rung edges of `K_3 □ K_2`:
- `Sum.inl ()`: the 1 size-3 rung matching `{(u₀, v₀), (u₁, v₁), (u₂, v₂)}`;
- `Sum.inr (Sum.inl k)` (`k : Fin 3`): the 3 size-2 rung matchings (omitting rung `k`);
- `Sum.inr (Sum.inr k)` (`k : Fin 3`): the 3 size-1 rung matchings `{(u_k, v_k)}`. -/
abbrev PrismRungIdx : Type := Unit ⊕ Fin 3 ⊕ Fin 3

/-- Canonical index type `PrismMatchingIdx` for the 32 matchings of the triangular prism `K_3 □ K_2`:
- `Fin 3`: 3 size-3 parallel matchings `{e_{x,k}, e_{y,k}, e_{z,k}}`;
- `Fin 3`: 3 size-2 matchings `{e_{x,k}, e_{z,k}}`;
- `Fin 3`: 3 size-2 matchings `{e_{y,k}, e_{z,k}}`;
- `Fin 3 × Fin 3`: 9 size-2 triangle-pair matchings `{e_{x,i}, e_{y,j}}`;
- `Fin 3`: 3 size-1 matchings `{e_{x,i}}`;
- `Fin 3`: 3 size-1 matchings `{e_{y,j}}`;
- `PrismRungIdx`: 7 non-empty rung matchings on `{e_{z,0}, e_{z,1}, e_{z,2}}`;
- `Unit`: 1 empty matching `[]`. -/
abbrev PrismMatchingIdx : Type :=
  Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Fin 3 ⊕ PrismRungIdx ⊕ Unit

/-- Source vertex map on triangle `T_u` in opposite-vertex coordinates:
`0 ↦ u₁`, `1 ↦ u₂`, `2 ↦ u₀`. -/
def prismXSrc {V : Type*} (u₀ u₁ u₂ : V) (i : Fin 3) : V :=
  match i.val with
  | 0 => u₁
  | 1 => u₂
  | _ => u₀

/-- Destination vertex map on triangle `T_u` in opposite-vertex coordinates:
`0 ↦ u₂`, `1 ↦ u₀`, `2 ↦ u₁`. -/
def prismXDst {V : Type*} (u₀ u₁ u₂ : V) (i : Fin 3) : V :=
  match i.val with
  | 0 => u₂
  | 1 => u₀
  | _ => u₁

/-- Source vertex map on the 3 rungs of `K_3 □ K_2`: `0 ↦ u₀`, `1 ↦ u₁`, `2 ↦ u₂`. -/
def prismZSrc {V : Type*} (u₀ u₁ u₂ : V) (k : Fin 3) : V :=
  match k.val with
  | 0 => u₀
  | 1 => u₁
  | _ => u₂

/-- Unified source vertex map `prismSrc` for the 9 edges of `K_3 □ K_2`. -/
def prismSrc {V : Type*} (u₀ u₁ u₂ v₀ v₁ v₂ : V) : PrismEdgeIdx → V :=
  Sum.elim (prismXSrc u₀ u₁ u₂) (Sum.elim (prismXSrc v₀ v₁ v₂) (prismZSrc u₀ u₁ u₂))

/-- Unified destination vertex map `prismDst` for the 9 edges of `K_3 □ K_2`. -/
def prismDst {V : Type*} (u₀ u₁ u₂ v₀ v₁ v₂ : V) : PrismEdgeIdx → V :=
  Sum.elim (prismXDst u₀ u₁ u₂) (Sum.elim (prismXDst v₀ v₁ v₂) (prismZSrc v₀ v₁ v₂))

/-- Unified 9-edge weight/excess vector `prismEdgeVec x y z : PrismEdgeIdx → ℝ`. -/
def prismEdgeVec (x y z : Fin 3 → ℝ) : PrismEdgeIdx → ℝ :=
  Sum.elim x (Sum.elim y z)

/-- Candidate family of 7 non-empty rung matchings `prismRungCand` on `{(u_k, v_k)}`. -/
def prismRungCand {V : Type*} (u₀ u₁ u₂ v₀ v₁ v₂ : V) (r : PrismRungIdx) : List (V × V) :=
  let sz := prismZSrc u₀ u₁ u₂
  let dz := prismZSrc v₀ v₁ v₂
  match r with
  | Sum.inl () => [(sz 0, dz 0), (sz 1, dz 1), (sz 2, dz 2)]
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => [(sz 1, dz 1), (sz 2, dz 2)]
      | 1 => [(sz 2, dz 2), (sz 0, dz 0)]
      | _ => [(sz 0, dz 0), (sz 1, dz 1)]
  | Sum.inr (Sum.inr k) => [(sz k, dz k)]

/-- Canonical 32-matching candidate family `prismCand` on the triangular prism `K_3 □ K_2`. -/
def prismCand {V : Type*} (u₀ u₁ u₂ v₀ v₁ v₂ : V) (j : PrismMatchingIdx) : List (V × V) :=
  let sx := prismXSrc u₀ u₁ u₂
  let dx := prismXDst u₀ u₁ u₂
  let sy := prismXSrc v₀ v₁ v₂
  let dy := prismXDst v₀ v₁ v₂
  let sz := prismZSrc u₀ u₁ u₂
  let dz := prismZSrc v₀ v₁ v₂
  match j with
  | Sum.inl k => [(sx k, dx k), (sy k, dy k), (sz k, dz k)]
  | Sum.inr (Sum.inl k) => [(sx k, dx k), (sz k, dz k)]
  | Sum.inr (Sum.inr (Sum.inl k)) => [(sy k, dy k), (sz k, dz k)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l)))) => [(sx i, dx i), (sy l, dy l)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => [(sx i, dx i)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))) => [(sy l, dy l)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))) =>
      prismRungCand u₀ u₁ u₂ v₀ v₁ v₂ r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => []

/-- Closed-form size-3 parallel matching weights `prismU x y z k := min (z k) (min (x k) (y k))`. -/
def prismU (x y z : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  min (z k) (min (x k) (y k))

/-- Closed-form size-2 `{e_{x,k}, e_{z,k}}` matching weights `prismDX x y z k`. -/
def prismDX (x y z : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  if y 0 + y 1 + y 2 ≤ x 0 + x 1 + x 2 then
    max 0 (z k - prismU x y z k - (1 - (x 0 + x 1 + x 2)))
  else 0

/-- Closed-form size-2 `{e_{y,k}, e_{z,k}}` matching weights `prismDY x y z k`. -/
def prismDY (x y z : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  if y 0 + y 1 + y 2 ≤ x 0 + x 1 + x 2 then 0
  else max 0 (z k - prismU x y z k - (1 - (y 0 + y 1 + y 2)))

/-- Residual `T_u` edge weights `prismXRem x y z k := x k - prismU x y z k - prismDX x y z k`. -/
def prismXRem (x y z : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  x k - prismU x y z k - prismDX x y z k

/-- Residual `T_v` edge weights `prismYRem x y z k := y k - prismU x y z k - prismDY x y z k`. -/
def prismYRem (x y z : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  y k - prismU x y z k - prismDY x y z k

/-- Residual rung edge weights `prismZRem x y z k := z k - prismU x y z k - prismDX x y z k - prismDY x y z k`. -/
def prismZRem (x y z : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  z k - prismU x y z k - prismDX x y z k - prismDY x y z k

/-- Sequential `3 × 3` North-West Corner coupling `nwCoupling3 a b : Fin 3 → Fin 3 → ℝ`
between two non-negative 3-vectors `a, b : Fin 3 → ℝ`. -/
def nwCoupling3 (a b : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  let c00 := min (a 0) (b 0)
  let c01 := min (a 0 - c00) (b 1)
  let c02 := min (a 0 - c00 - c01) (b 2)
  let c10 := min (a 1) (b 0 - c00)
  let c11 := min (a 1 - c10) (b 1 - c01)
  let c12 := min (a 1 - c10 - c11) (b 2 - c02)
  let c20 := min (a 2) (b 0 - c00 - c10)
  let c21 := min (a 2 - c20) (b 1 - c01 - c11)
  let c22 := min (a 2 - c20 - c21) (b 2 - c02 - c12)
  fun i j =>
    match i.val, j.val with
    | 0, 0 => c00
    | 0, 1 => c01
    | 0, _ => c02
    | 1, 0 => c10
    | 1, 1 => c11
    | 1, _ => c12
    | _, 0 => c20
    | _, 1 => c21
    | _, _ => c22

/-- Row slack `nwRowSlack3 a b i := a i - ∑ j, nwCoupling3 a b i j`. -/
def nwRowSlack3 (a b : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  a i - (nwCoupling3 a b i 0 + nwCoupling3 a b i 1 + nwCoupling3 a b i 2)

/-- Column slack `nwColSlack3 a b j := b j - ∑ i, nwCoupling3 a b i j`. -/
def nwColSlack3 (a b : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  b j - (nwCoupling3 a b 0 j + nwCoupling3 a b 1 j + nwCoupling3 a b 2 j)

/-- Closed-form weights `prismRungWeights r : PrismRungIdx → ℝ` on the 7 non-empty rung matchings
for any residual rung vector `r : Fin 3 → ℝ`. -/
def prismRungWeights (r : Fin 3 → ℝ) (idx : PrismRungIdx) : ℝ :=
  let w012 := min (r 0) (min (r 1) (r 2))
  let w12 := min (r 1) (r 2) - w012
  let w20 := min (r 2) (r 0) - w012
  let w01 := min (r 0) (r 1) - w012
  match idx with
  | Sum.inl () => w012
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => w12
      | 1 => w20
      | _ => w01
  | Sum.inr (Sum.inr k) =>
      match k.val with
      | 0 => r 0 - (w012 + w20 + w01)
      | 1 => r 1 - (w012 + w01 + w12)
      | _ => r 2 - (w012 + w12 + w20)

/-- Total weight `prismNonEmptySum x y z` of the 31 non-empty matchings of `K_3 □ K_2`. -/
def prismNonEmptySum (x y z : Fin 3 → ℝ) : ℝ :=
  let u := prismU x y z
  let dx := prismDX x y z
  let dy := prismDY x y z
  let x' := prismXRem x y z
  let y' := prismYRem x y z
  let r := prismZRem x y z
  let c := nwCoupling3 x' y'
  let rw := prismRungWeights r
  (u 0 + u 1 + u 2) + (dx 0 + dx 1 + dx 2) + (dy 0 + dy 1 + dy 2) +
    ((c 0 0 + c 0 1 + c 0 2) + (c 1 0 + c 1 1 + c 1 2) + (c 2 0 + c 2 1 + c 2 2)) +
    (nwRowSlack3 x' y' 0 + nwRowSlack3 x' y' 1 + nwRowSlack3 x' y' 2) +
    (nwColSlack3 x' y' 0 + nwColSlack3 x' y' 1 + nwColSlack3 x' y' 2) +
    (rw (Sum.inl ()) +
      (rw (Sum.inr (Sum.inl 0)) + rw (Sum.inr (Sum.inl 1)) + rw (Sum.inr (Sum.inl 2))) +
      (rw (Sum.inr (Sum.inr 0)) + rw (Sum.inr (Sum.inr 1)) + rw (Sum.inr (Sum.inr 2))))

/-- Closed-form 32-matching convex weight distribution `prismPolytopeWeights x y z : PrismMatchingIdx → ℝ`
on the triangular prism `K_3 □ K_2`. -/
def prismPolytopeWeights (x y z : Fin 3 → ℝ) (j : PrismMatchingIdx) : ℝ :=
  let x' := prismXRem x y z
  let y' := prismYRem x y z
  match j with
  | Sum.inl k => prismU x y z k
  | Sum.inr (Sum.inl k) => prismDX x y z k
  | Sum.inr (Sum.inr (Sum.inl k)) => prismDY x y z k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l)))) => nwCoupling3 x' y' i l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => nwRowSlack3 x' y' i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))) => nwColSlack3 x' y' l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))) =>
      prismRungWeights (prismZRem x y z) r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) =>
      1 - prismNonEmptySum x y z

/-- Non-negativity and total-sum identity for `nwCoupling3`, `nwRowSlack3`, and `nwColSlack3`. -/
theorem nwCoupling3_nonneg_and_sum (a b : Fin 3 → ℝ)
    (ha : ∀ i : Fin 3, 0 ≤ a i) (hb : ∀ j : Fin 3, 0 ≤ b j) :
    (∀ i j : Fin 3, 0 ≤ nwCoupling3 a b i j) ∧
      (∀ i : Fin 3, 0 ≤ nwRowSlack3 a b i) ∧
      (∀ j : Fin 3, 0 ≤ nwColSlack3 a b j) ∧
      min (a 0 + a 1 + a 2) (b 0 + b 1 + b 2) ≤
        (nwCoupling3 a b 0 0 + nwCoupling3 a b 0 1 + nwCoupling3 a b 0 2) +
          (nwCoupling3 a b 1 0 + nwCoupling3 a b 1 1 + nwCoupling3 a b 1 2) +
          (nwCoupling3 a b 2 0 + nwCoupling3 a b 2 1 + nwCoupling3 a b 2 2) := by
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  set c00 := min (a 0) (b 0)
  have hc00_0 : 0 ≤ c00 := le_min ha0 hb0
  have hc00_a : c00 ≤ a 0 := min_le_left _ _
  have hc00_b : c00 ≤ b 0 := min_le_right _ _
  set c01 := min (a 0 - c00) (b 1)
  have hc01_0 : 0 ≤ c01 := le_min (by linarith) hb1
  have hc01_a : c01 ≤ a 0 - c00 := min_le_left _ _
  have hc01_b : c01 ≤ b 1 := min_le_right _ _
  set c02 := min (a 0 - c00 - c01) (b 2)
  have hc02_0 : 0 ≤ c02 := le_min (by linarith) hb2
  have hc02_a : c02 ≤ a 0 - c00 - c01 := min_le_left _ _
  have hc02_b : c02 ≤ b 2 := min_le_right _ _
  set c10 := min (a 1) (b 0 - c00)
  have hc10_0 : 0 ≤ c10 := le_min ha1 (by linarith)
  have hc10_a : c10 ≤ a 1 := min_le_left _ _
  have hc10_b : c10 ≤ b 0 - c00 := min_le_right _ _
  set c11 := min (a 1 - c10) (b 1 - c01)
  have hc11_0 : 0 ≤ c11 := le_min (by linarith) (by linarith)
  have hc11_a : c11 ≤ a 1 - c10 := min_le_left _ _
  have hc11_b : c11 ≤ b 1 - c01 := min_le_right _ _
  set c12 := min (a 1 - c10 - c11) (b 2 - c02)
  have hc12_0 : 0 ≤ c12 := le_min (by linarith) (by linarith)
  have hc12_a : c12 ≤ a 1 - c10 - c11 := min_le_left _ _
  have hc12_b : c12 ≤ b 2 - c02 := min_le_right _ _
  set c20 := min (a 2) (b 0 - c00 - c10)
  have hc20_0 : 0 ≤ c20 := le_min ha2 (by linarith)
  have hc20_a : c20 ≤ a 2 := min_le_left _ _
  have hc20_b : c20 ≤ b 0 - c00 - c10 := min_le_right _ _
  set c21 := min (a 2 - c20) (b 1 - c01 - c11)
  have hc21_0 : 0 ≤ c21 := le_min (by linarith) (by linarith)
  have hc21_a : c21 ≤ a 2 - c20 := min_le_left _ _
  have hc21_b : c21 ≤ b 1 - c01 - c11 := min_le_right _ _
  set c22 := min (a 2 - c20 - c21) (b 2 - c02 - c12)
  have hc22_0 : 0 ≤ c22 := le_min (by linarith) (by linarith)
  have hc22_a : c22 ≤ a 2 - c20 - c21 := min_le_left _ _
  have hc22_b : c22 ≤ b 2 - c02 - c12 := min_le_right _ _
  have hsum :
      min (a 0 + a 1 + a 2) (b 0 + b 1 + b 2) ≤
        (c00 + c01 + c02) + (c10 + c11 + c12) + (c20 + c21 + c22) := by
    by_cases hsx0 : 0 < a 0 - (c00 + c01 + c02)
    · have h1 : c02 = b 2 := by
        rcases min_cases (a 0 - c00 - c01) (b 2) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · exact h
      have h2 : c01 = b 1 := by
        rcases min_cases (a 0 - c00) (b 1) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · exact h
      have h3 : c00 = b 0 := by
        rcases min_cases (a 0) (b 0) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · exact h
      exact le_trans (min_le_right _ _) (by linarith)
    · by_cases hsx1 : 0 < a 1 - (c10 + c11 + c12)
      · have h1 : c12 = b 2 - c02 := by
          rcases min_cases (a 1 - c10 - c11) (b 2 - c02) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · exact h
        have h2 : c11 = b 1 - c01 := by
          rcases min_cases (a 1 - c10) (b 1 - c01) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · exact h
        have h3 : c10 = b 0 - c00 := by
          rcases min_cases (a 1) (b 0 - c00) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · exact h
        exact le_trans (min_le_right _ _) (by linarith)
      · by_cases hsx2 : 0 < a 2 - (c20 + c21 + c22)
        · have h1 : c22 = b 2 - c02 - c12 := by
            rcases min_cases (a 2 - c20 - c21) (b 2 - c02 - c12) with ⟨h, _⟩ | ⟨h, _⟩
            · linarith
            · exact h
          have h2 : c21 = b 1 - c01 - c11 := by
            rcases min_cases (a 2 - c20) (b 1 - c01 - c11) with ⟨h, _⟩ | ⟨h, _⟩
            · linarith
            · exact h
          have h3 : c20 = b 0 - c00 - c10 := by
            rcases min_cases (a 2) (b 0 - c00 - c10) with ⟨h, _⟩ | ⟨h, _⟩
            · linarith
            · exact h
          exact le_trans (min_le_right _ _) (by linarith)
        · exact le_trans (min_le_left _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp [nwCoupling3] <;> assumption
  · intro i
    fin_cases i <;>
      { simp [nwRowSlack3, nwCoupling3] <;>
        linarith }
  · intro j
    fin_cases j <;>
      { simp [nwColSlack3, nwCoupling3] <;>
        linarith }
  · dsimp [nwCoupling3]
    exact hsum

/-- Non-negativity and upper-bound identity for the 7 non-empty rung matching weights
`prismRungWeights r`. -/
theorem prismRungWeights_nonneg_and_sum (r : Fin 3 → ℝ) (hr : ∀ k : Fin 3, 0 ≤ r k) :
    (∀ idx : PrismRungIdx, 0 ≤ prismRungWeights r idx) ∧
      (∀ B : ℝ, r 0 ≤ B → r 1 ≤ B → r 2 ≤ B →
        prismRungWeights r (Sum.inl ()) +
          (prismRungWeights r (Sum.inr (Sum.inl 0)) +
            prismRungWeights r (Sum.inr (Sum.inl 1)) +
            prismRungWeights r (Sum.inr (Sum.inl 2))) +
          (prismRungWeights r (Sum.inr (Sum.inr 0)) +
            prismRungWeights r (Sum.inr (Sum.inr 1)) +
            prismRungWeights r (Sum.inr (Sum.inr 2))) ≤ B) := by
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2
  have hw012_0 : 0 ≤ min (r 0) (min (r 1) (r 2)) := le_min hr0 (le_min hr1 hr2)
  have hw12_0 : min (r 0) (min (r 1) (r 2)) ≤ min (r 1) (r 2) := min_le_right _ _
  have hw20_0 : min (r 0) (min (r 1) (r 2)) ≤ min (r 2) (r 0) :=
    le_min (le_trans (min_le_right _ _) (min_le_right _ _)) (min_le_left _ _)
  have hw01_0 : min (r 0) (min (r 1) (r 2)) ≤ min (r 0) (r 1) :=
    le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hw0_0 :
      min (r 2) (r 0) + min (r 0) (r 1) - min (r 0) (min (r 1) (r 2)) ≤ r 0 := by
    rcases min_cases (r 1) (r 2) with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
    rcases min_cases (r 0) (r 1) with ⟨h01, _⟩ | ⟨h01, _⟩ <;>
    rcases min_cases (r 2) (r 0) with ⟨h20, _⟩ | ⟨h20, _⟩ <;>
    (rw [h12, h01, h20]; try simp only [min_self]) <;>
    rcases min_cases (r 0) (r 2) with ⟨h02, _⟩ | ⟨h02, _⟩ <;>
    linarith
  have hw1_0 :
      min (r 0) (r 1) + min (r 1) (r 2) - min (r 0) (min (r 1) (r 2)) ≤ r 1 := by
    rcases min_cases (r 1) (r 2) with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
    rcases min_cases (r 0) (r 1) with ⟨h01, _⟩ | ⟨h01, _⟩ <;>
    (rw [h12, h01]; try simp only [min_self]) <;>
    rcases min_cases (r 0) (r 2) with ⟨h02, _⟩ | ⟨h02, _⟩ <;>
    linarith
  have hw2_0 :
      min (r 1) (r 2) + min (r 2) (r 0) - min (r 0) (min (r 1) (r 2)) ≤ r 2 := by
    rcases min_cases (r 1) (r 2) with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
    rcases min_cases (r 2) (r 0) with ⟨h20, _⟩ | ⟨h20, _⟩ <;>
    (rw [h12, h20]; try simp only [min_self]) <;>
    rcases min_cases (r 0) (r 1) with ⟨h01, _⟩ | ⟨h01, _⟩ <;>
    rcases min_cases (r 0) (r 2) with ⟨h02, _⟩ | ⟨h02, _⟩ <;>
    (try rw [h01]) <;> (try rw [h02]) <;>
    linarith
  refine ⟨?_, ?_⟩
  · intro idx
    rcases idx with ⟨⟩ | (k | k)
    · dsimp [prismRungWeights]; exact hw012_0
    · fin_cases k <;> simp [prismRungWeights] <;> linarith
    · fin_cases k <;> simp [prismRungWeights] <;> linarith
  · intro B hB0 hB1 hB2
    dsimp [prismRungWeights]
    rcases min_cases (r 1) (r 2) with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
    rcases min_cases (r 0) (r 1) with ⟨h01, _⟩ | ⟨h01, _⟩ <;>
    rcases min_cases (r 2) (r 0) with ⟨h20, _⟩ | ⟨h20, _⟩ <;>
    (rw [h12, h01, h20]; try simp only [min_self]) <;>
    rcases min_cases (r 0) (r 2) with ⟨h02, _⟩ | ⟨h02, _⟩ <;>
    linarith

/-- Key prism rung-and-deficit inequality: whenever `Y ≤ X` and the prism triangle, degree, and
5-vertex House Graph bounds hold, every rung `k` satisfies
`Y + (z k - u k) + max 0 (z (k+1) - u (k+1) - (1 - X)) + max 0 (z (k+2) - u (k+2) - (1 - X)) ≤ 1`. -/
private theorem prism_deficit_rung_bound_of_le
    (x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ)
    (htriX : x0 + x1 + x2 ≤ 1)
    (htriY : y0 + y1 + y2 ≤ 1)
    (hdu0 : x1 + x2 + z0 ≤ 1)
    (hdu1 : x0 + x2 + z1 ≤ 1)
    (hdu2 : x0 + x1 + z2 ≤ 1)
    (hdv0 : y1 + y2 + z0 ≤ 1)
    (hdv1 : y0 + y2 + z1 ≤ 1)
    (hdv2 : y0 + y1 + z2 ≤ 1)
    (hhX0 : (x0 + x1 + x2) + y0 + z1 + z2 ≤ 2)
    (hhX1 : (x0 + x1 + x2) + y1 + z0 + z2 ≤ 2)
    (hhX2 : (x0 + x1 + x2) + y2 + z0 + z1 ≤ 2)
    (hYX : y0 + y1 + y2 ≤ x0 + x1 + x2) :
    let u0 := min z0 (min x0 y0)
    let u1 := min z1 (min x1 y1)
    let u2 := min z2 (min x2 y2)
    let X := x0 + x1 + x2
    let Y := y0 + y1 + y2
    let d0 := max 0 (z0 - u0 - (1 - X))
    let d1 := max 0 (z1 - u1 - (1 - X))
    let d2 := max 0 (z2 - u2 - (1 - X))
    Y + (z0 - u0) + d1 + d2 ≤ 1 ∧
      Y + (z1 - u1) + d0 + d2 ≤ 1 ∧
      Y + (z2 - u2) + d0 + d1 ≤ 1 := by
  intro u0 u1 u2 X Y d0 d1 d2
  have hu0_Single : Y + (z0 - u0) ≤ 1 := by
    dsimp [u0, Y]
    rcases min_cases z0 (min x0 y0) with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · rcases min_cases x0 y0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hu1_Single : Y + (z1 - u1) ≤ 1 := by
    dsimp [u1, Y]
    rcases min_cases z1 (min x1 y1) with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · rcases min_cases x1 y1 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hu2_Single : Y + (z2 - u2) ≤ 1 := by
    dsimp [u2, Y]
    rcases min_cases z2 (min x2 y2) with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · rcases min_cases x2 y2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hpair01 : X + Y + (z0 - u0) + (z1 - u1) ≤ 2 := by
    dsimp [u0, u1, X, Y]
    rcases min_cases z0 (min x0 y0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases min_cases z1 (min x1 y1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases x0 y0 with ⟨hx0y0, _⟩ | ⟨hx0y0, _⟩ <;>
    rcases min_cases x1 y1 with ⟨hx1y1, _⟩ | ⟨hx1y1, _⟩ <;>
    linarith
  have hpair02 : X + Y + (z0 - u0) + (z2 - u2) ≤ 2 := by
    dsimp [u0, u2, X, Y]
    rcases min_cases z0 (min x0 y0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases min_cases z2 (min x2 y2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases x0 y0 with ⟨hx0y0, _⟩ | ⟨hx0y0, _⟩ <;>
    rcases min_cases x2 y2 with ⟨hx2y2, _⟩ | ⟨hx2y2, _⟩ <;>
    linarith
  have hpair12 : X + Y + (z1 - u1) + (z2 - u2) ≤ 2 := by
    dsimp [u1, u2, X, Y]
    rcases min_cases z1 (min x1 y1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases z2 (min x2 y2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases x1 y1 with ⟨hx1y1, _⟩ | ⟨hx1y1, _⟩ <;>
    rcases min_cases x2 y2 with ⟨hx2y2, _⟩ | ⟨hx2y2, _⟩ <;>
    linarith
  have htriple : 2 * X + Y + (z0 - u0) + (z1 - u1) + (z2 - u2) ≤ 3 := by
    dsimp [u0, u1, u2, X, Y]
    rcases min_cases z0 (min x0 y0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases min_cases z1 (min x1 y1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases z2 (min x2 y2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases x0 y0 with ⟨hx0y0, _⟩ | ⟨hx0y0, _⟩ <;>
    rcases min_cases x1 y1 with ⟨hx1y1, _⟩ | ⟨hx1y1, _⟩ <;>
    rcases min_cases x2 y2 with ⟨hx2y2, _⟩ | ⟨hx2y2, _⟩ <;>
    linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [d1, d2]
    rcases max_cases 0 (z1 - u1 - (1 - X)) with ⟨hd1, _⟩ | ⟨hd1, _⟩ <;>
    rcases max_cases 0 (z2 - u2 - (1 - X)) with ⟨hd2, _⟩ | ⟨hd2, _⟩ <;>
    linarith
  · dsimp [d0, d2]
    rcases max_cases 0 (z0 - u0 - (1 - X)) with ⟨hd0, _⟩ | ⟨hd0, _⟩ <;>
    rcases max_cases 0 (z2 - u2 - (1 - X)) with ⟨hd2, _⟩ | ⟨hd2, _⟩ <;>
    linarith
  · dsimp [d0, d1]
    rcases max_cases 0 (z0 - u0 - (1 - X)) with ⟨hd0, _⟩ | ⟨hd0, _⟩ <;>
    rcases max_cases 0 (z1 - u1 - (1 - X)) with ⟨hd1, _⟩ | ⟨hd1, _⟩ <;>
    linarith

/-- Non-negativity and unit-sum theorem for `prismPolytopeWeights x y z` on `K_3 □ K_2`. -/
theorem prismPolytopeWeights_nonneg_and_sum
    (x y z : Fin 3 → ℝ)
    (hx : ∀ i : Fin 3, 0 ≤ x i)
    (hy : ∀ i : Fin 3, 0 ≤ y i)
    (hz : ∀ i : Fin 3, 0 ≤ z i)
    (htriX : x 0 + x 1 + x 2 ≤ 1)
    (htriY : y 0 + y 1 + y 2 ≤ 1)
    (hdu0 : x 1 + x 2 + z 0 ≤ 1)
    (hdu1 : x 0 + x 2 + z 1 ≤ 1)
    (hdu2 : x 0 + x 1 + z 2 ≤ 1)
    (hdv0 : y 1 + y 2 + z 0 ≤ 1)
    (hdv1 : y 0 + y 2 + z 1 ≤ 1)
    (hdv2 : y 0 + y 1 + z 2 ≤ 1)
    (hhX0 : (x 0 + x 1 + x 2) + y 0 + z 1 + z 2 ≤ 2)
    (hhX1 : (x 0 + x 1 + x 2) + y 1 + z 0 + z 2 ≤ 2)
    (hhX2 : (x 0 + x 1 + x 2) + y 2 + z 0 + z 1 ≤ 2)
    (hhY0 : (y 0 + y 1 + y 2) + x 0 + z 1 + z 2 ≤ 2)
    (hhY1 : (y 0 + y 1 + y 2) + x 1 + z 0 + z 2 ≤ 2)
    (hhY2 : (y 0 + y 1 + y 2) + x 2 + z 0 + z 1 ≤ 2) :
    (∀ j : PrismMatchingIdx, 0 ≤ prismPolytopeWeights x y z j) ∧
      (∑ j : PrismMatchingIdx, prismPolytopeWeights x y z j) = 1 := by
  have hu_nonneg : ∀ k : Fin 3, 0 ≤ prismU x y z k := by
    intro k; fin_cases k <;> unfold prismU <;>
      exact le_min (hz _) (le_min (hx _) (hy _))
  have hu_le_z : ∀ k : Fin 3, prismU x y z k ≤ z k := fun _ => min_le_left _ _
  have hu_le_x : ∀ k : Fin 3, prismU x y z k ≤ x k := fun _ =>
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hu_le_y : ∀ k : Fin 3, prismU x y z k ≤ y k := fun _ =>
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hdx_nonneg : ∀ k : Fin 3, 0 ≤ prismDX x y z k := by
    intro k; unfold prismDX
    split_ifs
    · exact le_max_left 0 _
    · exact le_refl 0
  have hdy_nonneg : ∀ k : Fin 3, 0 ≤ prismDY x y z k := by
    intro k; unfold prismDY
    split_ifs
    · exact le_refl 0
    · exact le_max_left 0 _
  have hx'_nonneg : ∀ k : Fin 3, 0 ≤ prismXRem x y z k := by
    have hdeg_x : ∀ k : Fin 3, (x 0 + x 1 + x 2) - x k + z k ≤ 1 := by
      intro k; fin_cases k <;> dsimp <;> linarith
    intro k
    have hk := hdeg_x k
    have hu := hu_le_x k
    unfold prismXRem prismDX
    split_ifs with h
    · rcases max_cases 0 (z k - prismU x y z k - (1 - (x 0 + x 1 + x 2))) with
        ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
    · linarith
  have hy'_nonneg : ∀ k : Fin 3, 0 ≤ prismYRem x y z k := by
    have hdeg_y : ∀ k : Fin 3, (y 0 + y 1 + y 2) - y k + z k ≤ 1 := by
      intro k; fin_cases k <;> dsimp <;> linarith
    intro k
    have hk := hdeg_y k
    have hu := hu_le_y k
    unfold prismYRem prismDY
    split_ifs with h
    · linarith
    · rcases max_cases 0 (z k - prismU x y z k - (1 - (y 0 + y 1 + y 2))) with
        ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have hr_nonneg : ∀ k : Fin 3, 0 ≤ prismZRem x y z k := by
    intro k
    have hu := hu_le_z k
    unfold prismZRem prismDX prismDY
    split_ifs with h
    · rcases max_cases 0 (z k - prismU x y z k - (1 - (x 0 + x 1 + x 2))) with
        ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
    · rcases max_cases 0 (z k - prismU x y z k - (1 - (y 0 + y 1 + y 2))) with
        ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have hnw := nwCoupling3_nonneg_and_sum (prismXRem x y z) (prismYRem x y z)
    hx'_nonneg hy'_nonneg
  have hrung := prismRungWeights_nonneg_and_sum (prismZRem x y z) hr_nonneg
  have hnonempty_le_one : prismNonEmptySum x y z ≤ 1 := by
    unfold prismNonEmptySum
    set u := prismU x y z
    set dx := prismDX x y z
    set dy := prismDY x y z
    set x' := prismXRem x y z
    set y' := prismYRem x y z
    set r := prismZRem x y z
    set c := nwCoupling3 x' y'
    set B := 1 - ((u 0 + u 1 + u 2) + (dx 0 + dx 1 + dx 2) + (dy 0 + dy 1 + dy 2) +
      ((c 0 0 + c 0 1 + c 0 2) + (c 1 0 + c 1 1 + c 1 2) + (c 2 0 + c 2 1 + c 2 2)) +
      (nwRowSlack3 x' y' 0 + nwRowSlack3 x' y' 1 + nwRowSlack3 x' y' 2) +
      (nwColSlack3 x' y' 0 + nwColSlack3 x' y' 1 + nwColSlack3 x' y' 2))
    have hc_sum := hnw.2.2.2
    have hB_or :
        1 - (y 0 + y 1 + y 2 + (dx 0 + dx 1 + dx 2)) ≤ B ∨
          1 - (x 0 + x 1 + x 2 + (dy 0 + dy 1 + dy 2)) ≤ B := by
      rcases min_cases (x' 0 + x' 1 + x' 2) (y' 0 + y' 1 + y' 2) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left
        rw [hm] at hc_sum
        dsimp [B, nwRowSlack3, nwColSlack3, x', y', prismXRem, prismYRem] at hc_sum ⊢
        linarith
      · right
        rw [hm] at hc_sum
        dsimp [B, nwRowSlack3, nwColSlack3, x', y', prismXRem, prismYRem] at hc_sum ⊢
        linarith
    have hr_le_both :
        (r 0 ≤ 1 - (x 0 + x 1 + x 2 + (dy 0 + dy 1 + dy 2)) ∧
          r 1 ≤ 1 - (x 0 + x 1 + x 2 + (dy 0 + dy 1 + dy 2)) ∧
          r 2 ≤ 1 - (x 0 + x 1 + x 2 + (dy 0 + dy 1 + dy 2))) ∧
        (r 0 ≤ 1 - (y 0 + y 1 + y 2 + (dx 0 + dx 1 + dx 2)) ∧
          r 1 ≤ 1 - (y 0 + y 1 + y 2 + (dx 0 + dx 1 + dx 2)) ∧
          r 2 ≤ 1 - (y 0 + y 1 + y 2 + (dx 0 + dx 1 + dx 2))) := by
      dsimp [r, prismZRem, dx, dy, prismDX, prismDY]
      by_cases hYX : y 0 + y 1 + y 2 ≤ x 0 + x 1 + x 2
      · simp only [if_pos hYX]
        have hdef := prism_deficit_rung_bound_of_le
          (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2)
          htriX htriY hdu0 hdu1 hdu2 hdv0 hdv1 hdv2
          hhX0 hhX1 hhX2 hYX
        have hm0 := le_max_right 0 (z 0 - u 0 - (1 - (x 0 + x 1 + x 2)))
        have hm1 := le_max_right 0 (z 1 - u 1 - (1 - (x 0 + x 1 + x 2)))
        have hm2 := le_max_right 0 (z 2 - u 2 - (1 - (x 0 + x 1 + x 2)))
        dsimp [u, prismU] at hdef hm0 hm1 hm2 ⊢
        refine ⟨⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith [hdef.1], by linarith [hdef.2.1], by linarith [hdef.2.2]⟩⟩
      · simp only [if_neg hYX]
        have hXY : x 0 + x 1 + x 2 ≤ y 0 + y 1 + y 2 := le_of_not_ge hYX
        have hu_symm : ∀ k : Fin 3,
            min (z k) (min (y k) (x k)) = u k := by
          intro k; dsimp [u, prismU]; rw [min_comm (y k) (x k)]
        have hdef := prism_deficit_rung_bound_of_le
          (y 0) (y 1) (y 2) (x 0) (x 1) (x 2) (z 0) (z 1) (z 2)
          htriY htriX hdv0 hdv1 hdv2 hdu0 hdu1 hdu2
          hhY0 hhY1 hhY2 hXY
        dsimp at hdef
        rw [hu_symm 0, hu_symm 1, hu_symm 2] at hdef
        have hm0 := le_max_right 0 (z 0 - u 0 - (1 - (y 0 + y 1 + y 2)))
        have hm1 := le_max_right 0 (z 1 - u 1 - (1 - (y 0 + y 1 + y 2)))
        have hm2 := le_max_right 0 (z 2 - u 2 - (1 - (y 0 + y 1 + y 2)))
        refine ⟨⟨by linarith [hdef.1], by linarith [hdef.2.1], by linarith [hdef.2.2]⟩,
          ⟨by linarith, by linarith, by linarith⟩⟩
    have hr_le_B : r 0 ≤ B ∧ r 1 ≤ B ∧ r 2 ≤ B := by
      rcases hB_or with hB1 | hB2
      · exact ⟨le_trans hr_le_both.2.1 hB1, le_trans hr_le_both.2.2.1 hB1,
          le_trans hr_le_both.2.2.2 hB1⟩
      · exact ⟨le_trans hr_le_both.1.1 hB2, le_trans hr_le_both.1.2.1 hB2,
          le_trans hr_le_both.1.2.2 hB2⟩
    have hrB := hrung.2 B hr_le_B.1 hr_le_B.2.1 hr_le_B.2.2
    dsimp [B] at hrB
    linarith
  refine ⟨?_, ?_⟩
  · intro j
    rcases j with k | (k | (k | (⟨i, l⟩ | (i | (l | (r | ⟨⟩))))))
    · exact hu_nonneg k
    · exact hdx_nonneg k
    · exact hdy_nonneg k
    · exact hnw.1 i l
    · exact hnw.2.1 i
    · exact hnw.2.2.1 l
    · exact hrung.1 r
    · dsimp [prismPolytopeWeights]; linarith
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_unique]
    dsimp [prismPolytopeWeights, prismNonEmptySum]
    ring

set_option maxHeartbeats 600000 in
/-- **`G135` (Closed-Form 32-Matching Polytope Decomposition on the 6-Vertex, 9-Edge Triangular
Prism `K_3 □ K_2`)**:
For any 6 pairwise distinct vertices `u₀, u₁, u₂, v₀, v₁, v₂ ∈ V` and any 9 non-negative edge
weights/excesses `x, y, z : Fin 3 → ℝ` satisfying the 2 triangle odd-set bounds (`x 0 + x 1 + x 2 ≤ 1`,
`y 0 + y 1 + y 2 ≤ 1`), the 6 cubic vertex degree bounds (`x (k+1) + x (k+2) + z k ≤ 1`,
`y (k+1) + y (k+2) + z k ≤ 1`), and the 6 five-vertex House Graph bounds (`X + y k + z (k+1) + z (k+2) ≤ 2`,
`Y + x k + z (k+1) + z (k+2) ≤ 2`):
1. The total 9-edge sum satisfies `(x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) + (z 0 + z 1 + z 2) ≤ 3`;
2. Every candidate `prismCand u₀ u₁ u₂ v₀ v₁ v₂ j` (`j : PrismMatchingIdx`, 32 matchings) is a
   valid matching with no reversed edges;
3. Every closed-form weight `prismPolytopeWeights x y z j` is non-negative and the 32 weights sum
   to `1`;
4. For every edge `e : PrismEdgeIdx`, the weighted matching indicator sum equals
   `prismEdgeVec x y z e` **exactly**. -/
theorem triangularPrism_closedForm_matching_decomposition
    {V : Type*} [DecidableEq V]
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hu0v0 : u₀ ≠ v₀) (hu0v1 : u₀ ≠ v₁) (hu0v2 : u₀ ≠ v₂)
    (hu1v0 : u₁ ≠ v₀) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v0 : u₂ ≠ v₀) (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂)
    (x y z : Fin 3 → ℝ)
    (hx : ∀ i : Fin 3, 0 ≤ x i)
    (hy : ∀ i : Fin 3, 0 ≤ y i)
    (hz : ∀ i : Fin 3, 0 ≤ z i)
    (htriX : x 0 + x 1 + x 2 ≤ 1)
    (htriY : y 0 + y 1 + y 2 ≤ 1)
    (hdu0 : x 1 + x 2 + z 0 ≤ 1)
    (hdu1 : x 0 + x 2 + z 1 ≤ 1)
    (hdu2 : x 0 + x 1 + z 2 ≤ 1)
    (hdv0 : y 1 + y 2 + z 0 ≤ 1)
    (hdv1 : y 0 + y 2 + z 1 ≤ 1)
    (hdv2 : y 0 + y 1 + z 2 ≤ 1)
    (hhX0 : (x 0 + x 1 + x 2) + y 0 + z 1 + z 2 ≤ 2)
    (hhX1 : (x 0 + x 1 + x 2) + y 1 + z 0 + z 2 ≤ 2)
    (hhX2 : (x 0 + x 1 + x 2) + y 2 + z 0 + z 1 ≤ 2)
    (hhY0 : (y 0 + y 1 + y 2) + x 0 + z 1 + z 2 ≤ 2)
    (hhY1 : (y 0 + y 1 + y 2) + x 1 + z 0 + z 2 ≤ 2)
    (hhY2 : (y 0 + y 1 + y 2) + x 2 + z 0 + z 1 ≤ 2) :
    ((x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) + (z 0 + z 1 + z 2) ≤ 3) ∧
      (∀ j : PrismMatchingIdx, IsValidMatching (prismCand u₀ u₁ u₂ v₀ v₁ v₂ j)) ∧
      (∀ (j : PrismMatchingIdx) (e : PrismEdgeIdx),
        (prismDst u₀ u₁ u₂ v₀ v₁ v₂ e, prismSrc u₀ u₁ u₂ v₀ v₁ v₂ e) ∉
          prismCand u₀ u₁ u₂ v₀ v₁ v₂ j) ∧
      (∀ j : PrismMatchingIdx, 0 ≤ prismPolytopeWeights x y z j) ∧
      (∑ j : PrismMatchingIdx, prismPolytopeWeights x y z j) = 1 ∧
      (∀ e : PrismEdgeIdx,
        (∑ j : PrismMatchingIdx,
          prismPolytopeWeights x y z j *
            (if (prismSrc u₀ u₁ u₂ v₀ v₁ v₂ e, prismDst u₀ u₁ u₂ v₀ v₁ v₂ e) ∈
                prismCand u₀ u₁ u₂ v₀ v₁ v₂ j
              then (1 : ℝ) else 0)) = prismEdgeVec x y z e) := by
  have hu10 := hu01.symm; have hu20 := hu02.symm; have hu21 := hu12.symm
  have hv10 := hv01.symm; have hv20 := hv02.symm; have hv21 := hv12.symm
  have hv0u0 := hu0v0.symm; have hv1u0 := hu0v1.symm; have hv2u0 := hu0v2.symm
  have hv0u1 := hu1v0.symm; have hv1u1 := hu1v1.symm; have hv2u1 := hu1v2.symm
  have hv0u2 := hu2v0.symm; have hv1u2 := hu2v1.symm; have hv2u2 := hu2v2.symm
  have hw := prismPolytopeWeights_nonneg_and_sum x y z hx hy hz
    htriX htriY hdu0 hdu1 hdu2 hdv0 hdv1 hdv2
    hhX0 hhX1 hhX2 hhY0 hhY1 hhY2
  refine ⟨by linarith, ?_, ?_, hw.1, hw.2, ?_⟩
  · intro j
    rcases j with k | (k | (k | (⟨i, l⟩ | (i | (l | (r | ⟨⟩)))))) <;>
    (try rcases r with ⟨⟩ | (rk | rk)) <;>
    (try fin_cases k) <;>
    (try fin_cases i) <;>
    (try fin_cases l) <;>
    (try fin_cases rk) <;>
    { dsimp [prismCand, prismRungCand, prismXSrc, prismXDst, prismZSrc,
        IsValidMatching, matchingVertices]
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_self, and_self, not_false_eq_true,
        hu01, hu02, hu12, hv01, hv02, hv12,
        hu0v0, hu0v1, hu0v2, hu1v0, hu1v1, hu1v2, hu2v0, hu2v1, hu2v2,
        hu10, hu20, hu21, hv10, hv20, hv21,
        hv1u0, hv2u0, hv0u1, hv2u1, hv0u2, hv1u2] }
  · intro j e
    rcases j with k | (k | (k | (⟨i, l⟩ | (i | (l | (r | ⟨⟩)))))) <;>
    rcases e with m | (m | m) <;>
    (try rcases r with ⟨⟩ | (rk | rk)) <;>
    (try fin_cases k) <;>
    (try fin_cases i) <;>
    (try fin_cases l) <;>
    (try fin_cases rk) <;>
    (try fin_cases m) <;>
    { dsimp [prismCand, prismRungCand, prismSrc, prismDst, prismXSrc, prismXDst, prismZSrc]
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        or_self, and_self, and_false, and_true, not_false_eq_true,
        hu01, hu02, hu12, hv01, hv02, hv12,
        hu0v0, hu0v1, hu0v2, hu1v0, hu1v1, hu1v2, hu2v0, hu2v1, hu2v2,
        hu10, hu20, hu21, hv10, hv20, hv21,
        hv0u0, hv1u0, hv2u0, hv0u1, hv1u1, hv2u1, hv0u2, hv1u2, hv2u2] }
  · intro e
    rcases e with m | (m | m) <;> fin_cases m <;>
    { simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fintype.sum_unique]
      dsimp [prismSrc, prismDst, prismXSrc, prismXDst, prismZSrc,
        prismCand, prismRungCand, prismPolytopeWeights, prismEdgeVec,
        nwRowSlack3, nwColSlack3, prismRungWeights, prismXRem, prismYRem, prismZRem]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, or_self, if_true, if_false,
        hu01, hu02, hu12, hv01, hv02, hv12,
        hu0v0, hu0v1, hu0v2, hu1v0, hu1v1, hu1v2, hu2v0, hu2v1, hu2v2,
        hu10, hu20, hu21, hv10, hv20, hv21,
        hv0u0, hv1u0, hv2u0, hv0u1, hv1u1, hv2u1, hv0u2, hv1u2, hv2u2]
      ring }

/-- Helper lemma: on any 5 pairwise distinct vertices `a₀, a₁, b₁, b₂, a₂ ∈ V` forming a 6-edge
House subgraph of a triangular prism (triangle `{a₀, a₁, a₂}` plus 3-edge path
`(a₁, b₁), (b₁, b₂), (b₂, a₂)`), the 6-edge excess sum is unconditionally at most `2`. -/
private theorem houseSubgraph_prism_bound
    {V : Type*} [DecidableEq V] [Fintype V]
    {a₀ a₁ b₁ b₂ a₂ : V}
    (ha01 : a₀ ≠ a₁) (ha0b1 : a₀ ≠ b₁) (ha0b2 : a₀ ≠ b₂) (ha02 : a₀ ≠ a₂)
    (ha1b1 : a₁ ≠ b₁) (ha1b2 : a₁ ≠ b₂) (ha12 : a₁ ≠ a₂)
    (hb1b2 : b₁ ≠ b₂) (hb1a2 : b₁ ≠ a₂) (hb2a2 : b₂ ≠ a₂)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    (sdpEdgeExcess (statePauliGram ρ a₁ a₂) +
      sdpEdgeExcess (statePauliGram ρ a₂ a₀) +
      sdpEdgeExcess (statePauliGram ρ a₀ a₁)) +
      sdpEdgeExcess (statePauliGram ρ b₁ b₂) +
      sdpEdgeExcess (statePauliGram ρ a₁ b₁) +
      sdpEdgeExcess (statePauliGram ρ a₂ b₂) ≤ 2 := by
  have hh := (triangle_exists_zero_sdpEdgeExcess_and_houseGraph_oddSet
    ha01 ha0b1 ha0b2 ha02 ha1b1 ha1b2 ha12 hb1b2 hb1a2 hb2a2 hρ htr).2.2.2
  rw [Fin.sum_univ_five] at hh
  dsimp [c5Src, c5Dst] at hh
  rw [statePauliGram_symm ρ b₂ a₂, statePauliGram_symm ρ a₂ a₁] at hh
  linarith

/-- For any physical `n`-qubit density matrix `ρ` (`hρ : ρ.PosSemidef`, `Matrix.trace ρ = 1`) and
any 6 pairwise distinct vertices `u₀, u₁, u₂, v₀, v₁, v₂ ∈ V`, the 9 edge excesses of the
triangular prism `K_3 □ K_2` unconditionally satisfy all 17 inequalities of
`triangularPrism_closedForm_matching_decomposition`. -/
theorem statePauliGram_triangularPrism_constraints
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
    let z : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (prismZSrc u₀ u₁ u₂ i) (prismZSrc v₀ v₁ v₂ i))
    (∀ i : Fin 3, 0 ≤ x i) ∧
      (∀ i : Fin 3, 0 ≤ y i) ∧
      (∀ i : Fin 3, 0 ≤ z i) ∧
      (x 0 + x 1 + x 2 ≤ 1 ∧ y 0 + y 1 + y 2 ≤ 1) ∧
      (x 1 + x 2 + z 0 ≤ 1 ∧ x 0 + x 2 + z 1 ≤ 1 ∧ x 0 + x 1 + z 2 ≤ 1) ∧
      (y 1 + y 2 + z 0 ≤ 1 ∧ y 0 + y 2 + z 1 ≤ 1 ∧ y 0 + y 1 + z 2 ≤ 1) ∧
      ((x 0 + x 1 + x 2) + y 0 + z 1 + z 2 ≤ 2 ∧
        (x 0 + x 1 + x 2) + y 1 + z 0 + z 2 ≤ 2 ∧
        (x 0 + x 1 + x 2) + y 2 + z 0 + z 1 ≤ 2) ∧
      ((y 0 + y 1 + y 2) + x 0 + z 1 + z 2 ≤ 2 ∧
        (y 0 + y 1 + y 2) + x 1 + z 0 + z 2 ≤ 2 ∧
        (y 0 + y 1 + y 2) + x 2 + z 0 + z 1 ≤ 2) := by
  intro x y z
  have hu10 := hu01.symm; have hu20 := hu02.symm; have hu21 := hu12.symm
  have hv10 := hv01.symm; have hv20 := hv02.symm; have hv21 := hv12.symm
  have hv0u0 := hu0v0.symm; have hv1u0 := hu0v1.symm; have hv2u0 := hu0v2.symm
  have hv0u1 := hu1v0.symm; have hv1u1 := hu1v1.symm; have hv2u1 := hu1v2.symm
  have hv0u2 := hu2v0.symm; have hv1u2 := hu2v1.symm; have hv2u2 := hu2v2.symm
  have hx0 : ∀ i : Fin 3, 0 ≤ x i := fun _ => le_max_right _ 0
  have hy0 : ∀ i : Fin 3, 0 ≤ y i := fun _ => le_max_right _ 0
  have hz0 : ∀ i : Fin 3, 0 ≤ z i := fun _ => le_max_right _ 0
  have htriX : x 0 + x 1 + x 2 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr u₀ u₁ u₂ hu01 hu12 hu02).2.2.2.2.2
    simp [x, prismXSrc, prismXDst]
    rw [statePauliGram_symm ρ u₂ u₀]
    linarith
  have htriY : y 0 + y 1 + y 2 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ v₂ hv01 hv12 hv02).2.2.2.2.2
    simp [y, prismXSrc, prismXDst]
    rw [statePauliGram_symm ρ v₂ v₀]
    linarith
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
  have hdu0 : x 1 + x 2 + z 0 ≤ 1 := by
    have h := hstar3 u₀ u₂ u₁ v₀ hu02 hu01 hu0v0 hu21 hu2v0 hu1v0
    simp [x, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ u₂ u₀]
    exact h
  have hdu1 : x 0 + x 2 + z 1 ≤ 1 := by
    have h := hstar3 u₁ u₂ u₀ v₁ hu12 hu10 hu1v1 hu20 hu2v1 hu0v1
    simp [x, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ u₀ u₁]
    exact h
  have hdu2 : x 0 + x 1 + z 2 ≤ 1 := by
    have h := hstar3 u₂ u₁ u₀ v₂ hu21 hu20 hu2v2 hu10 hu1v2 hu0v2
    simp [x, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ u₁ u₂]
    exact h
  have hdv0 : y 1 + y 2 + z 0 ≤ 1 := by
    have h := hstar3 v₀ v₂ v₁ u₀ hv02 hv01 hv0u0 hv21 hv2u0 hv1u0
    simp [y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₂ v₀, statePauliGram_symm ρ u₀ v₀]
    exact h
  have hdv1 : y 0 + y 2 + z 1 ≤ 1 := by
    have h := hstar3 v₁ v₂ v₀ u₁ hv12 hv10 hv1u1 hv20 hv2u1 hv0u1
    simp [y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₀ v₁, statePauliGram_symm ρ u₁ v₁]
    exact h
  have hdv2 : y 0 + y 1 + z 2 ≤ 1 := by
    have h := hstar3 v₂ v₁ v₀ u₂ hv21 hv20 hv2u2 hv10 hv1u2 hv0u2
    simp [y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₁ v₂, statePauliGram_symm ρ u₂ v₂]
    exact h
  have hhX0 : (x 0 + x 1 + x 2) + y 0 + z 1 + z 2 ≤ 2 :=
    houseSubgraph_prism_bound hu01 hu0v1 hu0v2 hu02 hu1v1 hu1v2 hu12 hv12 hv1u2 hv2u2 hρ htr
  have hhX1 : (x 0 + x 1 + x 2) + y 1 + z 0 + z 2 ≤ 2 := by
    have h := houseSubgraph_prism_bound hu12 hu1v2 hu1v0 hu10 hu2v2 hu2v0 hu20 hv20 hv2u0 hv0u0 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    linarith
  have hhX2 : (x 0 + x 1 + x 2) + y 2 + z 0 + z 1 ≤ 2 := by
    have h := houseSubgraph_prism_bound hu20 hu2v0 hu2v1 hu21 hu0v0 hu0v1 hu01 hv01 hv0u1 hv1u1 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    linarith
  have hhY0 : (y 0 + y 1 + y 2) + x 0 + z 1 + z 2 ≤ 2 := by
    have h := houseSubgraph_prism_bound hv01 hv0u1 hv0u2 hv02 hv1u1 hv1u2 hv12 hu12 hu1v2 hu2v2 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₁ u₁, statePauliGram_symm ρ v₂ u₂] at h
    linarith
  have hhY1 : (y 0 + y 1 + y 2) + x 1 + z 0 + z 2 ≤ 2 := by
    have h := houseSubgraph_prism_bound hv12 hv1u2 hv1u0 hv10 hv2u2 hv2u0 hv20 hu20 hu2v0 hu0v0 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₂ u₂, statePauliGram_symm ρ v₀ u₀] at h
    linarith
  have hhY2 : (y 0 + y 1 + y 2) + x 2 + z 0 + z 1 ≤ 2 := by
    have h := houseSubgraph_prism_bound hv20 hv2u0 hv2u1 hv21 hv0u0 hv0u1 hv01 hu01 hu0v1 hu1v1 hρ htr
    simp [x, y, z, prismXSrc, prismXDst, prismZSrc]
    rw [statePauliGram_symm ρ v₀ u₀, statePauliGram_symm ρ v₁ u₁] at h
    linarith
  exact ⟨hx0, hy0, hz0, ⟨htriX, htriY⟩, ⟨hdu0, hdu1, hdu2⟩, ⟨hdv0, hdv1, hdv2⟩,
    ⟨hhX0, hhX1, hhX2⟩, ⟨hhY0, hhY1, hhY2⟩⟩

/-- **`G136` (Unconditional End-to-End Quantum-State-to-Quantum-State Approximation on the
6-Vertex, 9-Edge Triangular Prism `K_3 □ K_2`)**:
For any 6 pairwise distinct vertices `u₀, u₁, u₂, v₀, v₁, v₂ ∈ V`, any non-negative edge weights
`w : PrismEdgeIdx → ℝ` (`0 ≤ w e`), any physical `n`-qubit reference density matrix `ρ_ref`
(`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K` — with
**zero** extra spectral or SDP hypotheses — the 32-matching candidate family
`prismCand u₀ u₁ u₂ v₀ v₁ v₂` and closed-form distribution `prismPolytopeWeights x y z` satisfy:
1. Unconditional 9-edge sum bound `(∑ e : PrismEdgeIdx, prismEdgeVec x y z e) ≤ 3`, matching
   validity, non-negativity, unit sum, and exact edge reconstruction on all 9 edges of `K_3 □ K_2`;
2. Every rounded sample `Z` and every multi-sample batch `Z_batch` produces a physical `n`-qubit
   density matrix (`PosSemidef`, `trace = 1`);
3. Single-sample and Best-of-`N` `idealRatio = 7679 / 12500` expectation guarantees:
   `idealRatio * E(ρ_ref) ≤ ∫ Z, E(Z) ∂threeRowLaw` and
   `idealRatio * E(ρ_ref) ≤ ∫ Z_batch, E_best(Z_batch) ∂batchThreeRowLaw`;
4. Under the five-stage finite-precision error budget `∑ ε_stage ≤ 1 / 400000`, achieves
   `finiteRatio * E(ρ_ref) ≤ E_compiled` (`61431 / 100000`) and strict `targetRatio = 6143 / 10000`
   dominance. -/
theorem triangularPrism_unconditional_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hu0v0 : u₀ ≠ v₀) (hu0v1 : u₀ ≠ v₁) (hu0v2 : u₀ ≠ v₂)
    (hu1v0 : u₁ ≠ v₀) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v0 : u₂ ≠ v₀) (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂)
    (w : PrismEdgeIdx → ℝ) (hw : ∀ e : PrismEdgeIdx, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := prismSrc u₀ u₁ u₂ v₀ v₁ v₂
    let dst := prismDst u₀ u₁ u₂ v₀ v₁ v₂
    let x : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (prismXSrc u₀ u₁ u₂ i) (prismXDst u₀ u₁ u₂ i))
    let y : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (prismXSrc v₀ v₁ v₂ i) (prismXDst v₀ v₁ v₂ i))
    let z : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (prismZSrc u₀ u₁ u₂ i) (prismZSrc v₀ v₁ v₂ i))
    let cand := prismCand u₀ u₁ u₂ v₀ v₁ v₂
    let p := prismPolytopeWeights x y z
    let j₀ : PrismMatchingIdx :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    ((x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) + (z 0 + z 1 + z 2) ≤ 3) ∧
      (∀ j : PrismMatchingIdx, IsValidMatching (cand j)) ∧
      (∀ j : PrismMatchingIdx, 0 ≤ p j) ∧
      (∑ j : PrismMatchingIdx, p j) = 1 ∧
      (∀ e : PrismEdgeIdx,
        (∑ j : PrismMatchingIdx,
          p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) =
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
      (((1 / 4 : ℝ) * (∑ e : PrismEdgeIdx, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : PrismEdgeIdx, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst x y z cand p j₀ gVec E E_best
  obtain ⟨hx, hy, hz, ⟨htriX, htriY⟩, ⟨hdu0, hdu1, hdu2⟩, ⟨hdv0, hdv1, hdv2⟩,
    ⟨hhX0, hhX1, hhX2⟩, ⟨hhY0, hhY1, hhY2⟩⟩ :=
    statePauliGram_triangularPrism_constraints
      hu01 hu02 hu12 hv01 hv02 hv12
      hu0v0 hu0v1 hu0v2 hu1v0 hu1v1 hu1v2 hu2v0 hu2v1 hu2v2 hρ htr
  obtain ⟨hsum3, hvalid, horient, hp0, hp1, hcov_eq⟩ :=
    triangularPrism_closedForm_matching_decomposition
      hu01 hu02 hu12 hv01 hv02 hv12
      hu0v0 hu0v1 hu0v2 hu1v0 hu1v1 hu1v2 hu2v0 hu2v1 hu2v2
      x y z hx hy hz htriX htriY hdu0 hdu1 hdu2 hdv0 hdv1 hdv2
      hhX0 hhX1 hhX2 hhY0 hhY1 hhY2
  have hne : ∀ e : PrismEdgeIdx, src e ≠ dst e := by
    intro e
    rcases e with m | (m | m) <;> fin_cases m <;>
      dsimp [src, dst, prismSrc, prismDst, prismXSrc, prismXDst, prismZSrc]
    · exact hu12
    · exact hu02.symm
    · exact hu01
    · exact hv12
    · exact hv02.symm
    · exact hv01
    · exact hu0v0
    · exact hu1v1
    · exact hu2v2
  have hcov_exact : ∀ e : PrismEdgeIdx,
      (∑ j : PrismMatchingIdx,
        p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) =
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e
    rw [hcov_eq e]
    rcases e with m | (m | m) <;> rfl
  have hcov_le : ∀ e : PrismEdgeIdx,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : PrismMatchingIdx, p j * (if (src e, dst e) ∈ cand j then 1 else 0) := by
    intro e; exact le_of_eq (hcov_exact e).symm
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hp1 hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hp1 hcov_le k₀
  exact ⟨hsum3, hvalid, hp0, hp1, hcov_exact, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ## Part II: 7-Cycle `C_7` Coupled Operator Identities, Closed-Form 29-Matching Decomposition of `P_match(C_7)`, Even-Rim Wheel `W_{2m}`, and Double-Roofed Heptagon (`G137`–`G140`) -/

/-- Explicit 7-term expansion of `∑ i : Fin 7, f i`. -/
theorem fin_sum_univ_seven {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero, ← add_assoc]
  rfl

/-- Source vertex map `c7Src` for the 7 edges of the 7-cycle `C_7` on `v₀, v₁, v₂, v₃, v₄, v₅, v₆`. -/
def c7Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (i : Fin 7) : V :=
  match i.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | 4 => v₄
  | 5 => v₅
  | _ => v₆

/-- Destination vertex map `c7Dst` for the 7 edges of the 7-cycle `C_7`:
`c7Dst i = c7Src (i + 1)`. -/
def c7Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (i : Fin 7) : V :=
  match i.val with
  | 0 => v₁
  | 1 => v₂
  | 2 => v₃
  | 3 => v₄
  | 4 => v₅
  | 5 => v₆
  | _ => v₀

/-- Destination vertex map `c7Chord2Dst` for the 7 distance-2 chords `(v_i, v_{i+2})` of `C_7`. -/
def c7Chord2Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (i : Fin 7) : V :=
  match i.val with
  | 0 => v₂
  | 1 => v₃
  | 2 => v₄
  | 3 => v₅
  | 4 => v₆
  | 5 => v₀
  | _ => v₁

/-- Embedded 7-cycle Hamiltonian `sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆`. -/
def sevenCycleHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 7,
    embedTwoQubit (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) qmcEdgeTerm

/-- Embedded distance-2 heptagram Hamiltonian `sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆`. -/
def sevenChord2Hamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 7,
    embedTwoQubit (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Chord2Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) qmcEdgeTerm

/-- The `i`-th 2-leaf cycle star operator `c7CycleStar` centered at `c7Dst i = v_{i+1}`. -/
def c7CycleStar {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (i : Fin 7) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedTwoQubit (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) qmcEdgeTerm +
    embedTwoQubit (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ (i + 1)) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ (i + 1)) qmcEdgeTerm

private theorem sevenCycle_real_oddSet_of_adj_and_sum
    (e0 e1 e2 e3 e4 e5 e6 x0 x1 x2 x3 x4 x5 x6 : ℝ)
    (hx0_def : x0 = max (2 * e0 - 1) 0)
    (hx1_def : x1 = max (2 * e1 - 1) 0)
    (hx2_def : x2 = max (2 * e2 - 1) 0)
    (hx3_def : x3 = max (2 * e3 - 1) 0)
    (hx4_def : x4 = max (2 * e4 - 1) 0)
    (hx5_def : x5 = max (2 * e5 - 1) 0)
    (hx6_def : x6 = max (2 * e6 - 1) 0)
    (hd0 : x0 + x1 ≤ 1) (hd1 : x1 + x2 ≤ 1) (hd2 : x2 + x3 ≤ 1)
    (hd3 : x3 + x4 ≤ 1) (hd4 : x4 + x5 ≤ 1) (hd5 : x5 + x6 ≤ 1) (hd6 : x6 + x0 ≤ 1)
    (hcond : (x0 = 0 ∨ x1 = 0 ∨ x2 = 0 ∨ x3 = 0 ∨ x4 = 0 ∨ x5 = 0 ∨ x6 = 0) ∨
      e0 + e1 + e2 + e3 + e4 + e5 + e6 ≤ 5) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 ≤ 3 := by
  rcases hcond with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hsum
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
                · linarith
                · linarith
              · linarith
            · linarith
          · linarith
        · linarith
      · linarith
    · linarith

set_option maxHeartbeats 800000 in
/-- **`G137` (Coupled 7-Cycle / Heptagram Operator Identities, Quadratic Star Energy Inequality,
and Subpath / Conditional Odd-Set Bounds on `C_7`)**:
For any 7 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆ ∈ V` and any physical `n`-qubit
density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_cycle := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re`,
`E_chord2 := (Matrix.trace (sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re`, and
`x i := sdpEdgeExcess (statePauliGram ρ (c7Src ... i) (c7Dst ... i))`.
Then:
1. Exact 7-qubit coupled triangle and 2-leaf star operator identities:
   - `∑ i : Fin 7, embeddedTriangleHamiltonian (c7Src ... i) (c7Dst ... i) (c7Dst ... (i + 1)) = (2 : ℂ) • sevenCycleHamiltonian ... + sevenChord2Hamiltonian ...`,
   - `(∑ i : Fin 7, c7CycleStar ... i * c7CycleStar ... i) + (1 / 2 : ℂ) • sevenChord2Hamiltonian ... = (3 : ℂ) • sevenCycleHamiltonian ...`;
2. Unconditional coupled energy and quadratic star bounds:
   `2 * E_cycle + E_chord2 ≤ 21 / 2` and `(4 / 7 : ℝ) * E_cycle ^ 2 + (1 / 2 : ℝ) * E_chord2 ≤ 3 * E_cycle`;
3. Unconditional adjacent degree bounds and 6-edge subpath bounds:
   `∀ i : Fin 7, x i + x (i + 1) ≤ 1` and `∀ k : Fin 7, (∑ i : Fin 7, x i) ≤ 3 + x k`;
4. Conditional 7-cycle odd-set inequality:
   `((∃ k : Fin 7, x k = 0) ∨ E_cycle ≤ 5) → (∑ i : Fin 7, x i) ≤ 3`. -/
theorem sevenCycle_coupled_operator_and_excess_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆)
    (h56 : v₅ ≠ v₆)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_cycle := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    let E_chord2 := (Matrix.trace (sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    let x : Fin 7 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))
    ((∑ i : Fin 7,
        embeddedTriangleHamiltonian
          (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
          (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
          (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ (i + 1))) =
      (2 : ℂ) • sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ +
        sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ ∧
      (∑ i : Fin 7,
          c7CycleStar v₀ v₁ v₂ v₃ v₄ v₅ v₆ i * c7CycleStar v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) +
        (1 / 2 : ℂ) • sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ =
        (3 : ℂ) • sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆) ∧
    (2 * E_cycle + E_chord2 ≤ 21 / 2 ∧
      (4 / 7 : ℝ) * E_cycle ^ 2 + (1 / 2 : ℝ) * E_chord2 ≤ 3 * E_cycle) ∧
    (∀ i : Fin 7, x i + x (i + 1) ≤ 1) ∧
    (∀ k : Fin 7, (∑ i : Fin 7, x i) ≤ 3 + x k) ∧
    (((∃ k : Fin 7, x k = 0) ∨ E_cycle ≤ 5) → (∑ i : Fin 7, x i) ≤ 3) := by
  intro E_cycle E_chord2 x
  have h10 := h01.symm; have h20 := h02.symm; have h50 := h05.symm; have h60 := h06.symm
  have h21 := h12.symm; have h31 := h13.symm; have h61 := h16.symm
  have h32 := h23.symm; have h42 := h24.symm
  have h43 := h34.symm; have h53 := h35.symm
  have h54 := h45.symm; have h64 := h46.symm
  have h65 := h56.symm
  have htri_op :
      (∑ i : Fin 7,
          embeddedTriangleHamiltonian
            (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
            (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i)
            (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ (i + 1))) =
        (2 : ℂ) • sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ +
          sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ := by
    unfold sevenCycleHamiltonian sevenChord2Hamiltonian embeddedTriangleHamiltonian
    rw [fin_sum_univ_seven, fin_sum_univ_seven, fin_sum_univ_seven]
    dsimp [c7Src, c7Dst, c7Chord2Dst]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hstar_op :
      (∑ i : Fin 7,
          c7CycleStar v₀ v₁ v₂ v₃ v₄ v₅ v₆ i * c7CycleStar v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) +
        (1 / 2 : ℂ) • sevenChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ =
        (3 : ℂ) • sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ := by
    have hs0 := twoLeafStar_sq_add_half_leafEdge v₁ v₀ v₂ h10 h12 h02
    have hs1 := twoLeafStar_sq_add_half_leafEdge v₂ v₁ v₃ h21 h23 h13
    have hs2 := twoLeafStar_sq_add_half_leafEdge v₃ v₂ v₄ h32 h34 h24
    have hs3 := twoLeafStar_sq_add_half_leafEdge v₄ v₃ v₅ h43 h45 h35
    have hs4 := twoLeafStar_sq_add_half_leafEdge v₅ v₄ v₆ h54 h56 h46
    have hs5 := twoLeafStar_sq_add_half_leafEdge v₆ v₅ v₀ h65 h60 h50
    have hs6 := twoLeafStar_sq_add_half_leafEdge v₀ v₆ v₁ h06 h01 h61
    rw [embedTwoQubit_qmcEdgeTerm_symm v₀ v₁ h01] at hs0
    rw [embedTwoQubit_qmcEdgeTerm_symm v₁ v₂ h12] at hs1
    rw [embedTwoQubit_qmcEdgeTerm_symm v₂ v₃ h23] at hs2
    rw [embedTwoQubit_qmcEdgeTerm_symm v₃ v₄ h34] at hs3
    rw [embedTwoQubit_qmcEdgeTerm_symm v₄ v₅ h45] at hs4
    rw [embedTwoQubit_qmcEdgeTerm_symm v₅ v₆ h56] at hs5
    rw [embedTwoQubit_qmcEdgeTerm_symm v₆ v₀ h60] at hs6
    unfold c7CycleStar sevenCycleHamiltonian sevenChord2Hamiltonian
    rw [fin_sum_univ_seven, fin_sum_univ_seven, fin_sum_univ_seven]
    dsimp [c7Src, c7Dst, c7Chord2Dst]
    ext a b
    have h0 := congr_fun (congr_fun hs0 a) b
    have h1 := congr_fun (congr_fun hs1 a) b
    have h2 := congr_fun (congr_fun hs2 a) b
    have h3 := congr_fun (congr_fun hs3 a) b
    have h4 := congr_fun (congr_fun hs4 a) b
    have h5 := congr_fun (congr_fun hs5 a) b
    have h6 := congr_fun (congr_fun hs6 a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4 h5 h6 ⊢
    linear_combination h0 + h1 + h2 + h3 + h4 + h5 + h6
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
  have hE_cycle_eq : E_cycle = e0 + e1 + e2 + e3 + e4 + e5 + e6 := by
    dsimp [E_cycle, e0, e1, e2, e3, e4, e5, e6]
    unfold sevenCycleHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_seven]
    rfl
  have hE_chord2_eq : E_chord2 = c0 + c1 + c2 + c3 + c4 + c5 + c6 := by
    dsimp [E_chord2, c0, c1, c2, c3, c4, c5, c6]
    unfold sevenChord2Hamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, fin_sum_univ_seven]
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
  have ht0 := htri_energy v₀ v₁ v₂ h01 h12 h02
  have ht1 := htri_energy v₁ v₂ v₃ h12 h23 h13
  have ht2 := htri_energy v₂ v₃ v₄ h23 h34 h24
  have ht3 := htri_energy v₃ v₄ v₅ h34 h45 h35
  have ht4 := htri_energy v₄ v₅ v₆ h45 h56 h46
  have ht5 := htri_energy v₅ v₆ v₀ h56 h60 h50
  have ht6 := htri_energy v₆ v₀ v₁ h60 h01 h61
  have h2cycle_chord : 2 * E_cycle + E_chord2 ≤ 21 / 2 := by
    rw [hE_cycle_eq, hE_chord2_eq]
    dsimp [e0, e1, e2, e3, e4, e5, e6, c0, c1, c2, c3, c4, c5, c6]
    linarith
  have hs0 : (e0 + e1) ^ 2 + (1 / 2 : ℝ) * c0 ≤ (3 / 2 : ℝ) * (e0 + e1) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₁ v₀ v₂ h10 h12 h02
    rw [hsymm_edge v₁ v₀ h10] at h; exact h
  have hs1 : (e1 + e2) ^ 2 + (1 / 2 : ℝ) * c1 ≤ (3 / 2 : ℝ) * (e1 + e2) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₂ v₁ v₃ h21 h23 h13
    rw [hsymm_edge v₂ v₁ h21] at h; exact h
  have hs2 : (e2 + e3) ^ 2 + (1 / 2 : ℝ) * c2 ≤ (3 / 2 : ℝ) * (e2 + e3) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₃ v₂ v₄ h32 h34 h24
    rw [hsymm_edge v₃ v₂ h32] at h; exact h
  have hs3 : (e3 + e4) ^ 2 + (1 / 2 : ℝ) * c3 ≤ (3 / 2 : ℝ) * (e3 + e4) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₄ v₃ v₅ h43 h45 h35
    rw [hsymm_edge v₄ v₃ h43] at h; exact h
  have hs4 : (e4 + e5) ^ 2 + (1 / 2 : ℝ) * c4 ≤ (3 / 2 : ℝ) * (e4 + e5) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₅ v₄ v₆ h54 h56 h46
    rw [hsymm_edge v₅ v₄ h54] at h; exact h
  have hs5 : (e5 + e6) ^ 2 + (1 / 2 : ℝ) * c5 ≤ (3 / 2 : ℝ) * (e5 + e6) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₆ v₅ v₀ h65 h60 h50
    rw [hsymm_edge v₆ v₅ h65] at h; exact h
  have hs6 : (e6 + e0) ^ 2 + (1 / 2 : ℝ) * c6 ≤ (3 / 2 : ℝ) * (e6 + e0) := by
    have h := twoLeafStar_energy_sq_add_half_leaf_le hρ htr v₀ v₆ v₁ h06 h01 h61
    rw [hsymm_edge v₀ v₆ h06] at h; exact h
  have hcs7 :
      (4 / 7 : ℝ) * E_cycle ^ 2 ≤
        (e0 + e1) ^ 2 + (e1 + e2) ^ 2 + (e2 + e3) ^ 2 + (e3 + e4) ^ 2 +
          (e4 + e5) ^ 2 + (e5 + e6) ^ 2 + (e6 + e0) ^ 2 := by
    rw [hE_cycle_eq]
    set s0 := e0 + e1; set s1 := e1 + e2; set s2 := e2 + e3; set s3 := e3 + e4
    set s4 := e4 + e5; set s5 := e5 + e6; set s6 := e6 + e0
    have hident :
        (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2 + s5 ^ 2 + s6 ^ 2) -
          (4 / 7 : ℝ) * (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 =
        (1 / 7 : ℝ) *
          ((s0 - s1) ^ 2 + (s0 - s2) ^ 2 + (s0 - s3) ^ 2 + (s0 - s4) ^ 2 + (s0 - s5) ^ 2 + (s0 - s6) ^ 2 +
            (s1 - s2) ^ 2 + (s1 - s3) ^ 2 + (s1 - s4) ^ 2 + (s1 - s5) ^ 2 + (s1 - s6) ^ 2 +
            (s2 - s3) ^ 2 + (s2 - s4) ^ 2 + (s2 - s5) ^ 2 + (s2 - s6) ^ 2 +
            (s3 - s4) ^ 2 + (s3 - s5) ^ 2 + (s3 - s6) ^ 2 +
            (s4 - s5) ^ 2 + (s4 - s6) ^ 2 + (s5 - s6) ^ 2) := by
      dsimp [s0, s1, s2, s3, s4, s5, s6]; ring
    have hpos :
        0 ≤ (1 / 7 : ℝ) *
          ((s0 - s1) ^ 2 + (s0 - s2) ^ 2 + (s0 - s3) ^ 2 + (s0 - s4) ^ 2 + (s0 - s5) ^ 2 + (s0 - s6) ^ 2 +
            (s1 - s2) ^ 2 + (s1 - s3) ^ 2 + (s1 - s4) ^ 2 + (s1 - s5) ^ 2 + (s1 - s6) ^ 2 +
            (s2 - s3) ^ 2 + (s2 - s4) ^ 2 + (s2 - s5) ^ 2 + (s2 - s6) ^ 2 +
            (s3 - s4) ^ 2 + (s3 - s5) ^ 2 + (s3 - s6) ^ 2 +
            (s4 - s5) ^ 2 + (s4 - s6) ^ 2 + (s5 - s6) ^ 2) := by positivity
    linarith
  have hquad_cycle : (4 / 7 : ℝ) * E_cycle ^ 2 + (1 / 2 : ℝ) * E_chord2 ≤ 3 * E_cycle := by
    rw [hE_cycle_eq] at hcs7
    rw [hE_cycle_eq, hE_chord2_eq]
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
  have hd5 : x 5 + x 6 ≤ 1 := hstar2 v₆ v₅ v₀ h65 h60 h50
  have hd6 : x 6 + x 0 ≤ 1 := hstar2 v₀ v₆ v₁ h06 h01 h61
  have hdeg : ∀ i : Fin 7, x i + x (i + 1) ≤ 1 := by
    intro i
    fin_cases i <;> dsimp
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
    · exact hd5
    · exact hd6
  have hsubpath : ∀ k : Fin 7, (∑ i : Fin 7, x i) ≤ 3 + x k := by
    intro k
    rw [fin_sum_univ_seven]
    fin_cases k <;> dsimp <;> linarith
  have hex_eq : ∀ a b : V, a ≠ b →
      sdpEdgeExcess (statePauliGram ρ a b) =
        max (2 * (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re - 1) 0 := by
    intro a b hab
    unfold sdpEdgeExcess
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, statePauliGram_edge_energy htr a b hab]
  have hodd : ((∃ k : Fin 7, x k = 0) ∨ E_cycle ≤ 5) → (∑ i : Fin 7, x i) ≤ 3 := by
    intro hcond
    rw [fin_sum_univ_seven]
    refine sevenCycle_real_oddSet_of_adj_and_sum e0 e1 e2 e3 e4 e5 e6
      (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
      (hex_eq v₀ v₁ h01) (hex_eq v₁ v₂ h12) (hex_eq v₂ v₃ h23) (hex_eq v₃ v₄ h34)
      (hex_eq v₄ v₅ h45) (hex_eq v₅ v₆ h56) (hex_eq v₆ v₀ h60)
      hd0 hd1 hd2 hd3 hd4 hd5 hd6 ?_
    rcases hcond with ⟨k, hk⟩ | hE5
    · left
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk)))))
    · right
      rw [← hE_cycle_eq]
      exact hE5
  exact ⟨⟨htri_op, hstar_op⟩, ⟨h2cycle_chord, hquad_cycle⟩, hdeg, hsubpath, hodd⟩

/-- Index type `Path3Idx` for the 5 matchings on a 3-edge path `(e₀, e₁, e₂)`:
- `Sum.inl ()`: the 1 size-2 matching `{e₀, e₂}`;
- `Sum.inr (Sum.inl k)` (`k : Fin 3`): the 3 size-1 matchings `{e_k}`;
- `Sum.inr (Sum.inr ())`: the 1 empty matching `[]`. -/
abbrev Path3Idx : Type := Unit ⊕ Fin 3 ⊕ Unit

/-- Candidate matchings `path3Cand` on a 3-edge path `(s0, d0), (s1, d1), (s2, d2)`. -/
def path3Cand {V : Type*} (s0 d0 s1 d1 s2 d2 : V) (idx : Path3Idx) : List (V × V) :=
  match idx with
  | Sum.inl () => [(s0, d0), (s2, d2)]
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => [(s0, d0)]
      | 1 => [(s1, d1)]
      | _ => [(s2, d2)]
  | Sum.inr (Sum.inr ()) => []

/-- Closed-form 5-matching weights `path3Weights C a0 a1 a2` on a 3-edge path with capacity `C`. -/
def path3Weights (C a0 a1 a2 : ℝ) (idx : Path3Idx) : ℝ :=
  let w02 := min a0 a2
  match idx with
  | Sum.inl () => w02
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => a0 - w02
      | 1 => a1
      | _ => a2 - w02
  | Sum.inr (Sum.inr ()) => C - (a0 + a1 + a2 - w02)

/-- Non-negativity and capacity-sum lemma for `path3Weights C a0 a1 a2`. -/
theorem path3Weights_nonneg_and_sum (C a0 a1 a2 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) :
    (∀ idx : Path3Idx, 0 ≤ path3Weights C a0 a1 a2 idx) ∧
      (∑ idx : Path3Idx, path3Weights C a0 a1 a2 idx) = C := by
  have hw02_0 : 0 ≤ min a0 a2 := le_min ha0 ha2
  have hw02_a0 : min a0 a2 ≤ a0 := min_le_left _ _
  have hw02_a2 : min a0 a2 ≤ a2 := min_le_right _ _
  have hempty : a0 + a1 + a2 - min a0 a2 ≤ C := by
    rcases min_cases a0 a2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  refine ⟨?_, ?_⟩
  · intro idx
    rcases idx with ⟨⟩ | (k | ⟨⟩)
    · dsimp [path3Weights]; exact hw02_0
    · fin_cases k <;> simp [path3Weights] <;> linarith
    · dsimp [path3Weights]; linarith
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
    simp [path3Weights] <;> ring

/-- Index type `Path4Idx` for the 8 matchings on a 4-edge path `(e₀, e₁, e₂, e₃)`:
- `Sum.inl t` (`t : Fin 3`): the 3 size-2 matchings `{e₀, e₂}`, `{e₁, e₃}`, `{e₀, e₃}`;
- `Sum.inr (Sum.inl k)` (`k : Fin 3`): the first 3 size-1 matchings `{e₀}`, `{e₁}`, `{e₂}`;
- `Sum.inr (Sum.inr (Sum.inl ()))`: the 4th size-1 matching `{e₃}`;
- `Sum.inr (Sum.inr (Sum.inr ()))`: the 1 empty matching `[]`. -/
abbrev Path4Idx : Type := Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ Unit

/-- Candidate matchings `path4Cand` on a 4-edge path `(s0, d0), (s1, d1), (s2, d2), (s3, d3)`. -/
def path4Cand {V : Type*} (s0 d0 s1 d1 s2 d2 s3 d3 : V) (idx : Path4Idx) : List (V × V) :=
  match idx with
  | Sum.inl t =>
      match t.val with
      | 0 => [(s0, d0), (s2, d2)]
      | 1 => [(s1, d1), (s3, d3)]
      | _ => [(s0, d0), (s3, d3)]
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => [(s0, d0)]
      | 1 => [(s1, d1)]
      | _ => [(s2, d2)]
  | Sum.inr (Sum.inr (Sum.inl ())) => [(s3, d3)]
  | Sum.inr (Sum.inr (Sum.inr ())) => []

/-- Closed-form 8-matching weights `path4Weights C a0 a1 a2 a3` on a 4-edge path with capacity `C`. -/
def path4Weights (C a0 a1 a2 a3 : ℝ) (idx : Path4Idx) : ℝ :=
  let w02 := min a0 a2
  let w13 := min a1 a3
  let w03 := min (a0 - w02) (a3 - w13)
  match idx with
  | Sum.inl t =>
      match t.val with
      | 0 => w02
      | 1 => w13
      | _ => w03
  | Sum.inr (Sum.inl k) =>
      match k.val with
      | 0 => a0 - w02 - w03
      | 1 => a1 - w13
      | _ => a2 - w02
  | Sum.inr (Sum.inr (Sum.inl ())) => a3 - w13 - w03
  | Sum.inr (Sum.inr (Sum.inr ())) => C - (a0 + a1 + a2 + a3 - w02 - w13 - w03)

/-- Non-negativity and capacity-sum lemma for `path4Weights C a0 a1 a2 a3`. -/
theorem path4Weights_nonneg_and_sum (C a0 a1 a2 a3 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (h01 : a0 + a1 ≤ C) (h12 : a1 + a2 ≤ C) (h23 : a2 + a3 ≤ C) :
    (∀ idx : Path4Idx, 0 ≤ path4Weights C a0 a1 a2 a3 idx) ∧
      (∑ idx : Path4Idx, path4Weights C a0 a1 a2 a3 idx) = C := by
  set w02 := min a0 a2
  set w13 := min a1 a3
  set w03 := min (a0 - w02) (a3 - w13)
  have hw02_0 : 0 ≤ w02 := le_min ha0 ha2
  have hw02_a0 : w02 ≤ a0 := min_le_left _ _
  have hw02_a2 : w02 ≤ a2 := min_le_right _ _
  have hw13_0 : 0 ≤ w13 := le_min ha1 ha3
  have hw13_a1 : w13 ≤ a1 := min_le_left _ _
  have hw13_a3 : w13 ≤ a3 := min_le_right _ _
  have hw03_0 : 0 ≤ w03 := le_min (by linarith) (by linarith)
  have hw03_a0 : w03 ≤ a0 - w02 := min_le_left _ _
  have hw03_a3 : w03 ≤ a3 - w13 := min_le_right _ _
  have hempty : a0 + a1 + a2 + a3 - w02 - w13 - w03 ≤ C := by
    dsimp [w03]
    rcases min_cases (a0 - w02) (a3 - w13) with ⟨h03, _⟩ | ⟨h03, _⟩ <;>
    { dsimp [w02, w13] at h03 ⊢
      rcases min_cases a0 a2 with ⟨h02, _⟩ | ⟨h02, _⟩ <;>
      rcases min_cases a1 a3 with ⟨h13, _⟩ | ⟨h13, _⟩ <;>
      linarith }
  refine ⟨?_, ?_⟩
  · intro idx
    rcases idx with t | (k | (⟨⟩ | ⟨⟩))
    · fin_cases t <;> dsimp [path4Weights] <;> assumption
    · fin_cases k <;> simp [path4Weights] <;> linarith
    · dsimp [path4Weights]; linarith
    · dsimp [path4Weights]; linarith
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
    simp [path4Weights] <;> ring

/-- Reusable single-step path peeling operator
`pathPeelStep C a_last a_curr a_next z_next := min a_curr (max 0 (a_curr + a_next + a_last - C - z_next))`. -/
def pathPeelStep (C a_last a_curr a_next z_next : ℝ) : ℝ :=
  min a_curr (max 0 (a_curr + a_next + a_last - C - z_next))

/-- Universal inductive step for peeling the end edge `a_last` from a path of capacity `C`. -/
theorem pathPeelStep_properties (C a_last a_curr a_next z_next : ℝ)
    (ha_curr : 0 ≤ a_curr)
    (hdeg : a_curr + a_next ≤ C)
    (hz_next0 : 0 ≤ z_next)
    (hz_next_a : z_next ≤ a_next)
    (hz_next_last : z_next ≤ a_last)
    (hrem_next : a_next - z_next ≤ C - a_last) :
    let z_curr := pathPeelStep C a_last a_curr a_next z_next
    0 ≤ z_curr ∧
      z_curr ≤ a_curr ∧
      z_curr + z_next ≤ a_last ∧
      z_curr ≤ a_last ∧
      (a_curr - z_curr) + (a_next - z_next) ≤ C - a_last ∧
      a_curr - z_curr ≤ C - a_last := by
  intro z_curr
  have hz0 : 0 ≤ z_curr := le_min ha_curr (le_max_left 0 _)
  have hza : z_curr ≤ a_curr := min_le_left _ _
  have hz_sum_last : z_curr + z_next ≤ a_last := by
    have hle : z_curr ≤ max 0 (a_curr + a_next + a_last - C - z_next) := min_le_right _ _
    rcases max_cases 0 (a_curr + a_next + a_last - C - z_next) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      linarith
  have hz_last : z_curr ≤ a_last := by linarith
  have hrem_sum : (a_curr - z_curr) + (a_next - z_next) ≤ C - a_last := by
    dsimp [z_curr, pathPeelStep]
    rcases min_cases a_curr (max 0 (a_curr + a_next + a_last - C - z_next)) with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · linarith
    · have hge := le_max_right 0 (a_curr + a_next + a_last - C - z_next)
      linarith
  have hrem_curr : a_curr - z_curr ≤ C - a_last := by linarith
  exact ⟨hz0, hza, hz_sum_last, hz_last, hrem_sum, hrem_curr⟩

/-- Stage 1 peeling weights `(y1, y2, y3, y4)` on `(e₁, e₂, e₃, e₄)` paired with edge `e₆` of `C_7`. -/
def c7Peel6 (x : Fin 7 → ℝ) : Fin 4 → ℝ :=
  let u3 := min (x 3) (1 - x 4 - x 5)
  let y2 := max 0 (max (x 2 + x 6 - 1) (x 2 + x 3 + x 6 - 1 - u3))
  let y3 := max 0 (x 2 + x 3 + x 6 - 1 - y2)
  let y1 := max 0 (max (x 0 + x 1 + x 6 - 1) (x 1 + x 2 + x 6 - 1 - y2))
  let y4 := max 0 (max (x 4 + x 5 + x 6 - 1) (x 3 + x 4 + x 6 - 1 - y3))
  ![y1, y2, y3, y4]

/-- Stage 2 peeling weights `(z0, z1, z2, z3)` on `(e₀, e₁, e₂, e₃)` paired with edge `e₅` of `C_7`. -/
def c7Peel5 (C a0 a1 a2 a3 a4 a5 : ℝ) : Fin 4 → ℝ :=
  let z3 := pathPeelStep C a5 a3 a4 0
  let z2 := pathPeelStep C a5 a2 a3 z3
  let z1 := pathPeelStep C a5 a1 a2 z2
  let z0 := pathPeelStep C a5 a0 a1 z1
  ![z0, z1, z2, z3]

/-- Stage 3 peeling weights `(w0, w1, w2)` on `(e₀, e₁, e₂)` paired with residual edge `e₄` of `C_7`. -/
def c7Peel4 (C2 b0 b1 b2 b3 b4 : ℝ) : Fin 3 → ℝ :=
  let w2 := pathPeelStep C2 b4 b2 b3 0
  let w1 := pathPeelStep C2 b4 b1 b2 w2
  let w0 := pathPeelStep C2 b4 b0 b1 w1
  ![w0, w1, w2]

/-- Canonical index type `C7MatchingIdx` for the 29 matchings of the 7-cycle `C_7`:
`8 + 8 + 5 + 8 = 29` matchings across the 4 peeling stages. -/
abbrev C7MatchingIdx : Type := Path4Idx ⊕ Path4Idx ⊕ Path3Idx ⊕ Path4Idx

/-- Canonical 29-matching candidate family `c7Cand` on the 7-cycle `C_7`. -/
def c7Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) (j : C7MatchingIdx) : List (V × V) :=
  let s := c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆
  let d := c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆
  match j with
  | Sum.inl p4 =>
      (s 6, d 6) :: path4Cand (s 1) (d 1) (s 2) (d 2) (s 3) (d 3) (s 4) (d 4) p4
  | Sum.inr (Sum.inl p4) =>
      (s 5, d 5) :: path4Cand (s 0) (d 0) (s 1) (d 1) (s 2) (d 2) (s 3) (d 3) p4
  | Sum.inr (Sum.inr (Sum.inl p3)) =>
      (s 4, d 4) :: path3Cand (s 0) (d 0) (s 1) (d 1) (s 2) (d 2) p3
  | Sum.inr (Sum.inr (Sum.inr p4)) =>
      path4Cand (s 0) (d 0) (s 1) (d 1) (s 2) (d 2) (s 3) (d 3) p4

/-- Closed-form 29-matching convex weight distribution `c7PolytopeWeights x : C7MatchingIdx → ℝ`
on the 7-cycle `C_7`. -/
def c7PolytopeWeights (x : Fin 7 → ℝ) (j : C7MatchingIdx) : ℝ :=
  let y := c7Peel6 x
  let a0 := x 0
  let a1 := x 1 - y 0
  let a2 := x 2 - y 1
  let a3 := x 3 - y 2
  let a4 := x 4 - y 3
  let a5 := x 5
  let C1 := 1 - x 6
  let z := c7Peel5 C1 a0 a1 a2 a3 a4 a5
  let b0 := a0 - z 0
  let b1 := a1 - z 1
  let b2 := a2 - z 2
  let b3 := a3 - z 3
  let b4 := a4
  let C2 := C1 - a5
  let w := c7Peel4 C2 b0 b1 b2 b3 b4
  let c0 := b0 - w 0
  let c1 := b1 - w 1
  let c2 := b2 - w 2
  let c3 := b3
  let C3 := C2 - b4
  match j with
  | Sum.inl p4 => path4Weights (x 6) (y 0) (y 1) (y 2) (y 3) p4
  | Sum.inr (Sum.inl p4) => path4Weights a5 (z 0) (z 1) (z 2) (z 3) p4
  | Sum.inr (Sum.inr (Sum.inl p3)) => path3Weights b4 (w 0) (w 1) (w 2) p3
  | Sum.inr (Sum.inr (Sum.inr p4)) => path4Weights C3 c0 c1 c2 c3 p4

/-- Algebraic verification of Stage 1 (`c7Peel6`) on the 7-cycle `C_7`. -/
theorem c7Peel6_properties (x : Fin 7 → ℝ)
    (hx : ∀ i : Fin 7, 0 ≤ x i)
    (hdeg : ∀ i : Fin 7, x i + x (i + 1) ≤ 1)
    (hodd : (∑ i : Fin 7, x i) ≤ 3) :
    let y := c7Peel6 x
    (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3) ∧
      (y 0 ≤ x 1 ∧ y 1 ≤ x 2 ∧ y 2 ≤ x 3 ∧ y 3 ≤ x 4) ∧
      (y 0 + y 1 ≤ x 6 ∧ y 1 + y 2 ≤ x 6 ∧ y 2 + y 3 ≤ x 6) ∧
      (x 0 + (x 1 - y 0) ≤ 1 - x 6 ∧
        (x 1 - y 0) + (x 2 - y 1) ≤ 1 - x 6 ∧
        (x 2 - y 1) + (x 3 - y 2) ≤ 1 - x 6 ∧
        (x 3 - y 2) + (x 4 - y 3) ≤ 1 - x 6 ∧
        (x 4 - y 3) + x 5 ≤ 1 - x 6) := by
  intro y
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
  have hx4 := hx 4; have hx5 := hx 5; have hx6 := hx 6
  have hd0 := hdeg 0; have hd1 := hdeg 1; have hd2 := hdeg 2; have hd3 := hdeg 3
  have hd4 := hdeg 4; have hd5 := hdeg 5; have hd6 := hdeg 6
  dsimp at hd0 hd1 hd2 hd3 hd4 hd5 hd6
  rw [fin_sum_univ_seven] at hodd
  set u3 := min (x 3) (1 - x 4 - x 5)
  set y2 := max 0 (max (x 2 + x 6 - 1) (x 2 + x 3 + x 6 - 1 - u3))
  set y3 := max 0 (x 2 + x 3 + x 6 - 1 - y2)
  set y1 := max 0 (max (x 0 + x 1 + x 6 - 1) (x 1 + x 2 + x 6 - 1 - y2))
  set y4 := max 0 (max (x 4 + x 5 + x 6 - 1) (x 3 + x 4 + x 6 - 1 - y3))
  have hy2_0 : 0 ≤ y2 := le_max_left 0 _
  have hy3_0 : 0 ≤ y3 := le_max_left 0 _
  have hy1_0 : 0 ≤ y1 := le_max_left 0 _
  have hy4_0 : 0 ≤ y4 := le_max_left 0 _
  have hy2_ge1 : x 2 + x 6 - 1 ≤ y2 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy2_ge2 : x 2 + x 3 + x 6 - 1 - u3 ≤ y2 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  have hy2_le_x2 : y2 ≤ x 2 := by
    refine max_le (by linarith) (max_le (by linarith) ?_)
    dsimp [u3]
    rcases min_cases (x 3) (1 - x 4 - x 5) with ⟨hu3, _⟩ | ⟨hu3, _⟩ <;> linarith
  have hy2_le_cap : y2 ≤ 1 - x 0 - x 1 := by
    refine max_le (by linarith) (max_le (by linarith) ?_)
    dsimp [u3]
    rcases min_cases (x 3) (1 - x 4 - x 5) with ⟨hu3, _⟩ | ⟨hu3, _⟩ <;> linarith
  have hy2_le_x6 : y2 ≤ x 6 := by
    refine max_le (by linarith) (max_le (by linarith) ?_)
    dsimp [u3]
    rcases min_cases (x 3) (1 - x 4 - x 5) with ⟨hu3, _⟩ | ⟨hu3, _⟩ <;> linarith
  have hy3_ge : x 2 + x 3 + x 6 - 1 - y2 ≤ y3 := le_max_right 0 _
  have hy3_ge1 : x 3 + x 6 - 1 ≤ y3 := by linarith
  have hy3_le_x3 : y3 ≤ x 3 := max_le (by linarith) (by linarith)
  have hy3_le_cap : y3 ≤ 1 - x 4 - x 5 := by
    have hu3_cap : u3 ≤ 1 - x 4 - x 5 := min_le_right _ _
    exact max_le (by linarith) (by linarith)
  have hy23_le_x6 : y2 + y3 ≤ x 6 := by
    have h : y3 ≤ x 6 - y2 := max_le (by linarith) (by linarith)
    linarith
  have hy3_le_x6 : y3 ≤ x 6 := by linarith
  have hy1_ge1 : x 0 + x 1 + x 6 - 1 ≤ y1 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy1_ge2 : x 1 + x 2 + x 6 - 1 - y2 ≤ y1 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  have hy1_le_x1 : y1 ≤ x 1 :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have hy12_le_x6 : y1 + y2 ≤ x 6 := by
    have h : y1 ≤ x 6 - y2 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hy4_ge1 : x 4 + x 5 + x 6 - 1 ≤ y4 :=
    le_trans (le_max_left _ _) (le_max_right 0 _)
  have hy4_ge2 : x 3 + x 4 + x 6 - 1 - y3 ≤ y4 :=
    le_trans (le_max_right _ _) (le_max_right 0 _)
  have hy4_le_x4 : y4 ≤ x 4 :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have hy34_le_x6 : y3 + y4 ≤ x 6 := by
    have h : y4 ≤ x 6 - y3 := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  dsimp [y, c7Peel6]
  exact ⟨⟨hy1_0, hy2_0, hy3_0, hy4_0⟩,
    ⟨hy1_le_x1, hy2_le_x2, hy3_le_x3, hy4_le_x4⟩,
    ⟨hy12_le_x6, hy23_le_x6, hy34_le_x6⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Non-negativity and unit-sum theorem for `c7PolytopeWeights x` on `P_match(C_7)`. -/
theorem c7PolytopeWeights_nonneg_and_sum (x : Fin 7 → ℝ)
    (hx : ∀ i : Fin 7, 0 ≤ x i)
    (hdeg : ∀ i : Fin 7, x i + x (i + 1) ≤ 1)
    (hodd : (∑ i : Fin 7, x i) ≤ 3) :
    (∀ j : C7MatchingIdx, 0 ≤ c7PolytopeWeights x j) ∧
      (∑ j : C7MatchingIdx, c7PolytopeWeights x j) = 1 := by
  have hx0 := hx 0; have hx5 := hx 5; have hx6 := hx 6
  have hs1 := c7Peel6_properties x hx hdeg hodd
  set y := c7Peel6 x
  set a0 := x 0
  set a1 := x 1 - y 0
  set a2 := x 2 - y 1
  set a3 := x 3 - y 2
  set a4 := x 4 - y 3
  set a5 := x 5
  set C1 := 1 - x 6
  have ha0 : 0 ≤ a0 := hx0
  have ha1 : 0 ≤ a1 := by linarith [hs1.2.1.1]
  have ha2 : 0 ≤ a2 := by linarith [hs1.2.1.2.1]
  have ha3 : 0 ≤ a3 := by linarith [hs1.2.1.2.2.1]
  have ha4 : 0 ≤ a4 := by linarith [hs1.2.1.2.2.2]
  have ha5 : 0 ≤ a5 := hx5
  have hp4_1 := path4Weights_nonneg_and_sum (x 6) (y 0) (y 1) (y 2) (y 3)
    hs1.1.1 hs1.1.2.1 hs1.1.2.2.1 hs1.1.2.2.2
    hs1.2.2.1.1 hs1.2.2.1.2.1 hs1.2.2.1.2.2
  -- Stage 2: 4 calls to pathPeelStep_properties
  have hz3 := pathPeelStep_properties C1 a5 a3 a4 0 ha3 hs1.2.2.2.2.2.2.1
    (le_refl 0) ha4 ha5 (by linarith [hs1.2.2.2.2.2.2.2])
  set z3 := pathPeelStep C1 a5 a3 a4 0
  have hz2 := pathPeelStep_properties C1 a5 a2 a3 z3 ha2 hs1.2.2.2.2.2.1
    hz3.1 hz3.2.1 hz3.2.2.2.1 hz3.2.2.2.2.2
  set z2 := pathPeelStep C1 a5 a2 a3 z3
  have hz1 := pathPeelStep_properties C1 a5 a1 a2 z2 ha1 hs1.2.2.2.2.1
    hz2.1 hz2.2.1 hz2.2.2.2.1 hz2.2.2.2.2.2
  set z1 := pathPeelStep C1 a5 a1 a2 z2
  have hz0 := pathPeelStep_properties C1 a5 a0 a1 z1 ha0 hs1.2.2.2.1
    hz1.1 hz1.2.1 hz1.2.2.2.1 hz1.2.2.2.2.2
  set z0 := pathPeelStep C1 a5 a0 a1 z1
  have hp4_2 := path4Weights_nonneg_and_sum a5 z0 z1 z2 z3
    hz0.1 hz1.1 hz2.1 hz3.1 hz0.2.2.1 hz1.2.2.1 hz2.2.2.1
  -- Stage 3: 3 calls to pathPeelStep_properties
  set b0 := a0 - z0
  set b1 := a1 - z1
  set b2 := a2 - z2
  set b3 := a3 - z3
  set b4 := a4
  set C2 := C1 - a5
  have hb0 : 0 ≤ b0 := by linarith [hz0.2.1]
  have hb1 : 0 ≤ b1 := by linarith [hz1.2.1]
  have hb2 : 0 ≤ b2 := by linarith [hz2.2.1]
  have hb3 : 0 ≤ b3 := by linarith [hz3.2.1]
  have hw2 := pathPeelStep_properties C2 b4 b2 b3 0 hb2 hz2.2.2.2.2.1
    (le_refl 0) hb3 ha4 (by linarith [hz3.2.2.2.2.1])
  set w2 := pathPeelStep C2 b4 b2 b3 0
  have hw1 := pathPeelStep_properties C2 b4 b1 b2 w2 hb1 hz1.2.2.2.2.1
    hw2.1 hw2.2.1 hw2.2.2.2.1 hw2.2.2.2.2.2
  set w1 := pathPeelStep C2 b4 b1 b2 w2
  have hw0 := pathPeelStep_properties C2 b4 b0 b1 w1 hb0 hz0.2.2.2.2.1
    hw1.1 hw1.2.1 hw1.2.2.2.1 hw1.2.2.2.2.2
  set w0 := pathPeelStep C2 b4 b0 b1 w1
  have hp3_3 := path3Weights_nonneg_and_sum b4 w0 w1 w2
    hw0.1 hw1.1 hw2.1 hw0.2.2.1 hw1.2.2.1
  -- Stage 4: residual 4-edge path
  set c0 := b0 - w0
  set c1 := b1 - w1
  set c2 := b2 - w2
  set c3 := b3
  set C3 := C2 - b4
  have hc0 : 0 ≤ c0 := by linarith [hw0.2.1]
  have hc1 : 0 ≤ c1 := by linarith [hw1.2.1]
  have hc2 : 0 ≤ c2 := by linarith [hw2.2.1]
  have hc23 : c2 + c3 ≤ C3 := by linarith [hw2.2.2.2.2.1]
  have hp4_4 := path4Weights_nonneg_and_sum C3 c0 c1 c2 c3
    hc0 hc1 hc2 hb3 hw0.2.2.2.2.1 hw1.2.2.2.2.1 hc23
  refine ⟨?_, ?_⟩
  · intro j
    rcases j with p4 | (p4 | (p3 | p4))
    · exact hp4_1.1 p4
    · exact hp4_2.1 p4
    · exact hp3_3.1 p3
    · exact hp4_4.1 p4
  · have hsplit1 :
        (∑ j : C7MatchingIdx, c7PolytopeWeights x j) =
          (∑ p4 : Path4Idx, path4Weights (x 6) (y 0) (y 1) (y 2) (y 3) p4) +
            ∑ j2 : Path4Idx ⊕ Path3Idx ⊕ Path4Idx, c7PolytopeWeights x (Sum.inr j2) :=
      Fintype.sum_sum_type _
    have hsplit2 :
        (∑ j2 : Path4Idx ⊕ Path3Idx ⊕ Path4Idx, c7PolytopeWeights x (Sum.inr j2)) =
          (∑ p4 : Path4Idx, path4Weights a5 z0 z1 z2 z3 p4) +
            ∑ j3 : Path3Idx ⊕ Path4Idx, c7PolytopeWeights x (Sum.inr (Sum.inr j3)) :=
      Fintype.sum_sum_type _
    have hsplit3 :
        (∑ j3 : Path3Idx ⊕ Path4Idx, c7PolytopeWeights x (Sum.inr (Sum.inr j3))) =
          (∑ p3 : Path3Idx, path3Weights b4 w0 w1 w2 p3) +
            (∑ p4 : Path4Idx, path4Weights C3 c0 c1 c2 c3 p4) :=
      Fintype.sum_sum_type _
    rw [hsplit1, hsplit2, hsplit3, hp4_1.2, hp4_2.2, hp3_3.2, hp4_4.2]
    dsimp [C3, C2, C1, b4, a4, a5]
    ring

set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
/-- Matching validity, orientation, and exact 7-edge reconstruction for `c7Cand` and
`c7PolytopeWeights` on the 7-cycle `C_7`. -/
theorem c7Cand_valid_and_coverage
    {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    (x : Fin 7 → ℝ) :
    (∀ j : C7MatchingIdx, IsValidMatching (c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ j)) ∧
      (∀ (j : C7MatchingIdx) (e : Fin 7),
        (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ e, c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ e) ∉
          c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ j) ∧
      (∀ e : Fin 7,
        (∑ j : C7MatchingIdx,
          c7PolytopeWeights x j *
            (if (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ e, c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ e) ∈
                c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ j
              then (1 : ℝ) else 0)) = x e) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm
  have h40 := h04.symm; have h50 := h05.symm; have h60 := h06.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h51 := h15.symm; have h61 := h16.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm; have h62 := h26.symm
  have h43 := h34.symm; have h53 := h35.symm; have h63 := h36.symm
  have h54 := h45.symm; have h64 := h46.symm; have h65 := h56.symm
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rcases j with p4 | (p4 | (p3 | p4)) <;>
    (try rcases p4 with t | (k | (⟨⟩ | ⟨⟩))) <;>
    (try rcases p3 with ⟨⟩ | (k | ⟨⟩)) <;>
    (try fin_cases t) <;>
    (try fin_cases k) <;>
    { dsimp [c7Cand, path4Cand, path3Cand, c7Src, c7Dst, IsValidMatching, matchingVertices]
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_self, or_false, and_self, and_true, not_false_eq_true,
        h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16,
        h23, h24, h25, h26, h34, h35, h36, h45, h46, h56,
        h10, h20, h30, h40, h50, h60, h21, h31, h41, h51, h61,
        h32, h42, h52, h62, h43, h53, h63, h54, h64, h65] }
  · intro j e
    rcases j with p4 | (p4 | (p3 | p4)) <;>
    (try rcases p4 with t | (k | (⟨⟩ | ⟨⟩))) <;>
    (try rcases p3 with ⟨⟩ | (k | ⟨⟩)) <;>
    (try fin_cases t) <;>
    (try fin_cases k) <;>
    fin_cases e <;>
    { dsimp [c7Cand, path4Cand, path3Cand, c7Src, c7Dst]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one,
        List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        or_self, and_self, and_false, and_true, false_and, not_false_eq_true,
        h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16,
        h23, h24, h25, h26, h34, h35, h36, h45, h46, h56,
        h10, h20, h30, h40, h50, h60, h21, h31, h41, h51, h61,
        h32, h42, h52, h62, h43, h53, h63, h54, h64, h65] }
  · intro e
    fin_cases e <;>
    { simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
      dsimp [c7Cand, path4Cand, path3Cand, c7Src, c7Dst,
        c7PolytopeWeights, path4Weights, path3Weights]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_self, and_false, false_and, or_true, true_or, or_self, if_true, if_false,
        h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16,
        h23, h24, h25, h26, h34, h35, h36, h45, h46, h56,
        h10, h20, h30, h40, h50, h60, h21, h31, h41, h51, h61,
        h32, h42, h52, h62, h43, h53, h63, h54, h64, h65]
      ring }

/-- **`G138` (Closed-Form 29-Matching Polytope Decomposition of `P_match(C_7)` and End-to-End
Quantum-State-to-Quantum-State Approximation on Weighted 7-Cycles `C_7`)**:
1. For **any** point `x : Fin 7 → ℝ` in the 7-cycle matching polytope `P_match(C_7)`
   (`∀ i, 0 ≤ x i`, `∀ i, x i + x (i + 1) ≤ 1`, and `(∑ i : Fin 7, x i) ≤ 3`), the 29-matching
   family `c7Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆` and closed-form 4-stage peeling weights
   `c7PolytopeWeights x : C7MatchingIdx → ℝ` satisfy:
   - every `c7Cand ... j` is a valid matching with no reversed edges,
   - `∀ j, 0 ≤ c7PolytopeWeights x j` and `(∑ j, c7PolytopeWeights x j) = 1`,
   - exact edge reconstruction `∑ j, c7PolytopeWeights x j * 1_{(src e, dst e) ∈ c7Cand j} = x e`
     for all `e : Fin 7`;
2. Consequently, for any non-negative weights `w : Fin 7 → ℝ` (`0 ≤ w e`) and any physical
   `n`-qubit reference state `ρ_ref` satisfying `(∑ i : Fin 7, x i) ≤ 3`, `(∃ k, x k = 0)`, or
   `E_cycle ≤ 5`, the 29-matching family `c7Cand` achieves the single-sample and Best-of-`N`
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   quantum-state-to-quantum-state approximation guarantee. -/
theorem sevenCycle_closedForm_matching_decomposition_and_quantum_approximation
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
    let E_cycle := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ_ref)).re
    let j₀ : C7MatchingIdx := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∀ j : C7MatchingIdx, IsValidMatching (cand j)) ∧
      (∀ (j : C7MatchingIdx) (e : Fin 7), (dst e, src e) ∉ cand j) ∧
      (∀ x : Fin 7 → ℝ,
        (∀ i : Fin 7, 0 ≤ x i) →
        (∀ i : Fin 7, x i + x (i + 1) ≤ 1) →
        (∑ i : Fin 7, x i) ≤ 3 →
        (∀ j : C7MatchingIdx, 0 ≤ c7PolytopeWeights x j) ∧
          (∑ j : C7MatchingIdx, c7PolytopeWeights x j) = 1 ∧
          (∀ e : Fin 7,
            (∑ j : C7MatchingIdx,
              c7PolytopeWeights x j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x e)) ∧
      ((((∑ i : Fin 7, x_ρ i) ≤ 3) ∨ (∃ k : Fin 7, x_ρ k = 0) ∨ E_cycle ≤ 5) →
        (∑ i : Fin 7, x_ρ i) ≤ 3 ∧
          (∀ j : C7MatchingIdx, 0 ≤ c7PolytopeWeights x_ρ j) ∧
          (∑ j : C7MatchingIdx, c7PolytopeWeights x_ρ j) = 1 ∧
          (∀ e : Fin 7,
            (∑ j : C7MatchingIdx,
              c7PolytopeWeights x_ρ j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x_ρ e) ∧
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
  intro src dst cand x_ρ E_cycle j₀ gVec E E_best
  have hcand0 := c7Cand_valid_and_coverage
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    (fun _ => 0)
  have hpoly : ∀ x : Fin 7 → ℝ,
      (∀ i : Fin 7, 0 ≤ x i) →
      (∀ i : Fin 7, x i + x (i + 1) ≤ 1) →
      (∑ i : Fin 7, x i) ≤ 3 →
      (∀ j : C7MatchingIdx, 0 ≤ c7PolytopeWeights x j) ∧
        (∑ j : C7MatchingIdx, c7PolytopeWeights x j) = 1 ∧
        (∀ e : Fin 7,
          (∑ j : C7MatchingIdx,
            c7PolytopeWeights x j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) = x e) := by
    intro x hx hdeg hodd
    have hw_x := c7PolytopeWeights_nonneg_and_sum x hx hdeg hodd
    have hcov_x := (c7Cand_valid_and_coverage
      h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 x).2.2
    exact ⟨hw_x.1, hw_x.2, hcov_x⟩
  refine ⟨hcand0.1, hcand0.2.1, hpoly, ?_⟩
  intro hcond
  have hg137 := sevenCycle_coupled_operator_and_excess_bounds
    h01 h02 h05 h06 h12 h13 h16 h23 h24 h34 h35 h45 h46 h56 hρ htr
  have hodd_ρ : (∑ i : Fin 7, x_ρ i) ≤ 3 := by
    rcases hcond with h3 | hrest
    · exact h3
    · exact hg137.2.2.2.2 hrest
  have hx_ρ0 : ∀ i : Fin 7, 0 ≤ x_ρ i := fun _ => le_max_right _ 0
  obtain ⟨hp0, hp1, hcov_eq⟩ := hpoly x_ρ hx_ρ0 hg137.2.2.1 hodd_ρ
  have hne : ∀ e : Fin 7, src e ≠ dst e := by
    intro e
    fin_cases e <;> dsimp [src, dst, c7Src, c7Dst]
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h06.symm
  have hcov_le : ∀ e : Fin 7,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : C7MatchingIdx, c7PolytopeWeights x_ρ j * (if (src e, dst e) ∈ cand j then 1 else 0) := by
    intro e; exact le_of_eq (hcov_eq e).symm
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hcand0.1 hcand0.2.1 (c7PolytopeWeights x_ρ) hp0 hp1 hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hcand0.1 hcand0.2.1 (c7PolytopeWeights x_ρ) hp0 hp1 hcov_le k₀
  exact ⟨hodd_ρ, hp0, hp1, hcov_eq, hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-- Pairwise grouping of a `2 * m` range sum:
`∑ i ∈ Finset.range (2 * m), f i = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1))`. -/
private theorem sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), f i) =
      ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- Shift-by-one invariance of a finite range sum when `f n = f 0`. -/
private theorem sum_range_shift_one_of_eq (f : ℕ → ℝ) (n : ℕ) (h : f n = f 0) :
    (∑ i ∈ Finset.range n, f (i + 1)) = ∑ i ∈ Finset.range n, f i := by
  have h1 := Finset.sum_range_succ f n
  have h2 := Finset.sum_range_succ' f n
  linarith

/-- **`G139` (Unconditional Half-Spoked and Weighted Odd-Set Bounds on the `(2m + 1)`-Vertex
Even-Rim Wheel `W_{2m} = K_1 ∨ C_{2m}`)**:
For any `m : ℕ`, any hub vertex `c : V`, any `2 * m`-periodic rim sequence `v : ℕ → V`
(`v (2 * m) = v 0`, `v (2 * m + 1) = v 1`, `∀ i, c ≠ v i`, `∀ i, v i ≠ v (i + 1)`,
`∀ i, v i ≠ v (i + 2)`), and any physical `n`-qubit density matrix `ρ`
(`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`r i := sdpEdgeExcess (statePauliGram ρ (v i) (v (i + 1)))` and
`s i := sdpEdgeExcess (statePauliGram ρ c (v i))`.
Then **unconditionally**:
1. Local 3-leaf star and spoke-triangle bounds:
   `∀ i, r i + r (i + 1) + s (i + 1) ≤ 1` and `∀ i, r i + s i + s (i + 1) ≤ 1`;
2. Half-spoked wheel `(2m + 1)`-vertex odd-set bounds (`3m` edges each):
   `(∑ i ∈ Finset.range (2 * m), r i) + (∑ k ∈ Finset.range m, s (2 * k + 1)) ≤ (m : ℝ)` and
   `(∑ i ∈ Finset.range (2 * m), r i) + (∑ k ∈ Finset.range m, s (2 * k)) ≤ (m : ℝ)`;
3. Alternating-rim full-spoke bounds (`3m` edges each):
   `(∑ k ∈ Finset.range m, r (2 * k)) + (∑ i ∈ Finset.range (2 * m), s i) ≤ (m : ℝ)` and
   `(∑ k ∈ Finset.range m, r (2 * k + 1)) + (∑ i ∈ Finset.range (2 * m), s i) ≤ (m : ℝ)`;
4. Combined `4m`-edge weighted wheel bounds:
   `2 * (∑ i ∈ Finset.range (2 * m), r i) + (∑ i ∈ Finset.range (2 * m), s i) ≤ 2 * (m : ℝ)` and
   `(∑ i ∈ Finset.range (2 * m), r i) + 2 * (∑ i ∈ Finset.range (2 * m), s i) ≤ 2 * (m : ℝ)`. -/
theorem evenWheel_halfSpoke_and_weighted_oddSet_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    (m : ℕ) (c : V) (v : ℕ → V)
    (hv_per0 : v (2 * m) = v 0)
    (hv_per1 : v (2 * m + 1) = v 1)
    (hcv : ∀ i : ℕ, c ≠ v i)
    (hv1 : ∀ i : ℕ, v i ≠ v (i + 1))
    (hv2 : ∀ i : ℕ, v i ≠ v (i + 2))
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let r : ℕ → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ (v i) (v (i + 1)))
    let s : ℕ → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ c (v i))
    (∀ i : ℕ, r i + r (i + 1) + s (i + 1) ≤ 1 ∧ r i + s i + s (i + 1) ≤ 1) ∧
      ((∑ i ∈ Finset.range (2 * m), r i) + (∑ k ∈ Finset.range m, s (2 * k + 1)) ≤ (m : ℝ) ∧
        (∑ i ∈ Finset.range (2 * m), r i) + (∑ k ∈ Finset.range m, s (2 * k)) ≤ (m : ℝ)) ∧
      ((∑ k ∈ Finset.range m, r (2 * k)) + (∑ i ∈ Finset.range (2 * m), s i) ≤ (m : ℝ) ∧
        (∑ k ∈ Finset.range m, r (2 * k + 1)) + (∑ i ∈ Finset.range (2 * m), s i) ≤ (m : ℝ)) ∧
      (2 * (∑ i ∈ Finset.range (2 * m), r i) + (∑ i ∈ Finset.range (2 * m), s i) ≤ 2 * (m : ℝ) ∧
        (∑ i ∈ Finset.range (2 * m), r i) + 2 * (∑ i ∈ Finset.range (2 * m), s i) ≤ 2 * (m : ℝ)) := by
  intro r s
  have hlocal : ∀ i : ℕ, r i + r (i + 1) + s (i + 1) ≤ 1 ∧ r i + s i + s (i + 1) ≤ 1 := by
    intro i
    constructor
    · have hmem : v (i + 1) ∉ ({v i, v (i + 1 + 1), c} : Finset V) := by
        simp [(hv1 i).symm, hv1 (i + 1), (hcv (i + 1)).symm]
      have hst := statePauliGram_degree_constraint_le_one hρ htr (v (i + 1))
        ({v i, v (i + 1 + 1), c} : Finset V) hmem
      have ha_not : v i ∉ ({v (i + 1 + 1), c} : Finset V) := by
        simp [hv2 i, (hcv i).symm]
      have hb_ne : v (i + 1 + 1) ≠ c := (hcv (i + 1 + 1)).symm
      rw [Finset.sum_insert ha_not, Finset.sum_pair hb_ne, ← add_assoc,
        statePauliGram_symm ρ (v (i + 1)) (v i),
        statePauliGram_symm ρ (v (i + 1)) c] at hst
      exact hst
    · have htri := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr
        c (v i) (v (i + 1)) (hcv i) (hv1 i) (hcv (i + 1))).2.2.2.2.2
      dsimp [r, s]
      linarith
  have hr_per : r (2 * m) = r 0 := by
    dsimp [r]; rw [hv_per0, hv_per1]
  have hs_per : s (2 * m) = s 0 := by
    dsimp [s]; rw [hv_per0]
  have hr_shift : (∑ i ∈ Finset.range (2 * m), r (i + 1)) = ∑ i ∈ Finset.range (2 * m), r i :=
    sum_range_shift_one_of_eq r (2 * m) hr_per
  have hs_shift : (∑ i ∈ Finset.range (2 * m), s (i + 1)) = ∑ i ∈ Finset.range (2 * m), s i :=
    sum_range_shift_one_of_eq s (2 * m) hs_per
  have hs_even_shift :
      (∑ k ∈ Finset.range m, s (2 * k + 2)) = ∑ k ∈ Finset.range m, s (2 * k) := by
    have h := sum_range_shift_one_of_eq (fun k => s (2 * k)) m hs_per
    exact h
  have hhalf_odd :
      (∑ i ∈ Finset.range (2 * m), r i) + (∑ k ∈ Finset.range m, s (2 * k + 1)) ≤ (m : ℝ) := by
    rw [sum_range_two_mul r m, ← Finset.sum_add_distrib]
    have hle : ∑ k ∈ Finset.range m, (r (2 * k) + r (2 * k + 1) + s (2 * k + 1)) ≤
        ∑ _k ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => (hlocal (2 * k)).1
    simpa using hle
  have hhalf_even :
      (∑ i ∈ Finset.range (2 * m), r i) + (∑ k ∈ Finset.range m, s (2 * k)) ≤ (m : ℝ) := by
    rw [← hr_shift, ← hs_even_shift, sum_range_two_mul (fun i => r (i + 1)) m,
      ← Finset.sum_add_distrib]
    have hle : ∑ k ∈ Finset.range m, (r (2 * k + 1) + r (2 * k + 1 + 1) + s (2 * k + 2)) ≤
        ∑ _k ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => (hlocal (2 * k + 1)).1
    simpa using hle
  have htri_even :
      (∑ k ∈ Finset.range m, r (2 * k)) + (∑ i ∈ Finset.range (2 * m), s i) ≤ (m : ℝ) := by
    rw [sum_range_two_mul s m, ← Finset.sum_add_distrib]
    have hle : ∑ k ∈ Finset.range m, (r (2 * k) + (s (2 * k) + s (2 * k + 1))) ≤
        ∑ _k ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => by linarith [(hlocal (2 * k)).2]
    simpa using hle
  have htri_odd :
      (∑ k ∈ Finset.range m, r (2 * k + 1)) + (∑ i ∈ Finset.range (2 * m), s i) ≤ (m : ℝ) := by
    rw [← hs_shift, sum_range_two_mul (fun i => s (i + 1)) m, ← Finset.sum_add_distrib]
    have hle : ∑ k ∈ Finset.range m, (r (2 * k + 1) + (s (2 * k + 1) + s (2 * k + 1 + 1))) ≤
        ∑ _k ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => by linarith [(hlocal (2 * k + 1)).2]
    simpa using hle
  have hs_split := sum_range_two_mul s m
  have hr_split := sum_range_two_mul r m
  rw [Finset.sum_add_distrib] at hs_split hr_split
  exact ⟨hlocal, ⟨hhalf_odd, hhalf_even⟩, ⟨htri_even, htri_odd⟩,
    ⟨by linarith, by linarith⟩⟩

/-- **`G140` (Double-Roofed Heptagon / 2-Chorded 7-Cycle Odd-Set Bound `≤ 3`)**:
On the 7-cycle `v₀, v₁, v₂, v₃, v₄, v₅, v₆` with two vertex-disjoint roof chords `c₁ = (v₀, v₂)`
and `c₂ = (v₃, v₅)`, let `x i := sdpEdgeExcess (statePauliGram ρ (c7Src ... i) (c7Dst ... i))`,
`xc1 := sdpEdgeExcess (statePauliGram ρ v₀ v₂)`,
`xc2 := sdpEdgeExcess (statePauliGram ρ v₃ v₅)`, and
`E_cycle := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re`.
Then for any physical `n`-qubit density matrix `ρ`:
1. Unconditional roof-triangle zero-excess disjunctions (`G114`):
   `(x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) ∧ (x 3 = 0 ∨ x 4 = 0 ∨ xc2 = 0)`;
2. Unconditional 3-leaf star degree bounds at the 4 chord endpoints (`G74`) and roof triangle
   bounds (`G72`):
   `(x 6 + x 0 + xc1 ≤ 1 ∧ x 1 + x 2 + xc1 ≤ 1 ∧ x 0 + x 1 + xc1 ≤ 1)` and
   `(x 2 + x 3 + xc2 ≤ 1 ∧ x 4 + x 5 + xc2 ≤ 1 ∧ x 3 + x 4 + xc2 ≤ 1)`;
3. Whenever `0 < xc1 ∨ 0 < xc2 ∨ (∑ i : Fin 7, x i) ≤ 3 ∨ (∃ k : Fin 7, x k = 0) ∨ E_cycle ≤ 5`,
   the 9-edge double-roofed heptagon satisfies the 7-vertex odd-set inequality:
   `(∑ i : Fin 7, x i) + xc1 + xc2 ≤ 3`. -/
theorem sevenCycle_twoDisjointRoofChords_oddSet_bound
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let x : Fin 7 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c7Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ i) (c7Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ i))
    let xc1 : ℝ := sdpEdgeExcess (statePauliGram ρ v₀ v₂)
    let xc2 : ℝ := sdpEdgeExcess (statePauliGram ρ v₃ v₅)
    let E_cycle : ℝ := (Matrix.trace (sevenCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ * ρ)).re
    ((x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) ∧ (x 3 = 0 ∨ x 4 = 0 ∨ xc2 = 0)) ∧
      ((x 6 + x 0 + xc1 ≤ 1 ∧ x 1 + x 2 + xc1 ≤ 1 ∧ x 0 + x 1 + xc1 ≤ 1) ∧
        (x 2 + x 3 + xc2 ≤ 1 ∧ x 4 + x 5 + xc2 ≤ 1 ∧ x 3 + x 4 + xc2 ≤ 1)) ∧
      ((0 < xc1 ∨ 0 < xc2 ∨ (∑ i : Fin 7, x i) ≤ 3 ∨ (∃ k : Fin 7, x k = 0) ∨ E_cycle ≤ 5) →
        (∑ i : Fin 7, x i) + xc1 + xc2 ≤ 3) := by
  intro x xc1 xc2 E_cycle
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h60 := h06.symm
  have h21 := h12.symm; have h61 := h16.symm
  have h32 := h23.symm; have h62 := h26.symm
  have h43 := h34.symm; have h53 := h35.symm; have h63 := h36.symm
  have h54 := h45.symm
  have htri1 := triangle_exists_zero_sdpEdgeExcess hρ htr v₀ v₁ v₂ h01 h12 h02
  have htri2 := triangle_exists_zero_sdpEdgeExcess hρ htr v₃ v₄ v₅ h34 h45 h35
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
  have hst_v0 : x 6 + x 0 + xc1 ≤ 1 := by
    have h := hstar3 v₀ v₆ v₁ v₂ h06 h01 h02 h61 h62 h12
    rw [statePauliGram_symm ρ v₀ v₆] at h
    exact h
  have hst_v2 : x 1 + x 2 + xc1 ≤ 1 := by
    have h := hstar3 v₂ v₁ v₃ v₀ h21 h23 h20 h13 h10 h30
    rw [statePauliGram_symm ρ v₂ v₁, statePauliGram_symm ρ v₂ v₀] at h
    exact h
  have htr_c1 : x 0 + x 1 + xc1 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ v₂ h01 h12 h02).2.2.2.2.2
    simp [x, xc1, c7Src, c7Dst]
    linarith
  have hst_v3 : x 2 + x 3 + xc2 ≤ 1 := by
    have h := hstar3 v₃ v₂ v₄ v₅ h32 h34 h35 h24 h25 h45
    rw [statePauliGram_symm ρ v₃ v₂] at h
    exact h
  have hst_v5 : x 4 + x 5 + xc2 ≤ 1 := by
    have h := hstar3 v₅ v₄ v₆ v₃ h54 h56 h53 h46 h43 h63
    rw [statePauliGram_symm ρ v₅ v₄, statePauliGram_symm ρ v₅ v₃] at h
    exact h
  have htr_c2 : x 3 + x 4 + xc2 ≤ 1 := by
    have h := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₃ v₄ v₅ h34 h45 h35).2.2.2.2.2
    simp [x, xc2, c7Src, c7Dst]
    linarith
  have hg137 := sevenCycle_coupled_operator_and_excess_bounds
    h01 h02 h05 h06 h12 h13 h16 h23 h24 h34 h35 h45 h46 h56 hρ htr
  have hdeg := hg137.2.2.1
  have hd0 := hdeg 0; have hd1 := hdeg 1; have hd2 := hdeg 2
  have hd3 := hdeg 3; have hd4 := hdeg 4; have hd5 := hdeg 5; have hd6 := hdeg 6
  change x 0 + x 1 ≤ 1 at hd0; change x 1 + x 2 ≤ 1 at hd1
  change x 2 + x 3 ≤ 1 at hd2; change x 3 + x 4 ≤ 1 at hd3
  change x 4 + x 5 ≤ 1 at hd4; change x 5 + x 6 ≤ 1 at hd5
  change x 6 + x 0 ≤ 1 at hd6
  have hx0 : ∀ i : Fin 7, 0 ≤ x i := fun _ => le_max_right _ 0
  have hsum_x : (∑ i : Fin 7, x i) = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 :=
    fin_sum_univ_seven x
  refine ⟨⟨htri1, htri2⟩,
    ⟨⟨hst_v0, hst_v2, htr_c1⟩, ⟨hst_v3, hst_v5, htr_c2⟩⟩, ?_⟩
  intro hcond
  have hx0_0 := hx0 0
  change x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0 at htri1
  change x 3 = 0 ∨ x 4 = 0 ∨ xc2 = 0 at htri2
  rcases htri1 with hx0_z | hx1_z | hxc1_z <;>
    rcases htri2 with hx3_z | hx4_z | hxc2_z
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rcases hcond with h1 | h2 | h3 | h4
    · linarith
    · linarith
    · linarith
    · have h3 := hg137.2.2.2.2 h4
      linarith

/-! ## Part III: Componentwise Unit Bloch Perturbation and Master Round 13 Summary (`G141`–`G142`) -/

/-- **`G141` (Componentwise Unit Bloch Vector Perturbation and Global Hybrid Energy Stability)**:
For any two unit Bloch assignments `vBloch vBloch' : V → Fin 3 → ℝ`
(`∀ v, ∑ k : Fin 3, (vBloch v k)^2 = 1` and `∀ v, ∑ k : Fin 3, (vBloch' v k)^2 = 1`) satisfying
componentwise coordinate tolerance `∀ v k, |vBloch' v k - vBloch v k| ≤ δ_vec` (`0 ≤ δ_vec`):
1. Unit coordinate bounds: `∀ v k, |vBloch v k| ≤ 1 ∧ |vBloch' v k| ≤ 1`;
2. Pairwise Bloch inner-product stability:
   `∀ u w : V, |blochInner (vBloch' u) (vBloch' w) - blochInner (vBloch u) (vBloch w)| ≤ 6 * δ_vec`;
3. For any weighted graph `(w, src, dst)`, any candidate matching family `cand : J → List (V × V)`,
   and any `η_match * W`-optimal matching `j_approx`, the perturbed global hybrid state
   `ρ_pert = globalHybridDensity vBloch' (cand j_approx) (cand j_sing)` satisfies:
   - `∀ j : J, |blochUPMMatchingWeight w src dst vBloch' (cand j) - blochUPMMatchingWeight w src dst vBloch (cand j)| ≤ (336 / 625) * δ_vec * W`,
   - `(Matrix.trace (globalGraphHamiltonian w src dst * ρ_exact)).re - (Matrix.trace (globalGraphHamiltonian w src dst * ρ_pert)).re ≤ ((1056 / 625) * δ_vec + (22 / 25) * η_match) * W`;
4. Concrete per-coordinate budget: whenever `δ_vec ≤ 1 / 4000000`, the induced Bloch stage error
   satisfies `(1056 / 625) * δ_vec ≤ 33 / 78125000 < canonicalStageEps = 1 / 2000000`. -/
theorem unitBloch_componentwise_perturbation_and_globalHybrid_bound
    {V E_graph J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (vBloch vBloch' : V → Fin 3 → ℝ)
    (hv : ∀ v : V, ∑ k : Fin 3, (vBloch v k) ^ 2 = 1)
    (hv' : ∀ v : V, ∑ k : Fin 3, (vBloch' v k) ^ 2 = 1)
    (δ_vec η_match : ℝ)
    (hδ : ∀ (v : V) (k : Fin 3), |vBloch' v k - vBloch v k| ≤ δ_vec)
    (j_approx : J)
    (hj_approx : ∀ j : J,
      blochUPMMatchingWeight w src dst vBloch' (cand j) - η_match * (∑ e : E_graph, w e) ≤
        blochUPMMatchingWeight w src dst vBloch' (cand j_approx)) :
    let W := ∑ e : E_graph, w e
    let j_exact := selectMaxBlochMatchingIndex w src dst cand j₀ vBloch
    let j_sing := selectMaxSingletIndex w src dst cand j₀
    let ρ_exact := globalHybridDensity vBloch (cand j_exact) (cand j_sing)
    let ρ_pert := globalHybridDensity vBloch' (cand j_approx) (cand j_sing)
    (∀ (v : V) (k : Fin 3), |vBloch v k| ≤ 1 ∧ |vBloch' v k| ≤ 1) ∧
      (∀ u v : V,
        |blochInner (vBloch' u) (vBloch' v) - blochInner (vBloch u) (vBloch v)| ≤ 6 * δ_vec) ∧
      (∀ j : J,
        |blochUPMMatchingWeight w src dst vBloch' (cand j) -
          blochUPMMatchingWeight w src dst vBloch (cand j)| ≤ (336 / 625 : ℝ) * δ_vec * W) ∧
      (ρ_exact.PosSemidef ∧ Matrix.trace ρ_exact = 1) ∧
      (ρ_pert.PosSemidef ∧ Matrix.trace ρ_pert = 1) ∧
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ_exact)).re -
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_pert)).re ≤
        ((1056 / 625 : ℝ) * δ_vec + (22 / 25 : ℝ) * η_match) * W ∧
      (δ_vec ≤ 1 / 4000000 →
        (1056 / 625 : ℝ) * δ_vec ≤ 33 / 78125000 ∧
          (1056 / 625 : ℝ) * δ_vec < canonicalStageEps) := by
  intro W j_exact j_sing ρ_exact ρ_pert
  have hcoord : ∀ (b : V → Fin 3 → ℝ),
      (∀ v : V, ∑ k : Fin 3, (b v k) ^ 2 = 1) →
      ∀ (v : V) (k : Fin 3), |b v k| ≤ 1 := by
    intro b hb v k
    have hsum := hb v
    rw [Fin.sum_univ_three] at hsum
    have h0 := sq_nonneg (b v 0)
    have h1 := sq_nonneg (b v 1)
    have h2 := sq_nonneg (b v 2)
    have hsq : (b v k) ^ 2 ≤ 1 := by
      fin_cases k <;> { dsimp; linarith }
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (b v k + 1)],
      by nlinarith [sq_nonneg (b v k - 1)]⟩
  have hvb := hcoord vBloch hv
  have hvb' := hcoord vBloch' hv'
  have hboth : ∀ (v : V) (k : Fin 3), |vBloch v k| ≤ 1 ∧ |vBloch' v k| ≤ 1 :=
    fun v k => ⟨hvb v k, hvb' v k⟩
  have hinner : ∀ u v : V,
      |blochInner (vBloch' u) (vBloch' v) - blochInner (vBloch u) (vBloch v)| ≤ 6 * δ_vec := by
    intro u v
    unfold blochInner
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hterm : ∀ k : Fin 3,
        |vBloch' u k * vBloch' v k - vBloch u k * vBloch v k| ≤ 2 * δ_vec := by
      intro k
      have hdecomp :
          vBloch' u k * vBloch' v k - vBloch u k * vBloch v k =
            (vBloch' u k - vBloch u k) * vBloch' v k +
              vBloch u k * (vBloch' v k - vBloch v k) := by ring
      rw [hdecomp]
      have habs := (abs_add_le
        ((vBloch' u k - vBloch u k) * vBloch' v k)
        (vBloch u k * (vBloch' v k - vBloch v k)))
      rw [abs_mul, abs_mul] at habs
      have hdu := hδ u k
      have hdv := hδ v k
      have hu1 := hvb u k
      have hv1' := hvb' v k
      have hdu0 := abs_nonneg (vBloch' u k - vBloch u k)
      have hdv0 := abs_nonneg (vBloch' v k - vBloch v k)
      have hu0 := abs_nonneg (vBloch u k)
      have hv0' := abs_nonneg (vBloch' v k)
      nlinarith
    have h0 := hterm 0
    have h1 := hterm 1
    have h2 := hterm 2
    have hsub3 :
        (vBloch' u 0 * vBloch' v 0 + vBloch' u 1 * vBloch' v 1 + vBloch' u 2 * vBloch' v 2) -
          (vBloch u 0 * vBloch v 0 + vBloch u 1 * vBloch v 1 + vBloch u 2 * vBloch v 2) =
        ((vBloch' u 0 * vBloch' v 0 - vBloch u 0 * vBloch v 0) +
          (vBloch' u 1 * vBloch' v 1 - vBloch u 1 * vBloch v 1)) +
          (vBloch' u 2 * vBloch' v 2 - vBloch u 2 * vBloch v 2) := by ring
    rw [hsub3]
    have ha1 := abs_add_le
      ((vBloch' u 0 * vBloch' v 0 - vBloch u 0 * vBloch v 0) +
        (vBloch' u 1 * vBloch' v 1 - vBloch u 1 * vBloch v 1))
      (vBloch' u 2 * vBloch' v 2 - vBloch u 2 * vBloch v 2)
    have ha2 := abs_add_le
      (vBloch' u 0 * vBloch' v 0 - vBloch u 0 * vBloch v 0)
      (vBloch' u 1 * vBloch' v 1 - vBloch u 1 * vBloch v 1)
    linarith
  have hg132 := globalHybridDensity_blochAndMatching_perturbation_bound
    w hw src dst hne cand j₀ hvalid horient vBloch vBloch' hv hv'
    (6 * δ_vec) η_match (fun e => hinner (src e) (dst e)) j_approx hj_approx
  have hupm : ∀ j : J,
      |blochUPMMatchingWeight w src dst vBloch' (cand j) -
        blochUPMMatchingWeight w src dst vBloch (cand j)| ≤ (336 / 625 : ℝ) * δ_vec * W := by
    intro j
    have hj := hg132.1 j
    linarith
  have hloss :
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ_exact)).re -
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ_pert)).re ≤
      ((1056 / 625 : ℝ) * δ_vec + (22 / 25 : ℝ) * η_match) * W := by
    have hl := hg132.2.2.2
    linarith
  refine ⟨hboth, hinner, hupm, hg132.2.1, hg132.2.2.1, hloss, ?_⟩
  intro hδ_le
  unfold canonicalStageEps
  constructor <;> linarith

/-- **`G142` (Master Round 13 Summary: Triangular Prism `K_3 □ K_2`, 7-Cycle `P_match(C_7)`,
Even-Rim Wheel `W_{2m}`, Double-Roofed Heptagon, and Componentwise Bloch Perturbation)**:
Unites the closed-form 32-matching unconditional quantum approximation on the triangular prism
`K_3 □ K_2` (`G135`–`G136`), the 29-matching closed-form decomposition of `P_match(C_7)` (`G138`),
the unconditional `(2m + 1)`-vertex even-rim wheel odd-set bounds (`G139`), and the componentwise
Bloch tolerance bound (`G141`). -/
theorem triangularPrism_sevenCycle_and_perturbation_master_summary
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hu0v0 : u₀ ≠ v₀) (hu0v1 : u₀ ≠ v₁) (hu0v2 : u₀ ≠ v₂)
    (hu1v0 : u₁ ≠ v₀) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v0 : u₂ ≠ v₀) (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂)
    (w : PrismEdgeIdx → ℝ) (hw : ∀ e : PrismEdgeIdx, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := prismSrc u₀ u₁ u₂ v₀ v₁ v₂
    let dst := prismDst u₀ u₁ u₂ v₀ v₁ v₂
    let cand := prismCand u₀ u₁ u₂ v₀ v₁ v₂
    let x_ρ : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (prismXSrc u₀ u₁ u₂ i) (prismXDst u₀ u₁ u₂ i))
    let y_ρ : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (prismXSrc v₀ v₁ v₂ i) (prismXDst v₀ v₁ v₂ i))
    let z_ρ : Fin 3 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref (prismZSrc u₀ u₁ u₂ i) (prismZSrc v₀ v₁ v₂ i))
    let p := prismPolytopeWeights x_ρ y_ρ z_ρ
    let j₀ : PrismMatchingIdx :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    let W := ∑ e : PrismEdgeIdx, w e
    ((x_ρ 0 + x_ρ 1 + x_ρ 2) + (y_ρ 0 + y_ρ 1 + y_ρ 2) + (z_ρ 0 + z_ρ 1 + z_ρ 2) ≤ 3) ∧
      (∀ j : PrismMatchingIdx, IsValidMatching (cand j)) ∧
      (∀ j : PrismMatchingIdx, 0 ≤ p j) ∧
      (∑ j : PrismMatchingIdx, p j) = 1 ∧
      (∀ e : PrismEdgeIdx,
        (∑ j : PrismMatchingIdx, p j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0)) =
          sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * W ≤ (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ E_compiled : ℝ,
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (5 * canonicalStageEps) * W ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) ∧
      (∀ x_c7 : Fin 7 → ℝ,
        (∀ i : Fin 7, 0 ≤ x_c7 i) →
        (∀ i : Fin 7, x_c7 i + x_c7 (i + 1) ≤ 1) →
        (∑ i : Fin 7, x_c7 i) ≤ 3 →
        (∀ j : C7MatchingIdx, 0 ≤ c7PolytopeWeights x_c7 j) ∧
          (∑ j : C7MatchingIdx, c7PolytopeWeights x_c7 j) = 1) := by
  intro src dst cand x_ρ y_ρ z_ρ p j₀ gVec E E_best W
  have hg136 := triangularPrism_unconditional_quantum_approximation
    hu01 hu02 hu12 hv01 hv02 hv12
    hu0v0 hu0v1 hu0v2 hu1v0 hu1v1 hu1v2 hu2v0 hu2v1 hu2v2
    w hw hρ htr k₀
  refine ⟨hg136.1, hg136.2.1, hg136.2.2.1, hg136.2.2.2.1, hg136.2.2.2.2.1,
    hg136.2.2.2.2.2.2.2.2.1, hg136.2.2.2.2.2.2.2.2.2.1, ?_,
    fun x_c7 hx hdeg hodd => c7PolytopeWeights_nonneg_and_sum x_c7 hx hdeg hodd⟩
  intro hbase E_compiled hcomp
  exact hg136.2.2.2.2.2.2.2.2.2.2 hbase E_compiled
    canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps canonicalStageEps
    (by unfold canonicalStageEps; norm_num)
    (by unfold canonicalStageEps; norm_num)
    (by
      have h5 : canonicalStageEps + canonicalStageEps + canonicalStageEps +
          canonicalStageEps + canonicalStageEps = 5 * canonicalStageEps := by ring
      rwa [h5])

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangularPrismAndOddCycleChords

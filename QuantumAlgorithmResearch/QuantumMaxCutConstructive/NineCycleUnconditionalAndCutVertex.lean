import QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation
set_option backward.isDefEq.respectTransparency false
/-!
# Paired 2-Leaf Star Identities, Unconditional 9-Cycle Spectral Cap `≤ 113241/17438 < 13/2` and Quantum Approximation, Cut-Vertex `C_8`/`C_9` Joins, Roofed Nonagon, and 13-Cycle Bounds (`G175`–`G182`)

This module advances the constructive unweighted Quantum Max-Cut research program
in Round 18 by establishing:

1. **5-Vertex Paired 2-Leaf Star Operator Identity, Quadratic Density-Matrix Energy Inequality, and
   Linearized Tangent-Envelope Bounds (`G175`, `R01.2` / `R03.2`)**:
   - For any 5 pairwise distinct vertices `u, a₁, a₂, b₁, b₂ ∈ V` and any real weights `α, β ∈ ℝ`,
     we define the paired 2-leaf star operator
     `pairedTwoLeafStar u a₁ a₂ b₁ b₂ α β = α (P_{u,a₁} + P_{u,a₂}) + β (P_{u,b₁} + P_{u,b₂})`
     and prove the exact `n`-qubit operator identity coupling `S_{α,β}^2` with the 6 leaf-to-leaf
     singlet projectors `P_{a₁,a₂}`, `P_{b₁,b₂}`, and `P_{a_r,b_s}` (`r, s ∈ {1, 2}`).
   - Applying `trace_hermitian_mul_posSemidef_re_sq_le` and `(s - μ)^2 ≥ 0` yields a 3-parameter
     family (`α, β, μ ∈ ℝ`) of linear inequalities on 5-vertex subgraph energies valid for every
     physical `n`-qubit density matrix `ρ`.

2. **Unconditional 9-Cycle $C_9$ Spectral Cap `E_cycle ≤ 113241 / 17438 < 13 / 2` and Unconditional
   Odd-Set Inequality `∑_{i=0}^8 x_i ≤ 4` (`G176`, `R01.2` / `R03.2`)**:
   - Whereas all 3-qubit triangle inequalities across the 4 chord-step families of $K_9$ admit the
     joint point `(E_1, E_2, E_3, E_4) = (72/11, 9/22, 81/22, 18/11)` with `72/11 > 13/2`, summing
     the 5-vertex paired 2-leaf star tangent inequality (`G175`) over `Fin 9` at three rational
     parameter triples `((1,2), (1,-1), 4/3)`, `((1,4), (1,-1), 1)`, and `((1,3), (3,1), 5)` and
     combining with `2 E_cycle + E_chord2 ≤ 27/2` (`G157`) via positive weights `(2655, 528, 70, 52)`
     cancels `E_chord2, E_chord3, E_chord4` identically to prove the unconditional spectral cap
     `E_cycle ≤ 113241 / 17438 ≈ 6.493921 < 13 / 2 = 6.5`.
   - Feeding `E_cycle ≤ 13 / 2` into `G157` discharges the conditional hypothesis of Round 15/17
     and proves `(∑ i : Fin 9, x_i) ≤ 4` **unconditionally** for every physical `n`-qubit density
     matrix `ρ`.

3. **Unconditional Constructive Quantum Approximation on Weighted 9-Cycles $C_9$ and Disjoint Unions
   $C_9 \sqcup G$ (`G177`, `R03.2`)**:
   - Combining `G176` with the closed-form $L_9 = 76$-matching polytope decomposition (`G172`) and
     the product matching-hull composition theorem (`G137`) establishes zero-hypothesis
     **unconditional** single-sample (`threeRowLaw`) and multi-sample Best-of-`N`
     (`batchThreeRowLaw K`) `idealRatio = 7679 / 12500` and
     `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum-state-to-quantum-state
     approximation on all weighted 9-cycles $C_9$ and all vertex-disjoint unions $C_9 \sqcup G$.

4. **Unconditional Odd-Set Bound `≤ 4` on the 9-Vertex, 13-Edge Quadruple-Roofed Nonagon (`G178`)**:
   - Combining the 4 roof-triangle zero-excess disjunctions (`G114`), 5 roof-vertex star bounds
     (`G74`), and the unconditional $C_9$ odd-set bound (`G176`) proves that the 13-edge
     Quadruple-Roofed Nonagon ($C_9$ plus 4 roof chords `(v₀, v₂), (v₂, v₄), (v₄, v₆), (v₆, v₈)`)
     satisfies `(∑ i : Fin 9, x_i) + x_{c₁} + x_{c₂} + x_{c₃} + x_{c₄} ≤ 4` unconditionally.

5. **Cut-Vertex Saturation on $C_8$ and $C_9$, Unconditional Quantum Approximation on $C_8 \cup_{v_0} K_3$,
   $C_8 + e$, $C_9 \cup_{v_0} K_3$, $C_9 + e$, and the 9-Vertex Roofed Nonagon / House Graph (`G179`–`G180`)**:
   - We prove that `c8ScaledWeights` and `c9PolytopeWeights` have exact cut-vertex saturation loads
     `x 0 + x 7` on $C_8$ and `x 0 + x 8` on $C_9$, establishing unconditional quantum approximation
     on the 10-vertex, 11-edge $C_8 \cup_{v_0} K_3$ (covering the 9-vertex `(8,1)`-Tadpole $C_8 + e$)
     and the 11-vertex, 12-edge $C_9 \cup_{v_0} K_3$ (covering the 10-vertex `(9,1)`-Tadpole $C_9 + e$)
     (`G179`).
   - Using the 3-branch triangle reduction on `{v₀, v₁, v₂}` into two `(8,1)`-Tadpoles $C_8 + e$
     and one 9-cycle $C_9$, we establish exact closed-form matching decomposition and unconditional
     quantum approximation on the 9-vertex, 10-edge Roofed Nonagon / 9-Vertex House Graph $C_9 + c_1$
     (`G180`).

6. **Unconditional 13-Cycle $C_{13}$ Spectral Cap `≤ 702 / 73 < 39 / 4` and Master Round-18 Summary
   (`G181`–`G182`)**:
   - Specializing the universal `(2m+1)`-cycle recurrence (`G144`) at `m = 6` proves the 5-step
     quadratic chord scaling chain `E_chord4 ≤ 4 E_chord2`, `E_chord6 ≤ 9 E_chord2`,
     `E_chord5 ≤ 16 E_chord2`, `E_chord3 ≤ 25 E_chord2`, `E_cycle ≤ 36 E_chord2`, and the
     unconditional rational spectral cap `E_cycle ≤ 702 / 73 < 39 / 4 = 9.75` across all 6 step-size
     13-cycles of $K_{13}$ (`G181`), followed by the master Round-18 synthesis theorem (`G182`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.NineCycleUnconditionalAndCutVertex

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

noncomputable section

instance instFintypeC8MatchingIdx : Fintype C8MatchingIdx := inferInstance
instance instFintypeC9MatchingIdx : Fintype C9MatchingIdx := inferInstance

/-! ## Part I: 5-Vertex Paired 2-Leaf Star Operator Identity and Unconditional 9-Cycle $C_9$ Spectral Cap & Odd-Set Bound (`G175`–`G178`) -/

/-- Paired 2-leaf star operator `pairedTwoLeafStar u a₁ a₂ b₁ b₂ α β` centered at `u ∈ V`
with leaf pair `(a₁, a₂)` weighted by `α : ℝ` and leaf pair `(b₁, b₂)` weighted by `β : ℝ`. -/
def pairedTwoLeafStar {V : Type*} [DecidableEq V] [Fintype V]
    (u a₁ a₂ b₁ b₂ : V) (α β : ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (α : ℂ) • (embedTwoQubit u a₁ qmcEdgeTerm + embedTwoQubit u a₂ qmcEdgeTerm) +
    (β : ℂ) • (embedTwoQubit u b₁ qmcEdgeTerm + embedTwoQubit u b₂ qmcEdgeTerm)

/-- **`G175` (5-Vertex Paired 2-Leaf Star Operator Identity, Quadratic Density-Matrix Energy
Inequality, and Linearized Tangent-Envelope Bounds)**:
For any 5 pairwise distinct vertices `u, a₁, a₂, b₁, b₂ ∈ V`, any real weights `α, β : ℝ`, and any
physical `n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`S := pairedTwoLeafStar u a₁ a₂ b₁ b₂ α β` and
`e x y := (Matrix.trace (embedTwoQubit x y qmcEdgeTerm * ρ)).re`. Then:
1. **Exact 5-vertex paired 2-leaf star operator identity**:
   `S * S + ((α ^ 2 / 2 : ℝ) : ℂ) • P_{a₁,a₂} + ((β ^ 2 / 2 : ℝ) : ℂ) • P_{b₁,b₂} + ((α * β / 2 : ℝ) : ℂ) • (P_{a₁,b₁} + P_{a₁,b₂} + P_{a₂,b₁} + P_{a₂,b₂}) = ((α * (3 / 2 * α + β) : ℝ) : ℂ) • (P_{u,a₁} + P_{u,a₂}) + ((β * (α + 3 / 2 * β) : ℝ) : ℂ) • (P_{u,b₁} + P_{u,b₂})`;
2. **Quadratic density-matrix energy inequality**:
   `(α * (e u a₁ + e u a₂) + β * (e u b₁ + e u b₂)) ^ 2 + (α ^ 2 / 2) * e a₁ a₂ + (β ^ 2 / 2) * e b₁ b₂ + (α * β / 2) * (e a₁ b₁ + e a₁ b₂ + e a₂ b₁ + e a₂ b₂) ≤ α * (3 / 2 * α + β) * (e u a₁ + e u a₂) + β * (α + 3 / 2 * β) * (e u b₁ + e u b₂)`;
3. **Linearized tangent-envelope inequality**: for every `μ : ℝ`,
   `α * (2 * μ - 3 / 2 * α - β) * (e u a₁ + e u a₂) + β * (2 * μ - α - 3 / 2 * β) * (e u b₁ + e u b₂) + (α ^ 2 / 2) * e a₁ a₂ + (β ^ 2 / 2) * e b₁ b₂ + (α * β / 2) * (e a₁ b₁ + e a₁ b₂ + e a₂ b₁ + e a₂ b₂) ≤ μ ^ 2`. -/
theorem pairedTwoLeafStar_sq_and_linearized_energy_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {u a₁ a₂ b₁ b₂ : V}
    (hua1 : u ≠ a₁) (hua2 : u ≠ a₂) (hub1 : u ≠ b₁) (hub2 : u ≠ b₂)
    (ha1a2 : a₁ ≠ a₂) (hb1b2 : b₁ ≠ b₂)
    (ha1b1 : a₁ ≠ b₁) (ha1b2 : a₁ ≠ b₂) (ha2b1 : a₂ ≠ b₁) (ha2b2 : a₂ ≠ b₂)
    (α β : ℝ)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let S := pairedTwoLeafStar u a₁ a₂ b₁ b₂ α β
    let e := fun x y : V => (Matrix.trace (embedTwoQubit x y qmcEdgeTerm * ρ)).re
    (S * S +
      ((α ^ 2 / 2 : ℝ) : ℂ) • embedTwoQubit a₁ a₂ qmcEdgeTerm +
      ((β ^ 2 / 2 : ℝ) : ℂ) • embedTwoQubit b₁ b₂ qmcEdgeTerm +
      ((α * β / 2 : ℝ) : ℂ) •
        (embedTwoQubit a₁ b₁ qmcEdgeTerm + embedTwoQubit a₁ b₂ qmcEdgeTerm +
          embedTwoQubit a₂ b₁ qmcEdgeTerm + embedTwoQubit a₂ b₂ qmcEdgeTerm) =
      ((α * (3 / 2 * α + β) : ℝ) : ℂ) •
        (embedTwoQubit u a₁ qmcEdgeTerm + embedTwoQubit u a₂ qmcEdgeTerm) +
      ((β * (α + 3 / 2 * β) : ℝ) : ℂ) •
        (embedTwoQubit u b₁ qmcEdgeTerm + embedTwoQubit u b₂ qmcEdgeTerm)) ∧
    ((α * (e u a₁ + e u a₂) + β * (e u b₁ + e u b₂)) ^ 2 +
      (α ^ 2 / 2) * e a₁ a₂ + (β ^ 2 / 2) * e b₁ b₂ +
      (α * β / 2) * (e a₁ b₁ + e a₁ b₂ + e a₂ b₁ + e a₂ b₂) ≤
      α * (3 / 2 * α + β) * (e u a₁ + e u a₂) +
        β * (α + 3 / 2 * β) * (e u b₁ + e u b₂)) ∧
    (∀ μ : ℝ,
      α * (2 * μ - 3 / 2 * α - β) * (e u a₁ + e u a₂) +
        β * (2 * μ - α - 3 / 2 * β) * (e u b₁ + e u b₂) +
        (α ^ 2 / 2) * e a₁ a₂ + (β ^ 2 / 2) * e b₁ b₂ +
        (α * β / 2) * (e a₁ b₁ + e a₁ b₂ + e a₂ b₁ + e a₂ b₂) ≤ μ ^ 2) := by
  intro S e
  have hA := twoLeafStar_sq_add_half_leafEdge u a₁ a₂ hua1 hua2 ha1a2
  have hB := twoLeafStar_sq_add_half_leafEdge u b₁ b₂ hub1 hub2 hb1b2
  have hc11 := embedTwoQubit_qmcEdgeTerm_anticomm u a₁ b₁ hua1 ha1b1 hub1
  have hc12 := embedTwoQubit_qmcEdgeTerm_anticomm u a₁ b₂ hua1 ha1b2 hub2
  have hc21 := embedTwoQubit_qmcEdgeTerm_anticomm u a₂ b₁ hua2 ha2b1 hub1
  have hc22 := embedTwoQubit_qmcEdgeTerm_anticomm u a₂ b₂ hua2 ha2b2 hub2
  have hop :
      S * S +
        ((α ^ 2 / 2 : ℝ) : ℂ) • embedTwoQubit a₁ a₂ qmcEdgeTerm +
        ((β ^ 2 / 2 : ℝ) : ℂ) • embedTwoQubit b₁ b₂ qmcEdgeTerm +
        ((α * β / 2 : ℝ) : ℂ) •
          (embedTwoQubit a₁ b₁ qmcEdgeTerm + embedTwoQubit a₁ b₂ qmcEdgeTerm +
            embedTwoQubit a₂ b₁ qmcEdgeTerm + embedTwoQubit a₂ b₂ qmcEdgeTerm) =
        ((α * (3 / 2 * α + β) : ℝ) : ℂ) •
          (embedTwoQubit u a₁ qmcEdgeTerm + embedTwoQubit u a₂ qmcEdgeTerm) +
        ((β * (α + 3 / 2 * β) : ℝ) : ℂ) •
          (embedTwoQubit u b₁ qmcEdgeTerm + embedTwoQubit u b₂ qmcEdgeTerm) := by
    dsimp [S, pairedTwoLeafStar]
    ext x y
    have hA' := congr_fun (congr_fun hA x) y
    have hB' := congr_fun (congr_fun hB x) y
    have h11 := congr_fun (congr_fun hc11 x) y
    have h12 := congr_fun (congr_fun hc12 x) y
    have h21 := congr_fun (congr_fun hc21 x) y
    have h22 := congr_fun (congr_fun hc22 x) y
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul] at hA' hB' h11 h12 h21 h22 ⊢
    push_cast
    linear_combination
      (α : ℂ) ^ 2 * hA' + (β : ℂ) ^ 2 * hB' +
        (α : ℂ) * (β : ℂ) * (h11 + h12 + h21 + h22)
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp [S, pairedTwoLeafStar]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      (embedTwoQubit_qmcEdgeTerm_isHermitian u a₁ hua1).eq,
      (embedTwoQubit_qmcEdgeTerm_isHermitian u a₂ hua2).eq,
      (embedTwoQubit_qmcEdgeTerm_isHermitian u b₁ hub1).eq,
      (embedTwoQubit_qmcEdgeTerm_isHermitian u b₂ hub2).eq]
    simp
  have hcs := trace_hermitian_mul_posSemidef_re_sq_le hS_herm hρ htr
  have htr_S :
      (Matrix.trace (S * ρ)).re =
        α * (e u a₁ + e u a₂) + β * (e u b₁ + e u b₂) := by
    dsimp [S, pairedTwoLeafStar, e]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
  have htr_op :
      (Matrix.trace ((S * S) * ρ)).re +
        (α ^ 2 / 2) * e a₁ a₂ + (β ^ 2 / 2) * e b₁ b₂ +
        (α * β / 2) * (e a₁ b₁ + e a₁ b₂ + e a₂ b₁ + e a₂ b₂) =
      α * (3 / 2 * α + β) * (e u a₁ + e u a₂) +
        β * (α + 3 / 2 * β) * (e u b₁ + e u b₂) := by
    have hmul := congr_arg (fun M => (Matrix.trace (M * ρ)).re) hop
    dsimp [e] at hmul ⊢
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul] at hmul
    exact hmul
  have hquad :
      (α * (e u a₁ + e u a₂) + β * (e u b₁ + e u b₂)) ^ 2 +
        (α ^ 2 / 2) * e a₁ a₂ + (β ^ 2 / 2) * e b₁ b₂ +
        (α * β / 2) * (e a₁ b₁ + e a₁ b₂ + e a₂ b₁ + e a₂ b₂) ≤
      α * (3 / 2 * α + β) * (e u a₁ + e u a₂) +
        β * (α + 3 / 2 * β) * (e u b₁ + e u b₂) := by
    rw [← htr_S]
    linarith
  refine ⟨hop, hquad, fun μ => ?_⟩
  have hsq : 0 ≤ (α * (e u a₁ + e u a₂) + β * (e u b₁ + e u b₂) - μ) ^ 2 := sq_nonneg _
  linarith

/-- Step-`s` 9-cycle Hamiltonian `nineStepHamiltonian v s` on 9 vertices `v : Fin 9 → V`
for any step size `s : Fin 9`. -/
def nineStepHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin 9 → V) (s : Fin 9) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 9, embedTwoQubit (v i) (v (i + s)) qmcEdgeTerm

private theorem sum_fin9_shift {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) (a : Fin 9) :
    (∑ i : Fin 9, f (i + a)) = ∑ i : Fin 9, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

private theorem nineStep_energy_eq_sum {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin 9 → V) (s : Fin 9) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (Matrix.trace (nineStepHamiltonian v s * ρ)).re =
      ∑ i : Fin 9, (Matrix.trace (embedTwoQubit (v i) (v (i + s)) qmcEdgeTerm * ρ)).re := by
  unfold nineStepHamiltonian
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem nineStep_shifted_sum {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin 9 → V) (a s : Fin 9) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (∑ i : Fin 9, (Matrix.trace (embedTwoQubit (v (i + a)) (v (i + (a + s))) qmcEdgeTerm * ρ)).re) =
      (Matrix.trace (nineStepHamiltonian v s * ρ)).re := by
  rw [nineStep_energy_eq_sum]
  rw [← sum_fin9_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + s)) qmcEdgeTerm * ρ)).re) a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc]

private theorem fin9_add_ne_left (i s : Fin 9) (hs : s ≠ 0) : i + s ≠ i := by
  revert i s hs; decide

private theorem nineStep_energy_neg {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 9 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (htr : Matrix.trace ρ = 1)
    (s : Fin 9) (hs : s ≠ 0) :
    (Matrix.trace (nineStepHamiltonian v (-s) * ρ)).re =
      (Matrix.trace (nineStepHamiltonian v s * ρ)).re := by
  rw [nineStep_energy_eq_sum, nineStep_energy_eq_sum]
  rw [← sum_fin9_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + -s)) qmcEdgeTerm * ρ)).re) s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : i + s + -s = i := by abel
  rw [h1]
  have hne : v (i + s) ≠ v i := hv.ne (fin9_add_ne_left i s hs)
  rw [← statePauliGram_edge_energy htr (v (i + s)) (v i) hne,
    ← statePauliGram_edge_energy htr (v i) (v (i + s)) hne.symm,
    statePauliGram_symm ρ (v (i + s)) (v i)]

/-- Decidable predicate confirming that `0, p, -p, q, -q` are 5 pairwise distinct offsets in `Fin 9`. -/
def isValidStepPair9 (p q : Fin 9) : Bool :=
  (p != 0) && (q != 0) && (p != -p) && (q != -q) && (p != q) && (p != -q)

private theorem validStepPair9_offsets_ne (p q i : Fin 9) (h : isValidStepPair9 p q = true) :
    i ≠ i + p ∧ i ≠ i + -p ∧ i ≠ i + q ∧ i ≠ i + -q ∧
      i + p ≠ i + -p ∧ i + q ≠ i + -q ∧
      i + p ≠ i + q ∧ i + p ≠ i + -q ∧ i + -p ≠ i + q ∧ i + -p ≠ i + -q := by
  revert p q i h; decide

private theorem validStepPair9_step_ne_zero (p q : Fin 9) (h : isValidStepPair9 p q = true) :
    p ≠ 0 ∧ q ≠ 0 ∧ p + p ≠ 0 ∧ q + q ≠ 0 ∧ p - q ≠ 0 ∧ p + q ≠ 0 := by
  revert p q h; decide

private theorem nineStep_pairedStar_linear_le {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 9 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (p q : Fin 9) (hpq : isValidStepPair9 p q = true) (α β μ : ℝ) :
    let E := fun s : Fin 9 => (Matrix.trace (nineStepHamiltonian v s * ρ)).re
    2 * α * (2 * μ - 3 / 2 * α - β) * E p +
      2 * β * (2 * μ - α - 3 / 2 * β) * E q +
      (α ^ 2 / 2) * E (p + p) + (β ^ 2 / 2) * E (q + q) +
      α * β * (E (p - q) + E (p + q)) ≤ 9 * μ ^ 2 := by
  intro E
  let e := fun x y : V => (Matrix.trace (embedTwoQubit x y qmcEdgeTerm * ρ)).re
  have hvertex : ∀ i : Fin 9,
      α * (2 * μ - 3 / 2 * α - β) * (e (v i) (v (i + p)) + e (v i) (v (i + -p))) +
        β * (2 * μ - α - 3 / 2 * β) * (e (v i) (v (i + q)) + e (v i) (v (i + -q))) +
        (α ^ 2 / 2) * e (v (i + p)) (v (i + (p + -(p + p)))) +
        (β ^ 2 / 2) * e (v (i + q)) (v (i + (q + -(q + q)))) +
        (α * β / 2) *
          (e (v (i + p)) (v (i + (p + -(p - q)))) +
            e (v (i + p)) (v (i + (p + -(p + q)))) +
            e (v (i + -p)) (v (i + (-p + (p + q)))) +
            e (v (i + -p)) (v (i + (-p + (p - q))))) ≤ μ ^ 2 := by
    intro i
    have hne := validStepPair9_offsets_ne p q i hpq
    have hlin := (pairedTwoLeafStar_sq_and_linearized_energy_bounds
      (hv.ne hne.1) (hv.ne hne.2.1) (hv.ne hne.2.2.1) (hv.ne hne.2.2.2.1)
      (hv.ne hne.2.2.2.2.1) (hv.ne hne.2.2.2.2.2.1)
      (hv.ne hne.2.2.2.2.2.2.1) (hv.ne hne.2.2.2.2.2.2.2.1)
      (hv.ne hne.2.2.2.2.2.2.2.2.1) (hv.ne hne.2.2.2.2.2.2.2.2.2)
      α β hρ htr).2.2 μ
    have id1 : p + -(p + p) = -p := by abel
    have id2 : q + -(q + q) = -q := by abel
    have id3 : p + -(p - q) = q := by abel
    have id4 : p + -(p + q) = -q := by abel
    have id5 : -p + (p + q) = q := by abel
    have id6 : -p + (p - q) = -q := by abel
    rw [id1, id2, id3, id4, id5, id6]
    exact hlin
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hvertex i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hs0 : (∑ _i : Fin 9, μ ^ 2) = 9 * μ ^ 2 := by norm_num
  have hs_p : (∑ i : Fin 9, e (v i) (v (i + p))) = E p :=
    (nineStep_energy_eq_sum v p ρ).symm
  have hs_np : (∑ i : Fin 9, e (v i) (v (i + -p))) = E (-p) :=
    (nineStep_energy_eq_sum v (-p) ρ).symm
  have hs_q : (∑ i : Fin 9, e (v i) (v (i + q))) = E q :=
    (nineStep_energy_eq_sum v q ρ).symm
  have hs_nq : (∑ i : Fin 9, e (v i) (v (i + -q))) = E (-q) :=
    (nineStep_energy_eq_sum v (-q) ρ).symm
  have hs_2p : (∑ i : Fin 9, e (v (i + p)) (v (i + (p + -(p + p))))) = E (-(p + p)) :=
    nineStep_shifted_sum v p (-(p + p)) ρ
  have hs_2q : (∑ i : Fin 9, e (v (i + q)) (v (i + (q + -(q + q))))) = E (-(q + q)) :=
    nineStep_shifted_sum v q (-(q + q)) ρ
  have hs_pq1 : (∑ i : Fin 9, e (v (i + p)) (v (i + (p + -(p - q))))) = E (-(p - q)) :=
    nineStep_shifted_sum v p (-(p - q)) ρ
  have hs_pq2 : (∑ i : Fin 9, e (v (i + p)) (v (i + (p + -(p + q))))) = E (-(p + q)) :=
    nineStep_shifted_sum v p (-(p + q)) ρ
  have hs_pq3 : (∑ i : Fin 9, e (v (i + -p)) (v (i + (-p + (p + q))))) = E (p + q) :=
    nineStep_shifted_sum v (-p) (p + q) ρ
  have hs_pq4 : (∑ i : Fin 9, e (v (i + -p)) (v (i + (-p + (p - q))))) = E (p - q) :=
    nineStep_shifted_sum v (-p) (p - q) ρ
  have hnz := validStepPair9_step_ne_zero p q hpq
  have hn_p : E (-p) = E p := nineStep_energy_neg hv htr p hnz.1
  have hn_q : E (-q) = E q := nineStep_energy_neg hv htr q hnz.2.1
  have hn_2p : E (-(p + p)) = E (p + p) := nineStep_energy_neg hv htr (p + p) hnz.2.2.1
  have hn_2q : E (-(q + q)) = E (q + q) := nineStep_energy_neg hv htr (q + q) hnz.2.2.2.1
  have hn_pmq : E (-(p - q)) = E (p - q) := nineStep_energy_neg hv htr (p - q) hnz.2.2.2.2.1
  have hn_ppq : E (-(p + q)) = E (p + q) := nineStep_energy_neg hv htr (p + q) hnz.2.2.2.2.2
  rw [hs0, hs_p, hs_np, hs_q, hs_nq, hs_2p, hs_2q, hs_pq1, hs_pq2, hs_pq3, hs_pq4,
    hn_p, hn_q, hn_2p, hn_2q, hn_pmq, hn_ppq] at hsum
  linarith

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

private theorem nineStepHamiltonian_eq_named {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) :
    let v : Fin 9 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
    nineStepHamiltonian v 1 = nineCycleHamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ ∧
      nineStepHamiltonian v 2 = nineChord2Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ ∧
      nineStepHamiltonian v 3 = nineChord3Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ ∧
      nineStepHamiltonian v 4 = nineChord4Hamiltonian v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold nineStepHamiltonian nineCycleHamiltonian
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> rfl
  · unfold nineStepHamiltonian nineChord2Hamiltonian
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> rfl
  · unfold nineStepHamiltonian nineChord3Hamiltonian
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> rfl
  · unfold nineStepHamiltonian nineChord4Hamiltonian
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> rfl

/-- **`G176` (Unconditional 9-Cycle $C_9$ Paired-Star Linear Energy Inequalities, Spectral Cap
`E_cycle ≤ 113241 / 17438 < 13 / 2`, and Unconditional Odd-Set Bound `∑_{i=0}^8 x_i ≤ 4`)**:
For any 9 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈ ∈ V` and any physical
`n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_cycle := (Matrix.trace (nineCycleHamiltonian v₀ ... v₈ * ρ)).re`,
`E_chord2 := (Matrix.trace (nineChord2Hamiltonian v₀ ... v₈ * ρ)).re`,
`E_chord3 := (Matrix.trace (nineChord3Hamiltonian v₀ ... v₈ * ρ)).re`,
`E_chord4 := (Matrix.trace (nineChord4Hamiltonian v₀ ... v₈ * ρ)).re`, and
`x : Fin 9 → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ (c9Src ... i) (c9Dst ... i))`.
Then **unconditionally**:
1. **Coupled 4-step-family linear paired-star inequalities**:
   - `(10 / 3) * E_cycle - (35 / 6) * E_chord2 - E_chord3 + (1 / 2) * E_chord4 ≤ 16`,
   - `(7 / 2) * E_cycle + (1 / 2) * E_chord2 - E_chord3 - 6 * E_chord4 ≤ 9`,
   - `27 * E_cycle + (15 / 2) * E_chord2 + (23 / 2) * E_chord3 + 3 * E_chord4 ≤ 225`;
2. **Unconditional 9-cycle spectral cap below `13 / 2`**:
   `0 ≤ E_cycle ∧ E_cycle ≤ 113241 / 17438 ∧ E_cycle < 13 / 2`;
3. **Unconditional 9-cycle odd-set and degree bounds**:
   `(∀ i : Fin 9, 0 ≤ x i) ∧ (∀ i : Fin 9, x i + x (i + 1) ≤ 1) ∧ (∑ i : Fin 9, x i) ≤ 4`. -/
theorem nineCycle_unconditional_spectral_le_113241_div_17438_and_oddSet_le_four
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
    ((10 / 3 : ℝ) * E_cycle - (35 / 6 : ℝ) * E_chord2 - E_chord3 + (1 / 2 : ℝ) * E_chord4 ≤ 16 ∧
      (7 / 2 : ℝ) * E_cycle + (1 / 2 : ℝ) * E_chord2 - E_chord3 - 6 * E_chord4 ≤ 9 ∧
      27 * E_cycle + (15 / 2 : ℝ) * E_chord2 + (23 / 2 : ℝ) * E_chord3 + 3 * E_chord4 ≤ 225) ∧
    (0 ≤ E_cycle ∧ E_cycle ≤ 113241 / 17438 ∧ E_cycle < 13 / 2) ∧
    ((∀ i : Fin 9, 0 ≤ x i) ∧
      (∀ i : Fin 9, x i + x (i + 1) ≤ 1) ∧
      (∑ i : Fin 9, x i) ≤ 4) := by
  intro E_cycle E_chord2 E_chord3 E_chord4 x
  let v : Fin 9 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  have hv : Function.Injective v :=
    fin9Vec_injective h01 h02 h03 h04 h05 h06 h07 h08
      h12 h13 h14 h15 h16 h17 h18 h23 h24 h25 h26 h27 h28
      h34 h35 h36 h37 h38 h45 h46 h47 h48 h56 h57 h58 h67 h68 h78
  have hnamed := nineStepHamiltonian_eq_named v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
  have hE1 : (Matrix.trace (nineStepHamiltonian v 1 * ρ)).re = E_cycle := by
    dsimp [v, E_cycle]; rw [hnamed.1]
  have hE2 : (Matrix.trace (nineStepHamiltonian v 2 * ρ)).re = E_chord2 := by
    dsimp [v, E_chord2]; rw [hnamed.2.1]
  have hE3 : (Matrix.trace (nineStepHamiltonian v 3 * ρ)).re = E_chord3 := by
    dsimp [v, E_chord3]; rw [hnamed.2.2.1]
  have hE4 : (Matrix.trace (nineStepHamiltonian v 4 * ρ)).re = E_chord4 := by
    dsimp [v, E_chord4]; rw [hnamed.2.2.2]
  have hE8 : (Matrix.trace (nineStepHamiltonian v 8 * ρ)).re = E_cycle :=
    (nineStep_energy_neg hv htr 1 (by decide)).trans hE1
  have hE7 : (Matrix.trace (nineStepHamiltonian v 7 * ρ)).re = E_chord2 :=
    (nineStep_energy_neg hv htr 2 (by decide)).trans hE2
  have hE6 : (Matrix.trace (nineStepHamiltonian v 6 * ρ)).re = E_chord3 :=
    (nineStep_energy_neg hv htr 3 (by decide)).trans hE3
  have hE5 : (Matrix.trace (nineStepHamiltonian v 5 * ρ)).re = E_chord4 :=
    (nineStep_energy_neg hv htr 4 (by decide)).trans hE4
  -- Inequality 1: (p, q) = (1, 2), (α, β) = (1, -1), μ = 4 / 3
  have hp1 := nineStep_pairedStar_linear_le hv hρ htr 1 2 (by decide) 1 (-1) (4 / 3)
  dsimp only at hp1
  rw [show (1 : Fin 9) + 1 = 2 by decide, show (2 : Fin 9) + 2 = 4 by decide,
    show (1 : Fin 9) - 2 = 8 by decide, show (1 : Fin 9) + 2 = 3 by decide,
    hE1, hE2, hE3, hE4, hE8] at hp1
  have hineq1 : (10 / 3 : ℝ) * E_cycle - (35 / 6 : ℝ) * E_chord2 - E_chord3 + (1 / 2 : ℝ) * E_chord4 ≤ 16 := by
    linarith
  -- Inequality 2: (p, q) = (1, 4), (α, β) = (1, -1), μ = 1
  have hp2 := nineStep_pairedStar_linear_le hv hρ htr 1 4 (by decide) 1 (-1) 1
  dsimp only at hp2
  rw [show (1 : Fin 9) + 1 = 2 by decide, show (4 : Fin 9) + 4 = 8 by decide,
    show (1 : Fin 9) - 4 = 6 by decide, show (1 : Fin 9) + 4 = 5 by decide,
    hE1, hE2, hE4, hE5, hE6, hE8] at hp2
  have hineq2 : (7 / 2 : ℝ) * E_cycle + (1 / 2 : ℝ) * E_chord2 - E_chord3 - 6 * E_chord4 ≤ 9 := by
    linarith
  -- Inequality 3: (p, q) = (1, 3), (α, β) = (3, 1), μ = 5
  have hp3 := nineStep_pairedStar_linear_le hv hρ htr 1 3 (by decide) 3 1 5
  dsimp only at hp3
  rw [show (1 : Fin 9) + 1 = 2 by decide, show (3 : Fin 9) + 3 = 6 by decide,
    show (1 : Fin 9) - 3 = 7 by decide, show (1 : Fin 9) + 3 = 4 by decide,
    hE1, hE2, hE3, hE4, hE6, hE7] at hp3
  have hineq3 : 27 * E_cycle + (15 / 2 : ℝ) * E_chord2 + (23 / 2 : ℝ) * E_chord3 + 3 * E_chord4 ≤ 225 := by
    linarith
  -- Combine with G157: 2 * E_cycle + E_chord2 ≤ 27 / 2
  have hg157 := nineCycle_unconditional_spectral_and_chord_scaling_bounds
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 hρ htr
  have htri : 2 * E_cycle + E_chord2 ≤ 27 / 2 := hg157.1.1
  have hE1_0 : 0 ≤ E_cycle := hg157.2.1.1.1
  have hE1_cap : E_cycle ≤ 113241 / 17438 := by linarith
  have hE1_lt : E_cycle < 13 / 2 := by linarith
  have hodd : (∑ i : Fin 9, x i) ≤ 4 := hg157.2.2.2.2.2.2 (Or.inr (le_of_lt hE1_lt))
  exact ⟨⟨hineq1, hineq2, hineq3⟩,
    ⟨hE1_0, hE1_cap, hE1_lt⟩,
    ⟨fun _ => le_max_right _ 0, hg157.2.2.2.1, hodd⟩⟩

/-- **`G177` (Unconditional Constructive Quantum Approximation on Weighted 9-Cycles $C_9$ and
Vertex-Disjoint Unions $C_9 \sqcup G$)**:
For any 9 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈ ∈ V`, any non-negative
9-cycle edge weights `w : Fin 9 → ℝ` (`0 ≤ w e`), any physical `n`-qubit reference density matrix
`ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K`
— **unconditionally** (with zero spectral or support hypotheses):
1. The 9-cycle SDP edge excesses `x_ρ : Fin 9 → ℝ` satisfy `(∑ i : Fin 9, x_ρ i) ≤ 4`, every
   `c9Cand v₀ ... v₈ idx` (`idx : C9MatchingIdx`, $L_9 = 76$ matchings) is a valid matching with
   no reversed edges, and `p_ρ = c9PolytopeWeights x_ρ` is non-negative, sums to `1`, and
   reconstructs `x_ρ e` **exactly** for every `e : Fin 9`;
2. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   on $C_9$;
3. For any second weighted graph `(E₂, w₂, src₂, dst₂)` vertex-disjoint from `{v₀, ..., v₈}` with
   matching-hull decomposition `(cand₂, p₂)`, the product distribution `prodWeights p_ρ p₂` on
   `prodCand (c9Cand v₀ ... v₈) cand₂` achieves `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` on the disjoint union $C_9 \sqcup G$. -/
theorem nineCycle_unconditional_quantum_approximation_and_disjoint_union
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
    let x_ρ : Fin 9 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let p_ρ := c9PolytopeWeights x_ρ
    let j₀ : C9MatchingIdx := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (∑ i : Fin 9, x_ρ i) ≤ 4 ∧
      (∀ idx : C9MatchingIdx, IsValidMatching (cand idx)) ∧
      (∀ (idx : C9MatchingIdx) (e : Fin 9), (dst e, src e) ∉ cand idx) ∧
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
                E_compiled)) := by
  intro src dst cand x_ρ p_ρ j₀ gVec E E_best
  have hg176 := nineCycle_unconditional_spectral_le_113241_div_17438_and_oddSet_le_four
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 hρ htr
  have hg172 := nineCycle_closedForm_matching_decomposition_and_quantum_approximation
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 w hw hρ htr k₀
  have happ := hg172.2.2.2 (Or.inr (le_of_lt hg176.2.1.2.2))
  exact ⟨happ.1, hg172.1, hg172.2.1, happ.2.1, happ.2.2.1, happ.2.2.2.1,
    happ.2.2.2.2.1, happ.2.2.2.2.2.1, happ.2.2.2.2.2.2.1,
    happ.2.2.2.2.2.2.2.1, happ.2.2.2.2.2.2.2.2.1, happ.2.2.2.2.2.2.2.2.2⟩

/-- **`G178` (Unconditional 13-Edge Odd-Set Bound `≤ 4` on the 9-Vertex Quadruple-Roofed Nonagon)**:
For any 9 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈ ∈ V` and any physical
`n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`x i := sdpEdgeExcess (statePauliGram ρ (c9Src ... i) (c9Dst ... i))` (`i : Fin 9`) be the 9 cycle
edge excesses of $C_9$, and let
`xc1 := sdpEdgeExcess (statePauliGram ρ v₀ v₂)`,
`xc2 := sdpEdgeExcess (statePauliGram ρ v₂ v₄)`,
`xc3 := sdpEdgeExcess (statePauliGram ρ v₄ v₆)`,
`xc4 := sdpEdgeExcess (statePauliGram ρ v₆ v₈)` be the 4 roof chord excesses.
Then **unconditionally**:
1. **Four roof-triangle zero-excess disjunctions**:
   `(x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) ∧ (x 2 = 0 ∨ x 3 = 0 ∨ xc2 = 0) ∧ (x 4 = 0 ∨ x 5 = 0 ∨ xc3 = 0) ∧ (x 6 = 0 ∨ x 7 = 0 ∨ xc4 = 0)`;
2. **Five roof-vertex star bounds and four roof-triangle sum bounds**:
   `x 8 + x 0 + xc1 ≤ 1 ∧ x 1 + x 2 + xc1 + xc2 ≤ 1 ∧ x 3 + x 4 + xc2 + xc3 ≤ 1 ∧ x 5 + x 6 + xc3 + xc4 ≤ 1 ∧ x 7 + x 8 + xc4 ≤ 1 ∧ x 0 + x 1 + xc1 ≤ 1 ∧ x 2 + x 3 + xc2 ≤ 1 ∧ x 4 + x 5 + xc3 ≤ 1 ∧ x 6 + x 7 + xc4 ≤ 1`;
3. **Unconditional 13-edge Quadruple-Roofed Nonagon odd-set bound**:
   `(∑ i : Fin 9, x i) + xc1 + xc2 + xc3 + xc4 ≤ 4`. -/
theorem nineCycle_fourRoofChords_unconditional_oddSet_bound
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
    let x : Fin 9 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ
        (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i))
    let xc1 := sdpEdgeExcess (statePauliGram ρ v₀ v₂)
    let xc2 := sdpEdgeExcess (statePauliGram ρ v₂ v₄)
    let xc3 := sdpEdgeExcess (statePauliGram ρ v₄ v₆)
    let xc4 := sdpEdgeExcess (statePauliGram ρ v₆ v₈)
    ((x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) ∧
      (x 2 = 0 ∨ x 3 = 0 ∨ xc2 = 0) ∧
      (x 4 = 0 ∨ x 5 = 0 ∨ xc3 = 0) ∧
      (x 6 = 0 ∨ x 7 = 0 ∨ xc4 = 0)) ∧
    (x 8 + x 0 + xc1 ≤ 1 ∧
      x 1 + x 2 + xc1 + xc2 ≤ 1 ∧
      x 3 + x 4 + xc2 + xc3 ≤ 1 ∧
      x 5 + x 6 + xc3 + xc4 ≤ 1 ∧
      x 7 + x 8 + xc4 ≤ 1 ∧
      x 0 + x 1 + xc1 ≤ 1 ∧
      x 2 + x 3 + xc2 ≤ 1 ∧
      x 4 + x 5 + xc3 ≤ 1 ∧
      x 6 + x 7 + xc4 ≤ 1) ∧
    (∑ i : Fin 9, x i) + xc1 + xc2 + xc3 + xc4 ≤ 4 := by
  intro x xc1 xc2 xc3 xc4
  have h20 := h02.symm; have h80 := h08.symm
  have h21 := h12.symm; have h42 := h24.symm
  have h43 := h34.symm; have h64 := h46.symm
  have h65 := h56.symm; have h86 := h68.symm; have h87 := h78.symm
  have htri1 := triangle_exists_zero_sdpEdgeExcess hρ htr v₀ v₁ v₂ h01 h12 h02
  have htri2 := triangle_exists_zero_sdpEdgeExcess hρ htr v₂ v₃ v₄ h23 h34 h24
  have htri3 := triangle_exists_zero_sdpEdgeExcess hρ htr v₄ v₅ v₆ h45 h56 h46
  have htri4 := triangle_exists_zero_sdpEdgeExcess hρ htr v₆ v₇ v₈ h67 h78 h68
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
  have hst_v0 : x 8 + x 0 + xc1 ≤ 1 := by
    have h := hstar3 v₀ v₈ v₁ v₂ h08 h01 h02 h18.symm h28.symm h12
    rw [statePauliGram_symm ρ v₀ v₈] at h
    exact h
  have hst_v2 : x 1 + x 2 + xc1 + xc2 ≤ 1 := by
    have h := hstar4 v₂ v₁ v₃ v₀ v₄ h21 h23 h20 h24 h13 h01.symm h14 h03.symm h34 h04
    rw [statePauliGram_symm ρ v₂ v₁, statePauliGram_symm ρ v₂ v₀] at h
    exact h
  have hst_v4 : x 3 + x 4 + xc2 + xc3 ≤ 1 := by
    have h := hstar4 v₄ v₃ v₅ v₂ v₆ h43 h45 h42 h46 h35 h23.symm h36 h25.symm h56 h26
    rw [statePauliGram_symm ρ v₄ v₃, statePauliGram_symm ρ v₄ v₂] at h
    exact h
  have hst_v6 : x 5 + x 6 + xc3 + xc4 ≤ 1 := by
    have h := hstar4 v₆ v₅ v₇ v₄ v₈ h65 h67 h64 h68 h57 h45.symm h58 h47.symm h78 h48
    rw [statePauliGram_symm ρ v₆ v₅, statePauliGram_symm ρ v₆ v₄] at h
    exact h
  have hst_v8 : x 7 + x 8 + xc4 ≤ 1 := by
    have h := hstar3 v₈ v₇ v₀ v₆ h87 h80 h86 h07.symm h67.symm h06
    rw [statePauliGram_symm ρ v₈ v₇, statePauliGram_symm ρ v₈ v₆] at h
    exact h
  have htr_c1 : x 0 + x 1 + xc1 ≤ 1 :=
    (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₀ v₁ v₂ h01 h12 h02).2.2.2.2.2
  have htr_c2 : x 2 + x 3 + xc2 ≤ 1 :=
    (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₂ v₃ v₄ h23 h34 h24).2.2.2.2.2
  have htr_c3 : x 4 + x 5 + xc3 ≤ 1 :=
    (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₄ v₅ v₆ h45 h56 h46).2.2.2.2.2
  have htr_c4 : x 6 + x 7 + xc4 ≤ 1 :=
    (embeddedTriangle_statePauliGram_sdp_feasible hρ htr v₆ v₇ v₈ h67 h78 h68).2.2.2.2.2
  have hg176 := nineCycle_unconditional_spectral_le_113241_div_17438_and_oddSet_le_four
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 hρ htr
  have hdeg := hg176.2.2.2.1
  have hd0 := hdeg 0; change x 0 + x 1 ≤ 1 at hd0
  have hd1 := hdeg 1; change x 1 + x 2 ≤ 1 at hd1
  have hd2 := hdeg 2; change x 2 + x 3 ≤ 1 at hd2
  have hd3 := hdeg 3; change x 3 + x 4 ≤ 1 at hd3
  have hd4 := hdeg 4; change x 4 + x 5 ≤ 1 at hd4
  have hd5 := hdeg 5; change x 5 + x 6 ≤ 1 at hd5
  have hd6 := hdeg 6; change x 6 + x 7 ≤ 1 at hd6
  have hd7 := hdeg 7; change x 7 + x 8 ≤ 1 at hd7
  have hd8 := hdeg 8; change x 8 + x 0 ≤ 1 at hd8
  have hodd_c9 : (∑ i : Fin 9, x i) ≤ 4 := hg176.2.2.2.2
  have hsum_x : (∑ i : Fin 9, x i) = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 :=
    fin_sum_univ_nine x
  have hxc1_0 : 0 ≤ xc1 := le_max_right _ 0
  have hxc2_0 : 0 ≤ xc2 := le_max_right _ 0
  have hxc3_0 : 0 ≤ xc3 := le_max_right _ 0
  have hxc4_0 : 0 ≤ xc4 := le_max_right _ 0
  change x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0 at htri1
  change x 2 = 0 ∨ x 3 = 0 ∨ xc2 = 0 at htri2
  change x 4 = 0 ∨ x 5 = 0 ∨ xc3 = 0 at htri3
  change x 6 = 0 ∨ x 7 = 0 ∨ xc4 = 0 at htri4
  refine ⟨⟨htri1, htri2, htri3, htri4⟩,
    ⟨hst_v0, hst_v2, hst_v4, hst_v6, hst_v8, htr_c1, htr_c2, htr_c3, htr_c4⟩, ?_⟩
  rcases htri1 with hx0 | hx1 | hxc1
  · linarith
  · rcases htri4 with hx6 | hx7 | hxc4
    · linarith
    · linarith
    · rcases htri3 with hx4 | hx5 | hxc3
      · linarith
      · linarith
      · rcases htri2 with hx2 | hx3 | hxc2 <;> linarith
  · rcases htri4 with hx6 | hx7 | hxc4
    · rcases htri2 with hx2 | hx3 | hxc2
      · linarith
      · linarith
      · rcases htri3 with hx4 | hx5 | hxc3 <;> linarith
    · linarith
    · rcases htri2 with hx2 | hx3 | hxc2
      · linarith
      · linarith
      · rcases htri3 with hx4 | hx5 | hxc3 <;> linarith

/-! ## Part II: Cut-Vertex Saturation on `C_8` and `C_9`, Unconditional Quantum Approximation on `C_8 ∪_{v₀} K_3`, `C_8 + e`, `C_9 ∪_{v₀} K_3`, `C_9 + e`, and the 9-Vertex Roofed Nonagon / House Graph (`G179`–`G180`) -/

/-- Cut-vertex saturation predicate `c8HitZero idx` at vertex `0 : Fin 8` for `c8Cand`. -/
def c8HitZero (idx : C8MatchingIdx) : Bool :=
  decide ((0 : Fin 8) ∈ matchingVertices (c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx))

/-- Cut-vertex saturation predicate `c9HitZero idx` at vertex `0 : Fin 9` for `c9Cand`. -/
def c9HitZero (idx : C9MatchingIdx) : Bool :=
  decide ((0 : Fin 9) ∈ matchingVertices (c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx))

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

private theorem c9Cand_map {α β : Type*} (f : α → β)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : α) (idx : C9MatchingIdx) :
    c9Cand (f v₀) (f v₁) (f v₂) (f v₃) (f v₄) (f v₅) (f v₆) (f v₇) (f v₈) idx =
      (c9Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ idx).map (Prod.map f f) := by
  rcases idx with p6 | p8
  · simp [c9Cand, path6Cand_map]
  · simp [c9Cand, path8Cand_map]

private theorem ite_bool_eq_add_of_iff_or {b : Bool} {P Q : Prop} [Decidable P] [Decidable Q]
    (hiff : b = true ↔ P ∨ Q) (hnot : ¬(P ∧ Q)) (w : ℝ) :
    (if b then w else 0) =
      w * (if P then (1 : ℝ) else 0) + w * (if Q then (1 : ℝ) else 0) := by
  by_cases hp : P <;> by_cases hq : Q
  · exfalso; exact hnot ⟨hp, hq⟩
  · have hb : b = true := hiff.mpr (Or.inl hp)
    simp [hb, hp, hq]
  · have hb : b = true := hiff.mpr (Or.inr hq)
    simp [hb, hp, hq]
  · have hb : b = false := by
      cases hb' : b
      · rfl
      · exfalso; rcases hiff.mp hb' with h | h <;> [exact hp h; exact hq h]
    simp [hb, hp, hq]

private theorem c8HitZero_iff_edges (idx : C8MatchingIdx) :
    (c8HitZero idx = true ↔
      ((c8Src (0 : Fin 8) 1 2 3 4 5 6 7 0, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 0) ∈
          c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx ∨
        (c8Src (0 : Fin 8) 1 2 3 4 5 6 7 7, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 7) ∈
          c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx)) ∧
    ¬((c8Src (0 : Fin 8) 1 2 3 4 5 6 7 0, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 0) ∈
        c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx ∧
      (c8Src (0 : Fin 8) 1 2 3 4 5 6 7 7, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 7) ∈
        c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx) := by
  refine ⟨?_, by revert idx; decide⟩
  have heq :
      c8HitZero idx =
        (decide ((c8Src (0 : Fin 8) 1 2 3 4 5 6 7 0, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 0) ∈
            c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx) ||
          decide ((c8Src (0 : Fin 8) 1 2 3 4 5 6 7 7, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 7) ∈
            c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx)) := by
    revert idx; decide
  rw [heq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]

private theorem c9HitZero_iff_edges (idx : C9MatchingIdx) :
    (c9HitZero idx = true ↔
      ((c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 0, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 0) ∈
          c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx ∨
        (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 8, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 8) ∈
          c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx)) ∧
    ¬((c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 0, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 0) ∈
        c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx ∧
      (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 8, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 8) ∈
        c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx) := by
  refine ⟨?_, by revert idx; decide⟩
  have heq :
      c9HitZero idx =
        (decide ((c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 0, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 0) ∈
            c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx) ||
          decide ((c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 8, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 8) ∈
            c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx)) := by
    revert idx; decide
  rw [heq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- Cut-vertex saturation load formula `cutVertexLoad p8 c8HitZero = x8 0 + x8 7` for any distribution
`p8 : C8MatchingIdx → ℝ` reconstructing `x8 : Fin 8 → ℝ` on `c8Cand`. -/
theorem c8HitZero_load {V : Type*} [DecidableEq V]
    {v : Fin 8 → V} (hv : Function.Injective v)
    (p8 : C8MatchingIdx → ℝ) (x8 : Fin 8 → ℝ)
    (hrec : ∀ e : Fin 8,
      (∑ idx : C8MatchingIdx,
        p8 idx *
          (if (c8Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) e,
               c8Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) e) ∈
              c8Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) idx
            then (1 : ℝ) else 0)) = x8 e) :
    cutVertexLoad p8 c8HitZero = x8 0 + x8 7 := by
  have hs : ∀ e : Fin 8,
      c8Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) e =
        v (c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e) := by
    intro e; fin_cases e <;> rfl
  have hd : ∀ e : Fin 8,
      c8Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) e =
        v (c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) := by
    intro e; fin_cases e <;> rfl
  have hmem : ∀ (idx : C8MatchingIdx) (e : Fin 8),
      ((c8Src (0 : Fin 8) 1 2 3 4 5 6 7 e, c8Dst (0 : Fin 8) 1 2 3 4 5 6 7 e) ∈
        c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx) ↔
        ((c8Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) e,
          c8Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) e) ∈
            c8Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) idx) := by
    intro idx e
    rw [hs e, hd e, c8Cand_map v (0 : Fin 8) 1 2 3 4 5 6 7 idx, mem_map_prod_of_injective hv]
  have hind : ∀ idx : C8MatchingIdx,
      (if c8HitZero idx then p8 idx else 0) =
        p8 idx *
          (if (c8Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) 0,
               c8Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) 0) ∈
              c8Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) idx
            then (1 : ℝ) else 0) +
        p8 idx *
          (if (c8Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) 7,
               c8Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) 7) ∈
              c8Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) idx
            then (1 : ℝ) else 0) := by
    intro idx
    have he := c8HitZero_iff_edges idx
    rw [ite_bool_eq_add_of_iff_or he.1 he.2 (p8 idx)]
    simp only [hmem idx 0, hmem idx 7]
  unfold cutVertexLoad
  simp_rw [hind]
  rw [Finset.sum_add_distrib, hrec 0, hrec 7]

/-- Cut-vertex saturation load formula `cutVertexLoad p9 c9HitZero = x9 0 + x9 8` for any distribution
`p9 : C9MatchingIdx → ℝ` reconstructing `x9 : Fin 9 → ℝ` on `c9Cand`. -/
theorem c9HitZero_load {V : Type*} [DecidableEq V]
    {v : Fin 9 → V} (hv : Function.Injective v)
    (p9 : C9MatchingIdx → ℝ) (x9 : Fin 9 → ℝ)
    (hrec : ∀ e : Fin 9,
      (∑ idx : C9MatchingIdx,
        p9 idx *
          (if (c9Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) e,
               c9Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) e) ∈
              c9Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) idx
            then (1 : ℝ) else 0)) = x9 e) :
    cutVertexLoad p9 c9HitZero = x9 0 + x9 8 := by
  have hs : ∀ e : Fin 9,
      c9Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) e =
        v (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e) := by
    intro e; fin_cases e <;> rfl
  have hd : ∀ e : Fin 9,
      c9Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) e =
        v (c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e) := by
    intro e; fin_cases e <;> rfl
  have hmem : ∀ (idx : C9MatchingIdx) (e : Fin 9),
      ((c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e, c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e) ∈
        c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx) ↔
        ((c9Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) e,
          c9Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) e) ∈
            c9Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) idx) := by
    intro idx e
    rw [hs e, hd e, c9Cand_map v (0 : Fin 9) 1 2 3 4 5 6 7 8 idx, mem_map_prod_of_injective hv]
  have hind : ∀ idx : C9MatchingIdx,
      (if c9HitZero idx then p9 idx else 0) =
        p9 idx *
          (if (c9Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) 0,
               c9Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) 0) ∈
              c9Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) idx
            then (1 : ℝ) else 0) +
        p9 idx *
          (if (c9Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) 8,
               c9Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) 8) ∈
              c9Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) idx
            then (1 : ℝ) else 0) := by
    intro idx
    have he := c9HitZero_iff_edges idx
    rw [ite_bool_eq_add_of_iff_or he.1 he.2 (p9 idx)]
    simp only [hmem idx 0, hmem idx 8]
  unfold cutVertexLoad
  simp_rw [hind]
  rw [Finset.sum_add_distrib, hrec 0, hrec 8]

private theorem k3CutCand_zero_mem_iff {V : Type*} {v₀ u₀ u₁ : V}
    (h0u0 : v₀ ≠ u₀) (h0u1 : v₀ ≠ u₁) (m : Fin 4) :
    v₀ ∈ matchingVertices (k3CutCand v₀ u₀ u₁ m) ↔ k3CutHitZero m = true := by
  fin_cases m <;>
    { dsimp [k3CutCand, k3CutHitZero, matchingVertices]
      simp [h0u0, h0u1] }

private theorem c8Cand_matchingVertices_mem {V : Type*}
    (v : Fin 8 → V) (idx : C8MatchingIdx) (a : V) :
    a ∈ matchingVertices (c8Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) idx) ↔
      ∃ i : Fin 8, i ∈ matchingVertices (c8Cand (0 : Fin 8) 1 2 3 4 5 6 7 idx) ∧ v i = a := by
  rw [c8Cand_map v (0 : Fin 8) 1 2 3 4 5 6 7 idx, matchingVertices_map_prod, List.mem_map]

private theorem c9Cand_matchingVertices_mem {V : Type*}
    (v : Fin 9 → V) (idx : C9MatchingIdx) (a : V) :
    a ∈ matchingVertices (c9Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) idx) ↔
      ∃ i : Fin 9, i ∈ matchingVertices (c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 idx) ∧ v i = a := by
  rw [c9Cand_map v (0 : Fin 9) 1 2 3 4 5 6 7 8 idx, matchingVertices_map_prod, List.mem_map]

private theorem fin_sum_univ_eight {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have h : (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

/-- **`G179` (Cut-Vertex Saturation on $C_8$ and $C_9$ and Unconditional Quantum Approximation on
$C_8 \cup_{v_0} K_3$, $C_8 + e$, $C_9 \cup_{v_0} K_3$, and $C_9 + e$)**:
Let `v : Fin 9 → V` (`Function.Injective v`) be 9 pairwise distinct cycle vertices and let
`u₀, u₁ ∈ V` (`u₀ ≠ u₁`, `∀ i, v i ≠ u₀`, `∀ i, v i ≠ u₁`) form a triangle `K_3(v 0, u₀, u₁)`
attached at the cut-vertex `v 0`. For any non-negative edge weights `w₈ : Fin 8 → ℝ`,
`w₉ : Fin 9 → ℝ`, `w_k3 : Fin 3 → ℝ`, any physical `n`-qubit reference density matrix `ρ_ref`
(`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch index `k₀ : K` —
**unconditionally**:
1. **Cut-vertex saturation load identities and excess bounds**:
   - `cutVertexLoad p8 c8HitZero = x8 0 + x8 7` and
     `cutVertexLoad p8 c8HitZero + cutVertexLoad p_k3 k3CutHitZero ≤ 1`,
   - `cutVertexLoad p9 c9HitZero = x9 0 + x9 8` and
     `cutVertexLoad p9 c9HitZero + cutVertexLoad p_k3 k3CutHitZero ≤ 1`,
   - `(∑ e : Fin 8, x8 e) + (∑ e : Fin 3, x_k3 e) ≤ 5` and
     `(∑ e : Fin 9, x9 e) + (∑ e : Fin 3, x_k3 e) ≤ 5`;
2. **Unconditional quantum approximation on the 10-vertex, 11-edge $C_8 \cup_{v_0} K_3$ (covering
   the 9-vertex, 9-edge `(8,1)`-Tadpole $C_8 + e$ when `w_k3 1 = w_k3 2 = 0`)**:
   `cutVertexCand cand8 cand_k3 c8HitZero k3CutHitZero` and
   `cutVertexWeights p8 p_k3 c8HitZero k3CutHitZero` (`47 × 4 = 188` matchings) form a valid
   matching-polytope decomposition achieving single-sample and Best-of-`N`
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`;
3. **Unconditional quantum approximation on the 11-vertex, 12-edge $C_9 \cup_{v_0} K_3$ (covering
   the 10-vertex, 10-edge `(9,1)`-Tadpole $C_9 + e$ when `w_k3 1 = w_k3 2 = 0`)**:
   `cutVertexCand cand9 cand_k3 c9HitZero k3CutHitZero` and
   `cutVertexWeights p9 p_k3 c9HitZero k3CutHitZero` (`76 × 4 = 304` matchings) form a valid
   matching-polytope decomposition achieving single-sample and Best-of-`N`
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem eightCycle_and_nineCycle_cutVertex_triangle_and_tadpole_quantum_approximation
    {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K]
    {v : Fin 9 → V} (hv : Function.Injective v)
    {u₀ u₁ : V} (hu0 : ∀ i : Fin 9, v i ≠ u₀) (hu1 : ∀ i : Fin 9, v i ≠ u₁) (hu01 : u₀ ≠ u₁)
    (w₈ : Fin 8 → ℝ) (hw₈ : ∀ e : Fin 8, 0 ≤ w₈ e)
    (w₉ : Fin 9 → ℝ) (hw₉ : ∀ e : Fin 9, 0 ≤ w₉ e)
    (w_k3 : Fin 3 → ℝ) (hw_k3 : ∀ e : Fin 3, 0 ≤ w_k3 e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src8 := c8Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    let dst8 := c8Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    let cand8 := c8Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    let src9 := c9Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    let dst9 := c9Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    let cand9 := c9Cand (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    let src_k3 := k3CutSrc (v 0) u₀ u₁
    let dst_k3 := k3CutDst (v 0) u₀ u₁
    let cand_k3 := k3CutCand (v 0) u₀ u₁
    let x8 : Fin 8 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src8 e) (dst8 e))
    let x9 : Fin 9 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src9 e) (dst9 e))
    let x_k3 : Fin 3 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src_k3 e) (dst_k3 e))
    let p8 := c8ScaledWeights 1 (x8 0) (x8 1) (x8 2) (x8 3) (x8 4) (x8 5) (x8 6) (x8 7)
    let p9 := c9PolytopeWeights x9
    let p_k3 := k3CutWeights (x_k3 0) (x_k3 1) (x_k3 2)
    let w_join8 : Fin 8 ⊕ Fin 3 → ℝ := Sum.elim w₈ w_k3
    let src_join8 : Fin 8 ⊕ Fin 3 → V := Sum.elim src8 src_k3
    let dst_join8 : Fin 8 ⊕ Fin 3 → V := Sum.elim dst8 dst_k3
    let cand_join8 : C8MatchingIdx × Fin 4 → List (V × V) :=
      cutVertexCand cand8 cand_k3 c8HitZero k3CutHitZero
    let p_join8 : C8MatchingIdx × Fin 4 → ℝ :=
      cutVertexWeights p8 p_k3 c8HitZero k3CutHitZero
    let j₀_join8 : C8MatchingIdx × Fin 4 :=
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))), 3)
    let w_join9 : Fin 9 ⊕ Fin 3 → ℝ := Sum.elim w₉ w_k3
    let src_join9 : Fin 9 ⊕ Fin 3 → V := Sum.elim src9 src_k3
    let dst_join9 : Fin 9 ⊕ Fin 3 → V := Sum.elim dst9 dst_k3
    let cand_join9 : C9MatchingIdx × Fin 4 → List (V × V) :=
      cutVertexCand cand9 cand_k3 c9HitZero k3CutHitZero
    let p_join9 : C9MatchingIdx × Fin 4 → ℝ :=
      cutVertexWeights p9 p_k3 c9HitZero k3CutHitZero
    let j₀_join9 : C9MatchingIdx × Fin 4 :=
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))), 3)
    let gVec := statePauliGramVec hρ
    let E_samp8 := sampleQuantumHybridEnergy w_join8 src_join8 dst_join8 cand_join8 j₀_join8 gVec
    let E_best8 := bestOfBatchQuantumEnergy w_join8 src_join8 dst_join8 cand_join8 j₀_join8 gVec k₀
    let E_samp9 := sampleQuantumHybridEnergy w_join9 src_join9 dst_join9 cand_join9 j₀_join9 gVec
    let E_best9 := bestOfBatchQuantumEnergy w_join9 src_join9 dst_join9 cand_join9 j₀_join9 gVec k₀
    (cutVertexLoad p8 c8HitZero = x8 0 + x8 7 ∧
      cutVertexLoad p8 c8HitZero + cutVertexLoad p_k3 k3CutHitZero ≤ 1 ∧
      cutVertexLoad p9 c9HitZero = x9 0 + x9 8 ∧
      cutVertexLoad p9 c9HitZero + cutVertexLoad p_k3 k3CutHitZero ≤ 1 ∧
      (∑ e : Fin 8, x8 e) + (∑ e : Fin 3, x_k3 e) ≤ 5 ∧
      (∑ e : Fin 9, x9 e) + (∑ e : Fin 3, x_k3 e) ≤ 5) ∧
    ((∀ j : C8MatchingIdx × Fin 4, IsValidMatching (cand_join8 j)) ∧
      (∀ (j : C8MatchingIdx × Fin 4) (e : Fin 8 ⊕ Fin 3), (dst_join8 e, src_join8 e) ∉ cand_join8 j) ∧
      (∀ j : C8MatchingIdx × Fin 4, 0 ≤ p_join8 j) ∧
      (∑ j : C8MatchingIdx × Fin 4, p_join8 j) = 1 ∧
      (∀ e : Fin 8 ⊕ Fin 3,
        sdpEdgeExcess (statePauliGram ρ_ref (src_join8 e) (dst_join8 e)) ≤
          ∑ j : C8MatchingIdx × Fin 4,
            p_join8 j * (if (src_join8 e, dst_join8 e) ∈ cand_join8 j then 1 else 0)) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w_join8 src_join8 dst_join8 cand_join8 j₀_join8 gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w_join8 src_join8 dst_join8 cand_join8 j₀_join8 gVec Z) = 1) ∧
      Measurable E_samp8 ∧
      Integrable E_samp8 (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_join8 src_join8 dst_join8 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp8 Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_join8 src_join8 dst_join8 * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best8 Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 8 ⊕ Fin 3, w_join8 e) ≤
          (Matrix.trace (globalGraphHamiltonian w_join8 src_join8 dst_join8 * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp8 Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 8 ⊕ Fin 3, w_join8 e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w_join8 src_join8 dst_join8 * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w_join8 src_join8 dst_join8 * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w_join8 src_join8 dst_join8 * ρ_ref)).re <
                E_compiled))) ∧
    ((∀ j : C9MatchingIdx × Fin 4, IsValidMatching (cand_join9 j)) ∧
      (∀ (j : C9MatchingIdx × Fin 4) (e : Fin 9 ⊕ Fin 3), (dst_join9 e, src_join9 e) ∉ cand_join9 j) ∧
      (∀ j : C9MatchingIdx × Fin 4, 0 ≤ p_join9 j) ∧
      (∑ j : C9MatchingIdx × Fin 4, p_join9 j) = 1 ∧
      (∀ e : Fin 9 ⊕ Fin 3,
        sdpEdgeExcess (statePauliGram ρ_ref (src_join9 e) (dst_join9 e)) ≤
          ∑ j : C9MatchingIdx × Fin 4,
            p_join9 j * (if (src_join9 e, dst_join9 e) ∈ cand_join9 j then 1 else 0)) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w_join9 src_join9 dst_join9 cand_join9 j₀_join9 gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w_join9 src_join9 dst_join9 cand_join9 j₀_join9 gVec Z) = 1) ∧
      Measurable E_samp9 ∧
      Integrable E_samp9 (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_join9 src_join9 dst_join9 * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp9 Z ∂(threeRowLaw (GramIndex V))) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w_join9 src_join9 dst_join9 * ρ_ref)).re ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ (GramIndex V)),
          E_best9 Z_batch ∂(batchThreeRowLaw K (GramIndex V))) ∧
      (((1 / 4 : ℝ) * (∑ e : Fin 9 ⊕ Fin 3, w_join9 e) ≤
          (Matrix.trace (globalGraphHamiltonian w_join9 src_join9 dst_join9 * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E_samp9 Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 9 ⊕ Fin 3, w_join9 e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w_join9 src_join9 dst_join9 * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w_join9 src_join9 dst_join9 * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w_join9 src_join9 dst_join9 * ρ_ref)).re <
                E_compiled))) := by
  intro src8 dst8 cand8 src9 dst9 cand9 src_k3 dst_k3 cand_k3 x8 x9 x_k3 p8 p9 p_k3
    w_join8 src_join8 dst_join8 cand_join8 p_join8 j₀_join8
    w_join9 src_join9 dst_join9 cand_join9 p_join9 j₀_join9
    gVec E_samp8 E_best8 E_samp9 E_best9
  have hne : ∀ a b : Fin 9, a ≠ b → v a ≠ v b := fun a b h => hv.ne h
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h03 := hne 0 3 (by decide)
  have h04 := hne 0 4 (by decide); have h05 := hne 0 5 (by decide); have h06 := hne 0 6 (by decide)
  have h07 := hne 0 7 (by decide); have h08 := hne 0 8 (by decide)
  have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide); have h14 := hne 1 4 (by decide)
  have h15 := hne 1 5 (by decide); have h16 := hne 1 6 (by decide); have h17 := hne 1 7 (by decide)
  have h18 := hne 1 8 (by decide)
  have h23 := hne 2 3 (by decide); have h24 := hne 2 4 (by decide); have h25 := hne 2 5 (by decide)
  have h26 := hne 2 6 (by decide); have h27 := hne 2 7 (by decide); have h28 := hne 2 8 (by decide)
  have h34 := hne 3 4 (by decide); have h35 := hne 3 5 (by decide); have h36 := hne 3 6 (by decide)
  have h37 := hne 3 7 (by decide); have h38 := hne 3 8 (by decide)
  have h45 := hne 4 5 (by decide); have h46 := hne 4 6 (by decide); have h47 := hne 4 7 (by decide)
  have h48 := hne 4 8 (by decide)
  have h56 := hne 5 6 (by decide); have h57 := hne 5 7 (by decide); have h58 := hne 5 8 (by decide)
  have h67 := hne 6 7 (by decide); have h68 := hne 6 8 (by decide); have h78 := hne 7 8 (by decide)
  have h0u0 := hu0 0; have h0u1 := hu1 0
  have hu00 := h0u0.symm; have hu10_v := h0u1.symm; have hu10 := hu01.symm
  -- Triangle K_3 properties
  have htri_u := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr (v 0) u₀ u₁ h0u0 hu01 h0u1).2.2.2.2.2
  have hp_k3_0 : ∀ m : Fin 4, 0 ≤ p_k3 m := by
    intro m; fin_cases m <;> dsimp [p_k3, k3CutWeights]
    · exact le_max_right _ 0
    · exact le_max_right _ 0
    · exact le_max_right _ 0
    · simp [x_k3, src_k3, dst_k3, k3CutSrc, k3CutDst]; linarith [htri_u]
  have hp_k3_sum : (∑ m : Fin 4, p_k3 m) = 1 := by
    rw [Fin.sum_univ_four]; dsimp [p_k3, k3CutWeights]; ring
  have hcov_k3 : ∀ e₂ : Fin 3,
      sdpEdgeExcess (statePauliGram ρ_ref (src_k3 e₂) (dst_k3 e₂)) ≤
        ∑ m : Fin 4, p_k3 m * (if (src_k3 e₂, dst_k3 e₂) ∈ cand_k3 m then 1 else 0) := by
    intro e₂
    fin_cases e₂ <;>
      { rw [Fin.sum_univ_four]
        dsimp [p_k3, k3CutWeights, cand_k3, k3CutCand, src_k3, dst_k3, k3CutSrc, k3CutDst, x_k3]
        simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
          and_self, and_false, false_and, if_true, if_false,
          h0u0, hu01, hu00, hu10]
        linarith }
  have hne_k3 : ∀ e₂ : Fin 3, src_k3 e₂ ≠ dst_k3 e₂ := by
    intro e₂; fin_cases e₂ <;> dsimp [src_k3, dst_k3, k3CutSrc, k3CutDst]
    · exact h0u0
    · exact hu01
    · exact h0u1
  have hvalid_k3 : ∀ m : Fin 4, IsValidMatching (cand_k3 m) := by
    intro m; fin_cases m <;>
      { dsimp [cand_k3, k3CutCand, IsValidMatching, matchingVertices]
        simp [h0u0, hu01, h0u1] }
  have horient_k3 : ∀ (m : Fin 4) (e₂ : Fin 3), (dst_k3 e₂, src_k3 e₂) ∉ cand_k3 m := by
    intro m e₂; fin_cases m <;> fin_cases e₂ <;>
      { dsimp [cand_k3, k3CutCand, src_k3, dst_k3, k3CutSrc, k3CutDst]
        simp [h0u0, hu01, h0u1, hu00, hu10_v, hu10] }
  have hload_k3 : cutVertexLoad p_k3 k3CutHitZero = x_k3 0 + x_k3 2 := by
    unfold cutVertexLoad
    rw [Fin.sum_univ_four]
    dsimp [k3CutHitZero, p_k3, k3CutWeights]
    ring
  -- 4-leaf star degree helper at v 0
  have hstar4_v0 : ∀ a b : Fin 9, a ≠ 0 → b ≠ 0 → a ≠ b →
      sdpEdgeExcess (statePauliGram ρ_ref (v 0) (v a)) +
        sdpEdgeExcess (statePauliGram ρ_ref (v 0) (v b)) +
        x_k3 0 + x_k3 2 ≤ 1 := by
    intro a b ha0 hb0 hab
    have h0a := hne 0 a ha0.symm
    have h0b := hne 0 b hb0.symm
    have hab_v := hne a b hab
    have hau0 := hu0 a; have hau1 := hu1 a
    have hbu0 := hu0 b; have hbu1 := hu1 b
    have hmem : v 0 ∉ ({v a, v b, u₀, u₁} : Finset V) := by simp [h0a, h0b, h0u0, h0u1]
    have hst := statePauliGram_degree_constraint_le_one hρ htr (v 0)
      ({v a, v b, u₀, u₁} : Finset V) hmem
    have na : v a ∉ ({v b, u₀, u₁} : Finset V) := by simp [hab_v, hau0, hau1]
    have nb : v b ∉ ({u₀, u₁} : Finset V) := by simp [hbu0, hbu1]
    rw [Finset.sum_insert na, Finset.sum_insert nb, Finset.sum_pair hu01] at hst
    simp [x_k3, src_k3, dst_k3, k3CutSrc, k3CutDst]
    linarith
  -- C_8 properties via G171
  let v8 : Fin 8 → V := ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]
  have hv8 : Function.Injective v8 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [v8] at hab <;>
      first | rfl | exact False.elim (hv.ne (by decide) hab)
  have hg171 := fibonacciPath_and_lucasEightCycle_closedForm_matching_decomposition
    h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27
    h34 h35 h36 h37 h45 h46 h47 h56 h57 h67 1
  have hx8_0 : ∀ i : Fin 8, 0 ≤ x8 i := fun _ => le_max_right _ 0
  have hdeg8 : ∀ i : Fin 8, x8 i + x8 (i + 1) ≤ 1 := by
    intro i
    have h2 : ∀ c a b : V, c ≠ a → c ≠ b → a ≠ b →
        sdpEdgeExcess (statePauliGram ρ_ref a c) + sdpEdgeExcess (statePauliGram ρ_ref c b) ≤ 1 := by
      intro c a b hca hcb hab
      have hmem : c ∉ ({a, b} : Finset V) := by simp [hca, hcb]
      have hst := statePauliGram_degree_constraint_le_one hρ htr c ({a, b} : Finset V) hmem
      rw [Finset.sum_pair hab, statePauliGram_symm ρ_ref c a] at hst
      exact hst
    fin_cases i <;> dsimp [x8, src8, dst8, c8Src, c8Dst]
    · exact h2 (v 1) (v 0) (v 2) h01.symm h12 h02
    · exact h2 (v 2) (v 1) (v 3) h12.symm h23 h13
    · exact h2 (v 3) (v 2) (v 4) h23.symm h34 h24
    · exact h2 (v 4) (v 3) (v 5) h34.symm h45 h35
    · exact h2 (v 5) (v 4) (v 6) h45.symm h56 h46
    · exact h2 (v 6) (v 5) (v 7) h56.symm h67 h57
    · exact h2 (v 7) (v 6) (v 0) h67.symm h07.symm h06.symm
    · exact h2 (v 0) (v 7) (v 1) h07 h01 h17.symm
  obtain ⟨hp8_0, hp8_sum, hp8_rec⟩ := hg171.2.2.2.2.2 x8 hx8_0 hdeg8
  have hload8 : cutVertexLoad p8 c8HitZero = x8 0 + x8 7 :=
    c8HitZero_load hv8 p8 x8 hp8_rec
  have hload_join8 : cutVertexLoad p8 c8HitZero + cutVertexLoad p_k3 k3CutHitZero ≤ 1 := by
    rw [hload8, hload_k3]
    have hst := hstar4_v0 1 7 (by decide) (by decide) (by decide)
    simp [x8, src8, dst8, c8Src, c8Dst]
    rw [statePauliGram_symm ρ_ref (v 7) (v 0)]
    linarith
  have hsum8 : (∑ e : Fin 8, x8 e) + (∑ e : Fin 3, x_k3 e) ≤ 5 := by
    have hd0 := hdeg8 0; change x8 0 + x8 1 ≤ 1 at hd0
    have hd2 := hdeg8 2; change x8 2 + x8 3 ≤ 1 at hd2
    have hd4 := hdeg8 4; change x8 4 + x8 5 ≤ 1 at hd4
    have hd6 := hdeg8 6; change x8 6 + x8 7 ≤ 1 at hd6
    rw [fin_sum_univ_eight, Fin.sum_univ_three]
    simp [x_k3, src_k3, dst_k3, k3CutSrc, k3CutDst]
    linarith [htri_u]
  have hne8 : ∀ e₁ : Fin 8, src8 e₁ ≠ dst8 e₁ := by
    intro e₁; fin_cases e₁ <;> dsimp [src8, dst8, c8Src, c8Dst] <;>
      first | exact h01 | exact h12 | exact h23 | exact h34
            | exact h45 | exact h56 | exact h67 | exact h07.symm
  have horient8_k3 : ∀ (idx : C8MatchingIdx) (e₂ : Fin 3), (dst_k3 e₂, src_k3 e₂) ∉ cand8 idx := by
    intro idx e₂ hmem
    rcases (c8Cand_matchingVertices_mem v8 idx (dst_k3 e₂)).mp
      (mem_matchingVertices_of_mem_left hmem) with ⟨i, _, hi⟩
    have hv_eq : ∃ j : Fin 9, v j = v8 i := by
      fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩;
        exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩]
    rcases hv_eq with ⟨j, hj⟩
    rw [← hj] at hi
    fin_cases e₂ <;> dsimp [dst_k3, k3CutDst] at hi
    · exact hu0 j hi
    · exact hu1 j hi
    · exact hu1 j hi
  have horient_k3_8 : ∀ (m : Fin 4) (e₁ : Fin 8), (dst8 e₁, src8 e₁) ∉ cand_k3 m := by
    intro m e₁ hmem
    have hs1 : ∃ j : Fin 9, src8 e₁ = v j := by
      fin_cases e₁ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩;
        exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩]
    have hd1 : ∃ j : Fin 9, dst8 e₁ = v j := by
      fin_cases e₁ <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩;
        exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩; exact ⟨0, rfl⟩]
    rcases hs1 with ⟨js, hjs⟩
    rcases hd1 with ⟨jd, hjd⟩
    rw [hjs, hjd] at hmem
    fin_cases m <;> dsimp [cand_k3, k3CutCand] at hmem <;>
      simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hmem
    · exact hu0 js hmem.2
    · exact hu0 jd hmem.1
    · exact hu1 js hmem.2
  have hdisj8 : ∀ (idx : C8MatchingIdx) (m : Fin 4),
      ¬(c8HitZero idx = true ∧ k3CutHitZero m = true) →
        List.Disjoint (matchingVertices (cand8 idx)) (matchingVertices (cand_k3 m)) := by
    intro idx m hnot a ha1 ha2
    rcases (c8Cand_matchingVertices_mem v8 idx a).mp ha1 with ⟨i, hi, rfl⟩
    have hv_eq : ∃ j : Fin 9, v8 i = v j ∧ (j = 0 → i = 0) := by
      fin_cases i <;>
        [exact ⟨0, rfl, fun _ => rfl⟩; exact ⟨1, rfl, by decide⟩;
         exact ⟨2, rfl, by decide⟩; exact ⟨3, rfl, by decide⟩;
         exact ⟨4, rfl, by decide⟩; exact ⟨5, rfl, by decide⟩;
         exact ⟨6, rfl, by decide⟩; exact ⟨7, rfl, by decide⟩]
    rcases hv_eq with ⟨j, hj, hj0⟩
    rcases k3CutCand_matchingVertices_cases (v 0) u₀ u₁ m ha2 with h0 | hu | hu
    · have hi0 : i = 0 := hj0 (hv (hj.symm.trans h0))
      subst hi0
      exact hnot ⟨decide_eq_true hi, (k3CutCand_zero_mem_iff h0u0 h0u1 m).mp (h0 ▸ ha2)⟩
    · exact hu0 j (hj.symm.trans hu)
    · exact hu1 j (hj.symm.trans hu)
  have hjoin8 := cutVertexJoin_matching_polytope_and_quantum_approximation
    w₈ hw₈ src8 dst8 hne8 w_k3 hw_k3 src_k3 dst_k3 hne_k3
    cand8 j₀_join8.1 hg171.1 hg171.2.1 horient8_k3
    cand_k3 3 hvalid_k3 horient_k3 horient_k3_8
    c8HitZero k3CutHitZero hdisj8
    p8 hp8_0 hp8_sum p_k3 hp_k3_0 hp_k3_sum hload_join8 hρ htr
    (fun e₁ => le_of_eq (hp8_rec e₁).symm) hcov_k3 k₀
  -- C_9 properties via G177
  have hg177 := nineCycle_unconditional_quantum_approximation_and_disjoint_union
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 w₉ hw₉ hρ htr k₀
  have hodd9 := hg177.1
  have hvalid9 := hg177.2.1
  have horient9 := hg177.2.2.1
  have hp9_0 := hg177.2.2.2.1
  have hp9_sum := hg177.2.2.2.2.1
  have hp9_rec := hg177.2.2.2.2.2.1
  have hload9 : cutVertexLoad p9 c9HitZero = x9 0 + x9 8 :=
    c9HitZero_load hv p9 x9 hp9_rec
  have hload_join9 : cutVertexLoad p9 c9HitZero + cutVertexLoad p_k3 k3CutHitZero ≤ 1 := by
    rw [hload9, hload_k3]
    have hst := hstar4_v0 1 8 (by decide) (by decide) (by decide)
    simp [x9, src9, dst9, c9Src, c9Dst]
    rw [statePauliGram_symm ρ_ref (v 8) (v 0)]
    linarith
  have hsum9 : (∑ e : Fin 9, x9 e) + (∑ e : Fin 3, x_k3 e) ≤ 5 := by
    have hcycle : (∑ e : Fin 9, x9 e) ≤ 4 := by
      simpa only [x9, src9, dst9] using hodd9
    rw [Fin.sum_univ_three]
    simp [x_k3, src_k3, dst_k3, k3CutSrc, k3CutDst]
    linarith [hcycle, htri_u]
  have hne9 : ∀ e₁ : Fin 9, src9 e₁ ≠ dst9 e₁ := by
    intro e₁; fin_cases e₁ <;> dsimp [src9, dst9, c9Src, c9Dst] <;>
      first | exact h01 | exact h12 | exact h23 | exact h34
            | exact h45 | exact h56 | exact h67 | exact h78 | exact h08.symm
  have horient9_k3 : ∀ (idx : C9MatchingIdx) (e₂ : Fin 3), (dst_k3 e₂, src_k3 e₂) ∉ cand9 idx := by
    intro idx e₂ hmem
    rcases (c9Cand_matchingVertices_mem v idx (dst_k3 e₂)).mp
      (mem_matchingVertices_of_mem_left hmem) with ⟨i, _, hi⟩
    fin_cases e₂ <;> dsimp [dst_k3, k3CutDst] at hi
    · exact hu0 i hi
    · exact hu1 i hi
    · exact hu1 i hi
  have horient_k3_9 : ∀ (m : Fin 4) (e₁ : Fin 9), (dst9 e₁, src9 e₁) ∉ cand_k3 m := by
    intro m e₁ hmem
    have hs1 : src9 e₁ = v (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e₁) := by fin_cases e₁ <;> rfl
    have hd1 : dst9 e₁ = v (c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e₁) := by fin_cases e₁ <;> rfl
    rw [hs1, hd1] at hmem
    fin_cases m <;> dsimp [cand_k3, k3CutCand] at hmem <;>
      simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hmem
    · exact hu0 (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e₁) hmem.2
    · exact hu0 (c9Dst (0 : Fin 9) 1 2 3 4 5 6 7 8 e₁) hmem.1
    · exact hu1 (c9Src (0 : Fin 9) 1 2 3 4 5 6 7 8 e₁) hmem.2
  have hdisj9 : ∀ (idx : C9MatchingIdx) (m : Fin 4),
      ¬(c9HitZero idx = true ∧ k3CutHitZero m = true) →
        List.Disjoint (matchingVertices (cand9 idx)) (matchingVertices (cand_k3 m)) := by
    intro idx m hnot a ha1 ha2
    rcases (c9Cand_matchingVertices_mem v idx a).mp ha1 with ⟨i, hi, rfl⟩
    rcases k3CutCand_matchingVertices_cases (v 0) u₀ u₁ m ha2 with h0 | hu | hu
    · have hi0 : i = 0 := hv h0
      subst hi0
      exact hnot ⟨decide_eq_true hi, (k3CutCand_zero_mem_iff h0u0 h0u1 m).mp ha2⟩
    · exact hu0 i hu
    · exact hu1 i hu
  have hjoin9 := cutVertexJoin_matching_polytope_and_quantum_approximation
    w₉ hw₉ src9 dst9 hne9 w_k3 hw_k3 src_k3 dst_k3 hne_k3
    cand9 j₀_join9.1 hvalid9 horient9 horient9_k3
    cand_k3 3 hvalid_k3 horient_k3 horient_k3_9
    c9HitZero k3CutHitZero hdisj9
    p9 hp9_0 hp9_sum p_k3 hp_k3_0 hp_k3_sum hload_join9 hρ htr
    (fun e₁ => le_of_eq (hp9_rec e₁).symm) hcov_k3 k₀
  exact ⟨⟨hload8, hload_join8, hload9, hload_join9, hsum8, hsum9⟩, hjoin8, hjoin9⟩

/-- Canonical `Fin 9` source vertex map `rnonFin9Src : Fin 9 ⊕ Unit → Fin 9` for the 10-edge
9-Vertex Roofed Nonagon / 9-Vertex House Graph (`9` rim edges of `C_9` plus roof chord `(0, 2)`). -/
def rnonFin9Src (e : Fin 9 ⊕ Unit) : Fin 9 :=
  match e with
  | Sum.inl i => c9Src 0 1 2 3 4 5 6 7 8 i
  | Sum.inr () => 0

/-- Canonical `Fin 9` destination vertex map `rnonFin9Dst : Fin 9 ⊕ Unit → Fin 9` for the 10-edge
9-Vertex Roofed Nonagon / 9-Vertex House Graph. -/
def rnonFin9Dst (e : Fin 9 ⊕ Unit) : Fin 9 :=
  match e with
  | Sum.inl i => c9Dst 0 1 2 3 4 5 6 7 8 i
  | Sum.inr () => 2

/-- Source vertex map `rnonSrc v₀ ... v₈ : Fin 9 ⊕ Unit → V` for the 10-edge Roofed Nonagon. -/
def rnonSrc {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (e : Fin 9 ⊕ Unit) : V :=
  (![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] : Fin 9 → V) (rnonFin9Src e)

/-- Destination vertex map `rnonDst v₀ ... v₈ : Fin 9 ⊕ Unit → V` for the 10-edge Roofed Nonagon. -/
def rnonDst {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (e : Fin 9 ⊕ Unit) : V :=
  (![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] : Fin 9 → V) (rnonFin9Dst e)

/-- Single pendant edge candidate matching family `pendantEdgeCand u w : Fin 2 → List (V × V)`. -/
def pendantEdgeCand {V : Type*} (u w : V) (s : Fin 2) : List (V × V) :=
  if s = 0 then [(u, w)] else []

/-- Unified matching index type `RnonMatchingIdx` for the 264 matchings (`94 + 94 + 76 = 264`)
of the 9-Vertex Roofed Nonagon / 9-Vertex House Graph. -/
abbrev RnonMatchingIdx : Type := (C8MatchingIdx × Fin 2) ⊕ (C8MatchingIdx × Fin 2) ⊕ C9MatchingIdx

instance instFintypeRnonMatchingIdx : Fintype RnonMatchingIdx := inferInstance

/-- Candidate matching family `rnonCand v₀ ... v₈ : RnonMatchingIdx → List (V × V)` on the
9-Vertex Roofed Nonagon / 9-Vertex House Graph. -/
def rnonCand {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V) (m : RnonMatchingIdx) : List (V × V) :=
  match m with
  | Sum.inl j =>
      cutVertexCand
        (c8Cand v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₀)
        (pendantEdgeCand v₁ v₂)
        c8HitZero pendantHitZero j
  | Sum.inr (Sum.inl j) =>
      cutVertexCand
        (c8Cand v₀ v₂ v₃ v₄ v₅ v₆ v₇ v₈)
        (pendantEdgeCand v₀ v₁)
        c8HitZero pendantHitZero j
  | Sum.inr (Sum.inr j9) =>
      c9Cand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ j9

/-- Closed-form probability distribution `rnonPolytopeWeights x xc1 : RnonMatchingIdx → ℝ` on the
9-Vertex Roofed Nonagon / 9-Vertex House Graph. -/
def rnonPolytopeWeights (x : Fin 9 → ℝ) (xc1 : ℝ) (m : RnonMatchingIdx) : ℝ :=
  if x 0 = 0 then
    match m with
    | Sum.inl j =>
        cutVertexWeights
          (c8ScaledWeights 1 (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) xc1)
          ![x 1, 1 - x 1]
          c8HitZero pendantHitZero j
    | _ => 0
  else if x 1 = 0 then
    match m with
    | Sum.inr (Sum.inl j) =>
        cutVertexWeights
          (c8ScaledWeights 1 xc1 (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8))
          ![x 0, 1 - x 0]
          c8HitZero pendantHitZero j
    | _ => 0
  else
    match m with
    | Sum.inr (Sum.inr j9) => c9PolytopeWeights x j9
    | _ => 0

private theorem pendantEdgeCand_map {α β : Type*} (f : α → β) (u w : α) (s : Fin 2) :
    pendantEdgeCand (f u) (f w) s = (pendantEdgeCand u w s).map (Prod.map f f) := by
  fin_cases s <;> rfl

private theorem cutVertexCand_map {α β J₁ J₂ : Type*} (f : α → β)
    (cand₁ : J₁ → List (α × α)) (cand₂ : J₂ → List (α × α))
    (hit₁ : J₁ → Bool) (hit₂ : J₂ → Bool) (j : J₁ × J₂) :
    cutVertexCand (fun j₁ => (cand₁ j₁).map (Prod.map f f))
        (fun j₂ => (cand₂ j₂).map (Prod.map f f)) hit₁ hit₂ j =
      (cutVertexCand cand₁ cand₂ hit₁ hit₂ j).map (Prod.map f f) := by
  unfold cutVertexCand
  split_ifs
  · rfl
  · rw [List.map_append]

private theorem rnonCand_map {α β : Type*} (f : α → β)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : α) (m : RnonMatchingIdx) :
    rnonCand (f v₀) (f v₁) (f v₂) (f v₃) (f v₄) (f v₅) (f v₆) (f v₇) (f v₈) m =
      (rnonCand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ m).map (Prod.map f f) := by
  rcases m with j | (j | j9)
  · dsimp [rnonCand]
    rw [← cutVertexCand_map f]
    congr 1
    · funext idx; exact c8Cand_map f v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₀ idx
    · funext s; exact pendantEdgeCand_map f v₁ v₂ s
  · dsimp [rnonCand]
    rw [← cutVertexCand_map f]
    congr 1
    · funext idx; exact c8Cand_map f v₀ v₂ v₃ v₄ v₅ v₆ v₇ v₈ idx
    · funext s; exact pendantEdgeCand_map f v₀ v₁ s
  · exact c9Cand_map f v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ j9

private theorem iff_of_decide_eq {P Q : Prop} [Decidable P] [Decidable Q]
    (h : decide P = decide Q) : P ↔ Q := by
  constructor <;> intro hp
  · exact of_decide_eq_true (h ▸ decide_eq_true hp)
  · exact of_decide_eq_true (h.symm ▸ decide_eq_true hp)

private theorem rnonBase_valid :
    ∀ m : RnonMatchingIdx, IsValidMatching (rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 m) := by
  unfold IsValidMatching
  rintro (j | (j | j9)) <;> [revert j; revert j; revert j9] <;> decide

private theorem rnonBase_orient :
    ∀ (m : RnonMatchingIdx) (e : Fin 9 ⊕ Unit),
      (rnonFin9Dst e, rnonFin9Src e) ∉ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 m := by
  rintro (j | (j | j9)) e <;> [revert j e; revert j e; revert j9 e] <;> decide

private theorem rnonBranch0_disj :
    ∀ (idx : C8MatchingIdx) (s : Fin 2),
      ¬(c8HitZero idx = true ∧ pendantHitZero s = true) →
        List.Disjoint
          (matchingVertices (c8Cand (2 : Fin 9) 3 4 5 6 7 8 0 idx))
          (matchingVertices (pendantEdgeCand (1 : Fin 9) 2 s)) := by
  intro idx s hnot a ha1 ha2; revert idx s hnot a ha1 ha2; decide

private theorem rnonBranch1_disj :
    ∀ (idx : C8MatchingIdx) (s : Fin 2),
      ¬(c8HitZero idx = true ∧ pendantHitZero s = true) →
        List.Disjoint
          (matchingVertices (c8Cand (0 : Fin 9) 2 3 4 5 6 7 8 idx))
          (matchingVertices (pendantEdgeCand (0 : Fin 9) 1 s)) := by
  intro idx s hnot a ha1 ha2; revert idx s hnot a ha1 ha2; decide

private theorem rnonBranch0_not_mem_01 (j : C8MatchingIdx × Fin 2) :
    ((0 : Fin 9), (1 : Fin 9)) ∉ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j) := by
  revert j; decide

private theorem rnonBranch0_mem_12 (j : C8MatchingIdx × Fin 2) :
    (if ((1 : Fin 9), (2 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
      then (1 : ℝ) else 0) =
    (if c8HitZero j.1 && pendantHitZero j.2 then (0 : ℝ)
      else (if ((1 : Fin 9), (2 : Fin 9)) ∈ pendantEdgeCand (1 : Fin 9) 2 j.2 then 1 else 0)) := by
  have h :
      decide (((1 : Fin 9), (2 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)) =
        (!(c8HitZero j.1 && pendantHitZero j.2) &&
          decide (((1 : Fin 9), (2 : Fin 9)) ∈ pendantEdgeCand (1 : Fin 9) 2 j.2)) := by
    revert j; decide
  by_cases hh : (c8HitZero j.1 && pendantHitZero j.2) = true
  · have hf : decide (((1 : Fin 9), (2 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)) = false := by
      rw [h, hh]; rfl
    rw [if_pos hh, if_neg (of_decide_eq_false hf)]
  · rw [if_neg hh]
    have hff : (c8HitZero j.1 && pendantHitZero j.2) = false := Bool.eq_false_iff.mpr hh
    have hd :
        decide (((1 : Fin 9), (2 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)) =
          decide (((1 : Fin 9), (2 : Fin 9)) ∈ pendantEdgeCand (1 : Fin 9) 2 j.2) := by
      rw [h, hff]; rfl
    have heq := iff_of_decide_eq hd
    simp only [heq]

private theorem rnonBranch0_mem_c8 (i : Fin 8) (j : C8MatchingIdx × Fin 2) :
    ((c8Src (2 : Fin 9) 3 4 5 6 7 8 0 i, c8Dst (2 : Fin 9) 3 4 5 6 7 8 0 i) ∈
      rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)) ↔
    ((c8Src (2 : Fin 9) 3 4 5 6 7 8 0 i, c8Dst (2 : Fin 9) 3 4 5 6 7 8 0 i) ∈
      c8Cand (2 : Fin 9) 3 4 5 6 7 8 0 j.1) := by
  have hd :
      decide ((c8Src (2 : Fin 9) 3 4 5 6 7 8 0 i, c8Dst (2 : Fin 9) 3 4 5 6 7 8 0 i) ∈
        rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)) =
      decide ((c8Src (2 : Fin 9) 3 4 5 6 7 8 0 i, c8Dst (2 : Fin 9) 3 4 5 6 7 8 0 i) ∈
        c8Cand (2 : Fin 9) 3 4 5 6 7 8 0 j.1) := by
    fin_cases i <;> { revert j; decide }
  exact iff_of_decide_eq hd

private theorem rnonBranch1_not_mem_12 (j : C8MatchingIdx × Fin 2) :
    ((1 : Fin 9), (2 : Fin 9)) ∉ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j)) := by
  revert j; decide

private theorem rnonBranch1_mem_01 (j : C8MatchingIdx × Fin 2) :
    (if ((0 : Fin 9), (1 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
      then (1 : ℝ) else 0) =
    (if c8HitZero j.1 && pendantHitZero j.2 then (0 : ℝ)
      else (if ((0 : Fin 9), (1 : Fin 9)) ∈ pendantEdgeCand (0 : Fin 9) 1 j.2 then 1 else 0)) := by
  have h :
      decide (((0 : Fin 9), (1 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))) =
        (!(c8HitZero j.1 && pendantHitZero j.2) &&
          decide (((0 : Fin 9), (1 : Fin 9)) ∈ pendantEdgeCand (0 : Fin 9) 1 j.2)) := by
    revert j; decide
  by_cases hh : (c8HitZero j.1 && pendantHitZero j.2) = true
  · have hf : decide (((0 : Fin 9), (1 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))) = false := by
      rw [h, hh]; rfl
    rw [if_pos hh, if_neg (of_decide_eq_false hf)]
  · rw [if_neg hh]
    have hff : (c8HitZero j.1 && pendantHitZero j.2) = false := Bool.eq_false_iff.mpr hh
    have hd :
        decide (((0 : Fin 9), (1 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))) =
          decide (((0 : Fin 9), (1 : Fin 9)) ∈ pendantEdgeCand (0 : Fin 9) 1 j.2) := by
      rw [h, hff]; rfl
    have heq := iff_of_decide_eq hd
    simp only [heq]

private theorem rnonBranch1_mem_c8 (i : Fin 8) (j : C8MatchingIdx × Fin 2) :
    ((c8Src (0 : Fin 9) 2 3 4 5 6 7 8 i, c8Dst (0 : Fin 9) 2 3 4 5 6 7 8 i) ∈
      rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))) ↔
    ((c8Src (0 : Fin 9) 2 3 4 5 6 7 8 i, c8Dst (0 : Fin 9) 2 3 4 5 6 7 8 i) ∈
      c8Cand (0 : Fin 9) 2 3 4 5 6 7 8 j.1) := by
  have hd :
      decide ((c8Src (0 : Fin 9) 2 3 4 5 6 7 8 i, c8Dst (0 : Fin 9) 2 3 4 5 6 7 8 i) ∈
        rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))) =
      decide ((c8Src (0 : Fin 9) 2 3 4 5 6 7 8 i, c8Dst (0 : Fin 9) 2 3 4 5 6 7 8 i) ∈
        c8Cand (0 : Fin 9) 2 3 4 5 6 7 8 j.1) := by
    fin_cases i <;> { revert j; decide }
  exact iff_of_decide_eq hd

private theorem rnonBranch2_not_mem_02 (j9 : C9MatchingIdx) :
    ((0 : Fin 9), (2 : Fin 9)) ∉ c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 j9 := by
  revert j9; decide

private theorem rnonPolytope_fin9_properties (x : Fin 9 → ℝ) (xc1 : ℝ)
    (hx : ∀ i : Fin 9, 0 ≤ x i) (hxc1 : 0 ≤ xc1)
    (hdeg : ∀ i : Fin 9, x i + x (i + 1) ≤ 1)
    (hst0 : x 8 + x 0 + xc1 ≤ 1)
    (hst2 : x 1 + x 2 + xc1 ≤ 1)
    (hodd : (∑ i : Fin 9, x i) ≤ 4)
    (htri : x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) :
    (∀ m : RnonMatchingIdx, 0 ≤ rnonPolytopeWeights x xc1 m) ∧
      (∑ m : RnonMatchingIdx, rnonPolytopeWeights x xc1 m) = 1 ∧
      (∀ e : Fin 9 ⊕ Unit,
        (∑ m : RnonMatchingIdx,
          rnonPolytopeWeights x xc1 m *
            (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 m
              then (1 : ℝ) else 0)) =
          match e with
          | Sum.inl i => x i
          | Sum.inr () => xc1) := by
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
  by_cases h0 : x 0 = 0
  · -- Branch 0: x 0 = 0
    let y8 : Fin 8 → ℝ := ![x 2, x 3, x 4, x 5, x 6, x 7, x 8, xc1]
    have hy8_0 : ∀ i : Fin 8, 0 ≤ y8 i := by
      intro i; fin_cases i <;> dsimp [y8] <;> assumption
    have hy8_deg : ∀ i : Fin 8, y8 i + y8 (i + 1) ≤ 1 := by
      intro i; fin_cases i <;> dsimp [y8] <;> linarith
    have hg171_0 := (@fibonacciPath_and_lucasEightCycle_closedForm_matching_decomposition
      (Fin 9) _ 2 3 4 5 6 7 8 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1).2.2.2.2.2 y8 hy8_0 hy8_deg
    let q₁ := c8ScaledWeights 1 (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) xc1
    let q₂ : Fin 2 → ℝ := ![x 1, 1 - x 1]
    have hq₁0 : ∀ idx : C8MatchingIdx, 0 ≤ q₁ idx := hg171_0.1
    have hq₁sum : (∑ idx : C8MatchingIdx, q₁ idx) = 1 := hg171_0.2.1
    have hq₁rec : ∀ i : Fin 8,
        (∑ idx : C8MatchingIdx,
          q₁ idx *
            (if (c8Src (2 : Fin 9) 3 4 5 6 7 8 0 i, c8Dst (2 : Fin 9) 3 4 5 6 7 8 0 i) ∈
                c8Cand (2 : Fin 9) 3 4 5 6 7 8 0 idx
              then (1 : ℝ) else 0)) = y8 i := hg171_0.2.2
    have hq₂0 : ∀ s : Fin 2, 0 ≤ q₂ s := by
      intro s; fin_cases s <;> dsimp [q₂] <;> linarith
    have hq₂sum : (∑ s : Fin 2, q₂ s) = 1 := by
      rw [Fin.sum_univ_two]; dsimp [q₂]; ring
    have hv8_0 : Function.Injective (![(2 : Fin 9), 3, 4, 5, 6, 7, 8, 0] : Fin 8 → Fin 9) := by decide
    have hload₁ : cutVertexLoad q₁ c8HitZero = x 2 + xc1 :=
      c8HitZero_load hv8_0 q₁ y8 hq₁rec
    have hload₂ : cutVertexLoad q₂ pendantHitZero = x 1 := by
      unfold cutVertexLoad; rw [Fin.sum_univ_two]; dsimp [pendantHitZero, q₂]; ring
    have hload : cutVertexLoad q₁ c8HitZero + cutVertexLoad q₂ pendantHitZero ≤ 1 := by
      rw [hload₁, hload₂]; linarith
    obtain ⟨_, hw0, _, _, hwsum, hexp₁, hexp₂⟩ :=
      cutVertexCoupling_isValidMatching_and_marginal_preservation
        (c8Cand (2 : Fin 9) 3 4 5 6 7 8 0) (pendantEdgeCand (1 : Fin 9) 2)
        c8HitZero pendantHitZero
        (by unfold IsValidMatching; intro idx; revert idx; decide)
        (by unfold IsValidMatching; intro s; revert s; decide)
        rnonBranch0_disj q₁ hq₁0 hq₁sum q₂ hq₂0 hq₂sum hload
    refine ⟨?_, ?_, ?_⟩
    · rintro (j | (j | j9)) <;> (unfold rnonPolytopeWeights; rw [if_pos h0])
      exact hw0 j
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hs1 : (∑ j : C8MatchingIdx × Fin 2, rnonPolytopeWeights x xc1 (Sum.inl j)) = 1 := by
        unfold rnonPolytopeWeights; simp_rw [if_pos h0]; exact hwsum
      have hs2 : (∑ j : C8MatchingIdx × Fin 2, rnonPolytopeWeights x xc1 (Sum.inr (Sum.inl j))) = 0 := by
        unfold rnonPolytopeWeights; simp_rw [if_pos h0]; simp
      have hs3 : (∑ j9 : C9MatchingIdx, rnonPolytopeWeights x xc1 (Sum.inr (Sum.inr j9))) = 0 := by
        unfold rnonPolytopeWeights; simp_rw [if_pos h0]; simp
      linarith
    · have hc8_edge : ∀ k : Fin 8,
          (∑ j : C8MatchingIdx × Fin 2,
            cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
              (if (c8Src (2 : Fin 9) 3 4 5 6 7 8 0 k, c8Dst (2 : Fin 9) 3 4 5 6 7 8 0 k) ∈
                  rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
                then (1 : ℝ) else 0)) = y8 k := by
        intro k
        simp_rw [rnonBranch0_mem_c8 k]
        rw [hexp₁ (fun idx =>
          if (c8Src (2 : Fin 9) 3 4 5 6 7 8 0 k, c8Dst (2 : Fin 9) 3 4 5 6 7 8 0 k) ∈
              c8Cand (2 : Fin 9) 3 4 5 6 7 8 0 idx
            then (1 : ℝ) else 0)]
        exact hq₁rec k
      intro e
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hs2 :
          (∑ j : C8MatchingIdx × Fin 2,
            rnonPolytopeWeights x xc1 (Sum.inr (Sum.inl j)) *
              (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
                then (1 : ℝ) else 0)) = 0 := by
        unfold rnonPolytopeWeights; simp_rw [if_pos h0, zero_mul, Finset.sum_const_zero]
      have hs3 :
          (∑ j9 : C9MatchingIdx,
            rnonPolytopeWeights x xc1 (Sum.inr (Sum.inr j9)) *
              (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inr j9))
                then (1 : ℝ) else 0)) = 0 := by
        unfold rnonPolytopeWeights; simp_rw [if_pos h0, zero_mul, Finset.sum_const_zero]
      rw [hs2, hs3, add_zero, add_zero]
      have hs1 :
          (∑ j : C8MatchingIdx × Fin 2,
            rnonPolytopeWeights x xc1 (Sum.inl j) *
              (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
                then (1 : ℝ) else 0)) =
          (∑ j : C8MatchingIdx × Fin 2,
            cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
              (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
                then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold rnonPolytopeWeights; rw [if_pos h0]
      rw [hs1]
      rcases e with i | ⟨⟩
      · fin_cases i
        · -- i = 0: (0, 1)
          change (∑ j : C8MatchingIdx × Fin 2,
            cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
              (if ((0 : Fin 9), (1 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
                then (1 : ℝ) else 0)) = x 0
          simp_rw [if_neg (rnonBranch0_not_mem_01 _), mul_zero, Finset.sum_const_zero]
          exact h0.symm
        · -- i = 1: (1, 2)
          change (∑ j : C8MatchingIdx × Fin 2,
            cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
              (if ((1 : Fin 9), (2 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
                then (1 : ℝ) else 0)) = x 1
          simp_rw [rnonBranch0_mem_12]
          rw [hexp₂ (fun s => if ((1 : Fin 9), (2 : Fin 9)) ∈ pendantEdgeCand (1 : Fin 9) 2 s then (1 : ℝ) else 0) (fun _ => 0)]
          rw [Fin.sum_univ_two]
          have hm0 : ((1 : Fin 9), (2 : Fin 9)) ∈ pendantEdgeCand (1 : Fin 9) 2 0 := by decide
          have hm1 : ((1 : Fin 9), (2 : Fin 9)) ∉ pendantEdgeCand (1 : Fin 9) 2 1 := by decide
          dsimp [q₂]; rw [if_pos hm0, if_neg hm1]; ring
        · exact hc8_edge 0
        · exact hc8_edge 1
        · exact hc8_edge 2
        · exact hc8_edge 3
        · exact hc8_edge 4
        · exact hc8_edge 5
        · exact hc8_edge 6
      · exact hc8_edge 7
  · by_cases h1 : x 1 = 0
    · -- Branch 1: x 0 ≠ 0, x 1 = 0
      let y8 : Fin 8 → ℝ := ![xc1, x 2, x 3, x 4, x 5, x 6, x 7, x 8]
      have hy8_0 : ∀ i : Fin 8, 0 ≤ y8 i := by
        intro i; fin_cases i <;> dsimp [y8] <;> assumption
      have hy8_deg : ∀ i : Fin 8, y8 i + y8 (i + 1) ≤ 1 := by
        intro i; fin_cases i <;> dsimp [y8] <;> linarith
      have hg171_1 := (@fibonacciPath_and_lucasEightCycle_closedForm_matching_decomposition
        (Fin 9) _ 0 2 3 4 5 6 7 8
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1).2.2.2.2.2 y8 hy8_0 hy8_deg
      let q₁ := c8ScaledWeights 1 xc1 (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
      let q₂ : Fin 2 → ℝ := ![x 0, 1 - x 0]
      have hq₁0 : ∀ idx : C8MatchingIdx, 0 ≤ q₁ idx := hg171_1.1
      have hq₁sum : (∑ idx : C8MatchingIdx, q₁ idx) = 1 := hg171_1.2.1
      have hq₁rec : ∀ i : Fin 8,
          (∑ idx : C8MatchingIdx,
            q₁ idx *
              (if (c8Src (0 : Fin 9) 2 3 4 5 6 7 8 i, c8Dst (0 : Fin 9) 2 3 4 5 6 7 8 i) ∈
                  c8Cand (0 : Fin 9) 2 3 4 5 6 7 8 idx
                then (1 : ℝ) else 0)) = y8 i := hg171_1.2.2
      have hq₂0 : ∀ s : Fin 2, 0 ≤ q₂ s := by
        intro s; fin_cases s <;> dsimp [q₂] <;> linarith
      have hq₂sum : (∑ s : Fin 2, q₂ s) = 1 := by
        rw [Fin.sum_univ_two]; dsimp [q₂]; ring
      have hv8_1 : Function.Injective (![(0 : Fin 9), 2, 3, 4, 5, 6, 7, 8] : Fin 8 → Fin 9) := by decide
      have hload₁ : cutVertexLoad q₁ c8HitZero = xc1 + x 8 :=
        c8HitZero_load hv8_1 q₁ y8 hq₁rec
      have hload₂ : cutVertexLoad q₂ pendantHitZero = x 0 := by
        unfold cutVertexLoad; rw [Fin.sum_univ_two]; dsimp [pendantHitZero, q₂]; ring
      have hload : cutVertexLoad q₁ c8HitZero + cutVertexLoad q₂ pendantHitZero ≤ 1 := by
        rw [hload₁, hload₂]; linarith
      obtain ⟨_, hw0, _, _, hwsum, hexp₁, hexp₂⟩ :=
        cutVertexCoupling_isValidMatching_and_marginal_preservation
          (c8Cand (0 : Fin 9) 2 3 4 5 6 7 8) (pendantEdgeCand (0 : Fin 9) 1)
          c8HitZero pendantHitZero
          (by unfold IsValidMatching; intro idx; revert idx; decide)
          (by unfold IsValidMatching; intro s; revert s; decide)
          rnonBranch1_disj q₁ hq₁0 hq₁sum q₂ hq₂0 hq₂sum hload
      refine ⟨?_, ?_, ?_⟩
      · rintro (j | (j | j9)) <;> (unfold rnonPolytopeWeights; rw [if_neg h0, if_pos h1])
        exact hw0 j
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hs1 : (∑ j : C8MatchingIdx × Fin 2, rnonPolytopeWeights x xc1 (Sum.inl j)) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_pos h1]; simp
        have hs2 : (∑ j : C8MatchingIdx × Fin 2, rnonPolytopeWeights x xc1 (Sum.inr (Sum.inl j))) = 1 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_pos h1]; exact hwsum
        have hs3 : (∑ j9 : C9MatchingIdx, rnonPolytopeWeights x xc1 (Sum.inr (Sum.inr j9))) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_pos h1]; simp
        linarith
      · have hc8_edge : ∀ k : Fin 8,
            (∑ j : C8MatchingIdx × Fin 2,
              cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
                (if (c8Src (0 : Fin 9) 2 3 4 5 6 7 8 k, c8Dst (0 : Fin 9) 2 3 4 5 6 7 8 k) ∈
                    rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
                  then (1 : ℝ) else 0)) = y8 k := by
          intro k
          simp_rw [rnonBranch1_mem_c8 k]
          rw [hexp₁ (fun idx =>
            if (c8Src (0 : Fin 9) 2 3 4 5 6 7 8 k, c8Dst (0 : Fin 9) 2 3 4 5 6 7 8 k) ∈
                c8Cand (0 : Fin 9) 2 3 4 5 6 7 8 idx
              then (1 : ℝ) else 0)]
          exact hq₁rec k
        intro e
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hs1 :
            (∑ j : C8MatchingIdx × Fin 2,
              rnonPolytopeWeights x xc1 (Sum.inl j) *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
                  then (1 : ℝ) else 0)) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_pos h1, zero_mul, Finset.sum_const_zero]
        have hs3 :
            (∑ j9 : C9MatchingIdx,
              rnonPolytopeWeights x xc1 (Sum.inr (Sum.inr j9)) *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inr j9))
                  then (1 : ℝ) else 0)) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_pos h1, zero_mul, Finset.sum_const_zero]
        rw [hs1, hs3, zero_add, add_zero]
        have hs2 :
            (∑ j : C8MatchingIdx × Fin 2,
              rnonPolytopeWeights x xc1 (Sum.inr (Sum.inl j)) *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
                  then (1 : ℝ) else 0)) =
            (∑ j : C8MatchingIdx × Fin 2,
              cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
                  then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold rnonPolytopeWeights; rw [if_neg h0, if_pos h1]
        rw [hs2]
        rcases e with i | ⟨⟩
        · fin_cases i
          · -- i = 0: (0, 1)
            change (∑ j : C8MatchingIdx × Fin 2,
              cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
                (if ((0 : Fin 9), (1 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
                  then (1 : ℝ) else 0)) = x 0
            simp_rw [rnonBranch1_mem_01]
            rw [hexp₂ (fun s => if ((0 : Fin 9), (1 : Fin 9)) ∈ pendantEdgeCand (0 : Fin 9) 1 s then (1 : ℝ) else 0) (fun _ => 0)]
            rw [Fin.sum_univ_two]
            have hm0 : ((0 : Fin 9), (1 : Fin 9)) ∈ pendantEdgeCand (0 : Fin 9) 1 0 := by decide
            have hm1 : ((0 : Fin 9), (1 : Fin 9)) ∉ pendantEdgeCand (0 : Fin 9) 1 1 := by decide
            dsimp [q₂]; rw [if_pos hm0, if_neg hm1]; ring
          · -- i = 1: (1, 2)
            change (∑ j : C8MatchingIdx × Fin 2,
              cutVertexWeights q₁ q₂ c8HitZero pendantHitZero j *
                (if ((1 : Fin 9), (2 : Fin 9)) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
                  then (1 : ℝ) else 0)) = x 1
            simp_rw [if_neg (rnonBranch1_not_mem_12 _), mul_zero, Finset.sum_const_zero]
            exact h1.symm
          · exact hc8_edge 1
          · exact hc8_edge 2
          · exact hc8_edge 3
          · exact hc8_edge 4
          · exact hc8_edge 5
          · exact hc8_edge 6
          · exact hc8_edge 7
        · exact hc8_edge 0
    · -- Branch 2: x 0 ≠ 0, x 1 ≠ 0, so xc1 = 0
      have hxc1_0 : xc1 = 0 := by rcases htri with h | h | h <;> [contradiction; contradiction; exact h]
      obtain ⟨hp9_0, hp9_sum, hp9_rec⟩ :=
        blockGraph_sevenVertex_and_nineCycle_master_summary.{0}.2.1 x hx hdeg hodd
      refine ⟨?_, ?_, ?_⟩
      · rintro (j | (j | j9)) <;> (unfold rnonPolytopeWeights; rw [if_neg h0, if_neg h1])
        exact hp9_0 j9
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hs1 : (∑ j : C8MatchingIdx × Fin 2, rnonPolytopeWeights x xc1 (Sum.inl j)) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_neg h1]; simp
        have hs2 : (∑ j : C8MatchingIdx × Fin 2, rnonPolytopeWeights x xc1 (Sum.inr (Sum.inl j))) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_neg h1]; simp
        have hs3 : (∑ j9 : C9MatchingIdx, rnonPolytopeWeights x xc1 (Sum.inr (Sum.inr j9))) = 1 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_neg h1]; exact hp9_sum
        linarith
      · intro e
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hs1 :
            (∑ j : C8MatchingIdx × Fin 2,
              rnonPolytopeWeights x xc1 (Sum.inl j) *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inl j)
                  then (1 : ℝ) else 0)) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_neg h1, zero_mul, Finset.sum_const_zero]
        have hs2 :
            (∑ j : C8MatchingIdx × Fin 2,
              rnonPolytopeWeights x xc1 (Sum.inr (Sum.inl j)) *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inl j))
                  then (1 : ℝ) else 0)) = 0 := by
          unfold rnonPolytopeWeights; simp_rw [if_neg h0, if_neg h1, zero_mul, Finset.sum_const_zero]
        rw [hs1, hs2, zero_add, zero_add]
        have hs3 :
            (∑ j9 : C9MatchingIdx,
              rnonPolytopeWeights x xc1 (Sum.inr (Sum.inr j9)) *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 (Sum.inr (Sum.inr j9))
                  then (1 : ℝ) else 0)) =
            (∑ j9 : C9MatchingIdx,
              c9PolytopeWeights x j9 *
                (if (rnonFin9Src e, rnonFin9Dst e) ∈ c9Cand (0 : Fin 9) 1 2 3 4 5 6 7 8 j9
                  then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun j9 _ => ?_
          unfold rnonPolytopeWeights rnonCand; rw [if_neg h0, if_neg h1]
        rw [hs3]
        rcases e with i | ⟨⟩
        · exact hp9_rec i
        · dsimp [rnonFin9Src, rnonFin9Dst]
          simp_rw [if_neg (rnonBranch2_not_mem_02 _), mul_zero, Finset.sum_const_zero]
          exact hxc1_0.symm

/-- **`G180` (Closed-Form 264-Matching Polytope Decomposition and Unconditional Quantum Approximation
on the 9-Vertex, 10-Edge Roofed Nonagon / 9-Vertex House Graph $C_9 + c_1$)**:
For any 9 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈ ∈ V`, any non-negative
10-edge weights `w : Fin 9 ⊕ Unit → ℝ` (`0 ≤ w e`) on the Roofed Nonagon / 9-Vertex House Graph
(`9` cycle edges of `C_9` plus roof chord `c₁ = (v₀, v₂)`), any physical `n`-qubit reference
density matrix `ρ_ref` (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`), and any multi-sample batch
index `k₀ : K` — **unconditionally**:
1. The roof-triangle zero-excess disjunction `x_ρ 0 = 0 ∨ x_ρ 1 = 0 ∨ xc1_ρ = 0` holds and the
   total 10-edge SDP excess sum satisfies `(∑ e : Fin 9 ⊕ Unit, x_rnon e) ≤ 4`;
2. Every `rnonCand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ m` (`m : RnonMatchingIdx`, 264 matchings) is a valid
   matching with no reversed edges;
3. The closed-form distribution `p_ρ = rnonPolytopeWeights x_ρ xc1_ρ` is non-negative
   (`∀ m, 0 ≤ p_ρ m`), sums to `1` (`(∑ m, p_ρ m) = 1`), and reconstructs every edge excess
   `x_rnon e` (`e : Fin 9 ⊕ Unit`) **with exact equality**;
4. Both single-sample (`threeRowLaw`) and multi-sample Best-of-`N` (`batchThreeRowLaw K`) achieve
   `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`. -/
theorem roofedNonagon_nineVertexHouse_unconditional_quantum_approximation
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
    (w : Fin 9 ⊕ Unit → ℝ) (hw : ∀ e : Fin 9 ⊕ Unit, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (k₀ : K) :
    let src := rnonSrc v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
    let dst := rnonDst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
    let cand := rnonCand v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
    let x_ρ : Fin 9 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ_ref
        (c9Src v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i) (c9Dst v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ i))
    let xc1_ρ := sdpEdgeExcess (statePauliGram ρ_ref v₀ v₂)
    let x_rnon : Fin 9 ⊕ Unit → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let p_ρ := rnonPolytopeWeights x_ρ xc1_ρ
    let j₀ : RnonMatchingIdx :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))
    let gVec := statePauliGramVec hρ
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    (x_ρ 0 = 0 ∨ x_ρ 1 = 0 ∨ xc1_ρ = 0) ∧
      (∑ e : Fin 9 ⊕ Unit, x_rnon e) ≤ 4 ∧
      (∀ m : RnonMatchingIdx, IsValidMatching (cand m)) ∧
      (∀ (m : RnonMatchingIdx) (e : Fin 9 ⊕ Unit), (dst e, src e) ∉ cand m) ∧
      (∀ m : RnonMatchingIdx, 0 ≤ p_ρ m) ∧
      (∑ m : RnonMatchingIdx, p_ρ m) = 1 ∧
      (∀ e : Fin 9 ⊕ Unit,
        (∑ m : RnonMatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
          x_rnon e) ∧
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
      (((1 / 4 : ℝ) * (∑ e : Fin 9 ⊕ Unit, w e) ≤
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
        ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
          0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
          ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V), E Z ∂(threeRowLaw (GramIndex V))) -
            (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) *
              (∑ e : Fin 9 ⊕ Unit, w e) ≤ E_compiled →
          finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
            (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
              targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                E_compiled)) := by
  intro src dst cand x_ρ xc1_ρ x_rnon p_ρ j₀ gVec E E_best
  let v : Fin 9 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  have hv : Function.Injective v :=
    fin9Vec_injective h01 h02 h03 h04 h05 h06 h07 h08
      h12 h13 h14 h15 h16 h17 h18 h23 h24 h25 h26 h27 h28
      h34 h35 h36 h37 h38 h45 h46 h47 h48 h56 h57 h58 h67 h68 h78
  have hmap : ∀ m : RnonMatchingIdx,
      cand m = (rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 m).map (Prod.map v v) :=
    fun m => rnonCand_map v (0 : Fin 9) 1 2 3 4 5 6 7 8 m
  have hs : ∀ e : Fin 9 ⊕ Unit, src e = v (rnonFin9Src e) := fun _ => rfl
  have hd : ∀ e : Fin 9 ⊕ Unit, dst e = v (rnonFin9Dst e) := fun _ => rfl
  have hvalid : ∀ m : RnonMatchingIdx, IsValidMatching (cand m) := by
    intro m; rw [hmap m]; exact isValidMatching_map_of_injective hv (rnonBase_valid m)
  have horient : ∀ (m : RnonMatchingIdx) (e : Fin 9 ⊕ Unit), (dst e, src e) ∉ cand m := by
    intro m e
    rw [hs e, hd e, hmap m, mem_map_prod_of_injective hv]
    exact rnonBase_orient m e
  have hg176 := nineCycle_unconditional_spectral_le_113241_div_17438_and_oddSet_le_four
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 hρ htr
  have hg178 := nineCycle_fourRoofChords_unconditional_oddSet_bound
    h01 h02 h03 h04 h05 h06 h07 h08 h12 h13 h14 h15 h16 h17 h18
    h23 h24 h25 h26 h27 h28 h34 h35 h36 h37 h38 h45 h46 h47 h48
    h56 h57 h58 h67 h68 h78 hρ htr
  have htri1 : x_ρ 0 = 0 ∨ x_ρ 1 = 0 ∨ xc1_ρ = 0 := hg178.1.1
  have hst0 : x_ρ 8 + x_ρ 0 + xc1_ρ ≤ 1 := hg178.2.1.1
  have hst2 : x_ρ 1 + x_ρ 2 + xc1_ρ ≤ 1 := by
    have h4 := hg178.2.1.2.1
    have hxc2_0 : 0 ≤ sdpEdgeExcess (statePauliGram ρ_ref v₂ v₄) := le_max_right _ 0
    linarith
  have hsum4 : (∑ e : Fin 9 ⊕ Unit, x_rnon e) ≤ 4 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have hx_eq : ∀ i : Fin 9, x_rnon (Sum.inl i) = x_ρ i := by
      intro i; fin_cases i <;> rfl
    simp_rw [hx_eq]
    have hxc1_eq : x_rnon (Sum.inr ()) = xc1_ρ := rfl
    rw [hxc1_eq]
    have hxc2_0 : 0 ≤ sdpEdgeExcess (statePauliGram ρ_ref v₂ v₄) := le_max_right _ 0
    have hxc3_0 : 0 ≤ sdpEdgeExcess (statePauliGram ρ_ref v₄ v₆) := le_max_right _ 0
    have hxc4_0 : 0 ≤ sdpEdgeExcess (statePauliGram ρ_ref v₆ v₈) := le_max_right _ 0
    linarith [hg178.2.2]
  obtain ⟨hp0, hpsum, hrec_fin9⟩ := rnonPolytope_fin9_properties x_ρ xc1_ρ
    (fun _ => le_max_right _ 0) (le_max_right _ 0)
    hg176.2.2.2.1 hst0 hst2 hg176.2.2.2.2 htri1
  have hrec_exact : ∀ e : Fin 9 ⊕ Unit,
      (∑ m : RnonMatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
        x_rnon e := by
    intro e
    have hmem : ∀ m : RnonMatchingIdx,
        ((src e, dst e) ∈ cand m) ↔
          ((rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 m) := by
      intro m
      rw [hs e, hd e, hmap m, mem_map_prod_of_injective hv]
    have hsum_eq :
        (∑ m : RnonMatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0)) =
        (∑ m : RnonMatchingIdx,
          p_ρ m *
            (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 m
              then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hmem m]
    rw [hsum_eq, hrec_fin9 e]
    rcases e with i | ⟨⟩
    · fin_cases i <;> rfl
    · rfl
  have hcov_le : ∀ e : Fin 9 ⊕ Unit,
      x_rnon e ≤ ∑ m : RnonMatchingIdx, p_ρ m * (if (src e, dst e) ∈ cand m then (1 : ℝ) else 0) :=
    fun e => le_of_eq (hrec_exact e).symm
  have hne : ∀ e : Fin 9 ⊕ Unit, src e ≠ dst e := by
    intro e
    have hne9 : rnonFin9Src e ≠ rnonFin9Dst e := by revert e; decide
    exact hv.ne hne9
  obtain ⟨hpsd_tr, hmeas, hint, hexp, hfin⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hpsum hcov_le
  obtain ⟨_, _, _, hexp_best, _⟩ :=
    batchThreeRowLaw_bestOfBatch_quantum_approximation_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p_ρ hp0 hpsum hcov_le k₀
  exact ⟨htri1, hsum4, hvalid, horient, hp0, hpsum, hrec_exact,
    hpsd_tr, hmeas, hint, hexp, hexp_best, hfin⟩

/-! ## Part III: Unconditional 13-Cycle Spectral & Chord-Step Scaling Bounds and Master Round 18 Summary (`G181`–`G182`) -/

/-- Step-`s` 13-cycle Hamiltonian `thirteenStepHamiltonian v s` on 13 vertices `v : Fin 13 → V`
for any step size `s : Fin 13`:
- `s = 1`: standard 13-cycle `C_{13}`;
- `s = 2`: step-2 tridecagram `{13/2}`;
- `s = 3`: step-3 tridecagram `{13/3}`;
- `s = 4`: step-4 tridecagram `{13/4}`;
- `s = 5`: step-5 tridecagram `{13/5}`;
- `s = 6`: step-6 tridecagram `{13/6}`. -/
def thirteenStepHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin 13 → V) (s : Fin 13) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 13, embedTwoQubit (v i) (v (i + s)) qmcEdgeTerm

private theorem sum_fin13_shift {α : Type*} [AddCommMonoid α] (f : Fin 13 → α) (a : Fin 13) :
    (∑ i : Fin 13, f (i + a)) = ∑ i : Fin 13, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

private theorem thirteenStep_energy_eq_sum {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin 13 → V) (s : Fin 13) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (Matrix.trace (thirteenStepHamiltonian v s * ρ)).re =
      ∑ i : Fin 13, (Matrix.trace (embedTwoQubit (v i) (v (i + s)) qmcEdgeTerm * ρ)).re := by
  unfold thirteenStepHamiltonian
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem fin13_add_ne_left (i s : Fin 13) (hs : s ≠ 0) : i + s ≠ i := by
  revert i s hs; decide

private theorem fin13_ne_add_right (i s : Fin 13) (hs : s ≠ 0) : i ≠ i + s := by
  revert i s hs; decide

private theorem fin13_add_ne_add (i a b : Fin 13) (hb : b ≠ 0) : i + a ≠ i + (a + b) := by
  revert i a b hb; decide

private theorem fin13_ne_add_one_add_one (i : Fin 13) : i ≠ i + 1 + 1 := by
  revert i; decide

private theorem thirteenStep_energy_neg {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 13 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (htr : Matrix.trace ρ = 1)
    (s : Fin 13) (hs : s ≠ 0) :
    (Matrix.trace (thirteenStepHamiltonian v (-s) * ρ)).re =
      (Matrix.trace (thirteenStepHamiltonian v s * ρ)).re := by
  rw [thirteenStep_energy_eq_sum, thirteenStep_energy_eq_sum]
  rw [← sum_fin13_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + -s)) qmcEdgeTerm * ρ)).re) s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : i + s + -s = i := by abel
  rw [h1]
  have hne : v (i + s) ≠ v i := hv.ne (fin13_add_ne_left i s hs)
  rw [← statePauliGram_edge_energy htr (v (i + s)) (v i) hne,
    ← statePauliGram_edge_energy htr (v i) (v (i + s)) hne.symm,
    statePauliGram_symm ρ (v (i + s)) (v i)]

private theorem thirteenStep_triangle_sum_le {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 13 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (a b : Fin 13) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    (Matrix.trace (thirteenStepHamiltonian v a * ρ)).re +
      (Matrix.trace (thirteenStepHamiltonian v b * ρ)).re +
      (Matrix.trace (thirteenStepHamiltonian v (a + b) * ρ)).re ≤ 39 / 2 := by
  rw [thirteenStep_energy_eq_sum, thirteenStep_energy_eq_sum, thirteenStep_energy_eq_sum]
  rw [← sum_fin13_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + b)) qmcEdgeTerm * ρ)).re) a]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hle : ∀ i : Fin 13,
      (Matrix.trace (embedTwoQubit (v i) (v (i + a)) qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit (v (i + a)) (v (i + a + b)) qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit (v i) (v (i + (a + b))) qmcEdgeTerm * ρ)).re ≤ 3 / 2 := by
    intro i
    have h_assoc : i + a + b = i + (a + b) := add_assoc i a b
    rw [h_assoc]
    have h1 : v i ≠ v (i + a) := hv.ne (fin13_ne_add_right i a ha)
    have h2 : v (i + a) ≠ v (i + (a + b)) := hv.ne (fin13_add_ne_add i a b hb)
    have h3 : v i ≠ v (i + (a + b)) := hv.ne (fin13_ne_add_right i (a + b) hab)
    have ht := (embeddedTriangle_statePauliGram_sdp_feasible hρ htr (v i) (v (i + a)) (v (i + (a + b))) h1 h2 h3).1.2
    unfold embeddedTriangleHamiltonian at ht
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re] at ht
    exact ht
  refine le_trans (Finset.sum_le_sum fun i _ => hle i) ?_
  norm_num

private theorem thirteenStep_jordan_recurrence {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 13 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (a b : Fin 13) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (k : ℝ) :
    k * (Matrix.trace (thirteenStepHamiltonian v (a + b) * ρ)).re ≤
      k * (k + 1) * (Matrix.trace (thirteenStepHamiltonian v a * ρ)).re +
        (k + 1) * (Matrix.trace (thirteenStepHamiltonian v b * ρ)).re := by
  rw [thirteenStep_energy_eq_sum, thirteenStep_energy_eq_sum, thirteenStep_energy_eq_sum]
  rw [← sum_fin13_shift (fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + b)) qmcEdgeTerm * ρ)).re) a]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h_assoc : i + a + b = i + (a + b) := add_assoc i a b
  rw [h_assoc]
  have h1 : v i ≠ v (i + a) := hv.ne (fin13_ne_add_right i a ha)
  have h2 : v (i + a) ≠ v (i + (a + b)) := hv.ne (fin13_add_ne_add i a b hb)
  have h3 : v i ≠ v (i + (a + b)) := hv.ne (fin13_ne_add_right i (a + b) hab)
  exact (parametricTriangleJordan_sq_and_metric_bounds h1 h2 h3 hρ htr).2.2.2 k

private theorem fin_sum_univ_thirteen {α : Type*} [AddCommMonoid α] (f : Fin 13 → α) :
    (∑ i : Fin 13, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have h : (Finset.univ : Finset (Fin 13)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private theorem thirteenCycle_real_oddSet_of_adj_and_sum
    (e x : Fin 13 → ℝ)
    (hx_def : ∀ i : Fin 13, x i = max (2 * e i - 1) 0)
    (hdeg : ∀ i : Fin 13, x i + x (i + 1) ≤ 1) :
    (∀ k : Fin 13, (∑ i : Fin 13, x i) ≤ 6 + x k) ∧
      (∑ i : Fin 13, x i) ≤ 13 / 2 ∧
      (((∃ k : Fin 13, x k = 0) ∨ (∑ i : Fin 13, e i) ≤ 19 / 2) →
        (∑ i : Fin 13, x i) ≤ 6) := by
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
  have hd10 := hdeg 10; change x 10 + x 11 ≤ 1 at hd10
  have hd11 := hdeg 11; change x 11 + x 12 ≤ 1 at hd11
  have hd12 := hdeg 12; change x 12 + x 0 ≤ 1 at hd12
  have hsub : ∀ k : Fin 13, (∑ i : Fin 13, x i) ≤ 6 + x k := by
    intro k
    rw [fin_sum_univ_thirteen]
    fin_cases k <;> dsimp <;> linarith
  have hle_two : ∀ i : Fin 13, x i ≤ 2 * e i - 1 ∨ x i = 0 := by
    intro i
    rw [hx_def i]
    rcases max_cases (2 * e i - 1) 0 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (le_of_eq h)
    · exact Or.inr h
  have h13_2 : (∑ i : Fin 13, x i) ≤ 13 / 2 := by
    rw [fin_sum_univ_thirteen]
    linarith
  refine ⟨hsub, h13_2, fun hcond => ?_⟩
  rcases hcond with ⟨k, hk⟩ | h19
  · have hsk := hsub k
    linarith
  · by_cases hex0 : ∃ k : Fin 13, x k = 0
    · rcases hex0 with ⟨k, hk⟩
      have hsk := hsub k
      linarith
    · simp only [not_exists] at hex0
      have hle_all : ∀ i : Fin 13, x i ≤ 2 * e i - 1 := by
        intro i
        rcases hle_two i with h | h0
        · exact h
        · exfalso; exact hex0 i h0
      have hsum_le : (∑ i : Fin 13, x i) ≤ ∑ i : Fin 13, (2 * e i - 1) :=
        Finset.sum_le_sum fun i _ => hle_all i
      rw [fin_sum_univ_thirteen] at h19 ⊢
      rw [fin_sum_univ_thirteen, fin_sum_univ_thirteen] at hsum_le
      linarith

/-- **`G181` (Unconditional 13-Cycle and Tridecagram Chord-Step Scaling Laws and Spectral Bounds)**:
For any 13 pairwise distinct vertices `v : Fin 13 → V` (`Function.Injective v`) and any physical
`n`-qubit density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`E_cycle := (Matrix.trace (thirteenStepHamiltonian v 1 * ρ)).re`,
`E_chord2 := (Matrix.trace (thirteenStepHamiltonian v 2 * ρ)).re`,
`E_chord3 := (Matrix.trace (thirteenStepHamiltonian v 3 * ρ)).re`,
`E_chord4 := (Matrix.trace (thirteenStepHamiltonian v 4 * ρ)).re`,
`E_chord5 := (Matrix.trace (thirteenStepHamiltonian v 5 * ρ)).re`,
`E_chord6 := (Matrix.trace (thirteenStepHamiltonian v 6 * ρ)).re`, and
`x : Fin 13 → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ (v i) (v (i + 1)))`.
Then:
1. **Coupled triangle & 5-step quadratic chord scaling chain**:
   - `2 * E_cycle + E_chord2 ≤ 39 / 2`,
   - `E_chord4 ≤ 4 * E_chord2`,
   - `E_chord6 ≤ 9 * E_chord2`,
   - `E_chord5 ≤ 16 * E_chord2`,
   - `E_chord3 ≤ 25 * E_chord2`,
   - `E_cycle ≤ 36 * E_chord2`;
2. **Unconditional 13-cycle spectral cap**:
   `0 ≤ E_cycle ∧ E_cycle ≤ 702 / 73 ∧ E_cycle < 39 / 4`;
3. **Adjacent degree, 12-edge subpath, and odd-set bounds on $C_{13}$**:
   - `∀ i : Fin 13, x i + x (i + 1) ≤ 1`,
   - `∀ k : Fin 13, (∑ i : Fin 13, x i) ≤ 6 + x k`,
   - `(∑ i : Fin 13, x i) ≤ 13 / 2`,
   - `(((∃ k : Fin 13, x k = 0) ∨ E_cycle ≤ 19 / 2) → (∑ i : Fin 13, x i) ≤ 6)`. -/
theorem thirteenCycle_unconditional_spectral_and_chord_scaling_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {v : Fin 13 → V} (hv : Function.Injective v)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let E_cycle := (Matrix.trace (thirteenStepHamiltonian v 1 * ρ)).re
    let E_chord2 := (Matrix.trace (thirteenStepHamiltonian v 2 * ρ)).re
    let E_chord3 := (Matrix.trace (thirteenStepHamiltonian v 3 * ρ)).re
    let E_chord4 := (Matrix.trace (thirteenStepHamiltonian v 4 * ρ)).re
    let E_chord5 := (Matrix.trace (thirteenStepHamiltonian v 5 * ρ)).re
    let E_chord6 := (Matrix.trace (thirteenStepHamiltonian v 6 * ρ)).re
    let x : Fin 13 → ℝ := fun i => sdpEdgeExcess (statePauliGram ρ (v i) (v (i + 1)))
    (2 * E_cycle + E_chord2 ≤ 39 / 2 ∧
      E_chord4 ≤ 4 * E_chord2 ∧
      E_chord6 ≤ 9 * E_chord2 ∧
      E_chord5 ≤ 16 * E_chord2 ∧
      E_chord3 ≤ 25 * E_chord2 ∧
      E_cycle ≤ 36 * E_chord2) ∧
    (0 ≤ E_cycle ∧ E_cycle ≤ 702 / 73 ∧ E_cycle < 39 / 4) ∧
    ((∀ i : Fin 13, x i + x (i + 1) ≤ 1) ∧
      (∀ k : Fin 13, (∑ i : Fin 13, x i) ≤ 6 + x k) ∧
      (∑ i : Fin 13, x i) ≤ 13 / 2 ∧
      (((∃ k : Fin 13, x k = 0) ∨ E_cycle ≤ 19 / 2) → (∑ i : Fin 13, x i) ≤ 6)) := by
  intro E_cycle E_chord2 E_chord3 E_chord4 E_chord5 E_chord6 x
  have htri : 2 * E_cycle + E_chord2 ≤ 39 / 2 := by
    have h := thirteenStep_triangle_sum_le hv hρ htr 1 1 (by decide) (by decide) (by decide)
    change E_cycle + E_cycle + E_chord2 ≤ 39 / 2 at h
    linarith
  have hj1 := thirteenStep_jordan_recurrence hv hρ htr 2 2 (by decide) (by decide) (by decide) 1
  change 1 * E_chord4 ≤ 1 * (1 + 1) * E_chord2 + (1 + 1) * E_chord2 at hj1
  have hE4 : E_chord4 ≤ 4 * E_chord2 := by linarith
  have hj2 := thirteenStep_jordan_recurrence hv hρ htr 2 4 (by decide) (by decide) (by decide) 2
  rw [show (2 : Fin 13) + 4 = 6 by decide] at hj2
  change 2 * E_chord6 ≤ 2 * (2 + 1) * E_chord2 + (2 + 1) * E_chord4 at hj2
  have hE6 : E_chord6 ≤ 9 * E_chord2 := by linarith
  have hj3 := thirteenStep_jordan_recurrence hv hρ htr 2 6 (by decide) (by decide) (by decide) 3
  have hneg5 : (Matrix.trace (thirteenStepHamiltonian v 8 * ρ)).re = E_chord5 :=
    thirteenStep_energy_neg hv htr 5 (by decide)
  rw [show (2 : Fin 13) + 6 = 8 by decide, hneg5] at hj3
  change 3 * E_chord5 ≤ 3 * (3 + 1) * E_chord2 + (3 + 1) * E_chord6 at hj3
  have hE5 : E_chord5 ≤ 16 * E_chord2 := by linarith
  have hj4 := thirteenStep_jordan_recurrence hv hρ htr 2 8 (by decide) (by decide) (by decide) 4
  have hneg3 : (Matrix.trace (thirteenStepHamiltonian v 10 * ρ)).re = E_chord3 :=
    thirteenStep_energy_neg hv htr 3 (by decide)
  rw [show (2 : Fin 13) + 8 = 10 by decide, hneg3, hneg5] at hj4
  change 4 * E_chord3 ≤ 4 * (4 + 1) * E_chord2 + (4 + 1) * E_chord5 at hj4
  have hE3 : E_chord3 ≤ 25 * E_chord2 := by linarith
  have hj5 := thirteenStep_jordan_recurrence hv hρ htr 2 10 (by decide) (by decide) (by decide) 5
  have hneg1 : (Matrix.trace (thirteenStepHamiltonian v 12 * ρ)).re = E_cycle :=
    thirteenStep_energy_neg hv htr 1 (by decide)
  rw [show (2 : Fin 13) + 10 = 12 by decide, hneg1, hneg3] at hj5
  change 5 * E_cycle ≤ 5 * (5 + 1) * E_chord2 + (5 + 1) * E_chord3 at hj5
  have hE1 : E_cycle ≤ 36 * E_chord2 := by linarith
  have hE1_cap : E_cycle ≤ 702 / 73 := by linarith
  have hE1_0 : 0 ≤ E_cycle := by
    dsimp [E_cycle]
    rw [thirteenStep_energy_eq_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hne : v i ≠ v (i + 1) := hv.ne (fin13_ne_add_right i 1 (by decide))
    exact (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr (v i) (v (i + 1)) hne).1
  have hdeg : ∀ i : Fin 13, x i + x (i + 1) ≤ 1 := by
    intro i
    have h1 : v (i + 1) ≠ v i := hv.ne (fin13_add_ne_left i 1 (by decide))
    have h2 : v (i + 1) ≠ v (i + 1 + 1) := hv.ne (fin13_ne_add_right (i + 1) 1 (by decide))
    have h3 : v i ≠ v (i + 1 + 1) := hv.ne (fin13_ne_add_one_add_one i)
    have hmem : v (i + 1) ∉ ({v i, v (i + 1 + 1)} : Finset V) := by simp [h1, h2]
    have hst := statePauliGram_degree_constraint_le_one hρ htr (v (i + 1))
      ({v i, v (i + 1 + 1)} : Finset V) hmem
    rw [Finset.sum_pair h3, statePauliGram_symm ρ (v (i + 1)) (v i)] at hst
    exact hst
  let e : Fin 13 → ℝ := fun i => (Matrix.trace (embedTwoQubit (v i) (v (i + 1)) qmcEdgeTerm * ρ)).re
  have hx_def : ∀ i : Fin 13, x i = max (2 * e i - 1) 0 := by
    intro i
    have hne : v i ≠ v (i + 1) := hv.ne (fin13_ne_add_right i 1 (by decide))
    dsimp [x, e]
    unfold sdpEdgeExcess
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, statePauliGram_edge_energy htr (v i) (v (i + 1)) hne]
  have hE_eq : E_cycle = ∑ i : Fin 13, e i := thirteenStep_energy_eq_sum v 1 ρ
  have hreal := thirteenCycle_real_oddSet_of_adj_and_sum e x hx_def hdeg
  rw [← hE_eq] at hreal
  exact ⟨⟨htri, hE4, hE6, hE5, hE3, hE1⟩,
    ⟨hE1_0, hE1_cap, by linarith⟩,
    ⟨hdeg, hreal.1, hreal.2.1, hreal.2.2⟩⟩

/-- **`G182` (Master Round 18 Unconditional 9-Cycle, Cut-Vertex `C_8`/`C_9`, Roofed Nonagon, and
13-Cycle Constructive Approximation Summary)**:
Unites the Round 18 breakthroughs into a master verification bundle:
1. 5-vertex paired 2-leaf star operator identity, quadratic energy bound, and linearized tangent
   envelope (`G175`);
2. Unconditional 9-cycle $C_9$ spectral cap `E_cycle ≤ 113241 / 17438 < 13 / 2` and unconditional
   odd-set bound `(∑ i : Fin 9, x_i) ≤ 4` (`G176`);
3. Unconditional `idealRatio = 7679 / 12500` and `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000`
   quantum approximation on weighted 9-cycles $C_9$ (`G177`);
4. Unconditional 13-edge odd-set bound `≤ 4` on the 9-vertex Quadruple-Roofed Nonagon (`G178`);
5. Cut-vertex saturation identities `cutVertexLoad p8 c8HitZero = x8 0 + x8 7` and
   `cutVertexLoad p9 c9HitZero = x9 0 + x9 8` and unconditional quantum approximation on
   $C_8 \cup_{v_0} K_3$, $C_8 + e$, $C_9 \cup_{v_0} K_3$, and $C_9 + e$ (`G179`);
6. Closed-form 264-matching polytope decomposition (`rnonPolytopeWeights`) and unconditional quantum
   approximation on the 9-vertex, 10-edge Roofed Nonagon / 9-Vertex House Graph $C_9 + c_1$ (`G180`);
7. Unconditional 13-cycle $C_{13}$ 5-step quadratic chord scaling (`E_cycle ≤ 36 * E_chord2`) and
   rational spectral cap `0 ≤ E_cycle ≤ 702 / 73 < 39 / 4` (`G181`);
8. Canonical 5-stage precision budget `5 * canonicalStageEps = 1 / 400000` and strict target
   certificate `targetRatio = 6143 / 10000 < finiteRatio = 61431 / 100000 < idealRatio = 7679 / 12500`. -/
theorem nineCycleUnconditional_cutVertex_and_thirteenCycle_master_summary :
    (∀ {V : Type*} [DecidableEq V] [Fintype V]
      {v : Fin 9 → V} (_hv : Function.Injective v)
      {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
      (_hρ : ρ.PosSemidef) (_htr : Matrix.trace ρ = 1),
      let E_cycle :=
        (Matrix.trace (nineCycleHamiltonian (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) * ρ)).re
      let x : Fin 9 → ℝ := fun i =>
        sdpEdgeExcess (statePauliGram ρ
          (c9Src (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) i)
          (c9Dst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) i))
      0 ≤ E_cycle ∧ E_cycle ≤ 113241 / 17438 ∧ E_cycle < 13 / 2 ∧
        (∑ i : Fin 9, x i) ≤ 4) ∧
    (∀ (x : Fin 9 → ℝ) (xc1 : ℝ),
      (∀ i : Fin 9, 0 ≤ x i) → 0 ≤ xc1 →
      (∀ i : Fin 9, x i + x (i + 1) ≤ 1) →
      x 8 + x 0 + xc1 ≤ 1 →
      x 1 + x 2 + xc1 ≤ 1 →
      (∑ i : Fin 9, x i) ≤ 4 →
      (x 0 = 0 ∨ x 1 = 0 ∨ xc1 = 0) →
      (∀ m : RnonMatchingIdx, 0 ≤ rnonPolytopeWeights x xc1 m) ∧
        (∑ m : RnonMatchingIdx, rnonPolytopeWeights x xc1 m) = 1 ∧
        (∀ e : Fin 9 ⊕ Unit,
          (∑ m : RnonMatchingIdx,
            rnonPolytopeWeights x xc1 m *
              (if (rnonFin9Src e, rnonFin9Dst e) ∈ rnonCand (0 : Fin 9) 1 2 3 4 5 6 7 8 m
                then (1 : ℝ) else 0)) =
            match e with
            | Sum.inl i => x i
            | Sum.inr () => xc1)) ∧
    (∀ {V : Type*} [DecidableEq V] [Fintype V]
      {v : Fin 13 → V} (_hv : Function.Injective v)
      {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
      (_hρ : ρ.PosSemidef) (_htr : Matrix.trace ρ = 1),
      let E_cycle := (Matrix.trace (thirteenStepHamiltonian v 1 * ρ)).re
      let E_chord2 := (Matrix.trace (thirteenStepHamiltonian v 2 * ρ)).re
      2 * E_cycle + E_chord2 ≤ 39 / 2 ∧
        E_cycle ≤ 36 * E_chord2 ∧
        0 ≤ E_cycle ∧ E_cycle ≤ 702 / 73 ∧ E_cycle < 39 / 4) ∧
    (5 * canonicalStageEps = 1 / 400000 ∧
      targetRatio < finiteRatio ∧
      finiteRatio < idealRatio ∧
      idealRatio = 7679 / 12500 ∧
      finiteRatio = 61431 / 100000 ∧
      targetRatio = 6143 / 10000) := by
  refine ⟨?_, rnonPolytope_fin9_properties, ?_, ?_⟩
  · intro V _ _ v hv ρ hρ htr
    have hne : ∀ a b : Fin 9, a ≠ b → v a ≠ v b := fun a b h => hv.ne h
    have hg176 := nineCycle_unconditional_spectral_le_113241_div_17438_and_oddSet_le_four
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide))
      (hne 0 5 (by decide)) (hne 0 6 (by decide)) (hne 0 7 (by decide)) (hne 0 8 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 1 5 (by decide))
      (hne 1 6 (by decide)) (hne 1 7 (by decide)) (hne 1 8 (by decide))
      (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 2 5 (by decide)) (hne 2 6 (by decide))
      (hne 2 7 (by decide)) (hne 2 8 (by decide))
      (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 3 6 (by decide)) (hne 3 7 (by decide)) (hne 3 8 (by decide))
      (hne 4 5 (by decide)) (hne 4 6 (by decide)) (hne 4 7 (by decide)) (hne 4 8 (by decide))
      (hne 5 6 (by decide)) (hne 5 7 (by decide)) (hne 5 8 (by decide))
      (hne 6 7 (by decide)) (hne 6 8 (by decide)) (hne 7 8 (by decide))
      hρ htr
    exact ⟨hg176.2.1.1, hg176.2.1.2.1, hg176.2.1.2.2, hg176.2.2.2.2⟩
  · intro V _ _ v hv ρ hρ htr
    have h13 := thirteenCycle_unconditional_spectral_and_chord_scaling_bounds hv hρ htr
    exact ⟨h13.1.1, h13.1.2.2.2.2.2, h13.2.1.1, h13.2.1.2.1, h13.2.1.2.2⟩
  · unfold canonicalStageEps targetRatio finiteRatio idealRatio
    norm_num

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.NineCycleUnconditionalAndCutVertex

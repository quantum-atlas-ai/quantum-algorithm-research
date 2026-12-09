import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedVector
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Qatlib.Papers.ExactSimon97.MainResults.FourierCoset
open Qatlib.Papers.ExactSimon97.MainResults
set_option backward.isDefEq.respectTransparency false
/-!
# General Star Spectral Bounds and Three-Row Gaussian Gram Rounding (`G71`–`G78`)

This module closes two core bridges toward the constructive Quantum Max-Cut
approximation guarantee (Route `R03`):

1. **General 3-Vertex Schur–Weyl Identity, Anshu–Gosset–Morenz Star Spectral Bound,
   and Unconditional General-Graph Vertex Degree & Triangle Odd-Set Feasibility (`G71`–`G74`)**:
   - **`G71` (`qubitPermMatrix_three_cycle_sum_eq_swap_sum`, `embedTwoQubit_qmcEdgeTerm_anticomm`,
     `embeddedTriangleHamiltonian_sq`)**:
     For any finite vertex type `V` and any three pairwise distinct vertices `u, v, w ∈ V`,
     proves the `n`-qubit three-vertex Schur–Weyl identity
     `1 + P_{swap(u,v)*swap(u,w)} + P_{swap(u,w)*swap(u,v)} = P_{swap(u,v)} + P_{swap(u,w)} + P_{swap(v,w)}`,
     the singlet projector anticommutator identity
     `P_{uv} P_{uw} + P_{uw} P_{uv} = (1/2) P_{uv} + (1/2) P_{uw} - (1/2) P_{vw}`,
     and the embedded triangle polynomial identity
     `(P_{uv} + P_{vw} + P_{uw})^2 = (3/2) • (P_{uv} + P_{vw} + P_{uw})`.
   - **`G72` (`embeddedTriangle_statePauliGram_sdp_feasible`)**:
     For any finite vertex type `V`, any three pairwise distinct vertices `u, v, w ∈ V`,
     and any `n`-qubit density matrix `ρ ⪰ 0` with `Tr(ρ) = 1`, proves unconditionally
     that `statePauliGram ρ` satisfies the embedded triangle energy bound `≤ 3/2`,
     all three induced vertex degree constraints `≤ 1`, and the 3-vertex odd-set
     constraint `x_{uv} + x_{vw} + x_{uw} ≤ 1`.
   - **`G73` (`starHamiltonian_sq_identity`, `starHamiltonian_density_energy_bounds`)**:
     For any center vertex `u ∈ V` and leaf finset `L ⊆ V` with `u ∉ L`, proves the exact
     star operator identity
     `starHamiltonian u L * starHamiltonian u L + (1/4) • ∑_{v ∈ L} ∑_{w ∈ L.erase v} P_{vw} = ((|L| + 1)/2) • starHamiltonian u L`,
     and deduces the unconditional Anshu–Gosset–Morenz star spectral bound
     `0 ≤ Re Tr(starHamiltonian u L * ρ) ≤ (|L| + 1) / 2` and
     `∑_{v ∈ L} sdpEdgeVal (statePauliGram ρ u v) ≤ |L| + 1` for every `n`-qubit density matrix `ρ`.
   - **`G74` (`statePauliGram_degree_constraint_le_one`)**:
     Combines the unconditional star spectral bound (`G73`) on the positive-excess neighbor
     subset with `sdpEdgeExcess_degree_bound_of_star_spectral` (`G65`) to prove unconditionally
     that for **every** finite vertex set `V`, center `u ∈ V`, neighbor finset `N ⊆ V` (`u ∉ N`),
     and `n`-qubit density matrix `ρ ⪰ 0` with `Tr(ρ) = 1`,
     `∑ v ∈ N, sdpEdgeExcess (statePauliGram ρ u v) ≤ 1` (`R03.3`).

2. **Joint Three-Row Gaussian Gram Rounding Bridge (`R03.7`, `G75`–`G78`)**:
   - **`G75` (`stdGaussian_map_orthonormalPair`, `threeRowLaw_map_orthonormalPair`)**:
     For any finite index type `I`, let `H = EuclideanSpace ℝ I`. For any orthonormal pair
     `u, u_perp ∈ H` (`‖u‖ = 1`, `‖u_perp‖ = 1`, `⟪u, u_perp⟫ = 0`), proves via
     characteristic functions (`charFun_eq_prod_iff`) that pushing `stdGaussian H`
     forward by `z ↦ (⟪u, z⟫, ⟪u_perp, z⟫)` yields `nu.prod nu`, and pushing the
     joint three-row Gaussian law `threeRowLaw I := Measure.pi (fun _ : Fin 3 => stdGaussian H)`
     forward by `Z ↦ (gramRowEval u Z, gramRowEval u_perp Z)` yields `baseMeasure`.
   - **`G76` (`threeRowLaw_map_unitPair`)**:
     Proves that for any two unit Gram vectors `u, w ∈ EuclideanSpace ℝ I` (`‖u‖ = 1`, `‖w‖ = 1`)
     with `|⟪u, w⟫| < 1`, pushing `threeRowLaw I` forward by
     `Z ↦ (gramRowEval u Z, gramRowEval w Z)` yields literally `correlatedLaw ⟪u, w⟫`.
   - **`G77` (`gramRoundedBloch_unit`, `threeRowLaw_directionInner_moments`)**:
     Defines the joint samplewise unit Bloch assignment `gramRoundedBloch gVec Z v` from
     unit Gram vectors `gVec : V → EuclideanSpace ℝ I`, proves unit norm for all `Z` and `v`,
     and proves that for every pair `u, w ∈ V` with `|⟪gVec u, gVec w⟫| < 1`, the direction mean,
     baseline energy expectation, and positive-part tail moment under the **single common joint
     measure `threeRowLaw I`** equal the `correlatedLaw ⟪gVec u, gVec w⟫` moments.
   - **`G78` (`jointThreeRow_expected_hybrid_ratio_bound`)**:
     Connects the joint three-row Gaussian rounding law `threeRowLaw I` directly to the
     multi-edge `idealRatio = 7679 / 12500` hybrid expectation lower bound.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory WithLp
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedVector
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIndependentTail
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding

noncomputable section

/-! ## Part I: General 3-Vertex Schur–Weyl Identity and Star Spectral Bounds (`G71`–`G74`) -/

private theorem fin2_pigeonhole_three (a b c : Fin 2) :
    a = b ∨ a = c ∨ b = c := by
  revert a b c
  decide

private theorem comp_swap_eq_self_of_eq {V α : Type*} [DecidableEq V]
    (x : V → α) {u v : V} (h : x u = x v) :
    x ∘ Equiv.swap u v = x := by
  funext z
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with hzu hzv
  · subst hzu; exact h.symm
  · subst hzv; exact h
  · rfl

private theorem comp_swap_mul_swap_of_eq_first {V α : Type*} [DecidableEq V]
    (x : V → α) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (h : x u = x v) :
    x ∘ (Equiv.swap u w * Equiv.swap u v) = x ∘ Equiv.swap v w := by
  funext z
  simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | rfl | exact h | exact h.symm | contradiction

private theorem comp_swap_mul_swap_of_eq_second {V α : Type*} [DecidableEq V]
    (x : V → α) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (h : x v = x w) :
    x ∘ (Equiv.swap u v * Equiv.swap u w) = x ∘ Equiv.swap u v := by
  funext z
  simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | rfl | exact h | exact h.symm | contradiction

/-- **`G71a` (General `n`-qubit three-vertex Schur–Weyl permutation identity)**:
For any finite vertex type `V` and any three pairwise distinct vertices `u, v, w ∈ V`,
the sum of the identity and the two 3-cycles on `{u, v, w}` equals the sum of the
three transpositions on `{u, v, w}` on the `n`-qubit space `V → Fin 2`. -/
theorem qubitPermMatrix_three_cycle_sum_eq_swap_sum {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
        qubitPermMatrix (Equiv.swap u v * Equiv.swap u w) +
        qubitPermMatrix (Equiv.swap u w * Equiv.swap u v) =
      qubitPermMatrix (Equiv.swap u v) +
        qubitPermMatrix (Equiv.swap u w) +
        qubitPermMatrix (Equiv.swap v w) := by
  ext x y
  rw [← qubitPermMatrix_one]
  simp only [Matrix.add_apply, qubitPermMatrix]
  have h1 : x ∘ (1 : Equiv.Perm V) = x := rfl
  rw [h1]
  rcases fin2_pigeonhole_three (x u) (x v) (x w) with hxy | hxz | hyz
  · have ha : x ∘ Equiv.swap u v = x := comp_swap_eq_self_of_eq x hxy
    have hb : x ∘ (Equiv.swap u v * Equiv.swap u w) = x ∘ Equiv.swap u w := by
      funext z
      change (x ∘ Equiv.swap u v) (Equiv.swap u w z) = x (Equiv.swap u w z)
      rw [ha]
    have hc : x ∘ (Equiv.swap u w * Equiv.swap u v) = x ∘ Equiv.swap v w :=
      comp_swap_mul_swap_of_eq_first x huv hvw huw hxy
    rw [ha, hb, hc]
  · have ha : x ∘ Equiv.swap u w = x := comp_swap_eq_self_of_eq x hxz
    have hb : x ∘ (Equiv.swap u w * Equiv.swap u v) = x ∘ Equiv.swap u v := by
      funext z
      change (x ∘ Equiv.swap u w) (Equiv.swap u v z) = x (Equiv.swap u v z)
      rw [ha]
    have hc : x ∘ (Equiv.swap u v * Equiv.swap u w) = x ∘ Equiv.swap v w := by
      rw [Equiv.swap_comm v w]
      exact comp_swap_mul_swap_of_eq_first x huw hvw.symm huv hxz
    rw [ha, hb, hc]
    ring
  · have ha : x ∘ Equiv.swap v w = x := comp_swap_eq_self_of_eq x hyz
    have hb : x ∘ (Equiv.swap u v * Equiv.swap u w) = x ∘ Equiv.swap u v :=
      comp_swap_mul_swap_of_eq_second x huv hvw huw hyz
    have hc : x ∘ (Equiv.swap u w * Equiv.swap u v) = x ∘ Equiv.swap u w :=
      comp_swap_mul_swap_of_eq_second x huw hvw.symm huv hyz.symm
    rw [ha, hb, hc]
    ring

/-- **`G71b` (General `n`-qubit two-qubit singlet projector anticommutator identity)**:
For any three pairwise distinct vertices `u, v, w ∈ V`, the anticommutator of the
embedded singlet projectors on `(u, v)` and `(u, w)` satisfies
`P_{uv} P_{uw} + P_{uw} P_{uv} = (1/2) P_{uv} + (1/2) P_{uw} - (1/2) P_{vw}`. -/
theorem embedTwoQubit_qmcEdgeTerm_anticomm {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    embedTwoQubit u v qmcEdgeTerm * embedTwoQubit u w qmcEdgeTerm +
        embedTwoQubit u w qmcEdgeTerm * embedTwoQubit u v qmcEdgeTerm =
      (1 / 2 : ℂ) • embedTwoQubit u v qmcEdgeTerm +
        (1 / 2 : ℂ) • embedTwoQubit u w qmcEdgeTerm -
        (1 / 2 : ℂ) • embedTwoQubit v w qmcEdgeTerm := by
  have h3 := qubitPermMatrix_three_cycle_sum_eq_swap_sum u v w huv hvw huw
  rw [embedTwoQubit_qmcEdgeTerm u v huv, embedTwoQubit_qmcEdgeTerm u w huw,
    embedTwoQubit_qmcEdgeTerm v w hvw]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub,
    one_mul, mul_one, qubitPermMatrix_mul]
  ext x y
  have hxy := congr_fun (congr_fun h3 x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢
  linear_combination (1 / 4 : ℂ) * hxy

/-- Embedded triangle Hamiltonian on any three vertices `u, v, w ∈ V` of an `n`-qubit system. -/
def embeddedTriangleHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedTwoQubit u v qmcEdgeTerm +
    embedTwoQubit v w qmcEdgeTerm +
    embedTwoQubit u w qmcEdgeTerm

theorem embedTwoQubit_qmcEdgeTerm_symm {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) :
    embedTwoQubit v u qmcEdgeTerm = embedTwoQubit u v qmcEdgeTerm := by
  rw [embedTwoQubit_qmcEdgeTerm v u huv.symm, embedTwoQubit_qmcEdgeTerm u v huv,
    Equiv.swap_comm]

/-- **`G71c` (General `n`-qubit embedded triangle polynomial identity)**:
For any three pairwise distinct vertices `u, v, w ∈ V`, the embedded triangle
Hamiltonian satisfies `H^2 = (3/2) H`. -/
theorem embeddedTriangleHamiltonian_sq {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    embeddedTriangleHamiltonian u v w * embeddedTriangleHamiltonian u v w =
      (3 / 2 : ℂ) • embeddedTriangleHamiltonian u v w := by
  unfold embeddedTriangleHamiltonian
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
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 ⊢
  linear_combination h1 + h2 + h3 + h4 + h5 + h6

theorem embeddedTriangleHamiltonian_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (embeddedTriangleHamiltonian u v w).IsHermitian := by
  unfold embeddedTriangleHamiltonian
  exact ((embedTwoQubit_qmcEdgeTerm_isHermitian u v huv).add
    (embedTwoQubit_qmcEdgeTerm_isHermitian v w hvw)).add
    (embedTwoQubit_qmcEdgeTerm_isHermitian u w huw)

/-- Cauchy–Schwarz / variance nonnegativity for any Hermitian operator `H` and
positive semidefinite trace-1 density matrix `ρ`:
`((Tr(H ρ)).re)^2 ≤ (Tr(H^2 ρ)).re`. -/
theorem trace_hermitian_mul_posSemidef_re_sq_le {n : Type*} [DecidableEq n] [Fintype n]
    {H ρ : Matrix n n ℂ} (hH : H.IsHermitian) (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    ((Matrix.trace (H * ρ)).re) ^ 2 ≤ (Matrix.trace ((H * H) * ρ)).re := by
  let c : ℝ := (Matrix.trace (H * ρ)).re
  let A : Matrix n n ℂ := H - (c : ℂ) • 1
  have hA : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH.eq, Complex.star_def, Complex.conj_ofReal]
  have h0 := trace_conjTranspose_mul_self_posSemidef_re_nonneg A hpsd
  rw [hA] at h0
  have hexp : (A * A) * ρ =
      (H * H) * ρ - ((2 * c : ℝ) : ℂ) • (H * ρ) + ((c ^ 2 : ℝ) : ℂ) • ρ := by
    ext x y
    simp only [A, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    ring
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    htr] at h0
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, mul_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
  change 0 ≤ (Matrix.trace ((H * H) * ρ)).re - 2 * c * c + c ^ 2 at h0
  linarith

/-- If a Hermitian operator `H` satisfies `0 ≤ Re Tr(H ρ)` and `Re Tr(H^2 ρ) ≤ b * Re Tr(H ρ)`
with `0 ≤ b`, then `Re Tr(H ρ) ≤ b`. -/
theorem trace_hermitian_re_le_of_sq_trace_le {n : Type*} [DecidableEq n] [Fintype n]
    {H ρ : Matrix n n ℂ} (hH : H.IsHermitian) (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    {b : ℝ} (hb : 0 ≤ b) (h0 : 0 ≤ (Matrix.trace (H * ρ)).re)
    (hsq : (Matrix.trace ((H * H) * ρ)).re ≤ b * (Matrix.trace (H * ρ)).re) :
    (Matrix.trace (H * ρ)).re ≤ b := by
  have hcs := trace_hermitian_mul_posSemidef_re_sq_le hH hpsd htr
  have hineq : ((Matrix.trace (H * ρ)).re) ^ 2 ≤ b * (Matrix.trace (H * ρ)).re :=
    le_trans hcs hsq
  rcases eq_or_lt_of_le h0 with heq | hgt
  · linarith
  · nlinarith

/-- **`G72` (General `n`-qubit 3-vertex triangle SDP feasibility)**:
For any finite vertex type `V`, any three pairwise distinct vertices `u, v, w ∈ V`,
and any `n`-qubit density matrix `ρ ⪰ 0` with `Tr(ρ) = 1`, `statePauliGram ρ`
satisfies the embedded triangle energy bound `≤ 3/2` (`sdpEdgeVal` sum `≤ 3`),
all three induced vertex degree constraints `≤ 1`, and the 3-vertex odd-set
constraint `x_{uv} + x_{vw} + x_{uw} ≤ 1`. -/
theorem embeddedTriangle_statePauliGram_sdp_feasible {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    let suv := statePauliGram ρ u v
    let svw := statePauliGram ρ v w
    let suw := statePauliGram ρ u w
    (0 ≤ (Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re ∧
        (Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re ≤ 3 / 2) ∧
      sdpEdgeVal suv + sdpEdgeVal svw + sdpEdgeVal suw ≤ 3 ∧
      sdpEdgeExcess suv + sdpEdgeExcess suw ≤ 1 ∧
      sdpEdgeExcess suv + sdpEdgeExcess svw ≤ 1 ∧
      sdpEdgeExcess suw + sdpEdgeExcess svw ≤ 1 ∧
      sdpEdgeExcess suv + sdpEdgeExcess svw + sdpEdgeExcess suw ≤ 1 := by
  dsimp only
  have he_uv := statePauliGram_edge_energy htr u v huv
  have he_vw := statePauliGram_edge_energy htr v w hvw
  have he_uw := statePauliGram_edge_energy htr u w huw
  have hb_uv := (statePauliGram_box_bounds hpsd htr u v huv).2
  have hb_vw := (statePauliGram_box_bounds hpsd htr v w hvw).2
  have hb_uw := (statePauliGram_box_bounds hpsd htr u w huw).2
  have htr_sum : (Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re =
      cardEdgeVal (statePauliGram ρ u v) +
        cardEdgeVal (statePauliGram ρ v w) +
        cardEdgeVal (statePauliGram ρ u w) := by
    unfold embeddedTriangleHamiltonian
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, ← he_uv, ← he_vw, ← he_uw]
  have h0 : 0 ≤ (Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re := by
    rw [htr_sum]
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal] at hb_uv hb_vw hb_uw
    linarith [hb_uv.1, hb_vw.1, hb_uw.1]
  have hsq : (Matrix.trace ((embeddedTriangleHamiltonian u v w *
      embeddedTriangleHamiltonian u v w) * ρ)).re ≤
      (3 / 2 : ℝ) * (Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re := by
    rw [embeddedTriangleHamiltonian_sq u v w huv hvw huw, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    have hre : (((3 / 2 : ℂ) * Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re) =
        (3 / 2 : ℝ) * (Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re := by
      simp [Complex.mul_re]
    linarith
  have hle : (Matrix.trace (embeddedTriangleHamiltonian u v w * ρ)).re ≤ 3 / 2 :=
    trace_hermitian_re_le_of_sq_trace_le
      (embeddedTriangleHamiltonian_isHermitian u v w huv hvw huw) hpsd htr (by norm_num) h0 hsq
  have hsum3 : sdpEdgeVal (statePauliGram ρ u v) +
      sdpEdgeVal (statePauliGram ρ v w) +
      sdpEdgeVal (statePauliGram ρ u w) ≤ 3 := by
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, sdpEdgeVal_eq_two_mul_cardEdgeVal,
      sdpEdgeVal_eq_two_mul_cardEdgeVal]
    linarith
  set guv := sdpEdgeVal (statePauliGram ρ u v)
  set gvw := sdpEdgeVal (statePauliGram ρ v w)
  set guw := sdpEdgeVal (statePauliGram ρ u w)
  unfold sdpEdgeExcess
  rcases max_cases (guv - 1) 0 with ⟨hquv, hquv'⟩ | ⟨hquv, hquv'⟩ <;>
    rcases max_cases (gvw - 1) 0 with ⟨hqvw, hqvw'⟩ | ⟨hqvw, hqvw'⟩ <;>
    rcases max_cases (guw - 1) 0 with ⟨hquw, hquw'⟩ | ⟨hquw, hquw'⟩ <;>
    refine ⟨⟨h0, hle⟩, hsum3, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Star Graph Operator Identity and Unconditional Anshu–Gosset–Morenz Bound (`G73`, `G74`) -/

/-- Embedded star graph Hamiltonian centered at vertex `u ∈ V` with leaf finset `L ⊆ V`. -/
def starHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (L : Finset V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ v ∈ L, embedTwoQubit u v qmcEdgeTerm

theorem starHamiltonian_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (L : Finset V) (hu : u ∉ L) :
    (starHamiltonian u L).IsHermitian := by
  unfold starHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have huv : u ≠ v := fun h => hu (h ▸ hv)
  exact (embedTwoQubit_qmcEdgeTerm_isHermitian u v huv).eq

private theorem sum_offDiag_swap {V α : Type*} [DecidableEq V] [AddCommMonoid α]
    (L : Finset V) (f : V → V → α) :
    (∑ v ∈ L, ∑ w ∈ L.erase v, f v w) = ∑ v ∈ L, ∑ w ∈ L.erase v, f w v := by
  have h1 : (∑ v ∈ L, ∑ w ∈ L.erase v, f v w) =
      ∑ v ∈ L, ∑ w ∈ L, if w = v then 0 else f v w := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.add_sum_erase L (fun w => if w = v then 0 else f v w) hv,
      if_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [if_neg (Finset.ne_of_mem_erase hw)]
  have h2 : (∑ v ∈ L, ∑ w ∈ L.erase v, f w v) =
      ∑ v ∈ L, ∑ w ∈ L, if w = v then 0 else f w v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.add_sum_erase L (fun w => if w = v then 0 else f w v) hv,
      if_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [if_neg (Finset.ne_of_mem_erase hw)]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v = w
  · subst h; simp
  · have h' : w ≠ v := Ne.symm h
    simp [h, h']

/-- **`G73a` (Exact `d`-leaf star Hamiltonian operator identity)**:
For any center vertex `u ∈ V` and any leaf finset `L ⊆ V` with `u ∉ L`,
`starHamiltonian u L ^ 2 + (1/4) • ∑_{v ∈ L} ∑_{w ∈ L.erase v} P_{vw} = ((|L| + 1)/2) • starHamiltonian u L`. -/
theorem starHamiltonian_sq_identity {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (L : Finset V) (hu : u ∉ L) :
    starHamiltonian u L * starHamiltonian u L +
        (1 / 4 : ℂ) • ∑ v ∈ L, ∑ w ∈ L.erase v, embedTwoQubit v w qmcEdgeTerm =
      (((L.card : ℂ) + 1) / 2) • starHamiltonian u L := by
  set P : V → V → Matrix (V → Fin 2) (V → Fin 2) ℂ :=
    fun a b => embedTwoQubit a b qmcEdgeTerm
  have hmul : starHamiltonian u L * starHamiltonian u L =
      (∑ v ∈ L, P u v * P u v) + ∑ v ∈ L, ∑ w ∈ L.erase v, P u v * P u w := by
    unfold starHamiltonian
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact (Finset.add_sum_erase L (fun w => P u v * P u w) hv).symm
  have hdiag : (∑ v ∈ L, P u v * P u v) = starHamiltonian u L := by
    unfold starHamiltonian
    refine Finset.sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := fun h => hu (h ▸ hv)
    exact embedTwoQubit_qmcEdgeTerm_idem u v huv
  have hoff_symm :
      (∑ v ∈ L, ∑ w ∈ L.erase v, P u v * P u w) =
        ∑ v ∈ L, ∑ w ∈ L.erase v, P u w * P u v :=
    sum_offDiag_swap L (fun v w => P u v * P u w)
  have hoff_two :
      (2 : ℂ) • (∑ v ∈ L, ∑ w ∈ L.erase v, P u v * P u w) =
        ∑ v ∈ L, ∑ w ∈ L.erase v, (P u v * P u w + P u w * P u v) := by
    rw [two_smul]
    conv_lhs => rhs; rw [hoff_symm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_add_distrib).symm
  have hoff_anticomm :
      (∑ v ∈ L, ∑ w ∈ L.erase v, (P u v * P u w + P u w * P u v)) =
        ∑ v ∈ L, ∑ w ∈ L.erase v,
          ((1 / 2 : ℂ) • P u v + (1 / 2 : ℂ) • P u w - (1 / 2 : ℂ) • P v w) := by
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => ?_
    have huv : u ≠ v := fun h => hu (h ▸ hv)
    have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
    have huw : u ≠ w := fun h => hu (h ▸ (Finset.mem_erase.mp hw).2)
    exact embedTwoQubit_qmcEdgeTerm_anticomm u v w huv hvw huw
  have hsum_left :
      (∑ v ∈ L, ∑ w ∈ L.erase v, P u v) =
        ((L.card : ℂ) - 1) • starHamiltonian u L := by
    unfold starHamiltonian
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, Finset.card_erase_of_mem hv]
    have hpos : 1 ≤ L.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hsum_right :
      (∑ v ∈ L, ∑ w ∈ L.erase v, P u w) =
        ((L.card : ℂ) - 1) • starHamiltonian u L := by
    rw [sum_offDiag_swap L (fun v w => P u w)]
    exact hsum_left
  ext x y
  have hm := congr_fun (congr_fun hmul x) y
  have hd := congr_fun (congr_fun hdiag x) y
  have ht := congr_fun (congr_fun hoff_two x) y
  have ha := congr_fun (congr_fun hoff_anticomm x) y
  have hl := congr_fun (congr_fun hsum_left x) y
  have hr := congr_fun (congr_fun hsum_right x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    at hm hd ht ha hl hr ⊢
  linear_combination hm + hd + (1 / 2 : ℂ) * ht + (1 / 2 : ℂ) * ha +
      (1 / 4 : ℂ) * hl + (1 / 4 : ℂ) * hr

/-- **`G73b` (Unconditional Anshu–Gosset–Morenz Star Graph Spectral Bound)**:
For any finite vertex type `V`, center `u ∈ V`, leaf finset `L ⊆ V` with `u ∉ L`,
and any `n`-qubit density matrix `ρ ⪰ 0` with `Tr(ρ) = 1`:
`0 ≤ Re Tr(starHamiltonian u L * ρ) ≤ (|L| + 1) / 2` and
`∑ v ∈ L, sdpEdgeVal (statePauliGram ρ u v) ≤ |L| + 1`. -/
theorem starHamiltonian_density_energy_bounds {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (u : V) (L : Finset V) (hu : u ∉ L) :
    (0 ≤ (Matrix.trace (starHamiltonian u L * ρ)).re ∧
        (Matrix.trace (starHamiltonian u L * ρ)).re ≤ ((L.card : ℝ) + 1) / 2) ∧
      (∑ v ∈ L, sdpEdgeVal (statePauliGram ρ u v)) ≤ (L.card : ℝ) + 1 := by
  have htr_star : (Matrix.trace (starHamiltonian u L * ρ)).re =
      ∑ v ∈ L, (Matrix.trace (embedTwoQubit u v qmcEdgeTerm * ρ)).re := by
    unfold starHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have h0 : 0 ≤ (Matrix.trace (starHamiltonian u L * ρ)).re := by
    rw [htr_star]
    refine Finset.sum_nonneg fun v hv => ?_
    have huv : u ≠ v := fun h => hu (h ▸ hv)
    exact (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hpsd htr u v huv).1
  have hleaf_nonneg :
      0 ≤ ((1 / 4 : ℂ) * Matrix.trace
        ((∑ v ∈ L, ∑ w ∈ L.erase v, embedTwoQubit v w qmcEdgeTerm) * ρ)).re := by
    have hre : (((1 / 4 : ℂ) * Matrix.trace
        ((∑ v ∈ L, ∑ w ∈ L.erase v, embedTwoQubit v w qmcEdgeTerm) * ρ)).re) =
        (1 / 4 : ℝ) * ∑ v ∈ L, ∑ w ∈ L.erase v,
          (Matrix.trace (embedTwoQubit v w qmcEdgeTerm * ρ)).re := by
      simp only [Finset.sum_mul, Matrix.trace_sum, Complex.mul_re, Complex.re_sum]
      norm_num
    rw [hre]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w hw => ?_)
    have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
    exact (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hpsd htr v w hvw).1
  have hsq_id := congrArg (fun M => (Matrix.trace (M * ρ)).re) (starHamiltonian_sq_identity u L hu)
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul] at hsq_id
  have hcoeff_re :
      (((((L.card : ℂ) + 1) / 2) * Matrix.trace (starHamiltonian u L * ρ)).re) =
        (((L.card : ℝ) + 1) / 2) * (Matrix.trace (starHamiltonian u L * ρ)).re := by
    have hc : (((L.card : ℂ) + 1) / 2) = ((((L.card : ℝ) + 1) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hcoeff_re] at hsq_id
  have hsq_le :
      (Matrix.trace ((starHamiltonian u L * starHamiltonian u L) * ρ)).re ≤
        (((L.card : ℝ) + 1) / 2) * (Matrix.trace (starHamiltonian u L * ρ)).re := by
    linarith
  have hb_nonneg : 0 ≤ ((L.card : ℝ) + 1) / 2 := by positivity
  have hle : (Matrix.trace (starHamiltonian u L * ρ)).re ≤ ((L.card : ℝ) + 1) / 2 :=
    trace_hermitian_re_le_of_sq_trace_le
      (starHamiltonian_isHermitian u L hu) hpsd htr hb_nonneg h0 hsq_le
  have hsdp :
      (∑ v ∈ L, sdpEdgeVal (statePauliGram ρ u v)) =
        2 * (Matrix.trace (starHamiltonian u L * ρ)).re := by
    rw [htr_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := fun h => hu (h ▸ hv)
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, statePauliGram_edge_energy htr u v huv]
  exact ⟨⟨h0, hle⟩, by linarith⟩

/-- **`G74` (Unconditional General-Graph Vertex Degree Constraint in Matching-Augmented SDP, `R03.3`)**:
For every finite vertex type `V`, center vertex `u ∈ V`, neighbor finset `N ⊆ V` with `u ∉ N`,
and every `n`-qubit density matrix `ρ ⪰ 0` with `Tr(ρ) = 1`, the sum of positive edge excesses
incident to `u` satisfies unconditionally
`∑ v ∈ N, sdpEdgeExcess (statePauliGram ρ u v) ≤ 1`. -/
theorem statePauliGram_degree_constraint_le_one {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (u : V) (N : Finset V) (hu : u ∉ N) :
    (∑ v ∈ N, sdpEdgeExcess (statePauliGram ρ u v)) ≤ 1 := by
  let Npos := N.filter (fun v => 1 < sdpEdgeVal (statePauliGram ρ u v))
  have hu_pos : u ∉ Npos := fun h => hu (Finset.mem_of_mem_filter u h)
  have hstar := (starHamiltonian_density_energy_bounds hpsd htr u Npos hu_pos).2
  exact sdpEdgeExcess_degree_bound_of_star_spectral N (fun v => statePauliGram ρ u v) hstar

/-! ## Part II: Joint Three-Row Gaussian Gram Rounding Bridge (`R03.7`, `G75`–`G78`) -/

/-- The joint probability measure of three independent standard Gaussian rows
`Z : Fin 3 → EuclideanSpace ℝ I` for any finite index type `I`. -/
def threeRowLaw (I : Type*) [Fintype I] : Measure (Fin 3 → EuclideanSpace ℝ I) :=
  Measure.pi (fun _ : Fin 3 => stdGaussian (EuclideanSpace ℝ I))

instance threeRowLaw_isProbabilityMeasure (I : Type*) [Fintype I] :
    IsProbabilityMeasure (threeRowLaw I) := by
  unfold threeRowLaw
  infer_instance

/-- Given a Gram vector `u ∈ EuclideanSpace ℝ I` and a 3-row sample
`Z : Fin 3 → EuclideanSpace ℝ I`, `gramRowEval u Z ∈ E = EuclideanSpace ℝ (Fin 3)`
is the 3D vector `(⟪u, Z 0⟫, ⟪u, Z 1⟫, ⟪u, Z 2⟫)`. -/
def gramRowEval {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) : E :=
  WithLp.toLp 2 (fun a : Fin 3 => ⟪u, Z a⟫)

@[simp]
theorem gramRowEval_apply {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) (a : Fin 3) :
    gramRowEval u Z a = ⟪u, Z a⟫ := rfl

@[fun_prop]
theorem measurable_gramRowEval {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) :
    Measurable (gramRowEval u) := by
  unfold gramRowEval
  fun_prop

theorem gramRowEval_linear_combo {I : Type*} [Fintype I]
    (a b : ℝ) (u v : EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) :
    gramRowEval (a • u + b • v) Z = a • gramRowEval u Z + b • gramRowEval v Z := by
  ext i
  simp [gramRowEval, inner_add_left, inner_smul_left]

/-- **`G75a` (Orthonormal pair projection of `stdGaussian (EuclideanSpace ℝ I)`)**:
For any finite index type `I` and any orthonormal pair `u, u_perp ∈ EuclideanSpace ℝ I`
(`‖u‖ = 1`, `‖u_perp‖ = 1`, `⟪u, u_perp⟫ = 0`), pushing `stdGaussian (EuclideanSpace ℝ I)`
forward by `z ↦ (⟪u, z⟫, ⟪u_perp, z⟫)` yields the product standard normal measure `nu.prod nu`. -/
theorem stdGaussian_map_orthonormalPair {I : Type*} [Fintype I]
    (u u_perp : EuclideanSpace ℝ I) (hu : ‖u‖ = 1) (hp : ‖u_perp‖ = 1)
    (horth : ⟪u, u_perp⟫ = 0) :
    (stdGaussian (EuclideanSpace ℝ I)).map
        (fun z : EuclideanSpace ℝ I => (⟪u, z⟫, ⟪u_perp, z⟫)) =
      nu.prod nu := by
  have hm : Measurable (fun z : EuclideanSpace ℝ I => (⟪u, z⟫, ⟪u_perp, z⟫)) := by fun_prop
  let ξ : Measure (ℝ × ℝ) :=
    (stdGaussian (EuclideanSpace ℝ I)).map (fun z : EuclideanSpace ℝ I => (⟪u, z⟫, ⟪u_perp, z⟫))
  haveI : IsProbabilityMeasure ξ := by
    dsimp only [ξ]
    infer_instance
  refine (charFun_eq_prod_iff (μ := nu) (ν := nu) (ξ := ξ)).mp (fun t => ?_)
  set a : ℝ := (WithLp.ofLp t).1
  set b : ℝ := (WithLp.ofLp t).2
  have hmap :
      (ξ.map (WithLp.toLp 2)) =
        (stdGaussian (EuclideanSpace ℝ I)).map
          (fun z : EuclideanSpace ℝ I => WithLp.toLp 2 (⟪u, z⟫, ⟪u_perp, z⟫)) := by
    dsimp [ξ]
    rw [Measure.map_map (by fun_prop) hm]
    rfl
  rw [hmap, MeasureTheory.charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hinner (z : EuclideanSpace ℝ I) :
      ⟪WithLp.toLp 2 (⟪u, z⟫, ⟪u_perp, z⟫), t⟫ = ⟪z, a • u + b • u_perp⟫ := by
    rw [prod_inner_apply]
    simp only [Real.inner_apply, a, b]
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm u z, real_inner_comm u_perp z]
    ring
  simp_rw [hinner, ← MeasureTheory.charFun_apply, charFun_stdGaussian]
  have hnorm : ‖a • u + b • u_perp‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu, hp, mul_one, mul_one, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, horth]
    simp
  have hnormC : ((‖a • u + b • u_perp‖ : ℂ) ^ 2) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  rw [hnormC]
  unfold nu
  rw [charFun_gaussianReal, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub, ← Complex.exp_add]
  congr 1
  ring

/-- **`G75b` (Three-row Gaussian orthonormal pair law equals `baseMeasure`)**:
For any orthonormal pair `u, u_perp ∈ EuclideanSpace ℝ I`, pushing `threeRowLaw I`
forward by `Z ↦ (gramRowEval u Z, gramRowEval u_perp Z)` yields `baseMeasure = gamma.prod gamma`. -/
theorem threeRowLaw_map_orthonormalPair {I : Type*} [Fintype I]
    (u u_perp : EuclideanSpace ℝ I) (hu : ‖u‖ = 1) (hp : ‖u_perp‖ = 1)
    (horth : ⟪u, u_perp⟫ = 0) :
    (threeRowLaw I).map
        (fun Z : Fin 3 → EuclideanSpace ℝ I => (gramRowEval u Z, gramRowEval u_perp Z)) =
      baseMeasure := by
  let rowPair : EuclideanSpace ℝ I → ℝ × ℝ := fun z => (⟪u, z⟫, ⟪u_perp, z⟫)
  have hrow_meas : Measurable rowPair := by
    unfold rowPair
    fun_prop
  have hrow_map : (stdGaussian (EuclideanSpace ℝ I)).map rowPair = nu.prod nu :=
    stdGaussian_map_orthonormalPair u u_perp hu hp horth
  haveI : SigmaFinite ((stdGaussian (EuclideanSpace ℝ I)).map rowPair) := by
    rw [hrow_map]
    infer_instance
  have hpi_map :
      (threeRowLaw I).map (fun Z : Fin 3 → EuclideanSpace ℝ I => fun i : Fin 3 => rowPair (Z i)) =
        coordinateLaw := by
    unfold threeRowLaw coordinateLaw
    rw [Measure.pi_map_pi (fun _ : Fin 3 => hrow_meas.aemeasurable)]
    simp_rw [hrow_map]
  have hfun :
      (fun Z : Fin 3 → EuclideanSpace ℝ I => (gramRowEval u Z, gramRowEval u_perp Z)) =
        coordinateEquiv ∘ (fun Z : Fin 3 → EuclideanSpace ℝ I => fun i : Fin 3 => rowPair (Z i)) := by
    funext Z
    refine Prod.ext ?_ ?_ <;>
    · ext i
      rfl
  have hm_rows :
      Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I => fun i : Fin 3 => rowPair (Z i)) :=
    measurable_pi_iff.mpr (fun i => hrow_meas.comp (measurable_pi_apply i))
  rw [hfun, ← Measure.map_map coordinateEquiv.measurable hm_rows, hpi_map]
  exact measurePreserving_coordinateEquiv.map_eq

/-- Explicit Gram–Schmidt orthogonal unit vector for two non-collinear unit vectors `u, w ∈ H`
with `s = ⟪u, w⟫` and `|s| < 1`. -/
def gramSchmidtOrth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u w : H) : H :=
  (Real.sqrt (1 - ⟪u, w⟫ ^ 2))⁻¹ • (w - ⟪u, w⟫ • u)

theorem gramSchmidtOrth_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hs : |⟪u, w⟫| < 1) :
    ‖gramSchmidtOrth u w‖ = 1 ∧
      ⟪u, gramSchmidtOrth u w⟫ = 0 ∧
      w = ⟪u, w⟫ • u + Real.sqrt (1 - ⟪u, w⟫ ^ 2) • gramSchmidtOrth u w := by
  set s := ⟪u, w⟫
  have hs2 : s ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact hs
  have h1s : 0 < 1 - s ^ 2 := sub_pos.mpr hs2
  have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
  have hsqrt_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  have hdiff_sq : ‖w - s • u‖ ^ 2 = 1 - s ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, hw, mul_one,
      inner_smul_right, real_inner_comm u w, sq_abs]
    change 1 ^ 2 - 2 * (s * s) + s ^ 2 = 1 - s ^ 2
    ring
  have hdiff_norm : ‖w - s • u‖ = Real.sqrt (1 - s ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (w - s • u)), hdiff_sq]
  refine ⟨?_, ?_, ?_⟩
  · unfold gramSchmidtOrth
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hsqrt_pos)),
      hdiff_norm]
    exact inv_mul_cancel₀ hsqrt_ne
  · unfold gramSchmidtOrth
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hu]
    change (Real.sqrt (1 - s ^ 2))⁻¹ * (s - s * 1 ^ 2) = 0
    ring
  · unfold gramSchmidtOrth
    rw [smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul, add_sub_cancel]

/-- **`G76` (Exact `R03.7` Three-Row Gaussian Edge Marginal Theorem)**:
For any finite index type `I` and any two unit Gram vectors
`u, w ∈ EuclideanSpace ℝ I` (`‖u‖ = 1`, `‖w‖ = 1`) with `|⟪u, w⟫| < 1`,
pushing the single common three-row Gaussian measure `threeRowLaw I` forward by
`Z ↦ (gramRowEval u Z, gramRowEval w Z)` yields `correlatedLaw ⟪u, w⟫`. -/
theorem threeRowLaw_map_unitPair {I : Type*} [Fintype I]
    {u w : EuclideanSpace ℝ I} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hs : |⟪u, w⟫| < 1) :
    (threeRowLaw I).map
        (fun Z : Fin 3 → EuclideanSpace ℝ I => (gramRowEval u Z, gramRowEval w Z)) =
      correlatedLaw ⟪u, w⟫ := by
  obtain ⟨hp_norm, hp_orth, hw_decomp⟩ := gramSchmidtOrth_properties hu hw hs
  set u_perp := gramSchmidtOrth u w
  set s := ⟪u, w⟫
  have hfun :
      (fun Z : Fin 3 → EuclideanSpace ℝ I => (gramRowEval u Z, gramRowEval w Z)) =
        correlatedMap s ∘
          (fun Z : Fin 3 → EuclideanSpace ℝ I => (gramRowEval u Z, gramRowEval u_perp Z)) := by
    funext Z
    refine Prod.ext rfl ?_
    calc
      gramRowEval w Z
          = gramRowEval (s • u + Real.sqrt (1 - s ^ 2) • u_perp) Z := by
            conv_lhs => rw [hw_decomp]
      _ = s • gramRowEval u Z + Real.sqrt (1 - s ^ 2) • gramRowEval u_perp Z :=
          gramRowEval_linear_combo s (Real.sqrt (1 - s ^ 2)) u u_perp Z
      _ = correlatedSecond s (gramRowEval u Z, gramRowEval u_perp Z) := rfl
  have hm_pair :
      Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I => (gramRowEval u Z, gramRowEval u_perp Z)) :=
    (measurable_gramRowEval u).prodMk (measurable_gramRowEval u_perp)
  rw [hfun, ← Measure.map_map (measurable_correlatedMap s) hm_pair,
    threeRowLaw_map_orthonormalPair u u_perp hu hp_norm hp_orth]
  rfl

/-- Samplewise rounded unit Bloch vector assignment `V → Fin 3 → ℝ` induced by
unit Gram vectors `gVec : V → EuclideanSpace ℝ I` and a 3-row Gaussian sample
`Z : Fin 3 → EuclideanSpace ℝ I`. -/
def gramRoundedBloch {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) (v : V) : Fin 3 → ℝ :=
  fun k => direction (gramRowEval (gVec v) Z) k

/-- **`G77a` (Samplewise unit Bloch norm of `gramRoundedBloch`)**:
For every Gram assignment `gVec : V → EuclideanSpace ℝ I`, every 3-row sample
`Z : Fin 3 → EuclideanSpace ℝ I`, and every vertex `v ∈ V`,
`gramRoundedBloch gVec Z v` is a unit vector in `ℝ³`. -/
theorem gramRoundedBloch_unit {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) (v : V) :
    ∑ k : Fin 3, (gramRoundedBloch gVec Z v k) ^ 2 = 1 := by
  unfold gramRoundedBloch
  rw [← EuclideanSpace.real_norm_sq_eq (direction (gramRowEval (gVec v) Z)),
    norm_direction, one_pow]

theorem blochInner_gramRoundedBloch {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) (u w : V) :
    blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w) =
      directionInner (gramRowEval (gVec u) Z, gramRowEval (gVec w) Z) := by
  unfold blochInner gramRoundedBloch directionInner
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.inner_apply, mul_comm]

/-- **`G77b` (Joint 3-Row Gaussian Rounding Direction Mean, Baseline Energy, & Tail Moments)**:
For any vertex Gram assignment `gVec : V → EuclideanSpace ℝ I` and any pair `u, w ∈ V` with
`‖gVec u‖ = 1`, `‖gVec w‖ = 1`, and `|⟪gVec u, gVec w⟫| < 1`, the expectations of
the samplewise Bloch inner product, statement baseline energy, and positive-part statement matching gain
under the **single common joint measure `threeRowLaw I`** equal the exact
`correlatedLaw ⟪gVec u, gVec w⟫` moments. -/
theorem threeRowLaw_directionInner_moments {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) {u w : V}
    (hu : ‖gVec u‖ = 1) (hw : ‖gVec w‖ = 1) (hs : |⟪gVec u, gVec w⟫| < 1) :
    (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w) ∂(threeRowLaw I)) =
      directionCorrelation ⟪gVec u, gVec w⟫ ∧
    (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w)) ∂(threeRowLaw I)) =
      (∫ p : E × E, cardBaselineEnergy (directionInner p) ∂(correlatedLaw ⟪gVec u, gVec w⟫)) ∧
    (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        cardPositiveGain
          (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w)) ∂(threeRowLaw I)) =
      ∫ p : E × E, cardPositiveGain (directionInner p) ∂(correlatedLaw ⟪gVec u, gVec w⟫) := by
  have hm_pair :
      Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
        (gramRowEval (gVec u) Z, gramRowEval (gVec w) Z)) :=
    (measurable_gramRowEval (gVec u)).prodMk (measurable_gramRowEval (gVec w))
  have hlaw := threeRowLaw_map_unitPair hu hw hs
  simp_rw [blochInner_gramRoundedBloch]
  refine ⟨?_, ?_, ?_⟩
  · unfold directionCorrelation
    rw [← hlaw, integral_map hm_pair.aemeasurable measurable_directionInner.aestronglyMeasurable]
  · have hmeas_base : Measurable (fun p : E × E => cardBaselineEnergy (directionInner p)) := by
      unfold cardBaselineEnergy
      fun_prop
    rw [← hlaw, integral_map hm_pair.aemeasurable hmeas_base.aestronglyMeasurable]
  · have hmeas_gain : Measurable (fun p : E × E => cardPositiveGain (directionInner p)) := by
      unfold cardPositiveGain cardExcessGain
      fun_prop
    rw [← hlaw, integral_map hm_pair.aemeasurable hmeas_gain.aestronglyMeasurable]

/-- **`G78` (Joint Three-Row Gaussian Rounding Multi-Edge Hybrid Expectation Bound)**:
For any finite graph `(V, E_graph)` with nonnegative edge weights `w : E_graph → ℝ`, endpoints
`src dst : E_graph → V`, and unit Gram vectors `gVec : V → EuclideanSpace ℝ I` (`‖gVec v‖ = 1`)
whose edge inner products `s e = ⟪gVec (src e), gVec (dst e)⟫` satisfy `-1 < s e ∧ s e ≤ 1 / 3`,
the sum of the expected hybrid edge energies evaluated under the **single joint
three-row Gaussian measure `threeRowLaw I`** dominates `idealRatio = 7679 / 12500`
times the SDP objective `∑ e, w e * cardEdgeVal (s e)`. -/
theorem jointThreeRow_expected_hybrid_ratio_bound
    {V E_graph I : Type*} [Fintype E_graph] [Fintype I]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (gVec : V → EuclideanSpace ℝ I) (hg : ∀ v : V, ‖gVec v‖ = 1)
    (hs : ∀ e : E_graph, -1 < ⟪gVec (src e), gVec (dst e)⟫ ∧
      ⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3) :
    idealRatio * (∑ e : E_graph, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) ≤
      ∑ e : E_graph, w e *
        ((22 / 25) *
          ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
            sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ *
              (∫ Z : Fin 3 → EuclideanSpace ℝ I,
                cardPositiveGain
                  (blochInner (gramRoundedBloch gVec Z (src e))
                    (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
          (1 - 22 / 25) * ((1 + 3 * sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫) / 4)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  set s := ⟪gVec (src e), gVec (dst e)⟫
  have habs : |s| < 1 := abs_lt.mpr ⟨(hs e).1, by linarith [(hs e).2]⟩
  obtain ⟨_, hm_base, hm_tail⟩ :=
    threeRowLaw_directionInner_moments gVec (hg (src e)) (hg (dst e)) habs
  change idealRatio * (w e * cardEdgeVal s) ≤
    w e * ((22 / 25) *
      ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
          cardBaselineEnergy
            (blochInner (gramRoundedBloch gVec Z (src e))
              (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
        sdpEdgeExcess s *
          (∫ Z : Fin 3 → EuclideanSpace ℝ I,
            cardPositiveGain
              (blochInner (gramRoundedBloch gVec Z (src e))
                (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
      (1 - 22 / 25) * ((1 + 3 * sdpEdgeExcess s) / 4))
  rw [hm_base, hm_tail]
  have hsingle := expectedHybridEdgeEnergy_bound s (le_of_lt (hs e).1) (hs e).2
  unfold expectedHybridEdgeEnergy at hsingle
  rw [← mul_assoc, mul_comm idealRatio (w e), mul_assoc]
  exact mul_le_mul_of_nonneg_left hsingle (hw e)

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding

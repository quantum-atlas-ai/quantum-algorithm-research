import QuantumAlgorithmResearch.LCHSCommutatorScaling.QuadraticNormalFormModel
import Mathlib.Tactic
/-!
# Local Quadratic Normal Form and Computational-Basis Coercivity Proofs

This module formalizes Proposition `prop:uniform-quadratic-normal-form` and Lemma
`lem:local-first-field-rotation` from
`general_graph_normal_form.tex`
(lines 24–175):

1. **First-Order Star Gauge Cancellation & Diagonal Weight Structure**:
   - `star_gauge_cancellation_identity`: `[A, 2TL] = -ω V` cancels the linear `O(ω)` term and
     leaves `Q₂ = H₂ - (1 / 2) [S₁, V]`.
   - `hyperbolicDiagonalWeight_common_denom`, `hyperbolicDiagonalWeight_odd`:
     common-denominator formula and oddness `d(T, -δ) = -d(T, δ)`.
   - `hyperbolicDiagonalWeight_lower_bound_neg`: for `0 ≤ T` and `δ < 0`,
     `d(T, δ) ≥ 2 T / δ = -2 T / |δ|` (hence `d(T, δ) ≥ -2 T` for `δ ≤ -1` and
     `d(T, δ) ≥ -T` for even negative shifts `δ ≤ -2`).
   - `cubicJetSurrogateWeight_pos`, `padeDiagonalWeightLowerBound_pos`,
     `padeDiagonalWeightLowerBound_le_of_tanh_bound`: positivity and Padé lower bound for `δ > 0`.
2. **Degree-Independent Computational-Basis Diagonal Coercivity on General Graphs**:
   - `vertexCutShift_ge_one_of_eq_zero`: `c(j) = 0 ∧ deg(j) ≥ 1 → δ(j) ≥ 1`.
   - `card_frustrated_vertices_le_two_mul_cut`: at most `2 D_x` vertices meet a cut edge, and
     at least `N - 2 D_x` vertices meet no cut edge.
   - `sum_vertex_weights_lower_bound`, `sum_vertex_weights_four_T_lower_bound`:
     universal degree-independent diagonal lower bounds
     `∑ j, w(j) ≥ (N - 2 D_x) d_* - 2 T_neg D_x = N d_* - 2 (d_* + T_neg) D_x ≥ N d_* - 4 T D_x`.
3. **Oriented Off-Diagonal Two-Flip Cauchy–Schwarz Bound & Uniform Quadratic Coercivity**:
   - `two_mul_abs_mul_le_sq_add_sq`: elementary Cauchy–Schwarz inequality `2 |u| |v| ≤ u² + v²`.
   - `uniform_quadratic_normal_form_coercivity`: proves
     `2 T ⟨D⟩ + ω² (N d_* - (4 T + 2 Δ α_{Δ,T}) ⟨D⟩) ≥ d_* N ω² + T ⟨D⟩ ≥ (d_* / 2) N ω² + T ⟨D⟩`
     whenever `(4 T + 2 Δ α_{Δ,T}) ω² ≤ T`, and exact reduction to `N d_* ω²` on `ker L` (`⟨D⟩ = 0`).
   - `young_offDiag_quadratic_bound` and `uniform_quadratic_normal_form_young_coercivity`:
     proves Eq. `eq:uniform-quadratic-coercivity` (`(d_* / 2) N ω² + 2 T ⟨D⟩` lower bound) under
     `ω² ≤ 1 / 4` and `(B_*² / (4 T)) ω² ≤ d_* / 2`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.QuadraticNormalForm

open scoped BigOperators

/-! ## Section 1: First-Order Star Gauge Cancellation & Diagonal Weight Structure -/

/-- Algebraic star-gauge cancellation identity (`general_graph_normal_form.tex`,
Lemma `lem:local-first-field-rotation` and Eq. `eq:fixed-volume-normal-form-jet`):
choosing `A = i ω S₁` so that `[A, 2 T L] = -ω V` and `[A, V] = -ω [S₁, V]` makes the linear
residual `starGaugeLinearResidual ω V (-ω * V)` vanish identically and reduces the second-order
rotated expansion `2 T L + (ω V + [A, 2 T L]) + ω² H₂ + (1 / 2) [A, 2 ω V + [A, 2 T L]]`
to `2 T L + ω² Q₂` with `Q₂ = starGaugeSecondOrderCoeff H₂ comm_S1_V`. -/
theorem star_gauge_cancellation_identity (T L ω V H_2 comm_S1_V : ℝ) :
    starGaugeLinearResidual ω V (-ω * V) = 0 ∧
    2 * T * L + (ω * V + (-ω * V)) + ω ^ 2 * H_2 + (1 / 2) * (-ω ^ 2 * comm_S1_V) =
      2 * T * L + ω ^ 2 * starGaugeSecondOrderCoeff H_2 comm_S1_V := by
  unfold starGaugeLinearResidual starGaugeSecondOrderCoeff
  constructor <;> ring

/-- Common-denominator representation of `hyperbolicDiagonalWeight T δ` for `δ ≠ 0`:
`d(T, δ) = (2 T δ cosh(T δ / 2) - 4 sinh(T δ / 2)) / (δ² cosh(T δ / 2))`. -/
theorem hyperbolicDiagonalWeight_common_denom (T : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    hyperbolicDiagonalWeight T δ =
      (2 * T * δ * Real.cosh (T * δ / 2) - 4 * Real.sinh (T * δ / 2)) /
        (δ ^ 2 * Real.cosh (T * δ / 2)) := by
  unfold hyperbolicDiagonalWeight
  rw [if_neg hδ]
  have hcosh : Real.cosh (T * δ / 2) ≠ 0 := (Real.cosh_pos (T * δ / 2)).ne'
  field_simp [hδ, hcosh]

/-- `hyperbolicDiagonalWeight T δ` is an odd function of `δ` (`general_graph_normal_form.tex`,
line 134): `d(T, -δ) = -d(T, δ)`. -/
theorem hyperbolicDiagonalWeight_odd (T δ : ℝ) :
    hyperbolicDiagonalWeight T (-δ) = -hyperbolicDiagonalWeight T δ := by
  unfold hyperbolicDiagonalWeight
  by_cases hδ : δ = 0
  · subst hδ
    simp
  · have hneg : -δ ≠ 0 := neg_ne_zero.mpr hδ
    rw [if_neg hneg, if_neg hδ]
    have harg : T * -δ / 2 = -(T * δ / 2) := by ring
    rw [harg, Real.sinh_neg, Real.cosh_neg]
    ring

/-- For `0 ≤ T` and `δ < 0`, `hyperbolicDiagonalWeight T δ` satisfies the unconditional lower
bound `d(T, δ) ≥ 2 T / δ = -2 T / |δ|`. Consequently:
- if `δ ≤ -1`, `d(T, δ) ≥ -2 T`, and
- if `δ ≤ -2` (all negative even integer shifts `δ = 2 j` with `j ≤ -1`, line 134),
  `d(T, δ) ≥ -T`. -/
theorem hyperbolicDiagonalWeight_lower_bound_neg {T δ : ℝ}
    (hT : 0 ≤ T) (hδ : δ < 0) :
    -2 * T / |δ| ≤ hyperbolicDiagonalWeight T δ ∧
    (δ ≤ -1 → -2 * T ≤ hyperbolicDiagonalWeight T δ) ∧
    (δ ≤ -2 → -T ≤ hyperbolicDiagonalWeight T δ) := by
  unfold hyperbolicDiagonalWeight
  rw [if_neg hδ.ne, abs_of_neg hδ]
  set u := T * δ / 2
  have hu : u ≤ 0 := by
    dsimp [u]
    nlinarith
  have hsinh_nonpos : Real.sinh u ≤ 0 := by
    rw [Real.sinh_eq]
    have hexp : Real.exp u ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hdiv_nonpos : Real.sinh u / Real.cosh u ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hsinh_nonpos hcosh_pos.le
  have h4_pos : 0 ≤ 4 / δ ^ 2 := by positivity
  have hterm_nonpos : (4 / δ ^ 2) * (Real.sinh u / Real.cosh u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h4_pos hdiv_nonpos
  have hbase : -2 * T / -δ ≤ 2 * T / δ - (4 / δ ^ 2) * (Real.sinh u / Real.cosh u) := by
    have heq : -2 * T / -δ = 2 * T / δ := by ring
    linarith
  refine ⟨hbase, ?_, ?_⟩
  · intro hδ1
    have hneg_ge1 : 1 ≤ -δ := by linarith
    have hdiv1 : 2 * T / (-δ) ≤ 2 * T := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have heq : -2 * T / -δ = -(2 * T / (-δ)) := by ring
    linarith
  · intro hδ2
    have hneg_ge2 : 2 ≤ -δ := by linarith
    have hdiv2 : 2 * T / (-δ) ≤ T := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have heq : -2 * T / -δ = -(2 * T / (-δ)) := by ring
    linarith

/-- Strict positivity and oddness of the cubic-jet surrogate `cubicJetSurrogateWeight T δ`
and Padé lower bound `padeDiagonalWeightLowerBound T δ` for `T > 0` and `δ > 0`. -/
theorem cubicJet_and_pade_surrogate_pos {T δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) :
    0 < cubicJetSurrogateWeight T δ ∧
    0 < padeDiagonalWeightLowerBound T δ ∧
    cubicJetSurrogateWeight T (-δ) = -cubicJetSurrogateWeight T δ ∧
    padeDiagonalWeightLowerBound T (-δ) = -padeDiagonalWeightLowerBound T δ := by
  unfold cubicJetSurrogateWeight padeDiagonalWeightLowerBound
  have hcosh : 0 < Real.cosh (T * δ / 2) := Real.cosh_pos (T * δ / 2)
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · have harg : T * -δ / 2 = -(T * δ / 2) := by ring
    rw [harg, Real.cosh_neg]
    ring
  · ring

/-- When `tanh(T δ / 2)` satisfies the Padé upper bound
`sinh(T δ / 2) / cosh(T δ / 2) ≤ (T δ / 2) / (1 + (T δ / 2)² / 3)` for `T > 0, δ > 0`,
`hyperbolicDiagonalWeight T δ` is bounded below by `padeDiagonalWeightLowerBound T δ > 0`. -/
theorem padeDiagonalWeightLowerBound_le_of_tanh_bound {T δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ)
    (htanh : Real.sinh (T * δ / 2) / Real.cosh (T * δ / 2) ≤
      (T * δ / 2) / (1 + (T * δ / 2) ^ 2 / 3)) :
    padeDiagonalWeightLowerBound T δ ≤ hyperbolicDiagonalWeight T δ := by
  unfold hyperbolicDiagonalWeight padeDiagonalWeightLowerBound
  rw [if_neg hδ.ne']
  have h4_pos : 0 ≤ 4 / δ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left htanh h4_pos
  have hden : 0 < 1 + (T * δ / 2) ^ 2 / 3 := by positivity
  have hden2 : 0 < 6 + T ^ 2 * δ ^ 2 / 2 := by positivity
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have halg :
      2 * T / δ - (4 / δ ^ 2) * ((T * δ / 2) / (1 + (T * δ / 2) ^ 2 / 3)) =
        (T ^ 3 * δ) / (6 + T ^ 2 * δ ^ 2 / 2) := by
    field_simp [hδ_ne, hden.ne', hden2.ne']
    ring
  linarith

/-! ## Section 2: Degree-Independent Computational-Basis Diagonal Coercivity on General Graphs -/

/-- Whenever vertex `j` has no incident frustrated edges (`c = 0`) and degree `deg ≥ 1`,
its cut shift `δ(j) = deg - 2 c` satisfies `δ(j) ≥ 1`. -/
theorem vertexCutShift_ge_one_of_eq_zero {deg c : ℕ}
    (hdeg : 1 ≤ deg) (hc : c = 0) :
    (1 : ℤ) ≤ vertexCutShift deg c := by
  unfold vertexCutShift
  omega

/-- Subset of vertices meeting no cut edge (`c j = 0`). -/
def unfrustratedVertices {V : Type*} [Fintype V] (c : V → ℕ) : Finset V :=
  Finset.univ.filter (fun j => c j = 0)

/-- Subset of vertices meeting at least one cut edge (`1 ≤ c j`). -/
def frustratedVertices {V : Type*} [Fintype V] (c : V → ℕ) : Finset V :=
  Finset.univ.filter (fun j => 1 ≤ c j)

/-- Handshake bound on frustrated vertices (`general_graph_normal_form.tex`, line 136):
if `∑ j : V, c j = 2 * D_x`, then at most `2 * D_x` vertices have `c j ≥ 1`, and the
unfrustrated and frustrated vertex sets partition `V`. -/
theorem card_frustrated_vertices_le_two_mul_cut {V : Type*} [Fintype V]
    (c : V → ℕ) (D_x : ℕ) (h_handshake : ∑ j : V, c j = 2 * D_x) :
    (frustratedVertices c).card ≤ 2 * D_x ∧
    (unfrustratedVertices c).card + (frustratedVertices c).card = Fintype.card V ∧
    (Fintype.card V : ℝ) - 2 * (D_x : ℝ) ≤ ((unfrustratedVertices c).card : ℝ) := by
  have hcard_le_sum : (frustratedVertices c).card ≤ ∑ j : V, c j := by
    unfold frustratedVertices
    calc
      (Finset.univ.filter (fun j => 1 ≤ c j)).card
        = ∑ _j ∈ Finset.univ.filter (fun j => 1 ≤ c j), 1 := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => 1 ≤ c j), c j := by
          apply Finset.sum_le_sum
          intro j hj
          exact (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Finset.univ, c j :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hcard_le : (frustratedVertices c).card ≤ 2 * D_x := by
    omega
  have hfilter_eq :
      frustratedVertices c = Finset.univ.filter (fun j => ¬(c j = 0)) := by
    unfold frustratedVertices
    ext j
    simp [Nat.one_le_iff_ne_zero]
  have hpart : (unfrustratedVertices c).card + (frustratedVertices c).card = Fintype.card V := by
    unfold unfrustratedVertices
    rw [hfilter_eq, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun j : V => c j = 0)
  have hreal_part :
      ((unfrustratedVertices c).card : ℝ) + ((frustratedVertices c).card : ℝ) =
        (Fintype.card V : ℝ) := by
    exact_mod_cast hpart
  have hreal_le : ((frustratedVertices c).card : ℝ) ≤ 2 * (D_x : ℝ) := by
    exact_mod_cast hcard_le
  refine ⟨hcard_le, hpart, by linarith⟩

/-- Universal degree-independent computational-basis diagonal lower bound
(`general_graph_normal_form.tex`, lines 135–137):
if `∑ j, c j = 2 D_x`, `w j ≥ d_*` whenever `c j = 0`, and `w j ≥ -T_neg` whenever `c j ≥ 1`
(with `0 ≤ d_*` and `0 ≤ T_neg`), then
`∑ j, w j ≥ (N - 2 D_x) d_* - 2 T_neg D_x = N d_* - 2 (d_* + T_neg) D_x`. -/
theorem sum_vertex_weights_lower_bound {V : Type*} [Fintype V]
    (c : V → ℕ) (w : V → ℝ) (D_x : ℕ) {d_star T_neg : ℝ}
    (hd : 0 ≤ d_star) (hT : 0 ≤ T_neg)
    (h_handshake : ∑ j : V, c j = 2 * D_x)
    (hw_pos : ∀ j : V, c j = 0 → d_star ≤ w j)
    (hw_neg : ∀ j : V, 1 ≤ c j → -T_neg ≤ w j) :
    ((Fintype.card V : ℝ) - 2 * (D_x : ℝ)) * d_star - 2 * T_neg * (D_x : ℝ) =
      diagonalWeightLowerBound (Fintype.card V) d_star T_neg (D_x : ℝ) ∧
    diagonalWeightLowerBound (Fintype.card V) d_star T_neg (D_x : ℝ) ≤ ∑ j : V, w j := by
  have hid :
      ((Fintype.card V : ℝ) - 2 * (D_x : ℝ)) * d_star - 2 * T_neg * (D_x : ℝ) =
        diagonalWeightLowerBound (Fintype.card V) d_star T_neg (D_x : ℝ) := by
    unfold diagonalWeightLowerBound
    ring
  refine ⟨hid, ?_⟩
  obtain ⟨hcard_le, hpart, _⟩ := card_frustrated_vertices_le_two_mul_cut c D_x h_handshake
  have hfilter_eq :
      frustratedVertices c = Finset.univ.filter (fun j => ¬(c j = 0)) := by
    unfold frustratedVertices
    ext j
    simp [Nat.one_le_iff_ne_zero]
  have hsum_split :
      (∑ j : V, w j) =
        (∑ j ∈ unfrustratedVertices c, w j) + (∑ j ∈ frustratedVertices c, w j) := by
    unfold unfrustratedVertices
    rw [hfilter_eq, Finset.sum_filter_add_sum_filter_not]
  have hsum_pos :
      ((unfrustratedVertices c).card : ℝ) * d_star ≤ ∑ j ∈ unfrustratedVertices c, w j := by
    calc
      ((unfrustratedVertices c).card : ℝ) * d_star
        = ∑ _j ∈ unfrustratedVertices c, d_star := by simp
      _ ≤ ∑ j ∈ unfrustratedVertices c, w j := by
          apply Finset.sum_le_sum
          intro j hj
          exact hw_pos j (Finset.mem_filter.mp hj).2
  have hsum_neg :
      ((frustratedVertices c).card : ℝ) * (-T_neg) ≤ ∑ j ∈ frustratedVertices c, w j := by
    calc
      ((frustratedVertices c).card : ℝ) * (-T_neg)
        = ∑ _j ∈ frustratedVertices c, (-T_neg) := by simp
      _ ≤ ∑ j ∈ frustratedVertices c, w j := by
          apply Finset.sum_le_sum
          intro j hj
          exact hw_neg j (Finset.mem_filter.mp hj).2
  have hreal_part :
      ((unfrustratedVertices c).card : ℝ) =
        (Fintype.card V : ℝ) - ((frustratedVertices c).card : ℝ) := by
    have hcast :
        ((unfrustratedVertices c).card : ℝ) + ((frustratedVertices c).card : ℝ) =
          (Fintype.card V : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hreal_le : ((frustratedVertices c).card : ℝ) ≤ 2 * (D_x : ℝ) := by
    exact_mod_cast hcard_le
  unfold diagonalWeightLowerBound
  rw [hsum_split]
  have hcomb :
      (Fintype.card V : ℝ) * d_star - 2 * (d_star + T_neg) * (D_x : ℝ) ≤
        ((unfrustratedVertices c).card : ℝ) * d_star +
          ((frustratedVertices c).card : ℝ) * (-T_neg) := by
    rw [hreal_part]
    nlinarith
  linarith

/-- Specialization to `d_* ≤ T_neg = T` (`general_graph_normal_form.tex`, line 137):
`∑ j, w j ≥ N d_* - 4 T D_x`. -/
theorem sum_vertex_weights_four_T_lower_bound {V : Type*} [Fintype V]
    (c : V → ℕ) (w : V → ℝ) (D_x : ℕ) {d_star T : ℝ}
    (hd : 0 ≤ d_star) (hdT : d_star ≤ T)
    (h_handshake : ∑ j : V, c j = 2 * D_x)
    (hw_pos : ∀ j : V, c j = 0 → d_star ≤ w j)
    (hw_neg : ∀ j : V, 1 ≤ c j → -T ≤ w j) :
    diagonalWeightFourTBound (Fintype.card V) d_star T (D_x : ℝ) ≤ ∑ j : V, w j := by
  have hT : 0 ≤ T := le_trans hd hdT
  have hlow := (sum_vertex_weights_lower_bound c w D_x hd hT h_handshake hw_pos hw_neg).2
  have h4T :
      diagonalWeightFourTBound (Fintype.card V) d_star T (D_x : ℝ) ≤
        diagonalWeightLowerBound (Fintype.card V) d_star T (D_x : ℝ) := by
    unfold diagonalWeightFourTBound diagonalWeightLowerBound
    have hDx : 0 ≤ (D_x : ℝ) := Nat.cast_nonneg D_x
    nlinarith
  exact h4T.trans hlow

/-! ## Section 3: Oriented Off-Diagonal Two-Flip Cauchy–Schwarz Bound & Uniform Coercivity -/

/-- Elementary two-flip Cauchy–Schwarz inequality `2 |u| |v| ≤ u² + v²`. -/
theorem two_mul_abs_mul_le_sq_add_sq (u v : ℝ) :
    2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by
  nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]

/-- Oriented two-flip off-diagonal bound: if each vertex `j` has at most `Δ` incident
two-flip paths of weight `α_{Δ,T}` and `∑ j, c j = 2 D_x`, the off-diagonal form is bounded
by `2 Δ α_{Δ,T} D_x`. -/
theorem oriented_two_flip_offDiag_bound {V : Type*} [Fintype V]
    (c : V → ℕ) (D_x : ℕ) {Δ α_ΔT offDiagAbs : ℝ}
    (h_handshake : ∑ j : V, c j = 2 * D_x)
    (hoff : offDiagAbs ≤ Δ * α_ΔT * (∑ j : V, (c j : ℝ))) :
    offDiagAbs ≤ 2 * Δ * α_ΔT * (D_x : ℝ) := by
  have hcast : (∑ j : V, (c j : ℝ)) = 2 * (D_x : ℝ) := by
    exact_mod_cast h_handshake
  rw [hcast] at hoff
  linarith

/-- Uniform quadratic normal-form coercivity:
combining unperturbed dissipation `2 T ⟨D⟩`, diagonal quadratic weight
`diagForm ≥ N d_* - 4 T ⟨D⟩`, and off-diagonal bound `|offDiagForm| ≤ 2 Δ α_{Δ,T} ⟨D⟩`:
1. whenever `(4 T + 2 Δ α_{Δ,T}) ω² ≤ T`, we have
   `2 T ⟨D⟩ + ω² (diagForm + offDiagForm) ≥ quadraticNormalFormLowerBound N T d_* Δ α_{Δ,T} ω ⟨D⟩ ≥ d_* N ω² + T ⟨D⟩ ≥ (d_* / 2) N ω² + T ⟨D⟩`,
2. on the monochromatic ground space `⟨D⟩ = 0` (`ker L`) where `diagForm = N d_*` and
   `offDiagForm = 0`, the quadratic normal form equals `N d_* ω²` identically. -/
theorem uniform_quadratic_normal_form_coercivity
    (N : ℕ) {T d_star Δ α_ΔT ω D_exp diagForm offDiagForm : ℝ}
    (hd : 0 ≤ d_star) (hD : 0 ≤ D_exp)
    (hdiag : (N : ℝ) * d_star - 4 * T * D_exp ≤ diagForm)
    (hoff : |offDiagForm| ≤ 2 * Δ * α_ΔT * D_exp)
    (hω : (4 * T + 2 * Δ * α_ΔT) * ω ^ 2 ≤ T) :
    quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp ≤
      2 * T * D_exp + ω ^ 2 * (diagForm + offDiagForm) ∧
    d_star * (N : ℝ) * ω ^ 2 + T * D_exp ≤
      quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp ∧
    (d_star / 2) * (N : ℝ) * ω ^ 2 + T * D_exp ≤
      quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp ∧
    quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω 0 = (N : ℝ) * d_star * ω ^ 2 := by
  have hoff_low : -(2 * Δ * α_ΔT * D_exp) ≤ offDiagForm := (abs_le.mp hoff).1
  have hsum_low :
      (N : ℝ) * d_star - (4 * T + 2 * Δ * α_ΔT) * D_exp ≤ diagForm + offDiagForm := by
    linarith
  have hω2_nonneg : 0 ≤ ω ^ 2 := sq_nonneg ω
  have hstep1 :
      quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp ≤
        2 * T * D_exp + ω ^ 2 * (diagForm + offDiagForm) := by
    unfold quadraticNormalFormLowerBound
    have hmul := mul_le_mul_of_nonneg_left hsum_low hω2_nonneg
    linarith
  have hstep2 :
      d_star * (N : ℝ) * ω ^ 2 + T * D_exp ≤
        quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp := by
    unfold quadraticNormalFormLowerBound
    have hmul := mul_le_mul_of_nonneg_right hω hD
    nlinarith
  have hstep3 :
      (d_star / 2) * (N : ℝ) * ω ^ 2 + T * D_exp ≤
        quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp := by
    have hNω : 0 ≤ (N : ℝ) * ω ^ 2 := by positivity
    have hhalf : (d_star / 2) * (N : ℝ) * ω ^ 2 ≤ d_star * (N : ℝ) * ω ^ 2 := by
      nlinarith
    linarith
  have hzero :
      quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω 0 = (N : ℝ) * d_star * ω ^ 2 := by
    unfold quadraticNormalFormLowerBound
    ring
  exact ⟨hstep1, hstep2, hstep3, hzero⟩

/-- Young's inequality bound on the oriented off-diagonal quadratic form
(`general_graph_normal_form.tex`, lines 166–172):
for `0 < T` and `0 ≤ D_exp`,
`ω² * (B_* * √N * √D_exp) ≤ T * D_exp + (B_*² / (4 T)) * N * ω⁴`. -/
theorem young_offDiag_quadratic_bound (N : ℕ) {T B_star ω D_exp : ℝ}
    (hT : 0 < T) (hD : 0 ≤ D_exp) :
    ω ^ 2 * (B_star * Real.sqrt (N : ℝ) * Real.sqrt D_exp) ≤
      T * D_exp + (B_star ^ 2 / (4 * T)) * (N : ℝ) * ω ^ 4 := by
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsqT : (Real.sqrt T) ^ 2 = T := Real.sq_sqrt hT.le
  have hsqD : (Real.sqrt D_exp) ^ 2 = D_exp := Real.sq_sqrt hD
  have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have h_nonneg :
      0 ≤ (Real.sqrt T * Real.sqrt D_exp -
            (B_star / (2 * Real.sqrt T)) * Real.sqrt (N : ℝ) * ω ^ 2) ^ 2 :=
    sq_nonneg _
  have hexpand :
      (Real.sqrt T * Real.sqrt D_exp -
          (B_star / (2 * Real.sqrt T)) * Real.sqrt (N : ℝ) * ω ^ 2) ^ 2 =
        T * D_exp + (B_star ^ 2 / (4 * T)) * (N : ℝ) * ω ^ 4 -
          ω ^ 2 * (B_star * Real.sqrt (N : ℝ) * Real.sqrt D_exp) := by
    calc
      (Real.sqrt T * Real.sqrt D_exp -
          (B_star / (2 * Real.sqrt T)) * Real.sqrt (N : ℝ) * ω ^ 2) ^ 2
        = (Real.sqrt T) ^ 2 * (Real.sqrt D_exp) ^ 2 +
            (B_star ^ 2 / (4 * (Real.sqrt T) ^ 2)) * (Real.sqrt (N : ℝ)) ^ 2 * ω ^ 4 -
            (Real.sqrt T / Real.sqrt T) * ω ^ 2 *
              (B_star * Real.sqrt (N : ℝ) * Real.sqrt D_exp) := by ring
      _ = T * D_exp + (B_star ^ 2 / (4 * T)) * (N : ℝ) * ω ^ 4 -
            ω ^ 2 * (B_star * Real.sqrt (N : ℝ) * Real.sqrt D_exp) := by
          rw [hsqT, hsqD, hsqN, div_self hsqrtT_ne, one_mul]
  linarith

/-- Proposition `prop:uniform-quadratic-normal-form`, Eq. `eq:uniform-quadratic-coercivity`
(`general_graph_normal_form.tex`, lines 92–96 and 169–174):
when `0 < T`, `0 ≤ D_exp`, `ω² ≤ 1 / 4`, and `(B_*² / (4 T)) * ω² ≤ d_* / 2`, the Young
lower bound `quadraticNormalFormYoungBound N T d_star B_star ω D_exp` dominates
`(d_* / 2) * N * ω² + 2 * T * D_exp`. -/
theorem uniform_quadratic_normal_form_young_coercivity
    (N : ℕ) {T d_star B_star ω D_exp : ℝ}
    (hT : 0 < T) (hD : 0 ≤ D_exp)
    (hω_quarter : ω ^ 2 ≤ 1 / 4)
    (hω_B : (B_star ^ 2 / (4 * T)) * ω ^ 2 ≤ d_star / 2) :
    (d_star / 2) * (N : ℝ) * ω ^ 2 + 2 * T * D_exp ≤
      quadraticNormalFormYoungBound N T d_star B_star ω D_exp := by
  unfold quadraticNormalFormYoungBound
  have hNω2 : 0 ≤ (N : ℝ) * ω ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg ω)
  have hTD : 0 ≤ T * D_exp := mul_nonneg hT.le hD
  have h1 := mul_le_mul_of_nonneg_right hω_B hNω2
  have h2 := mul_le_mul_of_nonneg_right hω_quarter (by positivity : 0 ≤ 4 * T * D_exp)
  linarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling.QuadraticNormalForm

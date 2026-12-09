import QuantumAlgorithmResearch.LCHSCommutatorScaling.QuadraticNormalForm
/-!
# Local Quadratic Normal Form and Computational-Basis Coercivity Regression Tests

Independently restated literal specifications, concrete numerical consumers, and axiom
audits for `QuadraticNormalFormModel.lean` and `QuadraticNormalForm.lean`
(Proposition `prop:uniform-quadratic-normal-form` and Lemma `lem:local-first-field-rotation` of
`general_graph_normal_form.tex`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSQuadraticNormalFormRegression

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.QuadraticNormalForm

/-! ## Section 1: Independently Restated Specifications -/

/-- Literal specification of Section 1:
first-order star-gauge cancellation, common-denominator representation and oddness of
`hyperbolicDiagonalWeight T δ`, unconditional lower bounds for `δ < 0`, and positivity/oddness
of the cubic-jet and Padé surrogates for `T > 0, δ > 0`. -/
def StarGaugeAndDiagonalWeightSpec : Prop :=
  (∀ T L ω V H_2 comm_S1_V : ℝ,
    starGaugeLinearResidual ω V (-ω * V) = 0 ∧
    2 * T * L + (ω * V + (-ω * V)) + ω ^ 2 * H_2 + (1 / 2) * (-ω ^ 2 * comm_S1_V) =
      2 * T * L + ω ^ 2 * starGaugeSecondOrderCoeff H_2 comm_S1_V) ∧
  (∀ T δ : ℝ, δ ≠ 0 →
    hyperbolicDiagonalWeight T δ =
      (2 * T * δ * Real.cosh (T * δ / 2) - 4 * Real.sinh (T * δ / 2)) /
        (δ ^ 2 * Real.cosh (T * δ / 2))) ∧
  (∀ T δ : ℝ, hyperbolicDiagonalWeight T (-δ) = -hyperbolicDiagonalWeight T δ) ∧
  (∀ T δ : ℝ, 0 ≤ T → δ < 0 →
    -2 * T / |δ| ≤ hyperbolicDiagonalWeight T δ ∧
    (δ ≤ -1 → -2 * T ≤ hyperbolicDiagonalWeight T δ) ∧
    (δ ≤ -2 → -T ≤ hyperbolicDiagonalWeight T δ)) ∧
  (∀ T δ : ℝ, 0 < T → 0 < δ →
    0 < cubicJetSurrogateWeight T δ ∧
    0 < padeDiagonalWeightLowerBound T δ ∧
    cubicJetSurrogateWeight T (-δ) = -cubicJetSurrogateWeight T δ ∧
    padeDiagonalWeightLowerBound T (-δ) = -padeDiagonalWeightLowerBound T δ)

theorem starGaugeAndDiagonalWeightSpec_holds : StarGaugeAndDiagonalWeightSpec :=
  ⟨star_gauge_cancellation_identity,
   fun T _ hδ => hyperbolicDiagonalWeight_common_denom T hδ,
   hyperbolicDiagonalWeight_odd,
   fun _ _ hT hδ => hyperbolicDiagonalWeight_lower_bound_neg hT hδ,
   fun _ _ hT hδ => cubicJet_and_pade_surrogate_pos hT hδ⟩

/-- Literal specification of Section 2:
cut-shift positivity at `c = 0`, handshake bound on frustrated vertices, and universal
degree-independent computational-basis diagonal weight lower bounds on `Fin 4`. -/
def ComputationalBasisDiagonalCoercivitySpec : Prop :=
  (∀ deg : ℕ, 1 ≤ deg → (1 : ℤ) ≤ vertexCutShift deg 0) ∧
  (∀ (c : Fin 4 → ℕ) (D_x : ℕ), ∑ j : Fin 4, c j = 2 * D_x →
    (frustratedVertices c).card ≤ 2 * D_x ∧
    (unfrustratedVertices c).card + (frustratedVertices c).card = 4 ∧
    (4 : ℝ) - 2 * (D_x : ℝ) ≤ ((unfrustratedVertices c).card : ℝ)) ∧
  (∀ (c : Fin 4 → ℕ) (w : Fin 4 → ℝ) (D_x : ℕ) (d_star T : ℝ),
    0 ≤ d_star → d_star ≤ T →
    ∑ j : Fin 4, c j = 2 * D_x →
    (∀ j : Fin 4, c j = 0 → d_star ≤ w j) →
    (∀ j : Fin 4, 1 ≤ c j → -T ≤ w j) →
    diagonalWeightLowerBound 4 d_star T (D_x : ℝ) ≤ ∑ j : Fin 4, w j ∧
    diagonalWeightFourTBound 4 d_star T (D_x : ℝ) ≤ ∑ j : Fin 4, w j)

theorem computationalBasisDiagonalCoercivitySpec_holds :
    ComputationalBasisDiagonalCoercivitySpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro deg hdeg
    exact vertexCutShift_ge_one_of_eq_zero hdeg rfl
  · intro c D_x h_handshake
    simpa using card_frustrated_vertices_le_two_mul_cut c D_x h_handshake
  · intro c w D_x d_star T hd hdT h_handshake hw_pos hw_neg
    have hT : 0 ≤ T := le_trans hd hdT
    have h1 := (sum_vertex_weights_lower_bound c w D_x hd hT h_handshake hw_pos hw_neg).2
    have h2 := sum_vertex_weights_four_T_lower_bound c w D_x hd hdT h_handshake hw_pos hw_neg
    simpa using And.intro h1 h2

/-- Literal specification of Section 3 (Proposition `prop:uniform-quadratic-normal-form`):
two-flip Cauchy–Schwarz inequality, uniform quadratic normal-form coercivity, ground-state
identity at `⟨D⟩ = 0`, and Young-inequality coercivity. -/
def UniformQuadraticNormalFormCoercivitySpec : Prop :=
  (∀ u v : ℝ, 2 * |u| * |v| ≤ u ^ 2 + v ^ 2) ∧
  (∀ (N : ℕ) (T d_star Δ α_ΔT ω D_exp diagForm offDiagForm : ℝ),
    0 ≤ d_star → 0 ≤ D_exp →
    (N : ℝ) * d_star - 4 * T * D_exp ≤ diagForm →
    |offDiagForm| ≤ 2 * Δ * α_ΔT * D_exp →
    (4 * T + 2 * Δ * α_ΔT) * ω ^ 2 ≤ T →
    quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp ≤
      2 * T * D_exp + ω ^ 2 * (diagForm + offDiagForm) ∧
    d_star * (N : ℝ) * ω ^ 2 + T * D_exp ≤
      quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp ∧
    (d_star / 2) * (N : ℝ) * ω ^ 2 + T * D_exp ≤
      quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω D_exp ∧
    quadraticNormalFormLowerBound N T d_star Δ α_ΔT ω 0 = (N : ℝ) * d_star * ω ^ 2) ∧
  (∀ (N : ℕ) (T d_star B_star ω D_exp : ℝ),
    0 < T → 0 ≤ D_exp → ω ^ 2 ≤ 1 / 4 →
    (B_star ^ 2 / (4 * T)) * ω ^ 2 ≤ d_star / 2 →
    (d_star / 2) * (N : ℝ) * ω ^ 2 + 2 * T * D_exp ≤
      quadraticNormalFormYoungBound N T d_star B_star ω D_exp)

theorem uniformQuadraticNormalFormCoercivitySpec_holds :
    UniformQuadraticNormalFormCoercivitySpec :=
  ⟨two_mul_abs_mul_le_sq_add_sq,
   fun N _ _ _ _ _ _ _ _ hd hD hdiag hoff hω =>
     uniform_quadratic_normal_form_coercivity N hd hD hdiag hoff hω,
   fun N _ _ _ _ _ hT hD hω1 hωB =>
     uniform_quadratic_normal_form_young_coercivity N hT hD hω1 hωB⟩

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete diagonal weight & Padé surrogate consumer at `T = 1, δ = 2` and `δ = -2`:
`hyperbolicDiagonalWeight 1 (-2) = -hyperbolicDiagonalWeight 1 2`,
`-1 ≤ hyperbolicDiagonalWeight 1 (-2)`, and `padeDiagonalWeightLowerBound 1 2 = 1 / 4`. -/
theorem concrete_diagonal_weight_and_pade_consumer :
    hyperbolicDiagonalWeight 1 (-2) = -hyperbolicDiagonalWeight 1 2 ∧
    -(1 : ℝ) ≤ hyperbolicDiagonalWeight 1 (-2) ∧
    padeDiagonalWeightLowerBound 1 2 = 1 / 4 ∧
    0 < cubicJetSurrogateWeight 1 2 := by
  have hodd := hyperbolicDiagonalWeight_odd 1 2
  have hneg := (hyperbolicDiagonalWeight_lower_bound_neg
    (T := 1) (δ := -2) (by norm_num) (by norm_num)).2.2 (by norm_num)
  have hpade : padeDiagonalWeightLowerBound 1 2 = 1 / 4 := by
    unfold padeDiagonalWeightLowerBound
    norm_num
  have hcubic := (cubicJet_and_pade_surrogate_pos (T := 1) (δ := 2) (by norm_num) (by norm_num)).1
  exact ⟨hodd, hneg, hpade, hcubic⟩

/-- Concrete 4-vertex configuration on `Fin 4` with frustrated-edge counts `c = ![1, 1, 0, 0]`
(`D_x = 1`, `∑ j, c j = 2`) and vertex weights `w = ![-1, -1, 1 / 4, 1 / 4]` (`d_* = 1 / 4, T = 1`). -/
def sampleCutCounts : Fin 4 → ℕ := ![1, 1, 0, 0]

noncomputable def sampleVertexWeights : Fin 4 → ℝ := ![-1, -1, 1 / 4, 1 / 4]

theorem concrete_four_vertex_diagonal_coercivity_consumer :
    ∑ j : Fin 4, sampleCutCounts j = 2 * 1 ∧
    (frustratedVertices sampleCutCounts).card ≤ 2 ∧
    diagonalWeightLowerBound (Fintype.card (Fin 4)) (1 / 4) 1 (1 : ℝ) ≤
      ∑ j : Fin 4, sampleVertexWeights j ∧
    diagonalWeightFourTBound (Fintype.card (Fin 4)) (1 / 4) 1 (1 : ℝ) ≤
      ∑ j : Fin 4, sampleVertexWeights j := by
  have h_handshake : ∑ j : Fin 4, sampleCutCounts j = 2 * 1 := by decide
  have hcard := (card_frustrated_vertices_le_two_mul_cut sampleCutCounts 1 h_handshake).1
  have hw_pos : ∀ j : Fin 4, sampleCutCounts j = 0 → (1 / 4 : ℝ) ≤ sampleVertexWeights j := by
    intro j hj
    fin_cases j <;> simp [sampleCutCounts, sampleVertexWeights] at hj ⊢
  have hw_neg : ∀ j : Fin 4, 1 ≤ sampleCutCounts j → -(1 : ℝ) ≤ sampleVertexWeights j := by
    intro j hj
    fin_cases j <;> simp [sampleCutCounts, sampleVertexWeights] at hj ⊢
  have hlow := (sum_vertex_weights_lower_bound sampleCutCounts sampleVertexWeights 1
    (by norm_num) (by norm_num) h_handshake hw_pos hw_neg).2
  have h4T := sum_vertex_weights_four_T_lower_bound sampleCutCounts sampleVertexWeights 1
    (by norm_num) (by norm_num) h_handshake hw_pos hw_neg
  exact ⟨h_handshake, hcard, by simpa using hlow, by simpa using h4T⟩

/-- Concrete uniform quadratic normal-form coercivity consumer at
`N = 6, T = 1, d_* = 1 / 4, Δ = 3, α_{Δ,T} = 1, ω = 1 / 4, D_exp = 2`:
`(4 * 1 + 2 * 3 * 1) * (1 / 4)² = 10 / 16 ≤ 1`, and at `D_exp = 0` (`ker L`),
`quadraticNormalFormLowerBound 6 1 (1 / 4) 3 1 (1 / 4) 0 = 3 / 32`. -/
theorem concrete_uniform_quadratic_coercivity_consumer :
    ((1 / 4 : ℝ) / 2) * (6 : ℝ) * (1 / 4 : ℝ) ^ 2 + 1 * 2 ≤
      quadraticNormalFormLowerBound 6 1 (1 / 4) 3 1 (1 / 4) 2 ∧
    quadraticNormalFormLowerBound 6 1 (1 / 4) 3 1 (1 / 4) 0 = 3 / 32 := by
  have hcoerc := uniform_quadratic_normal_form_coercivity 6
    (T := 1) (d_star := 1 / 4) (Δ := 3) (α_ΔT := 1) (ω := 1 / 4) (D_exp := 2)
    (diagForm := 6 * (1 / 4) - 4 * 1 * 2) (offDiagForm := -(2 * 3 * 1 * 2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hcoerc.2.2.1, ?_⟩
  rw [hcoerc.2.2.2]
  norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms star_gauge_cancellation_identity
#print axioms hyperbolicDiagonalWeight_common_denom
#print axioms hyperbolicDiagonalWeight_odd
#print axioms hyperbolicDiagonalWeight_lower_bound_neg
#print axioms cubicJet_and_pade_surrogate_pos
#print axioms padeDiagonalWeightLowerBound_le_of_tanh_bound
#print axioms vertexCutShift_ge_one_of_eq_zero
#print axioms card_frustrated_vertices_le_two_mul_cut
#print axioms sum_vertex_weights_lower_bound
#print axioms sum_vertex_weights_four_T_lower_bound
#print axioms two_mul_abs_mul_le_sq_add_sq
#print axioms oriented_two_flip_offDiag_bound
#print axioms uniform_quadratic_normal_form_coercivity
#print axioms young_offDiag_quadratic_bound
#print axioms uniform_quadratic_normal_form_young_coercivity
#print axioms starGaugeAndDiagonalWeightSpec_holds
#print axioms computationalBasisDiagonalCoercivitySpec_holds
#print axioms uniformQuadraticNormalFormCoercivitySpec_holds
#print axioms concrete_diagonal_weight_and_pade_consumer
#print axioms concrete_four_vertex_diagonal_coercivity_consumer
#print axioms concrete_uniform_quadratic_coercivity_consumer

end QuantumAlgorithmResearchTests.LCHSQuadraticNormalFormRegression

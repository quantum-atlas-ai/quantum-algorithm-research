import QuantumAlgorithmResearch.LCHSCommutatorScaling.ZeroFieldFilter
/-!
# Strict Regression and Concrete Consumer Tests for Zero-Field Filter & Cubic Rotated Jet Bounds

Independent full-type expectations, axiom checks, and concrete 4-vertex connected-core
consumers for `ZeroFieldFilterModel.lean` and `ZeroFieldFilter.lean`
(Proposition `prop:zero-field-filter-and-cubic-jet` of `sections/general_graph_normal_form.tex`).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSZeroFieldFilter

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

/-- Independent full-type contract for `(1 / 12)` zero-field filter core-norm contraction. -/
def ZeroFieldFilterContractionSpec : Prop :=
  ∀ {V CoreIdx : Type} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w' : CoreIdx → ℝ} {μ C : ℝ},
    (∀ Q : CoreIdx, w' Q ≤ (1 / 12 : ℝ) * w Q) →
    IsCoreNormBounded coreSupport w μ C →
    IsCoreNormBounded coreSupport w' μ ((1 / 12 : ℝ) * C)

/-- Independent full-type contract for the Cauchy exponential trade-off inequality. -/
def CauchyExpTradeoffSpec : Prop :=
  ∀ {σ x : ℝ}, 0 < σ → 0 ≤ x →
    x * Real.exp (-σ * x) ≤ 1 / (Real.exp 1 * σ)

/-- Independent full-type contract for the zero-field diagonal commutator core-norm bound. -/
def ZeroFieldCommutatorSpec : Prop :=
  ∀ {V CoreIdx : Type} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w_comm : CoreIdx → ℝ}
    {Δ T μ σ C : ℝ},
    0 ≤ Δ → 0 ≤ T → 0 < σ →
    (∀ Q : CoreIdx, 0 ≤ w Q) →
    (∀ Q : CoreIdx, w_comm Q ≤ 4 * Δ * T * ((coreSupport Q).card : ℝ) * w Q) →
    IsCoreNormBounded coreSupport w (μ + σ) C →
    IsCoreNormBounded coreSupport w_comm μ (zeroFieldCommutatorFactor Δ T σ * C)

/-- Independent full-type contract for the `(1 / 48)` Fréchet derivative vs commutator contraction. -/
def FrechetFactorContractionSpec : Prop :=
  ∀ {μ σ₁ σ₂ M₁ : ℝ},
    0 ≤ μ → 0 < σ₁ → 0 < σ₂ → 0 ≤ M₁ → M₁ ≤ 1 / 96 →
    2 * M₁ * coreCommutatorFactor μ σ₁ σ₂ ≤ zeroFieldFrechetFactor μ σ₁ σ₂ ∧
      zeroFieldFrechetFactor μ σ₁ σ₂ = (1 / 48 : ℝ) * coreCommutatorFactor μ σ₁ σ₂

/-- Independent full-type contract for the extensive global sum bound from intensive core norm. -/
def ExtensiveGlobalSumSpec : Prop :=
  ∀ {V CoreIdx : Type} [Fintype V] [DecidableEq V] [Fintype CoreIdx]
    (coreSupport : CoreIdx → Finset V) (w : CoreIdx → ℝ) {μ C : ℝ},
    (∀ Q : CoreIdx, (coreSupport Q).Nonempty) →
    0 ≤ μ →
    (∀ Q : CoreIdx, 0 ≤ w Q) →
    IsCoreNormBounded coreSupport w μ C →
    ∑ Q : CoreIdx, w Q ≤ Real.exp (-μ) * C * (Fintype.card V : ℝ)

/-- Independent full-type contract for the third-order rotated jet extensive bound. -/
def CubicJetExtensiveSpec : Prop :=
  ∀ {V CoreIdx : Type} [Fintype V] [DecidableEq V] [Fintype CoreIdx]
    (coreSupport : CoreIdx → Finset V) (w_Q3 : CoreIdx → ℝ) {M3 : ℝ},
    (∀ Q : CoreIdx, (coreSupport Q).Nonempty) →
    (∀ Q : CoreIdx, 0 ≤ w_Q3 Q) →
    IsCoreNormBounded coreSupport w_Q3 1 M3 →
    ∑ Q : CoreIdx, w_Q3 Q ≤ Real.exp (-1) * M3 * (Fintype.card V : ℝ)

example : ZeroFieldFilterContractionSpec := @isCoreNormBounded_zeroFieldFilter
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.siteCoreWeight_zeroFieldFilter_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.isCoreNormBounded_zeroFieldFilter

example : CauchyExpTradeoffSpec := @mul_exp_neg_mul_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.mul_exp_neg_mul_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.nat_card_mul_exp_neg_mul_le

example : ZeroFieldCommutatorSpec := @isCoreNormBounded_zeroFieldCommutator
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.siteCoreWeight_zeroFieldCommutator_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.isCoreNormBounded_zeroFieldCommutator

example : FrechetFactorContractionSpec := @frechetFactor_le_of_firstMomentBound
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.zeroFieldFrechetFactor_eq
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.frechetFactor_le_of_firstMomentBound

example : ExtensiveGlobalSumSpec := @extensive_global_sum_of_isCoreNormBounded
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.extensive_global_sum_of_isCoreNormBounded

example : CubicJetExtensiveSpec := @cubicJet_extensive_bound
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.cubicJet_extensive_bound
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.isCoreNormBounded_cubicJet_of_components
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.cubicJet_extensive_bound_of_components

/-! ## Concrete 4-Vertex Connected-Core Consumer Instantiation -/

/-- Three connected cores of sizes `1`, `2`, `3` on a 4-vertex bipartite graph `Fin 4`:
core `0` is `{0}`, core `1` is `{0, 1}`, and core `2` is `{1, 2, 3}`. -/
def concreteCoreSupport : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {0, 1}
  | ⟨2, _⟩ => {1, 2, 3}

/-- Every concrete core in `concreteCoreSupport` is non-empty. -/
theorem concreteCoreSupport_nonempty (Q : Fin 3) : (concreteCoreSupport Q).Nonempty := by
  fin_cases Q
  · exact ⟨0, by simp [concreteCoreSupport]⟩
  · exact ⟨0, by simp [concreteCoreSupport]⟩
  · exact ⟨1, by simp [concreteCoreSupport]⟩

/-- Concrete non-negative core weights on `Fin 3`, normalized by `exp (-|Q|)` so that each
active core contributes at most `1` at `μ = 1`. -/
def concreteWeights (Q : Fin 3) : ℝ :=
  Real.exp (-((concreteCoreSupport Q).card : ℝ))

theorem concreteWeights_nonneg (Q : Fin 3) : 0 ≤ concreteWeights Q :=
  Real.exp_nonneg _

/-- A concrete `ConnectedCoreDecomposition` witness on `Fin 4` with 3 connected cores. -/
def concreteDecomposition : ConnectedCoreDecomposition (Fin 4) (Fin 3) where
  coreSupport := concreteCoreSupport
  coreComponentNorm := concreteWeights
  nonempty_support := concreteCoreSupport_nonempty
  nonneg_norm := concreteWeights_nonneg

/-- At `μ = 1`, each core `Q` contributes `exp(1 * |Q|) * exp(-|Q|) = 1`, so every vertex
in `Fin 4` has `siteCoreWeight ≤ 3`. -/
theorem concreteWeights_isCoreNormBounded :
    IsCoreNormBounded concreteCoreSupport concreteWeights 1 3 := by
  intro v
  unfold siteCoreWeight concreteWeights
  have h_term : ∀ Q : Fin 3,
      Real.exp (1 * ((concreteCoreSupport Q).card : ℝ)) *
        Real.exp (-((concreteCoreSupport Q).card : ℝ)) = 1 := by
    intro Q
    rw [one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    ∑ Q ∈ Finset.univ.filter (fun Q : Fin 3 => v ∈ concreteCoreSupport Q),
        Real.exp (1 * ((concreteCoreSupport Q).card : ℝ)) *
          Real.exp (-((concreteCoreSupport Q).card : ℝ))
      = ∑ _Q ∈ Finset.univ.filter (fun Q : Fin 3 => v ∈ concreteCoreSupport Q), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro Q _
          exact h_term Q
    _ ≤ ∑ _Q : Fin 3, (1 : ℝ) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro _
          norm_num
    _ = 3 := by norm_num

/-- Concrete consumer of `isCoreNormBounded_zeroFieldFilter`: applying the `(1 / 12)` zero-field
filter contracts the intensive core norm bound on `Fin 4` from `3` to `1 / 4`. -/
example :
    IsCoreNormBounded concreteCoreSupport
      (fun Q => (1 / 12 : ℝ) * concreteWeights Q) 1 (1 / 4 : ℝ) := by
  have h := isCoreNormBounded_zeroFieldFilter concreteCoreSupport
    (w' := fun Q => (1 / 12 : ℝ) * concreteWeights Q)
    (fun _ => le_rfl) concreteWeights_isCoreNormBounded
  convert h using 1
  norm_num

/-- Concrete consumer of `isCoreNormBounded_zeroFieldCommutator` on `Fin 4` with
`Δ = 3`, `T = 1 / 2`, `μ = 1 / 2`, `σ = 1 / 2`: losing decay rate `1 / 2` from `μ + σ = 1`
bounds the zero-field commutator core norm by `zeroFieldCommutatorFactor 3 (1 / 2) (1 / 2) * 3`. -/
example :
    IsCoreNormBounded concreteCoreSupport
      (fun Q => 4 * (3 : ℝ) * (1 / 2 : ℝ) * ((concreteCoreSupport Q).card : ℝ) * concreteWeights Q)
      (1 / 2) (zeroFieldCommutatorFactor 3 (1 / 2) (1 / 2) * 3) := by
  have hC : IsCoreNormBounded concreteCoreSupport concreteWeights ((1 / 2 : ℝ) + (1 / 2 : ℝ)) 3 := by
    convert concreteWeights_isCoreNormBounded using 2
    norm_num
  exact isCoreNormBounded_zeroFieldCommutator concreteCoreSupport
    (by norm_num) (by norm_num) (by norm_num)
    concreteWeights_nonneg (fun _ => le_rfl) hC

/-- Concrete consumer of `cubicJet_extensive_bound`: for `V = Fin 4` (`N = 4`) and `M3 = 3`,
the global sum of core weights is bounded by `12 * exp (-1)`. -/
example :
    ∑ Q : Fin 3, concreteWeights Q ≤ Real.exp (-1) * 3 * 4 := by
  have h := cubicJet_extensive_bound concreteCoreSupport concreteWeights
    concreteCoreSupport_nonempty concreteWeights_nonneg concreteWeights_isCoreNormBounded
  simpa using h

/-- Concrete consumer of `cubicJet_extensive_bound_of_components` on `Fin 4` when all seven
constituent core components equal `concreteWeights` (with `cubicJetCoreBudget 3 3 3 3 3 3 3 = 15 / 2`). -/
example :
    let w_Q3 : Fin 3 → ℝ := fun Q =>
      cubicJetCoreBudget (concreteWeights Q) (concreteWeights Q) (concreteWeights Q)
        (concreteWeights Q) (concreteWeights Q) (concreteWeights Q) (concreteWeights Q)
    ∑ Q : Fin 3, w_Q3 Q ≤ Real.exp (-1) * (15 / 2 : ℝ) * 4 := by
  intro w_Q3
  have hw_nonneg : ∀ Q : Fin 3, 0 ≤ w_Q3 Q := by
    intro Q
    dsimp [w_Q3, cubicJetCoreBudget, thirdOrderFlowCoreBudget]
    have hQ := concreteWeights_nonneg Q
    linarith
  have h := cubicJet_extensive_bound_of_components concreteCoreSupport
    concreteCoreSupport_nonempty hw_nonneg (fun _ => le_rfl)
    concreteWeights_isCoreNormBounded concreteWeights_isCoreNormBounded
    concreteWeights_isCoreNormBounded concreteWeights_isCoreNormBounded
    concreteWeights_isCoreNormBounded concreteWeights_isCoreNormBounded
    concreteWeights_isCoreNormBounded
  have h_budget : cubicJetCoreBudget 3 3 3 3 3 3 3 = (15 / 2 : ℝ) := by
    unfold cubicJetCoreBudget thirdOrderFlowCoreBudget
    norm_num
  simpa [h_budget] using h

/-- Concrete consumer of `frechetFactor_le_of_firstMomentBound` at `μ = 1, σ₁ = 1/2, σ₂ = 1/2`. -/
example :
    2 * zeroFieldFirstMomentBound * coreCommutatorFactor 1 (1 / 2) (1 / 2) ≤
      zeroFieldFrechetFactor 1 (1 / 2) (1 / 2) ∧
    zeroFieldFrechetFactor 1 (1 / 2) (1 / 2) =
      (1 / 48 : ℝ) * coreCommutatorFactor 1 (1 / 2) (1 / 2) :=
  frechetFactor_le_of_firstMomentBound
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold zeroFieldFirstMomentBound; norm_num)
    (by unfold zeroFieldFirstMomentBound; norm_num)

end Qatlib.Tests.LCHSZeroFieldFilter

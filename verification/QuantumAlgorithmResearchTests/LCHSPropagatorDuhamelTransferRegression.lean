import QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransfer
/-!
# Regression & Consumer Tests for Propagator Duhamel Transfer (`PropagatorDuhamelTransfer`)

Verifies:
1. Independent `Prop` restatements of all main theorems in `PropagatorDuhamelTransfer.lean`.
2. Concrete consumer instantiations for the `N`-independent coercivity window, contractive
   two-sided Duhamel transfer, Mittag-Leffler partial fractions, positivity of `η(t)`, and
   derivative-loss-free source defect bounds.
3. Axiom audit (`#print axioms`) confirming only `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSPropagatorDuhamelTransferRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransfer

/-! ## Section 1: Independent Theorem Signature Checks -/

def TruncatedCoercivityFloorAddLaplacianLeStatement : Prop :=
  ∀ {d_star M_tail ω D_val T : ℝ} (N : ℕ),
    M_tail * |ω| ≤ d_star / 4 →
    truncatedCoercivityFloor d_star N ω + 2 * T * D_val ≤
      truncatedNormalFormLower d_star M_tail N ω D_val T

theorem truncatedCoercivityFloorAddLaplacianLe_holds :
    TruncatedCoercivityFloorAddLaplacianLeStatement :=
  @truncatedCoercivityFloor_add_laplacian_le

def TruncatedCoercivityFloorLeLowerStatement : Prop :=
  ∀ {d_star M_tail ω D_val T : ℝ} (N : ℕ),
    0 ≤ d_star → 0 ≤ T → 0 ≤ D_val →
    M_tail * |ω| ≤ d_star / 4 →
    0 ≤ truncatedCoercivityFloor d_star N ω ∧
    truncatedCoercivityFloor d_star N ω ≤
      truncatedNormalFormLower d_star M_tail N ω D_val T

theorem truncatedCoercivityFloorLeLower_holds :
    TruncatedCoercivityFloorLeLowerStatement :=
  @truncatedCoercivityFloor_le_lower

def TruncatedSemigroupFactorBoundsStatement : Prop :=
  ∀ {u d_star : ℝ} (N : ℕ) (ω : ℝ),
    0 ≤ u → 0 ≤ d_star →
    0 < truncatedSemigroupFactor u d_star N ω ∧
    truncatedSemigroupFactor u d_star N ω ≤ 1

theorem truncatedSemigroupFactorBounds_holds :
    TruncatedSemigroupFactorBoundsStatement :=
  @truncatedSemigroupFactor_bounds

def DuhamelDampingFactorPosStatement : Prop :=
  ∀ {γ : ℝ}, 0 ≤ γ → 0 < duhamelDampingFactor γ

theorem duhamelDampingFactorPos_holds : DuhamelDampingFactorPosStatement :=
  @duhamelDampingFactor_pos

def DuhamelDampingFactorLeOneStatement : Prop :=
  ∀ {γ : ℝ}, 0 ≤ γ → duhamelDampingFactor γ ≤ 1

theorem duhamelDampingFactorLeOne_holds : DuhamelDampingFactorLeOneStatement :=
  @duhamelDampingFactor_le_one

def DuhamelPropagatorDefectBoundBoundsStatement : Prop :=
  ∀ {γ deltaH : ℝ},
    0 ≤ γ → 0 ≤ deltaH →
    0 ≤ duhamelPropagatorDefectBound γ deltaH ∧
    duhamelPropagatorDefectBound γ deltaH ≤ deltaH

theorem duhamelPropagatorDefectBoundBounds_holds :
    DuhamelPropagatorDefectBoundBoundsStatement :=
  @duhamelPropagatorDefectBound_bounds

def DuhamelPropagatorDefectBoundLeDivStatement : Prop :=
  ∀ {γ deltaH : ℝ},
    0 < γ → 0 ≤ deltaH →
    duhamelPropagatorDefectBound γ deltaH ≤ deltaH / γ

theorem duhamelPropagatorDefectBoundLeDiv_holds :
    DuhamelPropagatorDefectBoundLeDivStatement :=
  @duhamelPropagatorDefectBound_le_div

def MittagLefflerTermPosStatement : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 < mittagLefflerTerm n x

theorem mittagLefflerTermPos_holds : MittagLefflerTermPosStatement :=
  mittagLefflerTerm_pos

def MittagLefflerTermLeZeroStatement : Prop :=
  ∀ (n : ℕ) (x : ℝ), mittagLefflerTerm n x ≤ mittagLefflerTerm n 0

theorem mittagLefflerTermLeZero_holds : MittagLefflerTermLeZeroStatement :=
  mittagLefflerTerm_le_zero

def InverseFilterKernelEtaPosStatement : Prop :=
  ∀ {t : ℝ}, t ≠ 0 → 0 < inverseFilterKernelEta t

theorem inverseFilterKernelEtaPos_holds : InverseFilterKernelEtaPosStatement :=
  @inverseFilterKernelEta_pos

def SourceDefectOrderMBoundStatement : Prop :=
  ∀ {sourceDefectNorm invFilterMass picardDefectNorm C_m ω : ℝ} (N m : ℕ),
    sourceDefectNorm ≤ invFilterMass * picardDefectNorm →
    invFilterMass = 1 →
    picardDefectNorm ≤ C_m * (N : ℝ) * |ω| ^ m →
    sourceDefectNorm ≤ C_m * (N : ℝ) * |ω| ^ m

theorem sourceDefectOrderMBound_holds : SourceDefectOrderMBoundStatement :=
  @sourceDefect_order_m_bound

def SourceDefectOptimalTruncationBoundStatement : Prop :=
  ∀ {sourceDefectNorm invFilterMass picardDefectNorm C_opt c_exp ω : ℝ} (N : ℕ),
    sourceDefectNorm ≤ invFilterMass * picardDefectNorm →
    invFilterMass = 1 →
    picardDefectNorm ≤ C_opt * (N : ℝ) * Real.exp (-c_exp / |ω|) →
    sourceDefectNorm ≤ C_opt * (N : ℝ) * Real.exp (-c_exp / |ω|)

theorem sourceDefectOptimalTruncationBound_holds :
    SourceDefectOptimalTruncationBoundStatement :=
  @sourceDefect_optimal_truncation_bound

/-! ## Section 2: Concrete Consumer Instantiations -/

/-- Coercivity window and contractive Duhamel transfer consumer at
`d_* = 4, M_tail = 2, N = 16, ω = 1 / 4, D_val = 3, T = 1, u = 1 / 2, deltaH = 8`
(where `truncatedCoercivityFloor 4 16 (1 / 4) = 1 > 0`). -/
theorem coercivity_and_duhamel_transfer_consumer :
    truncatedCoercivityFloor 4 16 (1 / 4) = 1 ∧
    truncatedCoercivityFloor 4 16 (1 / 4) + 2 * 1 * 3 ≤
      truncatedNormalFormLower 4 2 16 (1 / 4) 3 1 ∧
    (0 < truncatedSemigroupFactor (1 / 2) 4 16 (1 / 4) ∧
     truncatedSemigroupFactor (1 / 2) 4 16 (1 / 4) ≤ 1) ∧
    (0 ≤ duhamelPropagatorDefectBound 1 8 ∧
     duhamelPropagatorDefectBound 1 8 ≤ 8) ∧
    duhamelPropagatorDefectBound 2 8 ≤ 4 := by
  have h_floor_eq : truncatedCoercivityFloor 4 16 (1 / 4) = 1 := by
    unfold truncatedCoercivityFloor
    norm_num
  have h_win : (2 : ℝ) * |(1 / 4 : ℝ)| ≤ 4 / 4 := by norm_num
  have h_add := truncatedCoercivityFloor_add_laplacian_le
    (d_star := 4) (M_tail := 2) (ω := 1 / 4) (D_val := 3) (T := 1) 16 h_win
  have h_semi := truncatedSemigroupFactor_bounds
    (u := 1 / 2) (d_star := 4) 16 (1 / 4) (by norm_num) (by norm_num)
  have h_duh := duhamelPropagatorDefectBound_bounds
    (γ := 1) (deltaH := 8) (by norm_num) (by norm_num)
  have h_div := duhamelPropagatorDefectBound_le_div
    (γ := 2) (deltaH := 8) (by norm_num) (by norm_num)
  refine ⟨h_floor_eq, h_add, h_semi, h_duh, ?_⟩
  linarith

/-- Inverse-filter kernel `η(t)`, Mittag-Leffler partial fraction, and derivative-loss-free
source defect consumer at `n = 1, x = 2, t = 1, C_3 = 5, C_opt = 7, N = 20`. -/
theorem inverse_filter_and_source_defect_consumer
    {srcNorm3 picardNorm3 srcNormOpt picardNormOpt c_exp ω : ℝ}
    (h_inv3 : srcNorm3 ≤ (1 : ℝ) * picardNorm3)
    (h_pic3 : picardNorm3 ≤ 5 * (20 : ℝ) * |ω| ^ 3)
    (h_invOpt : srcNormOpt ≤ (1 : ℝ) * picardNormOpt)
    (h_picOpt : picardNormOpt ≤ 7 * (20 : ℝ) * Real.exp (-c_exp / |ω|)) :
    0 < mittagLefflerTerm 1 2 ∧
    mittagLefflerTerm 1 2 ≤ mittagLefflerTerm 1 0 ∧
    0 < inverseFilterKernelEta 1 ∧
    srcNorm3 ≤ 5 * (20 : ℝ) * |ω| ^ 3 ∧
    srcNormOpt ≤ 7 * (20 : ℝ) * Real.exp (-c_exp / |ω|) := by
  refine ⟨mittagLefflerTerm_pos 1 2,
    mittagLefflerTerm_le_zero 1 2,
    inverseFilterKernelEta_pos (by norm_num),
    sourceDefect_order_m_bound 20 3 h_inv3 rfl h_pic3,
    sourceDefect_optimal_truncation_bound 20 h_invOpt rfl h_picOpt⟩

/-! ## Section 3: Axiom Audit -/

#print axioms truncatedCoercivityFloor_nonneg
#print axioms truncatedCoercivityFloor_add_laplacian_le
#print axioms truncatedCoercivityFloor_le_lower
#print axioms truncatedSemigroupFactor_bounds
#print axioms duhamelDampingFactor_pos
#print axioms duhamelDampingFactor_le_one
#print axioms duhamelPropagatorDefectBound_bounds
#print axioms duhamelPropagatorDefectBound_le_div
#print axioms mittagLefflerTerm_pos
#print axioms mittagLefflerTerm_zero
#print axioms mittagLefflerTerm_le_zero
#print axioms one_lt_inverseFilterCothRatio
#print axioms inverseFilterKernelEta_pos
#print axioms sourceDefect_order_m_bound
#print axioms sourceDefect_optimal_truncation_bound
#print axioms coercivity_and_duhamel_transfer_consumer
#print axioms inverse_filter_and_source_defect_consumer

end QuantumAlgorithmResearchTests.LCHSPropagatorDuhamelTransferRegression

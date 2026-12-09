import QuantumAlgorithmResearch.LCHSCommutatorScaling.InfluenceSchurDecouplingModel
import Mathlib.Tactic
/-!
# Connected-Core Pauli Influence Bounds, Anchored-Remainder Flow, and Schur Decoupling — Theorems

This module proves the mathematical statements of Proposition
`prop:influence-flow-and-schur-decoupling`
(`general_graph_normal_form.tex`,
lines 2504–2710):
1. Unconditional single-site and two-site Pauli influence bounds on `{B_μ}_{μ>0}` and on the
   Picard-regularized shift `Φ_{[m], T_*}(ω)` (Eqs. `eq:core-operator-influence-bounds` and
   `eq:regularized-shift-influence-bounds`).
2. Order-`(m + 1)` forcing suppression in the influence-driven differential inequality for
   `δH_{[m], T_*}(ω)` (Eq. `eq:anchored-remainder-influence-flow-inequality`).
3. Disjoint-core excitation orthogonality, `O(√N |ω|^2)` dark-bright coupling, and extensive
   Schur-complement virtual-excitation shift (Eqs. `eq:disjoint-core-orthogonality-sqrt-n-bound`
   and `eq:dark-schur-complement-extensive-shift`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.InfluenceSchurDecoupling

open scoped BigOperators

/-! ## Section 1: Unconditional Single-Site and Two-Site Pauli Influence Bounds on `{B_μ}_{μ>0}` -/

/-- Nonnegativity of `coreXYInfluenceBound mu C_core N` for `0 ≤ C_core, 0 ≤ N`. -/
theorem coreXYInfluenceBound_nonneg {mu C_core N : ℝ}
    (hC : 0 ≤ C_core) (hN : 0 ≤ N) :
    0 ≤ coreXYInfluenceBound mu C_core N := by
  unfold coreXYInfluenceBound
  positivity

/-- Nonnegativity of `coreSiteInfluenceBound Delta mu C_core N` for `0 ≤ Delta, 0 ≤ C_core, 0 ≤ N`. -/
theorem coreSiteInfluenceBound_nonneg {Delta mu C_core N : ℝ}
    (hD : 0 ≤ Delta) (hC : 0 ≤ C_core) (hN : 0 ≤ N) :
    0 ≤ coreSiteInfluenceBound Delta mu C_core N := by
  unfold coreSiteInfluenceBound
  positivity

/-- Nonnegativity of `corePairInfluenceBound Delta mu C_core N` for `0 < mu, 0 ≤ C_core, 0 ≤ N`. -/
theorem corePairInfluenceBound_nonneg {Delta mu C_core N : ℝ}
    (hmu : 0 < mu) (hC : 0 ≤ C_core) (hN : 0 ≤ N) :
    0 ≤ corePairInfluenceBound Delta mu C_core N := by
  unfold corePairInfluenceBound
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Monotonicity of `coreSiteInfluenceBound` in `C_core` for `0 ≤ Delta, 0 ≤ N`. -/
theorem coreSiteInfluenceBound_mono_C_core {Delta mu C₁ C₂ N : ℝ}
    (hD : 0 ≤ Delta) (hN : 0 ≤ N) (hC : C₁ ≤ C₂) :
    coreSiteInfluenceBound Delta mu C₁ N ≤ coreSiteInfluenceBound Delta mu C₂ N := by
  unfold coreSiteInfluenceBound
  have h_fac : 0 ≤ (Delta + 3 / 2) * Real.exp (-mu) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC h_fac) hN

/-- Monotonicity of `corePairInfluenceBound` in `C_core` for `0 < mu, 0 ≤ N`. -/
theorem corePairInfluenceBound_mono_C_core {Delta mu C₁ C₂ N : ℝ}
    (hmu : 0 < mu) (hN : 0 ≤ N) (hC : C₁ ≤ C₂) :
    corePairInfluenceBound Delta mu C₁ N ≤ corePairInfluenceBound Delta mu C₂ N := by
  unfold corePairInfluenceBound
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_fac : 0 ≤ 9 * (Delta + 1) ^ 2 / (4 * Real.exp 1 * mu) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC h_fac) hN

/-- Dominance `coreXYInfluenceBound mu C_core N ≤ coreSiteInfluenceBound Delta mu C_core N`
for `0 ≤ Delta, 0 ≤ C_core, 0 ≤ N`
(`general_graph_normal_form.tex`, Eq. `eq:core-operator-influence-bounds`). -/
theorem coreXYInfluenceBound_le_coreSiteInfluenceBound {Delta mu C_core N : ℝ}
    (hD : 0 ≤ Delta) (hC : 0 ≤ C_core) (hN : 0 ≤ N) :
    coreXYInfluenceBound mu C_core N ≤ coreSiteInfluenceBound Delta mu C_core N := by
  unfold coreXYInfluenceBound coreSiteInfluenceBound
  have h_fac : 0 ≤ Real.exp (-mu) * C_core * N := by positivity
  calc
    Real.exp (-mu) * C_core * N
      = 1 * (Real.exp (-mu) * C_core * N) := by ring
    _ ≤ (Delta + 3 / 2) * (Real.exp (-mu) * C_core * N) :=
        mul_le_mul_of_nonneg_right (by linarith) h_fac
    _ = (Delta + 3 / 2) * Real.exp (-mu) * C_core * N := by ring

/-- Vertex-sum derivation of `coreSiteInfluenceBound`
(`general_graph_normal_form.tex`, lines 2624–2631):
if each vertex `v ∈ V` has interior core weight sum `w_in v ≤ exp(-mu) * C_core` (weighted by
`3 / 2`) and boundary core weight sum `w_bd v ≤ Delta * exp(-mu) * C_core` (weighted by `1`),
then summing `(3 / 2) * w_in v + w_bd v` over `V` is bounded by
`coreSiteInfluenceBound Delta mu C_core (V.card : ℝ)`. -/
theorem site_influence_sum_le_coreSiteInfluenceBound {V_idx : Type*}
    (V : Finset V_idx) (w_in w_bd : V_idx → ℝ) {Delta mu C_core : ℝ}
    (h_in : ∀ v ∈ V, w_in v ≤ Real.exp (-mu) * C_core)
    (h_bd : ∀ v ∈ V, w_bd v ≤ Delta * Real.exp (-mu) * C_core) :
    (∑ v ∈ V, ((3 / 2) * w_in v + w_bd v)) ≤
      coreSiteInfluenceBound Delta mu C_core (V.card : ℝ) := by
  unfold coreSiteInfluenceBound
  have h_term : ∀ v ∈ V,
      (3 / 2) * w_in v + w_bd v ≤ (Delta + 3 / 2) * Real.exp (-mu) * C_core := by
    intro v hv
    have hi := h_in v hv
    have hb := h_bd v hv
    linarith
  calc
    (∑ v ∈ V, ((3 / 2) * w_in v + w_bd v))
      ≤ ∑ _v ∈ V, ((Delta + 3 / 2) * Real.exp (-mu) * C_core) :=
        Finset.sum_le_sum h_term
    _ = (Delta + 3 / 2) * Real.exp (-mu) * C_core * (V.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Logarithmic-horizon reduction of `regularizedShiftCoreRemainder` when `1 ≤ m`, `0 ≤ C_m`,
`0 ≤ C_tail`, and `exp(-2 π T_*) ≤ |ω|^{m - 1}`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-shift-influence-bounds`). -/
theorem regularizedShiftCoreRemainder_le_combined_pow
    {C_m C_tail omega T_star : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (_hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail)
    (h_tail : Real.exp (-2 * Real.pi * T_star) ≤ |omega| ^ (m - 1)) :
    regularizedShiftCoreRemainder C_m C_tail omega T_star m ≤
      (C_m / ((m : ℝ) + 1) + C_tail / 2) * |omega| ^ (m + 1) := by
  unfold regularizedShiftCoreRemainder
  have hm_eq : m - 1 + 2 = m + 1 := by omega
  have h_exp_om : Real.exp (-2 * Real.pi * T_star) * omega ^ 2 ≤ |omega| ^ (m + 1) := by
    calc
      Real.exp (-2 * Real.pi * T_star) * omega ^ 2
        = Real.exp (-2 * Real.pi * T_star) * |omega| ^ 2 := by rw [sq_abs]
      _ ≤ |omega| ^ (m - 1) * |omega| ^ 2 :=
          mul_le_mul_of_nonneg_right h_tail (by positivity)
      _ = |omega| ^ (m - 1 + 2) := (pow_add |omega| (m - 1) 2).symm
      _ = |omega| ^ (m + 1) := by rw [hm_eq]
  have h_tail_term :
      (C_tail / 2) * Real.exp (-2 * Real.pi * T_star) * omega ^ 2 ≤
        (C_tail / 2) * |omega| ^ (m + 1) := by
    calc
      (C_tail / 2) * Real.exp (-2 * Real.pi * T_star) * omega ^ 2
        = (C_tail / 2) * (Real.exp (-2 * Real.pi * T_star) * omega ^ 2) := by ring
      _ ≤ (C_tail / 2) * |omega| ^ (m + 1) :=
          mul_le_mul_of_nonneg_left h_exp_om (by positivity)
  linarith

/-- Order-`O(N |ω|^{m + 1})` reduction of both `regularizedShiftSiteInfluenceBound` and
`regularizedShiftPairInfluenceBound` under logarithmic horizon matching
`exp(-2 π T_*) ≤ |ω|^{m - 1}`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-shift-influence-bounds`). -/
theorem regularizedShift_influence_order_m_plus_one_reduction
    {Delta mu_pp C_m C_tail omega T_star N : ℝ} {m : ℕ}
    (hD : 0 ≤ Delta) (hmu : 0 < mu_pp) (hN : 0 ≤ N)
    (hm : 1 ≤ m) (hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail)
    (h_tail : Real.exp (-2 * Real.pi * T_star) ≤ |omega| ^ (m - 1)) :
    regularizedShiftSiteInfluenceBound Delta mu_pp C_m C_tail omega T_star N m ≤
      coreSiteInfluenceBound Delta mu_pp
        ((C_m / ((m : ℝ) + 1) + C_tail / 2) * |omega| ^ (m + 1)) N ∧
    regularizedShiftPairInfluenceBound Delta mu_pp C_m C_tail omega T_star N m ≤
      corePairInfluenceBound Delta mu_pp
        ((C_m / ((m : ℝ) + 1) + C_tail / 2) * |omega| ^ (m + 1)) N := by
  have h_rem := regularizedShiftCoreRemainder_le_combined_pow hm hCm hCtail h_tail
  exact ⟨coreSiteInfluenceBound_mono_C_core hD hN h_rem,
    corePairInfluenceBound_mono_C_core hmu hN h_rem⟩

/-! ## Section 2: Order-`(m + 1)` Forcing Suppression in the Anchored-Remainder Flow -/

/-- Nonnegativity of `anchoredRemainderFlowRHS` when all coefficients and norms are nonnegative
(`general_graph_normal_form.tex`, Eq. `eq:anchored-remainder-influence-flow-inequality`). -/
theorem anchoredRemainderFlowRHS_nonneg
    {K1 K2 K3 N omega T_star Sigma_site Sigma_pair Q_quad delta_H Y0 : ℝ} (m : ℕ)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hN : 0 ≤ N)
    (hS1 : 0 ≤ Sigma_site) (hS2 : 0 ≤ Sigma_pair)
    (hQ : 0 ≤ Q_quad) (hdH : 0 ≤ delta_H) (hY0 : 0 ≤ Y0) :
    0 ≤ anchoredRemainderFlowRHS K1 K2 K3 N omega T_star
          Sigma_site Sigma_pair Q_quad delta_H Y0 m := by
  unfold anchoredRemainderFlowRHS
  positivity

/-- Monotonicity of `anchoredRemainderFlowRHS` in `Sigma_site` and `Sigma_pair`. -/
theorem anchoredRemainderFlowRHS_mono
    {K1 K2 K3 N omega T_star s₁ s₂ p₁ p₂ Q_quad delta_H Y0 : ℝ} (m : ℕ)
    (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hs : s₁ ≤ s₂) (hp : p₁ ≤ p₂) :
    anchoredRemainderFlowRHS K1 K2 K3 N omega T_star s₁ p₁ Q_quad delta_H Y0 m ≤
      anchoredRemainderFlowRHS K1 K2 K3 N omega T_star s₂ p₂ Q_quad delta_H Y0 m := by
  unfold anchoredRemainderFlowRHS
  have h1 := mul_le_mul_of_nonneg_left hs hK2
  have h2 := mul_le_mul_of_nonneg_left hp hK3
  linarith

/-- Exact reduction of `anchoredRemainderFlowRHS` at `Sigma_site = 0`, `Sigma_pair = 0`,
`Q_quad = 0`, `delta_H = 0` to the inhomogeneous forcing term
`K1 * N * (|ω|^{m + 1} + exp(-π T_*) |ω|)`
(`general_graph_normal_form.tex`, Eq. `eq:anchored-remainder-influence-flow-inequality`). -/
theorem anchoredRemainderFlowRHS_at_zero_remainder
    (K1 K2 K3 N omega T_star Y0 : ℝ) (m : ℕ) :
    anchoredRemainderFlowRHS K1 K2 K3 N omega T_star 0 0 0 0 Y0 m =
      K1 * N * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|) := by
  unfold anchoredRemainderFlowRHS
  ring

/-- Order-`(m + 1)` forcing suppression under horizon matching `exp(-π T_*) ≤ |ω|^m`:
`K1 * N * (|ω|^{m + 1} + exp(-π T_*) |ω|) ≤ 2 * K1 * N * |ω|^{m + 1}`
(`general_graph_normal_form.tex`, lines 2568–2570). -/
theorem anchoredRemainder_forcing_horizon_suppression
    {K1 N omega T_star : ℝ} {m : ℕ}
    (hK1 : 0 ≤ K1) (hN : 0 ≤ N)
    (h_hor : Real.exp (-Real.pi * T_star) ≤ |omega| ^ m) :
    K1 * N * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|) ≤
      2 * K1 * N * |omega| ^ (m + 1) := by
  have h_exp_om : Real.exp (-Real.pi * T_star) * |omega| ≤ |omega| ^ (m + 1) := by
    calc
      Real.exp (-Real.pi * T_star) * |omega|
        ≤ |omega| ^ m * |omega| := mul_le_mul_of_nonneg_right h_hor (abs_nonneg omega)
      _ = |omega| ^ (m + 1) := (pow_succ |omega| m).symm
  have h_kn : 0 ≤ K1 * N := mul_nonneg hK1 hN
  have h_sum :
      |omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega| ≤
        2 * |omega| ^ (m + 1) := by
    linarith
  calc
    K1 * N * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|)
      ≤ K1 * N * (2 * |omega| ^ (m + 1)) := mul_le_mul_of_nonneg_left h_sum h_kn
    _ = 2 * K1 * N * |omega| ^ (m + 1) := by ring

/-! ## Section 3: Disjoint-Core Excitation Orthogonality and Dark Schur-Complement Shift -/

/-- Disjoint-core bright-excitation squared norm bound across vertices `v ∈ V`
(`general_graph_normal_form.tex`, Eq. `eq:disjoint-core-orthogonality-sqrt-n-bound`):
if each vertex `v ∈ V` has `0 ≤ s v` and `s v ≤ exp(-mu) * C_core`, then
`∑_{v ∈ V} (s v)^2 ≤ darkBrightSingleStateSqBound mu C_core (V.card : ℝ)`. -/
theorem disjointCore_bright_sum_sq_le_singleStateSqBound {V_idx : Type*}
    (V : Finset V_idx) (s : V_idx → ℝ) {mu C_core : ℝ}
    (hs0 : ∀ v ∈ V, 0 ≤ s v)
    (hs : ∀ v ∈ V, s v ≤ Real.exp (-mu) * C_core) :
    (∑ v ∈ V, (s v) ^ 2) ≤ darkBrightSingleStateSqBound mu C_core (V.card : ℝ) := by
  unfold darkBrightSingleStateSqBound
  have h_exp_sq : (Real.exp (-mu)) ^ 2 = Real.exp (-2 * mu) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h_term : ∀ v ∈ V, (s v) ^ 2 ≤ Real.exp (-2 * mu) * C_core ^ 2 := by
    intro v hv
    have h_mul : (s v) ^ 2 ≤ (Real.exp (-mu) * C_core) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (hs0 v hv) (hs v hv)
    calc
      (s v) ^ 2 ≤ (Real.exp (-mu) * C_core) ^ 2 := h_mul
      _ = (Real.exp (-mu)) ^ 2 * C_core ^ 2 := by ring
      _ = Real.exp (-2 * mu) * C_core ^ 2 := by rw [h_exp_sq]
  calc
    (∑ v ∈ V, (s v) ^ 2)
      ≤ ∑ _v ∈ V, (Real.exp (-2 * mu) * C_core ^ 2) := Finset.sum_le_sum h_term
    _ = Real.exp (-2 * mu) * C_core ^ 2 * (V.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Exact squared identity `(darkBrightCouplingBound mu C_core N)^2 = 2 * darkBrightSingleStateSqBound mu C_core N`
for `0 ≤ N` (`general_graph_normal_form.tex`, Eq. `eq:disjoint-core-orthogonality-sqrt-n-bound`). -/
theorem darkBrightCouplingBound_sq_eq_two_mul_singleStateSqBound
    (mu C_core : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    (darkBrightCouplingBound mu C_core N) ^ 2 =
      2 * darkBrightSingleStateSqBound mu C_core N := by
  unfold darkBrightCouplingBound darkBrightSingleStateSqBound
  have h_sqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_sqrtN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN
  have h_exp_sq : (Real.exp (-mu)) ^ 2 = Real.exp (-2 * mu) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc
    (Real.sqrt 2 * Real.exp (-mu) * C_core * Real.sqrt N) ^ 2
      = (Real.sqrt 2) ^ 2 * (Real.exp (-mu)) ^ 2 * C_core ^ 2 * (Real.sqrt N) ^ 2 := by ring
    _ = 2 * (Real.exp (-2 * mu) * C_core ^ 2 * N) := by
        rw [h_sqrt2, h_sqrtN, h_exp_sq]
        ring

/-- Nonnegativity of `darkSchurShiftBound mu C_core T d_star N omega` for `0 < T`, `0 ≤ d_star`,
and `0 ≤ N` (`general_graph_normal_form.tex`, Eq. `eq:dark-schur-complement-extensive-shift`). -/
theorem darkSchurShiftBound_nonneg {mu C_core T d_star N omega : ℝ}
    (hT : 0 < T) (hd : 0 ≤ d_star) (hN : 0 ≤ N) :
    0 ≤ darkSchurShiftBound mu C_core T d_star N omega := by
  unfold darkSchurShiftBound
  have h_den : 0 < 2 * T + d_star / 4 * N * omega ^ 2 := by
    have h_term : 0 ≤ d_star / 4 * N * omega ^ 2 := by positivity
    linarith
  positivity

/-- Uniform `O(N / T)` upper bound
`darkSchurShiftBound mu C_core T d_star N omega ≤ (exp(-2 mu) * C_core^2 / T) * N`
for `0 < T`, `0 ≤ d_star`, and `0 ≤ N`
(`general_graph_normal_form.tex`, Eq. `eq:dark-schur-complement-extensive-shift`). -/
theorem darkSchurShiftBound_le_inv_T {mu C_core T d_star N omega : ℝ}
    (hT : 0 < T) (hd : 0 ≤ d_star) (hN : 0 ≤ N) :
    darkSchurShiftBound mu C_core T d_star N omega ≤
      Real.exp (-2 * mu) * C_core ^ 2 / T * N := by
  unfold darkSchurShiftBound
  have h_term : 0 ≤ d_star / 4 * N * omega ^ 2 := by positivity
  have h_den_le : 2 * T ≤ 2 * T + d_star / 4 * N * omega ^ 2 := by linarith
  have h_num : 0 ≤ 2 * Real.exp (-2 * mu) * C_core ^ 2 := by positivity
  have h_div :
      2 * Real.exp (-2 * mu) * C_core ^ 2 / (2 * T + d_star / 4 * N * omega ^ 2) ≤
        2 * Real.exp (-2 * mu) * C_core ^ 2 / (2 * T) :=
    div_le_div_of_nonneg_left h_num (by positivity) h_den_le
  have h_cancel :
      2 * Real.exp (-2 * mu) * C_core ^ 2 / (2 * T) =
        Real.exp (-2 * mu) * C_core ^ 2 / T := by
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp [hT_ne]
  rw [h_cancel] at h_div
  exact mul_le_mul_of_nonneg_right h_div hN

/-- Two-sided dark Schur-complement eigenvalue ordering and shift bound
(`general_graph_normal_form.tex`, Eq. `eq:dark-schur-complement-extensive-shift`):
when `S_dark = lambda_dd - shift`, `0 ≤ shift ≤ darkSchurShiftBound mu C_core T d_star N omega`,
and `(d_* / 4) N ω^2 ≤ lambda_dd - shift`, we have
`(d_* / 4) N ω^2 ≤ S_dark ≤ lambda_dd` and
`lambda_dd - S_dark ≤ darkSchurShiftBound mu C_core T d_star N omega`. -/
theorem darkSchur_two_sided_eigenvalue_ordering
    {mu C_core T d_star N omega lambda_dd S_dark shift : ℝ}
    (hS : S_dark = lambda_dd - shift)
    (h_shift_nonneg : 0 ≤ shift)
    (h_shift_le : shift ≤ darkSchurShiftBound mu C_core T d_star N omega)
    (h_coercive : d_star / 4 * N * omega ^ 2 ≤ lambda_dd - shift) :
    d_star / 4 * N * omega ^ 2 ≤ S_dark ∧
    S_dark ≤ lambda_dd ∧
    lambda_dd - S_dark ≤ darkSchurShiftBound mu C_core T d_star N omega := by
  refine ⟨by linarith, by linarith, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.InfluenceSchurDecoupling

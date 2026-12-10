import QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSemigroupSchurModel
import Mathlib.Tactic
/-!
# Dark-Subspace Semigroup Duhamel Decoupling and Local Schur Reduction — Theorems

This module proves the mathematical statements of Proposition
`prop:dark-semigroup-duhamel-and-local-schur`
(`general_graph_normal_form.tex`,
lines 2712–2880):
1. Imaginary-time simplex exponent cancellation and second-order Duhamel kernel bounds
   (Eqs. `eq:dark-semigroup-second-order-duhamel` and `eq:dark-semigroup-decoupling-bound`).
2. Simultaneous extensive and `N`-uniform `O(ω^2 / T)` dark-semigroup decoupling bounds
   (Eq. `eq:dark-semigroup-decoupling-bound`).
3. Higher-order adiabatic Schur-semigroup comparison bound
   (Eq. `eq:adiabatic-schur-semigroup-bound`).
4. Local incident-edge bright resolvent sandwich, leading Schur shift cluster bound, and
   resolvent perturbation bound (Eqs. `eq:local-incident-edge-bright-resolvent`,
   `eq:local-cluster-sum-leading-schur-shift`, and `eq:schur-shift-resolvent-perturbation-bound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSemigroupSchur

/-! ## Section 1: Second-Order Block-Duhamel Kernel & Imaginary-Time Simplex Exponent -/

/-- Exact cancellation of `(1 - s_1) γ + (s_1 - s_2) γ + s_2 γ = γ` in the imaginary-time
simplex exponent:
`duhamelSimplexExponent γ T s1 s2 = γ + 2 * T * (s1 - s2)`
(`general_graph_normal_form.tex`, lines 2830–2833). -/
theorem duhamelSimplexExponent_eq (γ T s1 s2 : ℝ) :
    duhamelSimplexExponent γ T s1 s2 = γ + 2 * T * (s1 - s2) := by
  unfold duhamelSimplexExponent
  ring

/-- Nonnegativity of `duhamelSecondOrderKernel T` for `0 < T`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
theorem duhamelSecondOrderKernel_nonneg {T : ℝ} (hT : 0 < T) :
    0 ≤ duhamelSecondOrderKernel T := by
  unfold duhamelSecondOrderKernel
  have h_exp : -2 * T + 1 ≤ Real.exp (-2 * T) := Real.add_one_le_exp (-2 * T)
  have h_num : 0 ≤ 2 * T - 1 + Real.exp (-2 * T) := by linarith
  have h_den : 0 < 4 * T ^ 2 := by positivity
  exact div_nonneg h_num h_den.le

/-- Upper bound `duhamelSecondOrderKernel T ≤ 1 / (2 * T)` for `0 < T`
(`general_graph_normal_form.tex`, line 2836). -/
theorem duhamelSecondOrderKernel_le_inv_two_T {T : ℝ} (hT : 0 < T) :
    duhamelSecondOrderKernel T ≤ 1 / (2 * T) := by
  unfold duhamelSecondOrderKernel
  have h_exp : Real.exp (-2 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_num : 2 * T - 1 + Real.exp (-2 * T) ≤ 2 * T := by linarith
  have h_den : 0 < 4 * T ^ 2 := by positivity
  calc
    (2 * T - 1 + Real.exp (-2 * T)) / (4 * T ^ 2)
      ≤ (2 * T) / (4 * T ^ 2) := div_le_div_of_nonneg_right h_num h_den.le
    _ = 1 / (2 * T) := by
        have hT_ne : T ≠ 0 := hT.ne'
        field_simp [hT_ne]
        ring

/-! ## Section 2: Simultaneous Extensive and `N`-Uniform `O(ω^2 / T)` Decoupling Bound -/

/-- Universal exponential damping inequality `x * exp(-x) ≤ exp(-1)` for all `x : ℝ`
(`general_graph_normal_form.tex`, line 2840). -/
theorem mul_exp_neg_le_exp_neg_one (x : ℝ) :
    x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h1 : x ≤ Real.exp (x - 1) := by
    have h_add := Real.add_one_le_exp (x - 1)
    linarith
  have h_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  calc
    x * Real.exp (-x)
      ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 h_pos.le
    _ = Real.exp ((x - 1) + (-x)) := (Real.exp_add (x - 1) (-x)).symm
    _ = Real.exp (-1) := by
        congr 1
        ring

/-- `N`-uniform domination `darkSemigroupExtensiveBound μ C_core T dStar N ω ≤ darkSemigroupUniformBound μ C_core T dStar ω`
for `0 < T`, `0 < dStar`, and `ω ≠ 0`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
theorem darkSemigroupExtensiveBound_le_uniformBound
    {μ C_core T dStar N ω : ℝ}
    (hT : 0 < T) (hd : 0 < dStar) (hω : ω ≠ 0) :
    darkSemigroupExtensiveBound μ C_core T dStar N ω ≤
      darkSemigroupUniformBound μ C_core T dStar ω := by
  have h_om2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have h_d_ne : dStar ≠ 0 := hd.ne'
  have h_t_ne : T ≠ 0 := hT.ne'
  have h_x :
      ((dStar / 4) * N * ω ^ 2) * Real.exp (-((dStar / 4) * N * ω ^ 2)) ≤ Real.exp (-1) :=
    mul_exp_neg_le_exp_neg_one ((dStar / 4) * N * ω ^ 2)
  have h_exp_neg : -((dStar / 4) * N * ω ^ 2) = -(dStar / 4) * N * ω ^ 2 := by ring
  rw [h_exp_neg] at h_x
  have h_fac_nonneg :
      0 ≤ 4 * Real.exp (-2 * μ) * C_core ^ 2 / (dStar * T * ω ^ 2) := by positivity
  have h_lhs_id :
      darkSemigroupExtensiveBound μ C_core T dStar N ω =
        (4 * Real.exp (-2 * μ) * C_core ^ 2 / (dStar * T * ω ^ 2)) *
          (((dStar / 4) * N * ω ^ 2) * Real.exp (-(dStar / 4) * N * ω ^ 2)) := by
    unfold darkSemigroupExtensiveBound
    field_simp [h_d_ne, hω, h_t_ne]
  have h_rhs_id :
      (4 * Real.exp (-2 * μ) * C_core ^ 2 / (dStar * T * ω ^ 2)) * Real.exp (-1) =
        darkSemigroupUniformBound μ C_core T dStar ω := by
    unfold darkSemigroupUniformBound
    have h_exp_sub : Real.exp (-2 * μ - 1) = Real.exp (-2 * μ) * Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
    rw [h_exp_sub]
    ring
  rw [h_lhs_id, ← h_rhs_id]
  exact mul_le_mul_of_nonneg_left h_x h_fac_nonneg

/-- Bound `darkSemigroupDuhamelBound ≤ darkSemigroupExtensiveBound` when `0 < T` and
`normHdb ^ 2 ≤ 2 * exp(-2 μ) * C_core ^ 2 * N`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
theorem darkSemigroupDuhamelBound_le_extensiveBound
    {μ C_core T dStar N ω normHdb : ℝ}
    (hT : 0 < T)
    (h_hdb : normHdb ^ 2 ≤ 2 * Real.exp (-2 * μ) * C_core ^ 2 * N) :
    darkSemigroupDuhamelBound T dStar N ω normHdb ≤
      darkSemigroupExtensiveBound μ C_core T dStar N ω := by
  unfold darkSemigroupDuhamelBound darkSemigroupExtensiveBound
  have h_ker_nonneg := duhamelSecondOrderKernel_nonneg hT
  have h_ker_le := duhamelSecondOrderKernel_le_inv_two_T hT
  have h_rhs_hdb_nonneg : 0 ≤ 2 * Real.exp (-2 * μ) * C_core ^ 2 * N :=
    le_trans (sq_nonneg normHdb) h_hdb
  have h_prod :
      duhamelSecondOrderKernel T * normHdb ^ 2 ≤
        (1 / (2 * T)) * (2 * Real.exp (-2 * μ) * C_core ^ 2 * N) :=
    mul_le_mul h_ker_le h_hdb (sq_nonneg normHdb) (by positivity)
  have h_simp :
      (1 / (2 * T)) * (2 * Real.exp (-2 * μ) * C_core ^ 2 * N) =
        (Real.exp (-2 * μ) * C_core ^ 2 / T) * N := by
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp [hT_ne]
  rw [h_simp] at h_prod
  calc
    duhamelSecondOrderKernel T * Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2
      = (duhamelSecondOrderKernel T * normHdb ^ 2) *
          Real.exp (-(dStar / 4) * N * ω ^ 2) := by ring
    _ ≤ ((Real.exp (-2 * μ) * C_core ^ 2 / T) * N) *
          Real.exp (-(dStar / 4) * N * ω ^ 2) :=
        mul_le_mul_of_nonneg_right h_prod (Real.exp_pos _).le

/-- Simultaneous extensive and `N`-uniform decoupling bound
`darkSemigroupDuhamelBound T dStar N ω normHdb ≤ min (darkSemigroupExtensiveBound ...) (darkSemigroupUniformBound ...)`
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
theorem darkSemigroupDuhamelBound_le_min
    {μ C_core T dStar N ω normHdb : ℝ}
    (hT : 0 < T) (hd : 0 < dStar) (hω : ω ≠ 0)
    (h_hdb : normHdb ^ 2 ≤ 2 * Real.exp (-2 * μ) * C_core ^ 2 * N) :
    darkSemigroupDuhamelBound T dStar N ω normHdb ≤
      min (darkSemigroupExtensiveBound μ C_core T dStar N ω)
          (darkSemigroupUniformBound μ C_core T dStar ω) := by
  have h_ext := darkSemigroupDuhamelBound_le_extensiveBound (dStar := dStar) (ω := ω) hT h_hdb
  have h_unif := darkSemigroupExtensiveBound_le_uniformBound
    (μ := μ) (C_core := C_core) (N := N) hT hd hω
  exact le_min h_ext (h_ext.trans h_unif)

/-! ## Section 3: Higher-Order Adiabatic Schur-Semigroup Comparison -/

/-- Nonnegativity of `adiabaticSchurSemigroupBound` for `0 ≤ normHdd, 0 ≤ normHdb, 0 ≤ normDeltaS`. -/
theorem adiabaticSchurSemigroupBound_nonneg
    {T dStar N ω normHdb normHdd normDeltaS : ℝ}
    (h_dd : 0 ≤ normHdd) (h_db : 0 ≤ normHdb) (h_dS : 0 ≤ normDeltaS) :
    0 ≤ adiabaticSchurSemigroupBound T dStar N ω normHdb normHdd normDeltaS := by
  unfold adiabaticSchurSemigroupBound
  have h_sum : 0 ≤ 1 + normHdd + normHdb + normDeltaS := by linarith
  positivity

/-- Upper bound `adiabaticSchurSemigroupBound ≤ (normHdb ^ 2 / (4 * T ^ 2)) * (1 + normHdd + normHdb + normDeltaS) * exp(-(d_* / 4) N ω^2)`
for `0 < T`, `0 ≤ dStar`, and `0 ≤ N`
(`general_graph_normal_form.tex`, Eq. `eq:adiabatic-schur-semigroup-bound`). -/
theorem adiabaticSchurSemigroupBound_le_inv_four_T_sq
    {T dStar N ω normHdb normHdd normDeltaS : ℝ}
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N)
    (h_dd : 0 ≤ normHdd) (h_db : 0 ≤ normHdb) (h_dS : 0 ≤ normDeltaS) :
    adiabaticSchurSemigroupBound T dStar N ω normHdb normHdd normDeltaS ≤
      (normHdb ^ 2 / (4 * T ^ 2)) * (1 + normHdd + normHdb + normDeltaS) *
        Real.exp (-(dStar / 4) * N * ω ^ 2) := by
  unfold adiabaticSchurSemigroupBound
  have h_term : 0 ≤ (dStar / 4) * N * ω ^ 2 := by positivity
  have h_base_le : 2 * T ≤ 2 * T + (dStar / 4) * N * ω ^ 2 := by linarith
  have h_sq_le : 4 * T ^ 2 ≤ (2 * T + (dStar / 4) * N * ω ^ 2) ^ 2 := by
    calc
      4 * T ^ 2 = (2 * T) * (2 * T) := by ring
      _ ≤ (2 * T + (dStar / 4) * N * ω ^ 2) * (2 * T + (dStar / 4) * N * ω ^ 2) :=
          mul_self_le_mul_self (by positivity) h_base_le
      _ = (2 * T + (dStar / 4) * N * ω ^ 2) ^ 2 := (sq _).symm
  have h_div :
      normHdb ^ 2 / (2 * T + (dStar / 4) * N * ω ^ 2) ^ 2 ≤
        normHdb ^ 2 / (4 * T ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg normHdb) (by positivity) h_sq_le
  have h_sum : 0 ≤ 1 + normHdd + normHdb + normDeltaS := by linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h_div h_sum)
    (Real.exp_pos _).le

/-! ## Section 4: Local Incident-Edge Bright Resolvent & Leading Schur Shift -/

/-- Two-sided sandwich `1 / (4 Δ T |Q|) ≤ localBrightResolventFactor T D_{∂Q} ≤ 1 / (4 T)`
when `0 < T`, `0 < Δ`, `0 < Q_card`, and `1 ≤ D_partial ≤ Δ * Q_card`
(`general_graph_normal_form.tex`, Eq. `eq:local-incident-edge-bright-resolvent`). -/
theorem localBrightResolventFactor_sandwich
    {T Δ Q_card D_partial : ℝ}
    (hT : 0 < T) (_hΔ : 0 < Δ) (_hQ : 0 < Q_card)
    (hD_low : 1 ≤ D_partial) (hD_up : D_partial ≤ Δ * Q_card) :
    1 / (4 * Δ * T * Q_card) ≤ localBrightResolventFactor T D_partial ∧
    localBrightResolventFactor T D_partial ≤ 1 / (4 * T) := by
  unfold localBrightResolventFactor
  have hD_pos : 0 < D_partial := by linarith
  have h_low : 1 / (4 * Δ * T * Q_card) ≤ 1 / (4 * T * D_partial) := by
    have h_den : 4 * T * D_partial ≤ 4 * Δ * T * Q_card := by
      calc
        4 * T * D_partial ≤ 4 * T * (Δ * Q_card) :=
          mul_le_mul_of_nonneg_left hD_up (by positivity)
        _ = 4 * Δ * T * Q_card := by ring
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h_den
  have h_up : 1 / (4 * T * D_partial) ≤ 1 / (4 * T) := by
    have h_den : 4 * T ≤ 4 * T * D_partial := by
      calc
        4 * T = 4 * T * 1 := by ring
        _ ≤ 4 * T * D_partial := mul_le_mul_of_nonneg_left hD_low (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h_den
  exact ⟨h_low, h_up⟩

/-- Nonnegativity of `leadingSchurShiftClusterBound μ C_core T N` for `0 < T` and `0 ≤ N`. -/
theorem leadingSchurShiftClusterBound_nonneg
    {μ C_core T N : ℝ} (hT : 0 < T) (hN : 0 ≤ N) :
    0 ≤ leadingSchurShiftClusterBound μ C_core T N := by
  unfold leadingSchurShiftClusterBound
  positivity

/-- Exact relation `leadingSchurShiftClusterBound μ C_core T N = (1 / 4) * (exp(-2 μ) * C_core^2 / T * N)`
(`general_graph_normal_form.tex`, Eq. `eq:local-cluster-sum-leading-schur-shift`). -/
theorem leadingSchurShiftClusterBound_eq_quarter
    (μ C_core T N : ℝ) :
    leadingSchurShiftClusterBound μ C_core T N =
      (1 / 4) * (Real.exp (-2 * μ) * C_core ^ 2 / T * N) := by
  unfold leadingSchurShiftClusterBound
  ring

/-- Nonnegativity of `schurShiftResolventPerturbationBound` for `0 < T`, `0 ≤ dStar`,
`0 ≤ N`, and `0 ≤ normWbb`. -/
theorem schurShiftResolventPerturbationBound_nonneg
    {T dStar N ω normHdb normWbb : ℝ}
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N) (hW : 0 ≤ normWbb) :
    0 ≤ schurShiftResolventPerturbationBound T dStar N ω normHdb normWbb := by
  unfold schurShiftResolventPerturbationBound
  have h_term : 0 ≤ (dStar / 4) * N * ω ^ 2 := by positivity
  have h_den : 0 < 2 * T + (dStar / 4) * N * ω ^ 2 := by linarith
  positivity

/-- Uniform upper bound `schurShiftResolventPerturbationBound ≤ normHdb ^ 2 * normWbb / (8 * T ^ 2)`
for `0 < T`, `0 ≤ dStar`, `0 ≤ N`, and `0 ≤ normWbb`
(`general_graph_normal_form.tex`, Eq. `eq:schur-shift-resolvent-perturbation-bound`). -/
theorem schurShiftResolventPerturbationBound_le_inv_eight_T_sq
    {T dStar N ω normHdb normWbb : ℝ}
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N) (hW : 0 ≤ normWbb) :
    schurShiftResolventPerturbationBound T dStar N ω normHdb normWbb ≤
      normHdb ^ 2 * normWbb / (8 * T ^ 2) := by
  unfold schurShiftResolventPerturbationBound
  have h_term : 0 ≤ (dStar / 4) * N * ω ^ 2 := by positivity
  have h_den : 8 * T ^ 2 ≤ 4 * T * (2 * T + (dStar / 4) * N * ω ^ 2) := by
    have h_inner : 2 * T ≤ 2 * T + (dStar / 4) * N * ω ^ 2 := by linarith
    calc
      8 * T ^ 2 = 4 * T * (2 * T) := by ring
      _ ≤ 4 * T * (2 * T + (dStar / 4) * N * ω ^ 2) :=
          mul_le_mul_of_nonneg_left h_inner (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h_den

end QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSemigroupSchur

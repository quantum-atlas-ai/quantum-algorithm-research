import QuantumAlgorithmResearch.LCHSCommutatorScaling.PairedClusterGeneratingModel
import Mathlib.Tactic
/-!
# Intersecting-Cluster Cumulant Decomposition and Pauli Influence Generating Function — Theorems

This module proves the mathematical statements of Proposition
`prop:paired-cluster-cumulant-and-influence-generating-function`
(`general_graph_normal_form.tex`,
lines 3067–3229):
1. Bipartite sublattice parity vanishing of odd-order diagonal Taylor jets
   (Eq. `eq:paired-cluster-cumulant-dark-exponent`).
2. Two-sided coercivity sandwich for the leading paired-cluster virtual-excitation rate and
   higher-order resolvent remainder bound
   (Eqs. `eq:leading-schur-shift-coercive-lower-bound`–`eq:paired-cluster-cumulant-remainder-bound`).
3. Exponentially weighted multi-site Pauli influence generating function bounds and
   connected-core extensive bound
   (Eqs. `eq:pauli-influence-generating-function`–`eq:core-operator-generating-function-bound`).
4. First-order scale-differential commutator inequality and Cauchy–Ovsyannikov scale bound
   (Eq. `eq:cauchy-ovsyannikov-generating-function-inequality`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-! ## Section 1: Bipartite Sublattice Parity Vanishing of Odd Diagonal Jets -/

/-- Bipartite sublattice parity vanishing of a single odd-order diagonal expectation
`⟨0^N| Q_{2j+1} |0^N⟩ = -⟨0^N| Q_{2j+1} |0^N⟩ = 0`
(`general_graph_normal_form.tex`, lines 3173–3180). -/
theorem oddJetTerm_eq_zero {qOdd : ℝ} (h_symm : qOdd = -qOdd) :
    qOdd = 0 := by
  linarith

/-- Vanishing of the odd-order diagonal jet series `oddJetSeries m omega qOdd = 0` when every
odd diagonal jet satisfies bipartite parity symmetry `qOdd j = -qOdd j`
(`general_graph_normal_form.tex`, Eq. `eq:paired-cluster-cumulant-dark-exponent`). -/
theorem oddJetSeries_eq_zero (m : ℕ) (omega : ℝ) (qOdd : ℕ → ℝ)
    (h_symm : ∀ j ∈ Finset.Icc 1 ((m - 1) / 2), qOdd j = -qOdd j) :
    oddJetSeries m omega qOdd = 0 := by
  unfold oddJetSeries
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have h0 : qOdd j = 0 := oddJetTerm_eq_zero (h_symm j hj)
  rw [h0, mul_zero]

/-! ## Section 2: Paired-Cluster Cumulant Leading Shift & Two-Sided Coercivity Sandwich -/

/-- Two-sided coercivity sandwich and extensive upper bound for the leading paired-cluster
virtual-excitation shift `s_{lead, [m]}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:leading-schur-shift-coercive-lower-bound`):
for `1 ≤ Delta`, `0 < T`, `1 ≤ m`, `0 ≤ hbdVecSq ≤ exp(-2 mu) * C_core^2 * N`, and
`leadingVirtualRateLower Delta T m hbdVecSq ≤ s_lead ≤ leadingVirtualRateUpper T hbdVecSq`,
we have `0 ≤ leadingVirtualRateLower ≤ s_lead ≤ leadingVirtualRateUpper ≤ leadingVirtualRateExtensiveUpper`. -/
theorem leadingVirtualRate_sandwich
    {Delta T mu C_core hbdVecSq s_lead : ℝ} {m N : ℕ}
    (hD : 1 ≤ Delta) (hT : 0 < T) (hm : 1 ≤ m)
    (h_sq0 : 0 ≤ hbdVecSq)
    (h_sq_ext : hbdVecSq ≤ Real.exp (-2 * mu) * C_core ^ 2 * (N : ℝ))
    (h_low : leadingVirtualRateLower Delta T m hbdVecSq ≤ s_lead)
    (h_up : s_lead ≤ leadingVirtualRateUpper T hbdVecSq) :
    0 ≤ leadingVirtualRateLower Delta T m hbdVecSq ∧
    leadingVirtualRateLower Delta T m hbdVecSq ≤ s_lead ∧
    s_lead ≤ leadingVirtualRateUpper T hbdVecSq ∧
    leadingVirtualRateUpper T hbdVecSq ≤ leadingVirtualRateExtensiveUpper mu T C_core N := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < Delta := by linarith
  have h_low_nonneg : 0 ≤ leadingVirtualRateLower Delta T m hbdVecSq := by
    unfold leadingVirtualRateLower
    positivity
  have h_ext :
      leadingVirtualRateUpper T hbdVecSq ≤
        leadingVirtualRateExtensiveUpper mu T C_core N := by
    unfold leadingVirtualRateUpper leadingVirtualRateExtensiveUpper
    calc
      hbdVecSq / (4 * T)
        ≤ (Real.exp (-2 * mu) * C_core ^ 2 * (N : ℝ)) / (4 * T) :=
          div_le_div_of_nonneg_right h_sq_ext (by positivity)
      _ = Real.exp (-2 * mu) * C_core ^ 2 / (4 * T) * (N : ℝ) := by ring
  exact ⟨h_low_nonneg, h_low, h_up, h_ext⟩

/-- Nonnegativity of `pairedClusterRemainderBound` for `0 < T`, `0 ≤ d_star`, and `0 ≤ wbbNorm`
(`general_graph_normal_form.tex`, Eq. `eq:paired-cluster-cumulant-remainder-bound`). -/
theorem pairedClusterRemainderBound_nonneg
    {T d_star omega hdbNorm wbbNorm : ℝ} (N : ℕ)
    (hT : 0 < T) (hd : 0 ≤ d_star) (hW : 0 ≤ wbbNorm) :
    0 ≤ pairedClusterRemainderBound T d_star omega hdbNorm wbbNorm N := by
  unfold pairedClusterRemainderBound
  have h_term : 0 ≤ d_star / 4 * (N : ℝ) * omega ^ 2 := by positivity
  have h_den : 0 < 2 * T + d_star / 4 * (N : ℝ) * omega ^ 2 := by linarith
  positivity

/-- Uniform upper bound `pairedClusterRemainderBound ≤ hdbNorm ^ 2 * wbbNorm / (8 * T ^ 2)`
for `0 < T`, `0 ≤ d_star`, and `0 ≤ wbbNorm`
(`general_graph_normal_form.tex`, Eq. `eq:paired-cluster-cumulant-remainder-bound`). -/
theorem pairedClusterRemainderBound_le_inv_eight_T_sq
    {T d_star omega hdbNorm wbbNorm : ℝ} (N : ℕ)
    (hT : 0 < T) (hd : 0 ≤ d_star) (hW : 0 ≤ wbbNorm) :
    pairedClusterRemainderBound T d_star omega hdbNorm wbbNorm N ≤
      hdbNorm ^ 2 * wbbNorm / (8 * T ^ 2) := by
  unfold pairedClusterRemainderBound
  have h_term : 0 ≤ d_star / 4 * (N : ℝ) * omega ^ 2 := by positivity
  have h_den : 8 * T ^ 2 ≤ 4 * T * (2 * T + d_star / 4 * (N : ℝ) * omega ^ 2) := by
    have h_in : 2 * T ≤ 2 * T + d_star / 4 * (N : ℝ) * omega ^ 2 := by linarith
    calc
      8 * T ^ 2 = 4 * T * (2 * T) := by ring
      _ ≤ 4 * T * (2 * T + d_star / 4 * (N : ℝ) * omega ^ 2) :=
          mul_le_mul_of_nonneg_left h_in (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h_den

/-! ## Section 3: Exponentially Weighted Multi-Site Pauli Influence Generating Function -/

/-- Nonnegativity of `pauliInfluenceGeneratingFn N theta Sigma` for `0 ≤ theta` and
nonnegative `Sigma r`. -/
theorem pauliInfluenceGeneratingFn_nonneg (N : ℕ) {theta : ℝ} {Sigma : ℕ → ℝ}
    (h_theta : 0 ≤ theta) (h_Sig : ∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) :
    0 ≤ pauliInfluenceGeneratingFn N theta Sigma := by
  unfold pauliInfluenceGeneratingFn
  refine Finset.sum_nonneg (fun r hr => ?_)
  exact mul_nonneg (pow_nonneg h_theta r) (h_Sig r hr)

/--Nonnegativity of `pauliInfluenceScaleDeriv N theta Sigma` for `0 ≤ theta` and
nonnegative `Sigma r`. -/
theorem pauliInfluenceScaleDeriv_nonneg (N : ℕ) {theta : ℝ} {Sigma : ℕ → ℝ}
    (h_theta : 0 ≤ theta) (h_Sig : ∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) :
    0 ≤ pauliInfluenceScaleDeriv N theta Sigma := by
  unfold pauliInfluenceScaleDeriv
  refine Finset.sum_nonneg (fun r hr => ?_)
  have h_pow : 0 ≤ theta ^ r := pow_nonneg h_theta r
  have h_sr : 0 ≤ Sigma r := h_Sig r hr
  positivity

/-- Lower bound `theta * Sigma 1 + theta ^ 2 * Sigma 2 ≤ pauliInfluenceGeneratingFn N theta Sigma`
for `2 ≤ N`, `0 ≤ theta`, and nonnegative `Sigma r`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-influence-generating-function`). -/
theorem pauliInfluenceGeneratingFn_ge_single_and_pair
    {N : ℕ} {theta : ℝ} {Sigma : ℕ → ℝ}
    (hN : 2 ≤ N) (h_theta : 0 ≤ theta)
    (h_Sig : ∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) :
    theta * Sigma 1 + theta ^ 2 * Sigma 2 ≤
      pauliInfluenceGeneratingFn N theta Sigma := by
  unfold pauliInfluenceGeneratingFn
  have h_sub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_Icc]
    rcases hr with rfl | rfl <;> omega
  have h_sum_le :
      (∑ r ∈ ({1, 2} : Finset ℕ), theta ^ r * Sigma r) ≤
        ∑ r ∈ Finset.Icc 1 N, theta ^ r * Sigma r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun r hr _ => ?_)
    exact mul_nonneg (pow_nonneg h_theta r) (h_Sig r hr)
  have h_pair :
      (∑ r ∈ ({1, 2} : Finset ℕ), theta ^ r * Sigma r) =
        theta * Sigma 1 + theta ^ 2 * Sigma 2 := by
    rw [Finset.sum_pair (by decide), pow_one]
  linarith

/-- Dominance `pauliInfluenceGeneratingFn N theta Sigma ≤ pauliInfluenceScaleDeriv N theta Sigma`
for `0 ≤ theta` and nonnegative `Sigma r`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-influence-generating-function`). -/
theorem pauliInfluenceGeneratingFn_le_scaleDeriv
    (N : ℕ) {theta : ℝ} {Sigma : ℕ → ℝ}
    (h_theta : 0 ≤ theta) (h_Sig : ∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) :
    pauliInfluenceGeneratingFn N theta Sigma ≤
      pauliInfluenceScaleDeriv N theta Sigma := by
  unfold pauliInfluenceGeneratingFn pauliInfluenceScaleDeriv
  refine Finset.sum_le_sum (fun r hr => ?_)
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hr_cast : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
  have h_term : 0 ≤ theta ^ r * Sigma r :=
    mul_nonneg (pow_nonneg h_theta r) (h_Sig r hr)
  calc
    theta ^ r * Sigma r
      = 1 * (theta ^ r * Sigma r) := by ring
    _ ≤ (r : ℝ) * (theta ^ r * Sigma r) :=
        mul_le_mul_of_nonneg_right hr_cast h_term
    _ = (r : ℝ) * theta ^ r * Sigma r := by ring

/-- Connected-core generating function properties for `0 ≤ theta ≤ (exp(mu) - 1) / 2` and
`0 ≤ C_core` (`general_graph_normal_form.tex`, Eq. `eq:core-operator-generating-function-bound`):
1. `0 ≤ coreGeneratingFunctionBound mu theta C_core N`,
2. `1 + 2 * theta ≤ exp(mu)`,
3. `(1 + 2 * theta) * exp(-mu) ≤ 1`,
4. `coreGeneratingFunctionBound mu theta C_core N ≤ C_core * N`. -/
theorem coreGeneratingFunctionBound_nonneg_and_le
    {mu theta C_core : ℝ} (N : ℕ)
    (h_theta0 : 0 ≤ theta) (h_theta_up : theta ≤ (Real.exp mu - 1) / 2)
    (hC : 0 ≤ C_core) :
    0 ≤ coreGeneratingFunctionBound mu theta C_core N ∧
    1 + 2 * theta ≤ Real.exp mu ∧
    (1 + 2 * theta) * Real.exp (-mu) ≤ 1 ∧
    coreGeneratingFunctionBound mu theta C_core N ≤ C_core * (N : ℝ) := by
  unfold coreGeneratingFunctionBound
  have h_nonneg : 0 ≤ (1 + 2 * theta) * Real.exp (-mu) * C_core * (N : ℝ) := by positivity
  have h_12 : 1 + 2 * theta ≤ Real.exp mu := by linarith
  have h_prod : (1 + 2 * theta) * Real.exp (-mu) ≤ 1 := by
    calc
      (1 + 2 * theta) * Real.exp (-mu)
        ≤ Real.exp mu * Real.exp (-mu) :=
          mul_le_mul_of_nonneg_right h_12 (Real.exp_pos _).le
      _ = Real.exp (mu + -mu) := (Real.exp_add mu (-mu)).symm
      _ = 1 := by simp
  have h_bound :
      (1 + 2 * theta) * Real.exp (-mu) * C_core * (N : ℝ) ≤ C_core * (N : ℝ) := by
    calc
      (1 + 2 * theta) * Real.exp (-mu) * C_core * (N : ℝ)
        = ((1 + 2 * theta) * Real.exp (-mu)) * (C_core * (N : ℝ)) := by ring
      _ ≤ 1 * (C_core * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h_prod (by positivity)
      _ = C_core * (N : ℝ) := one_mul _
  exact ⟨h_nonneg, h_12, h_prod, h_bound⟩

/-! ## Section 4: Scale-Differential Commutator Inequality -/

/-- Nonnegativity of `scaleDiffCommutatorBound` for `0 ≤ C_core`, `0 ≤ theta`, and
nonnegative `Sigma r`. -/
theorem scaleDiffCommutatorBound_nonneg
    {mu C_core theta : ℝ} (N : ℕ) {Sigma : ℕ → ℝ}
    (hC : 0 ≤ C_core) (h_theta : 0 ≤ theta)
    (h_Sig : ∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) :
    0 ≤ scaleDiffCommutatorBound mu C_core N theta Sigma := by
  unfold scaleDiffCommutatorBound
  have h_deriv := pauliInfluenceScaleDeriv_nonneg N h_theta h_Sig
  positivity

/-- Monotonicity of `scaleDiffCommutatorBound` in `Sigma` for `0 ≤ C_core` and `0 ≤ theta`. -/
theorem scaleDiffCommutatorBound_mono
    {mu C_core theta : ℝ} (N : ℕ) {Sigma₁ Sigma₂ : ℕ → ℝ}
    (hC : 0 ≤ C_core) (h_theta : 0 ≤ theta)
    (h_le : ∀ r ∈ Finset.Icc 1 N, Sigma₁ r ≤ Sigma₂ r) :
    scaleDiffCommutatorBound mu C_core N theta Sigma₁ ≤
      scaleDiffCommutatorBound mu C_core N theta Sigma₂ := by
  unfold scaleDiffCommutatorBound pauliInfluenceScaleDeriv
  have h_sum :
      (∑ r ∈ Finset.Icc 1 N, (r : ℝ) * theta ^ r * Sigma₁ r) ≤
        ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * theta ^ r * Sigma₂ r := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have h_pow : 0 ≤ theta ^ r := pow_nonneg h_theta r
    exact mul_le_mul_of_nonneg_left (h_le r hr) (by positivity)
  exact mul_le_mul_of_nonneg_left h_sum (by positivity)

/-- Specialization of `pauliInfluenceScaleDeriv` at `theta = 1`:
`pauliInfluenceScaleDeriv N 1 Sigma = ∑_{r=1}^N r * Sigma r`
(`general_graph_normal_form.tex`, line 3166). -/
theorem pauliInfluenceScaleDeriv_at_one (N : ℕ) (Sigma : ℕ → ℝ) :
    pauliInfluenceScaleDeriv N 1 Sigma =
      ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * Sigma r := by
  unfold pauliInfluenceScaleDeriv
  refine Finset.sum_congr rfl (fun r _ => by ring)

/-- Domination of the exact exponential scale-differential commutator bound by the
Cauchy–Ovsyannikov scale bound for `1 ≤ theta < exp(mu)`
(`general_graph_normal_form.tex`, Eq. `eq:cauchy-ovsyannikov-generating-function-inequality`
and line 3163):
`scaleDiffCommutatorBound mu C_core N theta Sigma ≤ cauchyOvsyannikovGeneratingBound mu theta C_core N Sigma`. -/
theorem scaleDiffCommutatorBound_le_cauchyOvsyannikov
    {mu theta C_core : ℝ} (N : ℕ) {Sigma : ℕ → ℝ}
    (h_theta1 : 1 ≤ theta) (h_theta_lt : theta < Real.exp mu)
    (hC : 0 ≤ C_core) (h_Sig : ∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) :
    scaleDiffCommutatorBound mu C_core N theta Sigma ≤
      cauchyOvsyannikovGeneratingBound mu theta C_core N Sigma := by
  unfold scaleDiffCommutatorBound cauchyOvsyannikovGeneratingBound
  have h_theta_pos : 0 < theta := by linarith
  have h_log_nonneg : 0 ≤ Real.log theta := Real.log_nonneg h_theta1
  have h_log_lt : Real.log theta < mu := by
    have h1 : Real.log theta < Real.log (Real.exp mu) :=
      Real.log_lt_log h_theta_pos h_theta_lt
    rwa [Real.log_exp] at h1
  let x : ℝ := mu - Real.log theta
  have hx_pos : 0 < x := sub_pos.mpr h_log_lt
  have h_exp_le : Real.exp (-mu) ≤ Real.exp (-x) := by
    dsimp [x]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_damp : Real.exp (-x) * (Real.exp 1 * x) ≤ 1 := by
    have h1 : x ≤ Real.exp (x - 1) := by
      have h_add := Real.add_one_le_exp (x - 1)
      linarith
    calc
      Real.exp (-x) * (Real.exp 1 * x)
        = Real.exp 1 * (x * Real.exp (-x)) := by ring
      _ ≤ Real.exp 1 * (Real.exp (x - 1) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (Real.exp_pos 1).le
      _ = Real.exp 1 * Real.exp ((x - 1) + (-x)) := by rw [← Real.exp_add]
      _ = Real.exp (1 + ((x - 1) + (-x))) := (Real.exp_add 1 _).symm
      _ = 1 := by
          have h_z : 1 + ((x - 1) + (-x)) = 0 := by ring
          rw [h_z, Real.exp_zero]
  have h_exp_bound : Real.exp (-mu) ≤ 1 / (Real.exp 1 * x) := by
    have h_prod : Real.exp (-mu) * (Real.exp 1 * x) ≤ 1 := by
      calc
        Real.exp (-mu) * (Real.exp 1 * x)
          ≤ Real.exp (-x) * (Real.exp 1 * x) :=
            mul_le_mul_of_nonneg_right h_exp_le (by positivity)
        _ ≤ 1 := h_damp
    exact (le_div_iff₀ (by positivity)).mpr h_prod
  have h_deriv_nonneg : 0 ≤ pauliInfluenceScaleDeriv N theta Sigma :=
    pauliInfluenceScaleDeriv_nonneg N h_theta_pos.le h_Sig
  have h_coeff :
      2 * Real.exp (-mu) * C_core ≤ 2 * C_core / (Real.exp 1 * x) := by
    calc
      2 * Real.exp (-mu) * C_core
        = (2 * C_core) * Real.exp (-mu) := by ring
      _ ≤ (2 * C_core) * (1 / (Real.exp 1 * x)) :=
          mul_le_mul_of_nonneg_left h_exp_bound (by positivity)
      _ = 2 * C_core / (Real.exp 1 * x) := by ring
  exact mul_le_mul_of_nonneg_right h_coeff h_deriv_nonneg

end QuantumAlgorithmResearch.LCHSCommutatorScaling

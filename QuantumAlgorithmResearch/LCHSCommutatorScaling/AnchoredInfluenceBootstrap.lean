import QuantumAlgorithmResearch.LCHSCommutatorScaling.AnchoredInfluenceBootstrapModel
import Mathlib.Tactic
/-!
# General `r`-Site Pauli Correlation Hierarchy and Anchored Influence Bootstrap — Theorems

This module proves the mathematical statements of Proposition
`prop:characteristic-transport-and-anchored-influence-bootstrap`
(`general_graph_normal_form.tex`,
lines 3231–3374):
1. All-order `r`-site inclusive Pauli correlation hierarchy coefficients, `r = 1`
   specialization, and Cauchy exponential-polynomial envelope bound
   (Eq. `eq:general-r-site-correlation-hierarchy`).
2. Anchored two-to-one shell dominance, closed Riccati bootstrap comparison, and
   dual-regime end-to-end generator and propagator bounds
   (Eqs. `eq:anchored-two-to-one-shell-dominance`–`eq:anchored-bootstrap-end-to-end-bounds`).
3. Unconditional truncated-Duhamel generating-function bound
   (Eq. `eq:truncated-duhamel-generating-function-bound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.AnchoredInfluenceBootstrap

open scoped BigOperators

/-! ## Section 1: All-Order `r`-Site Inclusive Pauli Correlation Hierarchy -/

/-- Strict positivity of `rSiteHierarchyCoeff Delta mu r j` for `0 ≤ Delta`, `0 < mu`,
and `1 ≤ j ≤ r` (`general_graph_normal_form.tex`, Eq. `eq:general-r-site-correlation-hierarchy`). -/
theorem rSiteHierarchyCoeff_pos {Delta mu : ℝ} {r j : ℕ}
    (hD : 0 ≤ Delta) (hmu : 0 < mu) (hj1 : 1 ≤ j) (_hjr : j ≤ r) :
    0 < rSiteHierarchyCoeff Delta mu r j := by
  unfold rSiteHierarchyCoeff
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < r - j + 1 := by omega
  have hs_cast : (0 : ℝ) < ((r - j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hs_pos
  have hfac : (0 : ℝ) < ((r - j + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Exact specialization `rSiteHierarchyCoeff Delta mu 1 1 = 3 * (Delta + 1)^2 / (e * mu)`
at `r = 1, j = 1` (`general_graph_normal_form.tex`, line 3255). -/
theorem rSiteHierarchyCoeff_one_one (Delta mu : ℝ) :
    rSiteHierarchyCoeff Delta mu 1 1 = 3 * (Delta + 1) ^ 2 / (Real.exp 1 * mu) := by
  unfold rSiteHierarchyCoeff
  norm_num
  ring

/-- Nonnegativity of `rSiteInclusiveHierarchyBound` for `0 ≤ Delta`, `0 < mu`,
`0 ≤ coreNormZ`, and nonnegative shell sums `SigmaInc`. -/
theorem rSiteInclusiveHierarchyBound_nonneg
    {Delta mu coreNormZ : ℝ} (r : ℕ) {SigmaInc : ℕ → ℝ}
    (hD : 0 ≤ Delta) (hmu : 0 < mu) (hZ : 0 ≤ coreNormZ)
    (h_sig : ∀ j ∈ Finset.Icc 1 r, 0 ≤ SigmaInc j)
    (h_next : 0 ≤ SigmaInc (r + 1)) :
    0 ≤ rSiteInclusiveHierarchyBound Delta mu coreNormZ r SigmaInc := by
  unfold rSiteInclusiveHierarchyBound rSiteNextShellCoupling
  have h_sum :
      0 ≤ ∑ j ∈ Finset.Icc 1 r, rSiteHierarchyCoeff Delta mu r j * coreNormZ * SigmaInc j := by
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hj_mem := Finset.mem_Icc.mp hj
    have h_c := (rSiteHierarchyCoeff_pos hD hmu hj_mem.1 hj_mem.2).le
    have h_sj := h_sig j hj
    positivity
  have h_tail :
      0 ≤ 2 * ((r : ℝ) + 1) * (Delta + 1) * Real.exp (-mu) * coreNormZ * SigmaInc (r + 1) := by
    positivity
  linarith

/-- Monotonicity of `rSiteInclusiveHierarchyBound` in `SigmaInc`. -/
theorem rSiteInclusiveHierarchyBound_mono
    {Delta mu coreNormZ : ℝ} (r : ℕ) {Sigma₁ Sigma₂ : ℕ → ℝ}
    (hD : 0 ≤ Delta) (hmu : 0 < mu) (hZ : 0 ≤ coreNormZ)
    (h_le : ∀ j ∈ Finset.Icc 1 r, Sigma₁ j ≤ Sigma₂ j)
    (h_next : Sigma₁ (r + 1) ≤ Sigma₂ (r + 1)) :
    rSiteInclusiveHierarchyBound Delta mu coreNormZ r Sigma₁ ≤
      rSiteInclusiveHierarchyBound Delta mu coreNormZ r Sigma₂ := by
  unfold rSiteInclusiveHierarchyBound rSiteNextShellCoupling
  have h_sum :
      (∑ j ∈ Finset.Icc 1 r, rSiteHierarchyCoeff Delta mu r j * coreNormZ * Sigma₁ j) ≤
        ∑ j ∈ Finset.Icc 1 r, rSiteHierarchyCoeff Delta mu r j * coreNormZ * Sigma₂ j := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj_mem := Finset.mem_Icc.mp hj
    have h_c := (rSiteHierarchyCoeff_pos hD hmu hj_mem.1 hj_mem.2).le
    exact mul_le_mul_of_nonneg_left (h_le j hj) (mul_nonneg h_c hZ)
  have h_tail :
      2 * ((r : ℝ) + 1) * (Delta + 1) * Real.exp (-mu) * coreNormZ * Sigma₁ (r + 1) ≤
        2 * ((r : ℝ) + 1) * (Delta + 1) * Real.exp (-mu) * coreNormZ * Sigma₂ (r + 1) :=
    mul_le_mul_of_nonneg_left h_next (by positivity)
  linarith

/-- Specialization of `rSiteInclusiveHierarchyBound` at `r = 1` with `SigmaPair = 2 * SigmaInc 2`,
recovering the two-point correlation hierarchy bound of `PauliWeightShells`
(`general_graph_normal_form.tex`, line 3255). -/
theorem rSiteInclusiveHierarchyBound_r_one
    (Delta mu coreNormZ : ℝ) (SigmaInc : ℕ → ℝ) (SigmaPair : ℝ)
    (h_pair : SigmaPair = 2 * SigmaInc 2) :
    rSiteInclusiveHierarchyBound Delta mu coreNormZ 1 SigmaInc =
      (3 * (Delta + 1) ^ 2 / (Real.exp 1 * mu)) * coreNormZ * SigmaInc 1 +
        2 * (Delta + 1) * Real.exp (-mu) * coreNormZ * SigmaPair := by
  unfold rSiteInclusiveHierarchyBound rSiteNextShellCoupling
  rw [Finset.Icc_self, Finset.sum_singleton, rSiteHierarchyCoeff_one_one, h_pair]
  push_cast
  ring

/-- Cauchy exponential-polynomial envelope bound
`(q_len * exp(-(mu * q_len / s)))^s ≤ (s / (e * mu))^s` for `1 ≤ s`, `0 < mu`, `0 ≤ q_len`
(`general_graph_normal_form.tex`, line 3349). -/
theorem cauchy_exp_poly_envelope_bound
    {mu q_len : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hmu : 0 < mu) (hq : 0 ≤ q_len) :
    (q_len * Real.exp (-(mu * q_len / (s : ℝ)))) ^ s ≤
      ((s : ℝ) / (Real.exp 1 * mu)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  let x : ℝ := mu * q_len / (s : ℝ)
  have hx_damp : x * Real.exp (-x) * Real.exp 1 ≤ 1 := by
    have h1 : x ≤ Real.exp (x - 1) := by
      have h_add := Real.add_one_le_exp (x - 1)
      linarith
    calc
      x * Real.exp (-x) * Real.exp 1
        ≤ Real.exp (x - 1) * Real.exp (-x) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            hexp1.le
      _ = Real.exp ((x - 1) + (-x)) * Real.exp 1 := by rw [← Real.exp_add]
      _ = Real.exp (((x - 1) + (-x)) + 1) := (Real.exp_add _ 1).symm
      _ = 1 := by
          have hz : ((x - 1) + (-x)) + 1 = 0 := by ring
          rw [hz, Real.exp_zero]
  have h_base : q_len * Real.exp (-x) ≤ (s : ℝ) / (Real.exp 1 * mu) := by
    have h_prod : (q_len * Real.exp (-x)) * (Real.exp 1 * mu) ≤ (s : ℝ) := by
      have h_eq :
          (q_len * Real.exp (-x)) * (Real.exp 1 * mu) =
            (s : ℝ) * (x * Real.exp (-x) * Real.exp 1) := by
        dsimp [x]
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        field_simp [hs_ne]
      rw [h_eq]
      calc
        (s : ℝ) * (x * Real.exp (-x) * Real.exp 1)
          ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left hx_damp hs_pos.le
        _ = (s : ℝ) := mul_one _
    exact (le_div_iff₀ (by positivity)).mpr h_prod
  exact pow_le_pow_left₀ (by positivity) h_base s

/-! ## Section 2: Anchored Two-to-One Shell Dominance & Closed Riccati Bootstrap -/

/-- Composite two-site inclusive influence bound under single-site proportionality and
two-to-one shell dominance
(`general_graph_normal_form.tex`, Eq. `eq:anchored-two-to-one-shell-dominance`). -/
theorem anchoredTwoShell_dominance
    {Sigma1 Sigma2 kappa_pair Upsilon_1 deltaHNorm C_pair N omega T_star : ℝ} (m : ℕ)
    (h_kap : 0 ≤ kappa_pair)
    (h_s1 : Sigma1 ≤ Upsilon_1 * deltaHNorm)
    (h_s2 : Sigma2 ≤ kappa_pair * Sigma1 + C_pair * N * (|omega| ^ m + Real.exp (-Real.pi * T_star) * |omega|)) :
    Sigma2 ≤ anchoredTwoShellBound kappa_pair Upsilon_1 deltaHNorm C_pair N omega T_star m := by
  unfold anchoredTwoShellBound
  have h_mul : kappa_pair * Sigma1 ≤ kappa_pair * (Upsilon_1 * deltaHNorm) :=
    mul_le_mul_of_nonneg_left h_s1 h_kap
  linarith

/-- Closed Riccati bootstrap comparison under logarithmic horizon matching
`exp(-π T_*) ≤ |ω|^m` and the window condition
`α_{boot} v(ω) + β_{boot} v(ω)^2 ≤ 2 C_{boot} |ω|^{m + 1}`
(`general_graph_normal_form.tex`, Eqs. `eq:closed-anchored-riccati-ode`–`eq:anchored-bootstrap-end-to-end-bounds`). -/
theorem anchoredRiccati_bootstrap_comparison
    {C_boot alpha_boot beta_boot omega T_star : ℝ} {m : ℕ}
    (hC : 0 ≤ C_boot)
    (h_hor : Real.exp (-Real.pi * T_star) ≤ |omega| ^ m)
    (h_win :
      alpha_boot * anchoredBootstrapMajorant C_boot omega m +
        beta_boot * (anchoredBootstrapMajorant C_boot omega m) ^ 2 ≤
          2 * C_boot * |omega| ^ (m + 1)) :
    anchoredRiccatiRHS C_boot alpha_boot beta_boot omega T_star
        (anchoredBootstrapMajorant C_boot omega m) m ≤
      anchoredBootstrapMajorantDeriv C_boot omega m := by
  unfold anchoredRiccatiRHS anchoredBootstrapMajorantDeriv
  have h_exp_om : Real.exp (-Real.pi * T_star) * |omega| ≤ |omega| ^ (m + 1) := by
    calc
      Real.exp (-Real.pi * T_star) * |omega|
        ≤ |omega| ^ m * |omega| := mul_le_mul_of_nonneg_right h_hor (abs_nonneg omega)
      _ = |omega| ^ (m + 1) := (pow_succ |omega| m).symm
  have h_force :
      C_boot * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|) ≤
        2 * C_boot * |omega| ^ (m + 1) := by
    have h_sum :
        |omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega| ≤
          2 * |omega| ^ (m + 1) := by linarith
    calc
      C_boot * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|)
        ≤ C_boot * (2 * |omega| ^ (m + 1)) := mul_le_mul_of_nonneg_left h_sum hC
      _ = 2 * C_boot * |omega| ^ (m + 1) := by ring
  linarith

/-- End-to-end generator and dual-regime propagator bounds from the anchored bootstrap
(`general_graph_normal_form.tex`, Eq. `eq:anchored-bootstrap-end-to-end-bounds`). -/
theorem anchored_end_to_end_generator_and_propagator_bounds
    {deltaH_total phiNorm deltaH_anc propDiff K_phi K_anc K_norm d_star N omega : ℝ}
    {m : ℕ}
    (hm : 1 ≤ m) (hd : 0 < d_star) (hN : 0 < N) (hω : omega ≠ 0)
    (hK_eq : K_norm = K_phi + K_anc) (hK_nonneg : 0 ≤ K_norm)
    (h_tri : deltaH_total ≤ phiNorm + deltaH_anc)
    (h_phi : phiNorm ≤ K_phi * N * |omega| ^ (m + 1))
    (h_anc : deltaH_anc ≤ K_anc * N * |omega| ^ (m + 1))
    (h_prop :
      propDiff ≤
        ((1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) /
          ((d_star / 4) * N * omega ^ 2)) * deltaH_total) :
    deltaH_total ≤ K_norm * N * |omega| ^ (m + 1) ∧
    propDiff ≤ anchoredEndToEndPropagatorBound K_norm d_star N omega m := by
  have h_gen : deltaH_total ≤ K_norm * N * |omega| ^ (m + 1) := by
    rw [hK_eq]
    linarith
  unfold anchoredEndToEndPropagatorBound
  let γ : ℝ := (d_star / 4) * N * omega ^ 2
  have h_om2 : 0 < omega ^ 2 := sq_pos_of_ne_zero hω
  have hγ_pos : 0 < γ := by positivity
  have h_neg_γ : -(d_star / 4) * N * omega ^ 2 = -γ := by
    dsimp [γ]
    ring
  have h_exp_pos : 0 < Real.exp (-(d_star / 4) * N * omega ^ 2) := Real.exp_pos _
  have h_exp_le : Real.exp (-(d_star / 4) * N * omega ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have h_num_nonneg : 0 ≤ 1 - Real.exp (-(d_star / 4) * N * omega ^ 2) := by linarith
  have h_damp_nonneg :
      0 ≤ (1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) / γ :=
    div_nonneg h_num_nonneg hγ_pos.le
  have h_prop_gen :
      propDiff ≤
        ((1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) / γ) *
          (K_norm * N * |omega| ^ (m + 1)) :=
    h_prop.trans (mul_le_mul_of_nonneg_left h_gen h_damp_nonneg)
  have h_damp_le_one :
      (1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) / γ ≤ 1 := by
    have h_add := Real.add_one_le_exp (-γ)
    have h_neg : -γ = -(d_star / 4) * N * omega ^ 2 := by
      dsimp [γ]
      ring
    rw [h_neg] at h_add
    have h_num_le : 1 - Real.exp (-(d_star / 4) * N * omega ^ 2) ≤ γ := by linarith
    exact (div_le_one hγ_pos).mpr h_num_le
  have h_bound1 : propDiff ≤ K_norm * N * |omega| ^ (m + 1) := by
    calc
      propDiff
        ≤ ((1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) / γ) *
            (K_norm * N * |omega| ^ (m + 1)) := h_prop_gen
      _ ≤ 1 * (K_norm * N * |omega| ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right h_damp_le_one (by positivity)
      _ = K_norm * N * |omega| ^ (m + 1) := one_mul _
  have h_damp_le_inv :
      (1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) / γ ≤ 1 / γ := by
    have h_num_le : 1 - Real.exp (-(d_star / 4) * N * omega ^ 2) ≤ 1 := by linarith
    exact div_le_div_of_nonneg_right h_num_le hγ_pos.le
  have h_pow_split : |omega| ^ (m + 1) = |omega| ^ (m - 1) * omega ^ 2 := by
    have hm_eq : m - 1 + 2 = m + 1 := by omega
    calc
      |omega| ^ (m + 1) = |omega| ^ (m - 1 + 2) := by rw [hm_eq]
      _ = |omega| ^ (m - 1) * |omega| ^ 2 := pow_add |omega| (m - 1) 2
      _ = |omega| ^ (m - 1) * omega ^ 2 := by rw [sq_abs]
  have h_bound2 : propDiff ≤ (4 * K_norm / d_star) * |omega| ^ (m - 1) := by
    calc
      propDiff
        ≤ ((1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) / γ) *
            (K_norm * N * |omega| ^ (m + 1)) := h_prop_gen
      _ ≤ (1 / γ) * (K_norm * N * |omega| ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right h_damp_le_inv (by positivity)
      _ = (4 * K_norm / d_star) * |omega| ^ (m - 1) := by
          dsimp [γ]
          rw [h_pow_split]
          have hd_ne : d_star ≠ 0 := hd.ne'
          have hN_ne : N ≠ 0 := hN.ne'
          field_simp [hd_ne, hN_ne, hω]
  exact ⟨h_gen, le_min h_bound1 h_bound2⟩

/-! ## Section 3: Unconditional Truncated-Duhamel Generating-Function Bound -/

/-- Nonnegativity and scale-contraction upper bound for `truncatedDuhamelGeneratingBound`
when `0 ≤ theta ≤ (exp(nu_pp) - 1) / 2` and `0 ≤ L_F, 0 ≤ coreNormW, 0 ≤ N`
(`general_graph_normal_form.tex`, Eq. `eq:truncated-duhamel-generating-function-bound`). -/
theorem truncatedDuhamelGeneratingBound_nonneg_and_le
    {theta nu_pp L_F coreNormW N : ℝ}
    (h_th0 : 0 ≤ theta) (h_th_up : theta ≤ (Real.exp nu_pp - 1) / 2)
    (hL : 0 ≤ L_F) (hW : 0 ≤ coreNormW) (hN : 0 ≤ N) :
    0 ≤ truncatedDuhamelGeneratingBound theta nu_pp L_F coreNormW N ∧
    (1 + 2 * theta) * Real.exp (-nu_pp) ≤ 1 ∧
    truncatedDuhamelGeneratingBound theta nu_pp L_F coreNormW N ≤
      L_F * coreNormW * N := by
  unfold truncatedDuhamelGeneratingBound
  have h_nonneg : 0 ≤ (1 + 2 * theta) * Real.exp (-nu_pp) * L_F * coreNormW * N := by
    positivity
  have h_12 : 1 + 2 * theta ≤ Real.exp nu_pp := by linarith
  have h_prod : (1 + 2 * theta) * Real.exp (-nu_pp) ≤ 1 := by
    calc
      (1 + 2 * theta) * Real.exp (-nu_pp)
        ≤ Real.exp nu_pp * Real.exp (-nu_pp) :=
          mul_le_mul_of_nonneg_right h_12 (Real.exp_pos _).le
      _ = Real.exp (nu_pp + -nu_pp) := (Real.exp_add nu_pp (-nu_pp)).symm
      _ = 1 := by simp
  have h_le :
      (1 + 2 * theta) * Real.exp (-nu_pp) * L_F * coreNormW * N ≤
        L_F * coreNormW * N := by
    calc
      (1 + 2 * theta) * Real.exp (-nu_pp) * L_F * coreNormW * N
        = ((1 + 2 * theta) * Real.exp (-nu_pp)) * (L_F * coreNormW * N) := by ring
      _ ≤ 1 * (L_F * coreNormW * N) :=
          mul_le_mul_of_nonneg_right h_prod (by positivity)
      _ = L_F * coreNormW * N := one_mul _
  exact ⟨h_nonneg, h_prod, h_le⟩

/-- Monotonicity of `truncatedDuhamelGeneratingBound` in `coreNormW` for `0 ≤ theta`,
`0 ≤ L_F`, and `0 ≤ N`. -/
theorem truncatedDuhamelGeneratingBound_mono
    {theta nu_pp L_F W₁ W₂ N : ℝ}
    (h_th0 : 0 ≤ theta) (hL : 0 ≤ L_F) (hN : 0 ≤ N) (hW : W₁ ≤ W₂) :
    truncatedDuhamelGeneratingBound theta nu_pp L_F W₁ N ≤
      truncatedDuhamelGeneratingBound theta nu_pp L_F W₂ N := by
  unfold truncatedDuhamelGeneratingBound
  have h_fac : 0 ≤ (1 + 2 * theta) * Real.exp (-nu_pp) * L_F := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW h_fac) hN

end QuantumAlgorithmResearch.LCHSCommutatorScaling.AnchoredInfluenceBootstrap

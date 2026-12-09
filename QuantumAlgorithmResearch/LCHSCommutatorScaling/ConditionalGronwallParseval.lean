import QuantumAlgorithmResearch.LCHSCommutatorScaling.ConditionalGronwallParsevalModel
import Mathlib.Tactic
/-!
# Conditional Riccati–Grönwall Closure and Unconditional Pauli–Parseval Frobenius Identity — Theorems

This module proves the mathematical statements of Proposition
`prop:conditional-gronwall-and-pauli-parseval`
(`general_graph_normal_form.tex`,
lines 1884–2036):
1. `N`-independent Riccati–Grönwall reduction under the relative connected-core commutator
   modulus hypothesis and logarithmic horizon `exp(-2 π T_*) ≤ 1 / N^2`
   (Eqs. `eq:relative-core-commutator-hypothesis` and `eq:riccati-gronwall-differential-inequality`).
2. Riccati–Grönwall bootstrap comparison inequality for `v(ω) = (2 C_m / (m + 1)) ω^{m + 1}`
   and extensive generator/Gram operator-norm bounds at general `m` and at `m = 2, 3`
   (Eq. `eq:conditional-gronwall-generator-and-gram-bounds`).
3. Unconditional finite-set Pauli–Parseval support-overlap identity and vertex Cauchy–Schwarz
   inequality (Eq. `eq:pauli-parseval-support-identity`).
4. Unconditional connected-core normalized Frobenius commutator bound
   (Eq. `eq:pauli-frobenius-commutator-bound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.ConditionalGronwallParseval

open scoped BigOperators

/-! ## Section 1: Relative Connected-Core Commutator Modulus & Riccati–Grönwall Reduction -/

/-- Logarithmic horizon tail suppression: when `1 ≤ N` and
`exp(-2 π T_*) ≤ 1 / (N : ℝ)^2`, we have
`(N : ℝ) * exp(-2 π T_*) ≤ 1 / (N : ℝ)` and `1 / (N : ℝ) ≤ 1`. -/
theorem tail_factor_le_one_of_exp_le_inv_sq {T_star : ℝ} {N : ℕ}
    (hN : 1 ≤ N)
    (h_exp : Real.exp (-2 * Real.pi * T_star) ≤ 1 / ((N : ℝ) ^ 2)) :
    (N : ℝ) * Real.exp (-2 * Real.pi * T_star) ≤ 1 / (N : ℝ) ∧
    1 / (N : ℝ) ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  refine ⟨?_, div_le_one_of_le₀ hN1 hN_pos.le⟩
  calc
    (N : ℝ) * Real.exp (-2 * Real.pi * T_star)
      ≤ (N : ℝ) * (1 / ((N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h_exp hN_pos.le
    _ = 1 / (N : ℝ) := by
        field_simp [hN_ne]

/-- For `0 ≤ T_*` and `0 ≤ C_{tail, 1}`, the effective linear growth rate satisfies
`riccatiGronwallAlpha alpha_0 C_tail1 T_star ≤ alpha_0 + C_tail1`. -/
theorem riccatiGronwallAlpha_le_sum {alpha_0 C_tail1 T_star : ℝ}
    (hC : 0 ≤ C_tail1) (hT : 0 ≤ T_star) :
    riccatiGronwallAlpha alpha_0 C_tail1 T_star ≤ alpha_0 + C_tail1 := by
  unfold riccatiGronwallAlpha
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : Real.exp (-2 * Real.pi * T_star) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h_prod : C_tail1 * Real.exp (-2 * Real.pi * T_star) ≤ C_tail1 * 1 :=
    mul_le_mul_of_nonneg_left hexp hC
  linarith

/-- Rescaling the extensive generator-error derivative bound by `N > 0` yields the
`N`-independent Riccati–Grönwall right-hand side (`general_graph_normal_form.tex`,
Eq. `eq:riccati-gronwall-differential-inequality`). -/
theorem rescaled_error_flow_le_riccatiGronwallRHS
    {derivNorm C_m ω alpha_T beta_0 u : ℝ} {m N : ℕ}
    (hN : 1 ≤ N)
    (h_ext :
      derivNorm ≤
        (N : ℝ) * (C_m * |ω| ^ m) +
          (N : ℝ) * (alpha_T * u) +
          (N : ℝ) * (beta_0 * u ^ 2)) :
    derivNorm / (N : ℝ) ≤ riccatiGronwallRHS C_m ω alpha_T beta_0 u m := by
  unfold riccatiGronwallRHS
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [div_le_iff₀ hN_pos]
  linarith

/-! ## Section 2: Riccati–Grönwall Bootstrap Comparison & Extensive Bounds -/

/-- Riccati–Grönwall bootstrap comparison inequality on `0 ≤ ω ≤ 1`
(`general_graph_normal_form.tex`, lines 1989–2002):
for `0 ≤ C_m`, `0 ≤ ω ≤ 1`, if
`alpha_T * ω ≤ (m + 1) / 4` and `beta_0 * gronwallMajorantProfile C_m ω m ≤ (m + 1) / 4`,
then:
1. `alpha_T * gronwallMajorantProfile C_m ω m ≤ (1 / 2) * C_m * ω ^ m`,
2. `beta_0 * (gronwallMajorantProfile C_m ω m) ^ 2 ≤ (1 / 2) * C_m * ω ^ m`,
3. `C_m * ω ^ m + alpha_T * v + beta_0 * v ^ 2 ≤ gronwallMajorantDeriv C_m ω m`. -/
theorem gronwall_bootstrap_comparison
    {C_m ω alpha_T beta_0 : ℝ} {m : ℕ}
    (hCm : 0 ≤ C_m) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (h_alpha_win : alpha_T * ω ≤ ((m : ℝ) + 1) / 4)
    (h_beta_win : beta_0 * gronwallMajorantProfile C_m ω m ≤ ((m : ℝ) + 1) / 4) :
    alpha_T * gronwallMajorantProfile C_m ω m ≤ (1 / 2) * C_m * ω ^ m ∧
    beta_0 * (gronwallMajorantProfile C_m ω m) ^ 2 ≤ (1 / 2) * C_m * ω ^ m ∧
    C_m * ω ^ m +
        alpha_T * gronwallMajorantProfile C_m ω m +
        beta_0 * (gronwallMajorantProfile C_m ω m) ^ 2 ≤
      gronwallMajorantDeriv C_m ω m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_ne : (m : ℝ) + 1 ≠ 0 := hm_pos.ne'
  have h_v_nonneg : 0 ≤ gronwallMajorantProfile C_m ω m := by
    unfold gronwallMajorantProfile
    positivity
  have h_coeff_nonneg : 0 ≤ (2 * C_m / ((m : ℝ) + 1)) * ω ^ m := by positivity
  have h_term1 : alpha_T * gronwallMajorantProfile C_m ω m ≤ (1 / 2) * C_m * ω ^ m := by
    calc
      alpha_T * gronwallMajorantProfile C_m ω m
        = (alpha_T * ω) * ((2 * C_m / ((m : ℝ) + 1)) * ω ^ m) := by
          unfold gronwallMajorantProfile
          rw [pow_succ]
          ring
      _ ≤ (((m : ℝ) + 1) / 4) * ((2 * C_m / ((m : ℝ) + 1)) * ω ^ m) :=
          mul_le_mul_of_nonneg_right h_alpha_win h_coeff_nonneg
      _ = (1 / 2) * C_m * ω ^ m := by
          field_simp [hm_ne]
          ring
  have h_pow_le : ω ^ (m + 1) ≤ ω ^ m := by
    calc
      ω ^ (m + 1) = ω ^ m * ω := pow_succ ω m
      _ ≤ ω ^ m * 1 := mul_le_mul_of_nonneg_left hω1 (pow_nonneg hω0 m)
      _ = ω ^ m := mul_one _
  have h_term2 :
      beta_0 * (gronwallMajorantProfile C_m ω m) ^ 2 ≤ (1 / 2) * C_m * ω ^ m := by
    calc
      beta_0 * (gronwallMajorantProfile C_m ω m) ^ 2
        = (beta_0 * gronwallMajorantProfile C_m ω m) *
            gronwallMajorantProfile C_m ω m := by ring
      _ ≤ (((m : ℝ) + 1) / 4) * gronwallMajorantProfile C_m ω m :=
          mul_le_mul_of_nonneg_right h_beta_win h_v_nonneg
      _ = (1 / 2) * C_m * ω ^ (m + 1) := by
          unfold gronwallMajorantProfile
          field_simp [hm_ne]
          ring
      _ ≤ (1 / 2) * C_m * ω ^ m :=
          mul_le_mul_of_nonneg_left h_pow_le (by positivity)
  unfold gronwallMajorantDeriv
  refine ⟨h_term1, h_term2, by linarith⟩

/-- Extensive generator and Gram operator-norm bounds from the rescaled Grönwall bound
(`general_graph_normal_form.tex`, Eq. `eq:conditional-gronwall-generator-and-gram-bounds`):
when `u ≤ (2 C_m / (m + 1)) |ω|^{m + 1}`, `deltaHNorm ≤ N * u`,
`gramDiffNorm ≤ damping * deltaHNorm`, `0 ≤ damping ≤ 1`, and `0 ≤ C_m`, both
`deltaHNorm` and `gramDiffNorm` are bounded by `extensiveGronwallGeneratorBound C_m ω m N`. -/
theorem extensive_generator_and_gram_bounds
    {C_m ω u deltaHNorm gramDiffNorm damping : ℝ} {m N : ℕ}
    (hCm : 0 ≤ C_m) (hd0 : 0 ≤ damping) (hd1 : damping ≤ 1)
    (hu : u ≤ (2 * C_m / ((m : ℝ) + 1)) * |ω| ^ (m + 1))
    (hDH : deltaHNorm ≤ (N : ℝ) * u)
    (hGram : gramDiffNorm ≤ damping * deltaHNorm) :
    deltaHNorm ≤ extensiveGronwallGeneratorBound C_m ω m N ∧
    gramDiffNorm ≤ extensiveGronwallGeneratorBound C_m ω m N := by
  unfold extensiveGronwallGeneratorBound
  have h_ext : deltaHNorm ≤ (2 * C_m / ((m : ℝ) + 1)) * (N : ℝ) * |ω| ^ (m + 1) := by
    calc
      deltaHNorm
        ≤ (N : ℝ) * u := hDH
      _ ≤ (N : ℝ) * ((2 * C_m / ((m : ℝ) + 1)) * |ω| ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)
      _ = (2 * C_m / ((m : ℝ) + 1)) * (N : ℝ) * |ω| ^ (m + 1) := by ring
  have h_rhs_nonneg : 0 ≤ (2 * C_m / ((m : ℝ) + 1)) * (N : ℝ) * |ω| ^ (m + 1) := by
    positivity
  refine ⟨h_ext, ?_⟩
  calc
    gramDiffNorm
      ≤ damping * deltaHNorm := hGram
    _ ≤ damping * ((2 * C_m / ((m : ℝ) + 1)) * (N : ℝ) * |ω| ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left h_ext hd0
    _ ≤ 1 * ((2 * C_m / ((m : ℝ) + 1)) * (N : ℝ) * |ω| ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right hd1 h_rhs_nonneg
    _ = (2 * C_m / ((m : ℝ) + 1)) * (N : ℝ) * |ω| ^ (m + 1) := one_mul _

/-- Specialization of `extensiveGronwallGeneratorBound` at `m = 2`:
`extensiveGronwallGeneratorBound C_2 ω 2 N = (2 * C_2 / 3) * N * |ω|^3`. -/
theorem extensiveGronwallGeneratorBound_m2 (C_2 ω : ℝ) (N : ℕ) :
    extensiveGronwallGeneratorBound C_2 ω 2 N = (2 * C_2 / 3) * (N : ℝ) * |ω| ^ 3 := by
  unfold extensiveGronwallGeneratorBound
  ring

/-- Specialization of `extensiveGronwallGeneratorBound` at `m = 3`:
`extensiveGronwallGeneratorBound C_3 ω 3 N = (C_3 / 2) * N * |ω|^4`. -/
theorem extensiveGronwallGeneratorBound_m3 (C_3 ω : ℝ) (N : ℕ) :
    extensiveGronwallGeneratorBound C_3 ω 3 N = (C_3 / 2) * (N : ℝ) * |ω| ^ 4 := by
  unfold extensiveGronwallGeneratorBound
  ring

/-! ## Section 3: Unconditional Pauli–Parseval Support-Overlap Identity -/

/-- Nonnegativity of `siteOverlapSq P_set supp w v` for `w P ≥ 0`. -/
theorem siteOverlapSq_nonneg {ι V_idx : Type*} [DecidableEq V_idx]
    (P_set : Finset ι) (supp : ι → Finset V_idx) {w : ι → ℝ} (v : V_idx)
    (hw : ∀ P ∈ P_set, 0 ≤ w P) :
    0 ≤ siteOverlapSq P_set supp w v := by
  unfold siteOverlapSq
  refine Finset.sum_nonneg (fun P hP => ?_)
  exact hw P (Finset.mem_of_mem_filter P hP)

/-- Monotonicity of `siteOverlapSq P_set supp w v` in `w`. -/
theorem siteOverlapSq_mono {ι V_idx : Type*} [DecidableEq V_idx]
    (P_set : Finset ι) (supp : ι → Finset V_idx) {w₁ w₂ : ι → ℝ} (v : V_idx)
    (hw : ∀ P ∈ P_set, w₁ P ≤ w₂ P) :
    siteOverlapSq P_set supp w₁ v ≤ siteOverlapSq P_set supp w₂ v := by
  unfold siteOverlapSq
  refine Finset.sum_le_sum (fun P hP => ?_)
  exact hw P (Finset.mem_of_mem_filter P hP)

/-- Exact finite-set Pauli–Parseval support-overlap identity
(`general_graph_normal_form.tex`, Eq. `eq:pauli-parseval-support-identity`):
when every `P ∈ P_set` has `supp P ⊆ V`,
`∑_{v ∈ V} siteOverlapSq P_set supp w v = ∑_{P ∈ P_set} |supp(P)| w(P)`. -/
theorem pauli_parseval_support_identity {ι V_idx : Type*} [DecidableEq V_idx]
    (P_set : Finset ι) (V : Finset V_idx)
    (supp : ι → Finset V_idx) (w : ι → ℝ)
    (h_sub : ∀ P ∈ P_set, supp P ⊆ V) :
    (∑ v ∈ V, siteOverlapSq P_set supp w v) =
      pauliSupportWeightedSum P_set supp w := by
  unfold siteOverlapSq pauliSupportWeightedSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  have h_ind :
      (∑ x ∈ V, if x ∈ supp P then w P else 0) =
        ∑ _x ∈ supp P, w P := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => h_sub P hP hx
  rw [h_ind, Finset.sum_const, nsmul_eq_mul]

/-- Finite-set Cauchy–Schwarz inequality across vertices `v ∈ V`:
`(∑_{v ∈ V} p(v))^2 ≤ |V| * ∑_{v ∈ V} p(v)^2`. -/
theorem sq_sum_le_card_mul_sum_sq {V_idx : Type*}
    (V : Finset V_idx) (p : V_idx → ℝ) :
    (∑ v ∈ V, p v) ^ 2 ≤ (V.card : ℝ) * (∑ v ∈ V, (p v) ^ 2) := by
  have h_nonneg : 0 ≤ ∑ u ∈ V, ∑ v ∈ V, (p u - p v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h_inner : ∀ u : V_idx,
      (∑ v ∈ V, (p u - p v) ^ 2) =
        (V.card : ℝ) * (p u) ^ 2 + (∑ v ∈ V, (p v) ^ 2) - 2 * (p u * ∑ v ∈ V, p v) := by
    intro u
    have h1 : ∀ v : V_idx, (p u - p v) ^ 2 = (p u) ^ 2 + (p v) ^ 2 - 2 * (p u * p v) :=
      fun _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  have h_sum_inner :
      (∑ u ∈ V, ∑ v ∈ V, (p u - p v) ^ 2) =
        ∑ u ∈ V, ((V.card : ℝ) * (p u) ^ 2 + (∑ v ∈ V, (p v) ^ 2) - 2 * (p u * ∑ v ∈ V, p v)) :=
    Finset.sum_congr rfl (fun u _ => h_inner u)
  have h_expand :
      (∑ u ∈ V, ∑ v ∈ V, (p u - p v) ^ 2) =
        2 * ((V.card : ℝ) * (∑ v ∈ V, (p v) ^ 2) - (∑ v ∈ V, p v) ^ 2) := by
    rw [h_sum_inner, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-! ## Section 4: Unconditional Connected-Core Normalized Frobenius Commutator Bound -/

/-- Unconditional connected-core normalized Frobenius commutator bound
(`general_graph_normal_form.tex`, Eq. `eq:pauli-frobenius-commutator-bound`):
if every `Q ∈ cores` has `suppCore Q ⊆ V`, `p v ≥ 0` on `V`, and vertex-incidence
weight sum `∑_{Q ∈ cores : v ∈ suppCore Q} coreWeight Q ≤ (Δ + 1) exp(-μ) coreNormZ`,
then `coreFrobeniusCommutatorSum cores suppCore coreWeight p ≤ coreFrobeniusCommutatorBound V Δ μ coreNormZ p`. -/
theorem coreFrobeniusCommutatorSum_le_bound {CoreIdx V_idx : Type*} [DecidableEq V_idx]
    (cores : Finset CoreIdx) (V : Finset V_idx)
    (suppCore : CoreIdx → Finset V_idx) (coreWeight : CoreIdx → ℝ) (p : V_idx → ℝ)
    {Δ μ coreNormZ : ℝ}
    (h_sub : ∀ Q ∈ cores, suppCore Q ⊆ V)
    (hp : ∀ v ∈ V, 0 ≤ p v)
    (h_inc : ∀ v ∈ V,
      (∑ Q ∈ cores.filter (fun Q => v ∈ suppCore Q), coreWeight Q) ≤
        (Δ + 1) * Real.exp (-μ) * coreNormZ) :
    coreFrobeniusCommutatorSum cores suppCore coreWeight p ≤
      coreFrobeniusCommutatorBound V Δ μ coreNormZ p := by
  unfold coreFrobeniusCommutatorSum coreFrobeniusCommutatorBound
  have h_swap :
      (∑ Q ∈ cores, coreWeight Q * (2 * ∑ v ∈ suppCore Q, p v)) =
        2 * ∑ v ∈ V, (∑ Q ∈ cores.filter (fun Q => v ∈ suppCore Q), coreWeight Q) * p v := by
    calc
      (∑ Q ∈ cores, coreWeight Q * (2 * ∑ v ∈ suppCore Q, p v))
        = 2 * ∑ Q ∈ cores, coreWeight Q * (∑ v ∈ suppCore Q, p v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun Q _ => by ring)
      _ = 2 * ∑ Q ∈ cores, ∑ v ∈ V, if v ∈ suppCore Q then coreWeight Q * p v else 0 := by
          congr 1
          refine Finset.sum_congr rfl (fun Q hQ => ?_)
          rw [Finset.mul_sum]
          have h_filter : suppCore Q = V.filter (fun v => v ∈ suppCore Q) := by
            ext v
            simp only [Finset.mem_filter]
            exact ⟨fun hv => ⟨h_sub Q hQ hv, hv⟩, fun h => h.2⟩
          conv_lhs => rw [h_filter, Finset.sum_filter]
      _ = 2 * ∑ v ∈ V, ∑ Q ∈ cores, if v ∈ suppCore Q then coreWeight Q * p v else 0 := by
          rw [Finset.sum_comm]
      _ = 2 * ∑ v ∈ V, (∑ Q ∈ cores.filter (fun Q => v ∈ suppCore Q), coreWeight Q) * p v := by
          congr 1
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Finset.sum_mul, Finset.sum_filter]
  rw [h_swap]
  have h_sum_le :
      (∑ v ∈ V, (∑ Q ∈ cores.filter (fun Q => v ∈ suppCore Q), coreWeight Q) * p v) ≤
        ∑ v ∈ V, ((Δ + 1) * Real.exp (-μ) * coreNormZ) * p v := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    exact mul_le_mul_of_nonneg_right (h_inc v hv) (hp v hv)
  calc
    2 * ∑ v ∈ V, (∑ Q ∈ cores.filter (fun Q => v ∈ suppCore Q), coreWeight Q) * p v
      ≤ 2 * ∑ v ∈ V, ((Δ + 1) * Real.exp (-μ) * coreNormZ) * p v :=
        mul_le_mul_of_nonneg_left h_sum_le (by norm_num)
    _ = 2 * (Δ + 1) * Real.exp (-μ) * coreNormZ * (∑ v ∈ V, p v) := by
        rw [← Finset.mul_sum]
        ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling.ConditionalGronwallParseval

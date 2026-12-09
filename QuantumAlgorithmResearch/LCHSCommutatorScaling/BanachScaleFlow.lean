import QuantumAlgorithmResearch.LCHSCommutatorScaling.BanachScaleFlowModel
/-!
# Banach-Scale Ovsyannikov Commutator Bounds and Finite-Horizon Flow Map — Theorems

This module proves the mathematical statements of Proposition `prop:banach-scale-finite-horizon-flow`
(`general_graph_normal_form.tex`,
lines 817–962):
1. Ovsyannikov step-splitting equal-increment identity and factorial-power cancellation
   `(k : ℝ)^k ≤ exp(k) * k!`, `factorialPowerRatio k ≤ 1`.
2. Symmetric and single-scale Ovsyannikov commutator bounds on `{B_μ}_{μ > 0}` and the
   iterated `k`-simplex Dyson term bound `≤ ρ^k`.
3. Finite-horizon Banach-scale Dyson geometric series contraction and half-radius `(1/6) x_μ` bound.
4. Nonnegativity, monotonicity, paper equivalence, and extensive `O(N)` global operator-norm
   bound for the finite-horizon right-logarithmic flow map `F_{T_*}(ω, 2TL + W)`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BanachScaleFlow

open scoped BigOperators

/-! ## Section 1: Ovsyannikov Step-Splitting & Factorial-Power Cancellation -/

/-- Equal-increment step positivity: for `μ' < μ` and `1 ≤ k`,
`0 < ovsyannikovStepWidth μ μ' k`. -/
theorem ovsyannikovStepWidth_pos {μ μ' : ℝ} {k : ℕ} (hμ : μ' < μ) (hk : 1 ≤ k) :
    0 < ovsyannikovStepWidth μ μ' k := by
  unfold ovsyannikovStepWidth
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  exact div_pos (sub_pos.mpr hμ) hk_pos

/-- Equal-increment partition identity: for `1 ≤ k`,
`(k : ℝ) * ovsyannikovStepWidth μ μ' k = μ - μ'`. -/
theorem mul_ovsyannikovStepWidth (μ μ' : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ovsyannikovStepWidth μ μ' k = μ - μ' := by
  unfold ovsyannikovStepWidth
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hk))
  exact mul_div_cancel₀ (μ - μ') hk_ne

/-- Inductive step ratio bound `((k + 1 : ℝ)) ^ k ≤ exp(1) * (k : ℝ) ^ k` for all `k : ℕ`. -/
theorem succ_pow_le_exp_one_mul_pow (k : ℕ) :
    ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    exact Real.one_le_exp (by norm_num)
  | succ n =>
    set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h_split : ((m : ℝ) + 1) = (1 + 1 / (m : ℝ)) * (m : ℝ) := by
      field_simp [hm_ne]
    have h_one_add : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / (m : ℝ))
    have h_pow_exp : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc
        (1 + 1 / (m : ℝ)) ^ m
          ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (by positivity) h_one_add m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by
            rw [mul_one_div_cancel hm_ne]
    calc
      ((m : ℝ) + 1) ^ m
        = (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := by
          rw [h_split, mul_pow]
      _ ≤ Real.exp 1 * (m : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right h_pow_exp (by positivity)

/-- Factorial-power bound `(k : ℝ) ^ k ≤ exp(k) * k!` for all `k : ℕ`
(`general_graph_normal_form.tex`, line 941). -/
theorem pow_self_le_exp_mul_factorial :
    ∀ k : ℕ, (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_self_le_exp_mul_factorial k
    have h_step := succ_pow_le_exp_one_mul_pow k
    have h_mul : ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (Real.exp (k : ℝ) * (k.factorial : ℝ)) :=
      h_step.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos 1).le)
    have h_exp : Real.exp 1 * Real.exp (k : ℝ) = Real.exp (((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one, add_comm]
    have h_fac : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      (((k + 1 : ℕ) : ℝ)) ^ (k + 1)
        = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ']
      _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (Real.exp (k : ℝ) * (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left h_mul (by positivity)
      _ = (Real.exp 1 * Real.exp (k : ℝ)) * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by ring
      _ = Real.exp (((k + 1 : ℕ) : ℝ)) * (((k + 1).factorial : ℕ) : ℝ) := by
          rw [h_exp, h_fac]

/-- Nonnegativity of `factorialPowerRatio k = k^k / (exp(k) * k!)`. -/
theorem factorialPowerRatio_nonneg (k : ℕ) :
    0 ≤ factorialPowerRatio k := by
  unfold factorialPowerRatio
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  positivity

/-- Factorial-power cancellation bound `k^k / (exp(k) * k!) ≤ 1` for all `k : ℕ`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-dyson-term` and line 941). -/
theorem factorialPowerRatio_le_one (k : ℕ) :
    factorialPowerRatio k ≤ 1 := by
  unfold factorialPowerRatio
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hden : 0 < Real.exp (k : ℝ) * (k.factorial : ℝ) := mul_pos (Real.exp_pos _) hfac
  rw [div_le_one hden]
  exact pow_self_le_exp_mul_factorial k

/-! ## Section 2: Symmetric Ovsyannikov Commutator Bound & Iterated Simplex Bound -/

/-- Positivity of the single-scale Ovsyannikov commutator factor `4 (Δ + 1) / (e (μ - μ'))`. -/
theorem ovsyannikovScaleLossFactor_pos {Δ μ μ' : ℝ} (hΔ : 0 ≤ Δ) (hμ : μ' < μ) :
    0 < ovsyannikovScaleLossFactor Δ μ μ' := by
  unfold ovsyannikovScaleLossFactor
  have h_sub : 0 < μ - μ' := sub_pos.mpr hμ
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Monotonicity of the Banach scale `{B_μ}_{μ > 0}` reduces the symmetric Ovsyannikov
commutator bound to the single-scale Ovsyannikov bound (`general_graph_normal_form.tex`,
Eq. `eq:ovsyannikov-commutator-bound`). -/
theorem ovsyannikovSymBound_le_scaleBound {Δ μ μ' w_μ w_μ' x_μ x_μ' : ℝ}
    (hΔ : 0 ≤ Δ) (hμ : μ' < μ)
    (hw0 : 0 ≤ w_μ') (hw : w_μ' ≤ w_μ)
    (hx0 : 0 ≤ x_μ') (hx : x_μ' ≤ x_μ) :
    ovsyannikovSymBound Δ μ μ' w_μ w_μ' x_μ x_μ' ≤
      ovsyannikovScaleBound Δ μ μ' w_μ x_μ := by
  unfold ovsyannikovSymBound ovsyannikovScaleBound
  have h_sub : 0 < μ - μ' := sub_pos.mpr hμ
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_pref : 0 ≤ 2 * (Δ + 1) / (Real.exp 1 * (μ - μ')) := by positivity
  have hw_μ : 0 ≤ w_μ := hw0.trans hw
  have hx_μ : 0 ≤ x_μ := hx0.trans hx
  have h_prod1 : x_μ * w_μ' ≤ w_μ * x_μ := by
    calc
      x_μ * w_μ' ≤ x_μ * w_μ := mul_le_mul_of_nonneg_left hw hx_μ
      _ = w_μ * x_μ := mul_comm _ _
  have h_prod2 : w_μ * x_μ' ≤ w_μ * x_μ :=
    mul_le_mul_of_nonneg_left hx hw_μ
  have h_sum : x_μ * w_μ' + w_μ * x_μ' ≤ 2 * (w_μ * x_μ) := by linarith
  calc
    (2 * (Δ + 1) / (Real.exp 1 * (μ - μ'))) * (x_μ * w_μ' + w_μ * x_μ')
      ≤ (2 * (Δ + 1) / (Real.exp 1 * (μ - μ'))) * (2 * (w_μ * x_μ)) :=
        mul_le_mul_of_nonneg_left h_sum h_pref
    _ = (4 * (Δ + 1) / (Real.exp 1 * (μ - μ'))) * w_μ * x_μ := by ring

/-- Zero-field diagonal commutator bound `4 Δ T / (e (μ - μ')) x_μ ≤ 8 Δ T / (e (μ - μ')) x_μ`
(`general_graph_normal_form.tex`, line 839). -/
theorem zeroFieldAdLossBound_le_double {Δ T μ μ' x_μ : ℝ}
    (hΔ : 0 ≤ Δ) (hT : 0 ≤ T) (hμ : μ' < μ) (hx : 0 ≤ x_μ) :
    zeroFieldAdLossBound Δ T μ μ' x_μ ≤
      (8 * Δ * T / (Real.exp 1 * (μ - μ'))) * x_μ := by
  unfold zeroFieldAdLossBound
  have h_sub : 0 < μ - μ' := sub_pos.mpr hμ
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_num : 4 * Δ * T ≤ 8 * Δ * T := by nlinarith
  have h_div : 4 * Δ * T / (Real.exp 1 * (μ - μ')) ≤ 8 * Δ * T / (Real.exp 1 * (μ - μ')) :=
    div_le_div_of_nonneg_right h_num (by positivity)
  exact mul_le_mul_of_nonneg_right h_div hx

/-- Exact factorization of the `k`-simplex Ovsyannikov product into
`factorialPowerRatio k * (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-dyson-term`). -/
theorem ovsyannikovIteratedSimplexTerm_eq (Δ T_star μ μ' w_μ : ℝ) (k : ℕ) :
    ovsyannikovIteratedSimplexTerm Δ T_star μ μ' w_μ k =
      factorialPowerRatio k * (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k := by
  unfold ovsyannikovIteratedSimplexTerm factorialPowerRatio ovsyannikovDysonRatio
  have h_exp : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  simp only [div_pow, mul_pow, h_exp]
  ring

/-- Cancellation of `(k : ℝ)^k / (exp(k) * k!) ≤ 1` in the `k`-simplex Ovsyannikov term:
`ovsyannikovIteratedSimplexTerm Δ T_star μ μ' w_μ k ≤ (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-dyson-term`). -/
theorem ovsyannikovIteratedSimplexTerm_le_dysonRatio_pow
    {Δ T_star μ μ' w_μ : ℝ} (k : ℕ)
    (hρ : 0 ≤ ovsyannikovDysonRatio Δ T_star μ μ' w_μ) :
    ovsyannikovIteratedSimplexTerm Δ T_star μ μ' w_μ k ≤
      (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k := by
  rw [ovsyannikovIteratedSimplexTerm_eq]
  calc
    factorialPowerRatio k * (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k
      ≤ 1 * (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k :=
        mul_le_mul_of_nonneg_right (factorialPowerRatio_le_one k) (pow_nonneg hρ k)
    _ = (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k := one_mul _

/-! ## Section 3: Banach-Scale Finite-Horizon Dyson Contraction -/

/-- Standard telescoping identity `(1 - ρ) * ∑_{k=0}^K ρ^k = 1 - ρ^{K + 1}`. -/
theorem one_sub_mul_geom_sum (ρ : ℝ) :
    ∀ K : ℕ, (1 - ρ) * (∑ k ∈ Finset.range (K + 1), ρ ^ k) = 1 - ρ ^ (K + 1)
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum ρ K]
    ring

/-- Partial geometric series upper bound `∑_{k=0}^K ρ^k ≤ 1 / (1 - ρ)` for `0 ≤ ρ < 1`. -/
theorem geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), ρ ^ k) ≤ 1 / (1 - ρ) := by
  have h_sub : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [le_div_iff₀ h_sub, mul_comm, one_sub_mul_geom_sum]
  have h_pow : 0 ≤ ρ ^ (K + 1) := pow_nonneg hρ0 (K + 1)
  linarith

/-- Finite-horizon Dyson filter partial sum bound: for `0 ≤ ρ < 1` and `0 ≤ x_μ`,
`∑_{k=0}^K (1 / 12) ρ^k x_μ ≤ (1 / (12 (1 - ρ))) x_μ`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-finite-horizon-contraction`). -/
theorem banachScalePartialDysonFilterSum_le_bound
    {ρ x_μ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : 0 ≤ x_μ) (K : ℕ) :
    banachScalePartialDysonFilterSum ρ x_μ K ≤ banachScaleDysonFilterBound ρ x_μ := by
  unfold banachScalePartialDysonFilterSum banachScaleDysonFilterBound
  have h_factor :
      (∑ k ∈ Finset.range (K + 1), (1 / 12 : ℝ) * ρ ^ k * x_μ) =
        (1 / 12 : ℝ) * (∑ k ∈ Finset.range (K + 1), ρ ^ k) * x_μ := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [h_factor]
  have h_geom := geom_sum_le_inv_one_sub hρ0 hρ1 K
  have h12 : (1 / 12 : ℝ) * (∑ k ∈ Finset.range (K + 1), ρ ^ k) ≤
      (1 / 12 : ℝ) * (1 / (1 - ρ)) :=
    mul_le_mul_of_nonneg_left h_geom (by norm_num)
  calc
    (1 / 12 : ℝ) * (∑ k ∈ Finset.range (K + 1), ρ ^ k) * x_μ
      ≤ ((1 / 12 : ℝ) * (1 / (1 - ρ))) * x_μ :=
        mul_le_mul_of_nonneg_right h12 hx
    _ = (1 / (12 * (1 - ρ))) * x_μ := by
        rw [one_div_mul_one_div]

/-- Half-radius Dyson filter contraction: when `ρ ≤ 1 / 2` and `0 ≤ x_μ`,
`(1 / (12 (1 - ρ))) x_μ ≤ (1 / 6) x_μ`. -/
theorem banachScaleDysonFilterBound_le_one_sixth
    {ρ x_μ : ℝ} (hρ_half : ρ ≤ 1 / 2) (hx : 0 ≤ x_μ) :
    banachScaleDysonFilterBound ρ x_μ ≤ (1 / 6 : ℝ) * x_μ := by
  unfold banachScaleDysonFilterBound
  have h_denom : (6 : ℝ) ≤ 12 * (1 - ρ) := by linarith
  have h_frac : 1 / (12 * (1 - ρ)) ≤ (1 / 6 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) h_denom
  exact mul_le_mul_of_nonneg_right h_frac hx

/-! ## Section 4: Finite-Horizon Right-Logarithmic Flow Map Bound -/

/-- Comparison between the exact two-half-step `outerDoubleCommFactor Δ T ν_2 w_μ` and
`4 * (perturbedAdLossFactor Δ T ν_2 w_μ) ^ 2` (`general_graph_normal_form.tex`, lines 952–960). -/
theorem outerDoubleCommFactor_le_four_perturbedAdLossFactor_sq
    {Δ T ν_2 w_μ : ℝ} (hΔ : 0 ≤ Δ) (hT : 0 ≤ T) (hν2 : 0 < ν_2) (hw : 0 ≤ w_μ) :
    outerDoubleCommFactor Δ T ν_2 w_μ ≤
      4 * (perturbedAdLossFactor Δ T ν_2 w_μ) ^ 2 := by
  unfold outerDoubleCommFactor perturbedAdLossFactor
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_den : 0 < Real.exp 1 * ν_2 := mul_pos h_exp hν2
  have h_base_nonneg :
      0 ≤ 8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w_μ / (Real.exp 1 * ν_2) := by
    positivity
  have h_base_le :
      8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w_μ / (Real.exp 1 * ν_2) ≤
        2 * ((8 * Δ * T + 4 * (Δ + 1) * w_μ) / (Real.exp 1 * ν_2)) := by
    rw [← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h_den.le
    nlinarith
  calc
    (8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w_μ / (Real.exp 1 * ν_2)) ^ 2
      ≤ (2 * ((8 * Δ * T + 4 * (Δ + 1) * w_μ) / (Real.exp 1 * ν_2))) ^ 2 :=
        pow_le_pow_left₀ h_base_nonneg h_base_le 2
    _ = 4 * ((8 * Δ * T + 4 * (Δ + 1) * w_μ) / (Real.exp 1 * ν_2)) ^ 2 := by ring

/-- Nonnegativity of `finiteHorizonFlowCoreBound`. -/
theorem finiteHorizonFlowCoreBound_nonneg
    {Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ : ℝ}
    (hΔ : 0 ≤ Δ) (hT : 0 ≤ T) (hν1 : 0 < ν_1) (hν2 : 0 < ν_2)
    (hw : 0 ≤ w_μ) (hρ1 : ρ < 1)
    (hcP'' : 0 ≤ cPlus_μ'') (hcM : 0 ≤ cMinus_μ) (hcP : 0 ≤ cPlus_μ) :
    0 ≤ finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ := by
  unfold finiteHorizonFlowCoreBound perturbedAdLossFactor outerDoubleCommFactor
  have h_sub : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_ν12 : 0 < ν_1 + ν_2 := add_pos hν1 hν2
  positivity

/-- Monotonicity of `finiteHorizonFlowCoreBound` in `w_μ` (`0 ≤ w₁ ≤ w₂`). -/
theorem finiteHorizonFlowCoreBound_mono_w
    {Δ T ν_1 ν_2 w₁ w₂ ρ cPlus_μ'' cMinus_μ cPlus_μ : ℝ}
    (hΔ : 0 ≤ Δ) (hT : 0 ≤ T) (hν1 : 0 < ν_1) (hν2 : 0 < ν_2)
    (hw1 : 0 ≤ w₁) (hw12 : w₁ ≤ w₂) (hρ1 : ρ < 1)
    (hcM : 0 ≤ cMinus_μ) (hcP : 0 ≤ cPlus_μ) :
    finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w₁ ρ cPlus_μ'' cMinus_μ cPlus_μ ≤
      finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w₂ ρ cPlus_μ'' cMinus_μ cPlus_μ := by
  unfold finiteHorizonFlowCoreBound perturbedAdLossFactor outerDoubleCommFactor
  have h_sub : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_ν12_pos : 0 < ν_1 + ν_2 := add_pos hν1 hν2
  have h_ν12 : 0 < Real.exp 1 * (ν_1 + ν_2) := mul_pos h_exp h_ν12_pos
  have h_ν2 : 0 < Real.exp 1 * ν_2 := mul_pos h_exp hν2
  have h_lin1 :
      (8 * Δ * T + 4 * (Δ + 1) * w₁) / (Real.exp 1 * (ν_1 + ν_2)) ≤
        (8 * Δ * T + 4 * (Δ + 1) * w₂) / (Real.exp 1 * (ν_1 + ν_2)) := by
    apply div_le_div_of_nonneg_right _ h_ν12.le
    nlinarith
  have h_term1 :
      1 / 2 * ((8 * Δ * T + 4 * (Δ + 1) * w₁) / (Real.exp 1 * (ν_1 + ν_2))) * cMinus_μ ≤
        1 / 2 * ((8 * Δ * T + 4 * (Δ + 1) * w₂) / (Real.exp 1 * (ν_1 + ν_2))) * cMinus_μ := by
    have h_half := mul_le_mul_of_nonneg_left h_lin1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact mul_le_mul_of_nonneg_right h_half hcM
  have h_base_nonneg :
      0 ≤ 8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w₁ / (Real.exp 1 * ν_2) := by
    positivity
  have h_base_le :
      8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w₁ / (Real.exp 1 * ν_2) ≤
        8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w₂ / (Real.exp 1 * ν_2) := by
    have h_div :
        8 * (Δ + 1) * w₁ / (Real.exp 1 * ν_2) ≤ 8 * (Δ + 1) * w₂ / (Real.exp 1 * ν_2) := by
      apply div_le_div_of_nonneg_right _ h_ν2.le
      nlinarith
    linarith
  have h_sq :
      (8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w₁ / (Real.exp 1 * ν_2)) ^ 2 ≤
        (8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w₂ / (Real.exp 1 * ν_2)) ^ 2 :=
    pow_le_pow_left₀ h_base_nonneg h_base_le 2
  have h_term2 :
      1 / (12 * (1 - ρ)) *
          (8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w₁ / (Real.exp 1 * ν_2)) ^ 2 * cPlus_μ ≤
        1 / (12 * (1 - ρ)) *
          (8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w₂ / (Real.exp 1 * ν_2)) ^ 2 * cPlus_μ := by
    have h_inv_pos : 0 ≤ 1 / (12 * (1 - ρ)) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sq h_inv_pos) hcP
  linarith

/-- Extensive global operator-norm bound for the finite-horizon flow map
(`general_graph_normal_form.tex`, lines 896–900):
when `1 ≤ μ''`, `0 ≤ N`, `0 ≤ yCore`, `yNorm ≤ exp(-μ'') * yCore * N`, and
`yCore ≤ finiteHorizonFlowCoreBound ...`, we have
`yNorm ≤ exp(-1) * finiteHorizonFlowCoreBound ... * N`. -/
theorem finiteHorizonFlow_extensive_operator_norm_bound
    {Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ μ'' yNorm yCore N : ℝ}
    (hμ'' : 1 ≤ μ'') (hN : 0 ≤ N) (hyCore0 : 0 ≤ yCore)
    (hyNorm : yNorm ≤ Real.exp (-μ'') * yCore * N)
    (hyCore : yCore ≤
      finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ) :
    yNorm ≤
      Real.exp (-1) *
        finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ * N := by
  have h_exp : Real.exp (-μ'') ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  have h_prod :
      Real.exp (-μ'') * yCore ≤
        Real.exp (-1) *
          finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ :=
    mul_le_mul h_exp hyCore hyCore0 (Real.exp_pos (-1)).le
  exact hyNorm.trans (mul_le_mul_of_nonneg_right h_prod hN)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BanachScaleFlow

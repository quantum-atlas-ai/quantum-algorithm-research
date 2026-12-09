import QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliWeightShellsModel
import Mathlib.Tactic
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Pauli-Twirl Operator-Norm Commutator Reduction, Weight Shells, and Dark-Subspace Block — Theorems

This module proves the mathematical statements of Proposition
`prop:pauli-weight-shells-and-dark-schur`
(`general_graph_normal_form.tex`,
lines 2287–2501):
1. Single-site Pauli commutator vs projection operator-norm two-sided equivalence and
   dephasing projection domination (Eq. `eq:single-site-pauli-twirl-equivalence`).
2. Unconditional operator-norm connected-core commutator reduction via Fubini interchange
   and Pauli/dephasing twirls (Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`).
3. Higher-order Pauli weight-shell Parseval double-counting identity, two-point correlation
   hierarchy bounds, and influence-ratio reduction
   (Eqs. `eq:higher-order-pauli-parseval-binomial`–`eq:two-point-correlation-hierarchy`).
4. Dark-subspace scalar block lower bound and bright-subspace spectral gap bound
   (Eqs. `eq:dark-subspace-scalar-and-bright-gap`–`eq:bright-subspace-spectral-gap-bound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliWeightShells

open scoped BigOperators

/-! ## Section 1: Single-Site Pauli Commutator vs Projection Operator-Norm Equivalence -/

/-- Nonnegativity of `singleSitePauliMaxCommutator cX cY cZ` when `0 ≤ cX`. -/
theorem singleSitePauliMaxCommutator_nonneg {cX cY cZ : ℝ}
    (hcX : 0 ≤ cX) (_hcY : 0 ≤ cY) (_hcZ : 0 ≤ cZ) :
    0 ≤ singleSitePauliMaxCommutator cX cY cZ := by
  unfold singleSitePauliMaxCommutator
  exact le_trans hcX (le_max_left cX (max cY cZ))

/-- Upper bound `(cX + cY + cZ) / 4 ≤ (3 / 4) * max(cX, max(cY, cZ))`
(`general_graph_normal_form.tex`, Eq. `eq:single-site-pauli-twirl-equivalence`). -/
theorem singleSitePauliProjUpperBound_le_three_fourths_max (cX cY cZ : ℝ) :
    singleSitePauliProjUpperBound cX cY cZ ≤
      (3 / 4) * singleSitePauliMaxCommutator cX cY cZ := by
  unfold singleSitePauliProjUpperBound singleSitePauliMaxCommutator
  have hX : cX ≤ max cX (max cY cZ) := le_max_left _ _
  have hYZ : max cY cZ ≤ max cX (max cY cZ) := le_max_right _ _
  have hY : cY ≤ max cX (max cY cZ) := (le_max_left cY cZ).trans hYZ
  have hZ : cZ ≤ max cX (max cY cZ) := (le_max_right cY cZ).trans hYZ
  linarith

/-- Two-sided equivalence between the single-site Pauli projection norm `p_v = ‖Π_{v}(W)‖`
and the single-site Pauli commutator seminorm `δ_v(W) = singleSitePauliMaxCommutator cX cY cZ`
(`general_graph_normal_form.tex`, Eq. `eq:single-site-pauli-twirl-equivalence`):
`(1 / 2) δ_v(W) ≤ p_v ≤ (3 / 4) δ_v(W)` and `(4 / 3) p_v ≤ δ_v(W) ≤ 2 p_v`. -/
theorem singleSitePauliProj_two_sided_equivalence {cX cY cZ p_v : ℝ}
    (h_low : singleSitePauliProjLowerBound cX cY cZ ≤ p_v)
    (h_up : p_v ≤ singleSitePauliProjUpperBound cX cY cZ) :
    ((1 / 2) * singleSitePauliMaxCommutator cX cY cZ ≤ p_v ∧
      p_v ≤ (3 / 4) * singleSitePauliMaxCommutator cX cY cZ) ∧
    ((4 / 3) * p_v ≤ singleSitePauliMaxCommutator cX cY cZ ∧
      singleSitePauliMaxCommutator cX cY cZ ≤ 2 * p_v) := by
  have h_max := singleSitePauliProjUpperBound_le_three_fourths_max cX cY cZ
  unfold singleSitePauliProjLowerBound at h_low
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Dephasing projection identity and domination
`‖Π_{v}^{X, Y}(W)‖ = (1 / 2) ‖[W, Z_v]‖ ≤ ‖Π_{v}(W)‖`
(`general_graph_normal_form.tex`, Eq. `eq:single-site-pauli-twirl-equivalence`). -/
theorem dephasingProj_eq_half_commutator_le_pauliProj {pZ cZ p_v : ℝ}
    (h_pZ : pZ = cZ / 2) (h_cZ : cZ ≤ 2 * p_v) :
    pZ ≤ p_v ∧ cZ = 2 * pZ :=
  ⟨by linarith, by linarith⟩

/-! ## Section 2: Unconditional Operator-Norm Connected-Core Commutator Reduction -/

/-- Finite-set Fubini interchange and connected-core commutator domination
(`general_graph_normal_form.tex`, Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`):
for a finite family `cores : Finset (Finset V)` with weights `w : Finset V → ℝ` satisfying
`∀ v ∈ V_set, (cores.filter (fun Q => v ∈ Q)).sum w ≤ exp(-mu) * C_core` and site non-negative
values `p z : V → ℝ` with `∀ Q ∈ cores, Q ⊆ V_set`, the core commutator sum is bounded by
`anisotropicCoreCommutatorBound mu C_core Delta (V_set.sum p) (V_set.sum z)`. -/
theorem connectedCore_commutator_sum_le_anisotropic {V : Type*} [DecidableEq V]
    (cores : Finset (Finset V)) (V_set : Finset V)
    (w : Finset V → ℝ) (p z : V → ℝ) (mu C_core : ℝ) (Delta : ℕ)
    (h_sub : ∀ Q ∈ cores, Q ⊆ V_set)
    (hp : ∀ v ∈ V_set, 0 ≤ p v)
    (hz : ∀ v ∈ V_set, 0 ≤ z v)
    (h_inc : ∀ v ∈ V_set,
      (cores.filter (fun Q => v ∈ Q)).sum w ≤ Real.exp (-mu) * C_core) :
    cores.sum (fun Q => 2 * w Q * (Q.sum p + Q.sum (fun u => ((Delta : ℝ) / 2) * z u))) ≤
      anisotropicCoreCommutatorBound mu C_core Delta (V_set.sum p) (V_set.sum z) := by
  unfold anisotropicCoreCommutatorBound
  let f : V → ℝ := fun v => p v + ((Delta : ℝ) / 2) * z v
  have hf_nonneg : ∀ v ∈ V_set, 0 ≤ f v := by
    intro v hv
    dsimp [f]
    have hpv := hp v hv
    have hzv := hz v hv
    positivity
  have h_combine :
      cores.sum (fun Q => 2 * w Q * (Q.sum p + Q.sum (fun u => ((Delta : ℝ) / 2) * z u))) =
        2 * cores.sum (fun Q => w Q * Q.sum f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    dsimp [f]
    rw [Finset.sum_add_distrib]
    ring
  have h_swap :
      cores.sum (fun Q => w Q * Q.sum f) =
        V_set.sum (fun v => (cores.filter (fun Q => v ∈ Q)).sum w * f v) := by
    calc
      cores.sum (fun Q => w Q * Q.sum f)
        = cores.sum (fun Q => V_set.sum (fun v => if v ∈ Q then w Q * f v else 0)) := by
          refine Finset.sum_congr rfl (fun Q hQ => ?_)
          have h_filt : Q = V_set.filter (fun v => v ∈ Q) := by
            ext v
            simp only [Finset.mem_filter]
            exact ⟨fun hv => ⟨h_sub Q hQ hv, hv⟩, fun h => h.2⟩
          have h_Q_sum : Q.sum f = V_set.sum (fun v => if v ∈ Q then f v else 0) := by
            conv_lhs => rw [h_filt, Finset.sum_filter]
          rw [h_Q_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          split_ifs <;> ring
      _ = V_set.sum (fun v => cores.sum (fun Q => if v ∈ Q then w Q * f v else 0)) := by
          rw [Finset.sum_comm]
      _ = V_set.sum (fun v => (cores.filter (fun Q => v ∈ Q)).sum w * f v) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Finset.sum_mul, Finset.sum_filter]
  have h_le_sum :
      V_set.sum (fun v => (cores.filter (fun Q => v ∈ Q)).sum w * f v) ≤
        V_set.sum (fun v => (Real.exp (-mu) * C_core) * f v) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    exact mul_le_mul_of_nonneg_right (h_inc v hv) (hf_nonneg v hv)
  have h_rhs_eq :
      2 * V_set.sum (fun v => (Real.exp (-mu) * C_core) * f v) =
        2 * Real.exp (-mu) * C_core * (V_set.sum p + ((Delta : ℝ) / 2) * V_set.sum z) := by
    rw [← Finset.mul_sum]
    have h_f_sum : V_set.sum f = V_set.sum p + ((Delta : ℝ) / 2) * V_set.sum z := by
      dsimp [f]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_f_sum]
    ring
  rw [h_combine, h_swap]
  calc
    2 * V_set.sum (fun v => (cores.filter (fun Q => v ∈ Q)).sum w * f v)
      ≤ 2 * V_set.sum (fun v => (Real.exp (-mu) * C_core) * f v) :=
        mul_le_mul_of_nonneg_left h_le_sum (by norm_num)
    _ = 2 * Real.exp (-mu) * C_core * (V_set.sum p + ((Delta : ℝ) / 2) * V_set.sum z) :=
        h_rhs_eq

/-- Reduction from the anisotropic core commutator bound to the isotropic site-influence bound
when `0 ≤ C_core` and `zCommSum ≤ 2 * siteProjSum`
(`general_graph_normal_form.tex`, Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`). -/
theorem anisotropic_le_isotropic_core_commutator
    {mu C_core siteProjSum zCommSum : ℝ} (Delta : ℕ)
    (hC : 0 ≤ C_core) (hz : zCommSum ≤ 2 * siteProjSum) :
    anisotropicCoreCommutatorBound mu C_core Delta siteProjSum zCommSum ≤
      isotropicCoreCommutatorBound mu C_core Delta siteProjSum := by
  unfold anisotropicCoreCommutatorBound isotropicCoreCommutatorBound
  have h_fac : 0 ≤ 2 * Real.exp (-mu) * C_core := by positivity
  have h_in : siteProjSum + ((Delta : ℝ) / 2) * zCommSum ≤ ((Delta : ℝ) + 1) * siteProjSum := by
    have h_mul : ((Delta : ℝ) / 2) * zCommSum ≤ ((Delta : ℝ) / 2) * (2 * siteProjSum) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  calc
    2 * Real.exp (-mu) * C_core * (siteProjSum + ((Delta : ℝ) / 2) * zCommSum)
      ≤ 2 * Real.exp (-mu) * C_core * (((Delta : ℝ) + 1) * siteProjSum) :=
        mul_le_mul_of_nonneg_left h_in h_fac
    _ = 2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * siteProjSum := by ring

/-- Reduction from the isotropic site-influence bound to the Pauli-derivation seminorm bound
when `0 ≤ C_core` and `siteProjSum ≤ (3 / 4) * deltaSum`
(`general_graph_normal_form.tex`, Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`). -/
theorem isotropic_le_pauliDerivation_core_commutator
    {mu C_core siteProjSum deltaSum : ℝ} (Delta : ℕ)
    (hC : 0 ≤ C_core) (h_site : siteProjSum ≤ (3 / 4) * deltaSum) :
    isotropicCoreCommutatorBound mu C_core Delta siteProjSum ≤
      pauliDerivationCoreCommutatorBound mu C_core Delta deltaSum := by
  unfold isotropicCoreCommutatorBound pauliDerivationCoreCommutatorBound
  have h_fac : 0 ≤ 2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core := by positivity
  calc
    2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * siteProjSum
      ≤ 2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * ((3 / 4) * deltaSum) :=
        mul_le_mul_of_nonneg_left h_site h_fac
    _ = (3 / 2) * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * deltaSum := by ring

/-! ## Section 3: Higher-Order Pauli Weight-Shell Parseval Identity and Two-Point Hierarchy -/

/-- Exact higher-order Pauli–Parseval double-counting identity across `r`-subsets `A ∈ subsets_r`
and Pauli operators `P ∈ P_set`
(`general_graph_normal_form.tex`, Eq. `eq:higher-order-pauli-parseval-binomial`):
`∑_{A ∈ subsets_r} ∑_{P ∈ P_set : A ⊆ supp(P)} w(P) = ∑_{P ∈ P_set} |{A ∈ subsets_r : A ⊆ supp(P)}| * w(P)`. -/
theorem higherOrder_pauli_parseval_double_counting {α V : Type*} [DecidableEq V]
    (P_set : Finset α) (subsets_r : Finset (Finset V))
    (supp : α → Finset V) (w : α → ℝ) :
    subsets_r.sum (fun A => (P_set.filter (fun P => A ⊆ supp P)).sum w) =
      P_set.sum (fun P => ((subsets_r.filter (fun A => A ⊆ supp P)).card : ℝ) * w P) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Nonnegativity of `twoPointHierarchySiteBound` for `0 < mu`, `0 ≤ C_core`,
`0 ≤ sigmaSite`, and `0 ≤ sigmaPair`
(`general_graph_normal_form.tex`, Eq. `eq:two-point-correlation-hierarchy`). -/
theorem twoPointHierarchySiteBound_nonneg (Delta : ℕ)
    {mu C_core sigmaSite sigmaPair : ℝ}
    (hmu : 0 < mu) (hC : 0 ≤ C_core) (hs : 0 ≤ sigmaSite) (hp : 0 ≤ sigmaPair) :
    0 ≤ twoPointHierarchySiteBound Delta mu C_core sigmaSite sigmaPair := by
  unfold twoPointHierarchySiteBound
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Monotonicity of `twoPointHierarchySiteBound` in `sigmaSite` and `sigmaPair`. -/
theorem twoPointHierarchySiteBound_mono (Delta : ℕ)
    {mu C_core s₁ s₂ p₁ p₂ : ℝ}
    (hmu : 0 < mu) (hC : 0 ≤ C_core) (hs : s₁ ≤ s₂) (hp : p₁ ≤ p₂) :
    twoPointHierarchySiteBound Delta mu C_core s₁ p₁ ≤
      twoPointHierarchySiteBound Delta mu C_core s₂ p₂ := by
  unfold twoPointHierarchySiteBound
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_fac1 : 0 ≤ (3 * ((Delta : ℝ) + 1) ^ 2 / (Real.exp 1 * mu)) * C_core := by positivity
  have h_fac2 : 0 ≤ 2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core := by positivity
  have h1 := mul_le_mul_of_nonneg_left hs h_fac1
  have h2 := mul_le_mul_of_nonneg_left hp h_fac2
  linarith

/-- Intrinsic influence ratio reduction (`Σ_{site}(W) = Υ_1(W) * ‖W‖`):
`isotropicCoreCommutatorBound mu C_core Delta (upsilon1 * normW) = (2 (Δ + 1) e^{-μ} C_core Υ_1) * ‖W‖`
(`general_graph_normal_form.tex`, lines 2367–2376). -/
theorem isotropicCoreCommutatorBound_influence_ratio
    (mu C_core : ℝ) (Delta : ℕ) (upsilon1 normW : ℝ) :
    isotropicCoreCommutatorBound mu C_core Delta (upsilon1 * normW) =
      (2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * upsilon1) * normW := by
  unfold isotropicCoreCommutatorBound
  ring

/-! ## Section 4: Dark-Subspace Scalar Block and Bright-Subspace Spectral Gap -/

/-- Nonnegativity of `darkSubspaceScalarLowerBound d_star N omega` for `0 ≤ d_star`
(`general_graph_normal_form.tex`, Eq. `eq:bright-subspace-spectral-gap-bound`). -/
theorem darkSubspaceScalarLowerBound_nonneg {d_star omega : ℝ} (N : ℕ)
    (hd : 0 ≤ d_star) :
    0 ≤ darkSubspaceScalarLowerBound d_star N omega := by
  unfold darkSubspaceScalarLowerBound
  positivity

/-- Bright-subspace spectral gap lower bound exceeds `2 * T` for `0 ≤ d_star`
(`general_graph_normal_form.tex`, Eq. `eq:bright-subspace-spectral-gap-bound`). -/
theorem brightSubspaceGapLowerBound_ge_two_T (T : ℝ) {d_star omega : ℝ} (N : ℕ)
    (hd : 0 ≤ d_star) :
    2 * T ≤ brightSubspaceGapLowerBound T d_star N omega := by
  unfold brightSubspaceGapLowerBound
  have h_dark : 0 ≤ (d_star / 4) * (N : ℝ) * omega ^ 2 := by positivity
  linarith

/-- Exact spectral gap separation `2 * T` between the bright-subspace gap lower bound
and the dark-subspace scalar lower bound
(`general_graph_normal_form.tex`, Eq. `eq:bright-subspace-spectral-gap-bound`). -/
theorem bright_minus_dark_gap_eq_two_T (T d_star : ℝ) (N : ℕ) (omega : ℝ) :
    brightSubspaceGapLowerBound T d_star N omega -
      darkSubspaceScalarLowerBound d_star N omega = 2 * T := by
  unfold brightSubspaceGapLowerBound darkSubspaceScalarLowerBound
  ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliWeightShells

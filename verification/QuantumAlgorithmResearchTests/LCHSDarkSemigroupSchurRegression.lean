import QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSemigroupSchur
/-!
# Dark-Subspace Semigroup Duhamel Decoupling and Local Schur Reduction — Regression Tests

Strict consumer regression suite for `DarkSemigroupSchurModel.lean` and
`DarkSemigroupSchur.lean`:
1. Independently restated literal specifications for Proposition
   `prop:dark-semigroup-duhamel-and-local-schur` of `sections/general_graph_normal_form.tex`
   (imaginary-time simplex exponent cancellation and second-order Duhamel kernel bounds,
   simultaneous extensive and `N`-uniform `O(ω^2 / T)` dark-semigroup decoupling bounds,
   higher-order adiabatic Schur-semigroup comparison, and local incident-edge bright
   resolvent sandwich with leading Schur shift cluster bound).
2. Concrete second-order Duhamel kernel and dark-semigroup decoupling consumer
   (`duhamel_and_decoupling_consumer`).
3. Concrete adiabatic Schur-semigroup and local incident-edge resolvent consumer
   (`adiabatic_and_local_resolvent_consumer`).
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSDarkSemigroupSchur

open QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSemigroupSchur

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of the imaginary-time simplex exponent
cancellation and second-order Duhamel kernel bounds
(`general_graph_normal_form.tex`, Eqs. `eq:dark-semigroup-second-order-duhamel`
and `eq:dark-semigroup-decoupling-bound`). -/
def DuhamelSimplexAndKernelSpec : Prop :=
  (∀ γ T s1 s2 : ℝ,
    duhamelSimplexExponent γ T s1 s2 = γ + 2 * T * (s1 - s2)) ∧
  (∀ T : ℝ, 0 < T →
    0 ≤ duhamelSecondOrderKernel T ∧
    duhamelSecondOrderKernel T ≤ 1 / (2 * T))

theorem duhamel_simplex_and_kernel_spec_holds : DuhamelSimplexAndKernelSpec :=
  ⟨duhamelSimplexExponent_eq,
   fun _ hT => ⟨duhamelSecondOrderKernel_nonneg hT, duhamelSecondOrderKernel_le_inv_two_T hT⟩⟩

/-- Independently restated specification of the simultaneous extensive and `N`-uniform
`O(ω^2 / T)` dark-semigroup decoupling bounds
(`general_graph_normal_form.tex`, Eq. `eq:dark-semigroup-decoupling-bound`). -/
def DarkSemigroupDecouplingSpec : Prop :=
  (∀ x : ℝ, x * Real.exp (-x) ≤ Real.exp (-1)) ∧
  (∀ μ C_core T dStar N ω : ℝ,
    0 < T → 0 < dStar → ω ≠ 0 →
    darkSemigroupExtensiveBound μ C_core T dStar N ω ≤
      darkSemigroupUniformBound μ C_core T dStar ω) ∧
  (∀ μ C_core T dStar N ω normHdb : ℝ,
    0 < T → 0 < dStar → ω ≠ 0 →
    normHdb ^ 2 ≤ 2 * Real.exp (-2 * μ) * C_core ^ 2 * N →
    darkSemigroupDuhamelBound T dStar N ω normHdb ≤
      min (darkSemigroupExtensiveBound μ C_core T dStar N ω)
          (darkSemigroupUniformBound μ C_core T dStar ω))

theorem dark_semigroup_decoupling_spec_holds : DarkSemigroupDecouplingSpec :=
  ⟨mul_exp_neg_le_exp_neg_one,
   fun _ _ _ _ _ _ hT hd hω => darkSemigroupExtensiveBound_le_uniformBound hT hd hω,
   fun _ _ _ _ _ _ _ hT hd hω hhdb => darkSemigroupDuhamelBound_le_min hT hd hω hhdb⟩

/-- Independently restated specification of the higher-order adiabatic Schur-semigroup
comparison (`general_graph_normal_form.tex`, Eq. `eq:adiabatic-schur-semigroup-bound`). -/
def AdiabaticSchurSemigroupSpec : Prop :=
  (∀ T dStar N ω normHdb normHdd normDeltaS : ℝ,
    0 < T → 0 ≤ dStar → 0 ≤ N →
    0 ≤ normHdd → 0 ≤ normHdb → 0 ≤ normDeltaS →
    0 ≤ adiabaticSchurSemigroupBound T dStar N ω normHdb normHdd normDeltaS ∧
    adiabaticSchurSemigroupBound T dStar N ω normHdb normHdd normDeltaS ≤
      (normHdb ^ 2 / (4 * T ^ 2)) * (1 + normHdd + normHdb + normDeltaS) *
        Real.exp (-(dStar / 4) * N * ω ^ 2))

theorem adiabatic_schur_semigroup_spec_holds : AdiabaticSchurSemigroupSpec :=
  fun _ _ _ _ _ _ _ hT hd hN hdd hdb hdS =>
    ⟨adiabaticSchurSemigroupBound_nonneg hdd hdb hdS,
     adiabaticSchurSemigroupBound_le_inv_four_T_sq hT hd hN hdd hdb hdS⟩

/-- Independently restated specification of the local incident-edge bright resolvent
sandwich, leading Schur shift cluster bound, and resolvent perturbation bound
(`general_graph_normal_form.tex`, Eqs. `eq:local-incident-edge-bright-resolvent`,
`eq:local-cluster-sum-leading-schur-shift`, and `eq:schur-shift-resolvent-perturbation-bound`). -/
def LocalBrightResolventAndLeadingSchurSpec : Prop :=
  (∀ T Δ Q_card D_partial : ℝ,
    0 < T → 0 < Δ → 0 < Q_card → 1 ≤ D_partial → D_partial ≤ Δ * Q_card →
    1 / (4 * Δ * T * Q_card) ≤ localBrightResolventFactor T D_partial ∧
    localBrightResolventFactor T D_partial ≤ 1 / (4 * T)) ∧
  (∀ μ C_core T N : ℝ,
    0 < T → 0 ≤ N →
    0 ≤ leadingSchurShiftClusterBound μ C_core T N ∧
    leadingSchurShiftClusterBound μ C_core T N =
      (1 / 4) * (Real.exp (-2 * μ) * C_core ^ 2 / T * N)) ∧
  (∀ T dStar N ω normHdb normWbb : ℝ,
    0 < T → 0 ≤ dStar → 0 ≤ N → 0 ≤ normWbb →
    0 ≤ schurShiftResolventPerturbationBound T dStar N ω normHdb normWbb ∧
    schurShiftResolventPerturbationBound T dStar N ω normHdb normWbb ≤
      normHdb ^ 2 * normWbb / (8 * T ^ 2))

theorem local_bright_resolvent_and_leading_schur_spec_holds :
    LocalBrightResolventAndLeadingSchurSpec :=
  ⟨fun _ _ _ _ hT hΔ hQ hlow hup =>
     localBrightResolventFactor_sandwich hT hΔ hQ hlow hup,
   fun μ C_core T N hT hN =>
     ⟨leadingSchurShiftClusterBound_nonneg hT hN,
      leadingSchurShiftClusterBound_eq_quarter μ C_core T N⟩,
   fun _ _ _ _ _ _ hT hd hN hW =>
     ⟨schurShiftResolventPerturbationBound_nonneg hT hd hN hW,
      schurShiftResolventPerturbationBound_le_inv_eight_T_sq hT hd hN hW⟩⟩

/-! ## 2. Concrete Second-Order Duhamel and Dark-Semigroup Decoupling Consumer -/

/-- Concrete instantiation at `γ = 3 / 2`, `T = 2`, `s1 = 3 / 4`, `s2 = 1 / 4`,
`μ = 1`, `C_core = 2`, `dStar = 4`, `N = 8`, `ω = 1 / 2`. -/
theorem duhamel_and_decoupling_consumer :
    duhamelSimplexExponent (3 / 2) 2 (3 / 4) (1 / 4) = 7 / 2 ∧
    0 ≤ duhamelSecondOrderKernel 2 ∧
    duhamelSecondOrderKernel 2 ≤ 1 / 4 ∧
    darkSemigroupExtensiveBound 1 2 2 4 8 (1 / 2) ≤
      darkSemigroupUniformBound 1 2 2 4 (1 / 2) ∧
    darkSemigroupDuhamelBound 2 4 8 (1 / 2) (Real.exp (-1) * 4) ≤
      min (darkSemigroupExtensiveBound 1 2 2 4 8 (1 / 2))
          (darkSemigroupUniformBound 1 2 2 4 (1 / 2)) := by
  have h_simp : duhamelSimplexExponent (3 / 2) 2 (3 / 4) (1 / 4) = 7 / 2 := by
    rw [duhamelSimplexExponent_eq]
    norm_num
  have h_ker_nonneg := duhamelSecondOrderKernel_nonneg (T := 2) (by norm_num)
  have h_ker_le : duhamelSecondOrderKernel 2 ≤ 1 / 4 := by
    have h := duhamelSecondOrderKernel_le_inv_two_T (T := 2) (by norm_num)
    linarith
  have h_unif := darkSemigroupExtensiveBound_le_uniformBound
    (μ := 1) (C_core := 2) (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h_hdb : (Real.exp (-1) * 4) ^ 2 ≤ 2 * Real.exp (-2 * 1) * (2 : ℝ) ^ 2 * 8 := by
    have h_exp : (Real.exp (-1)) ^ 2 = Real.exp (-2 * 1) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc
      (Real.exp (-1) * 4) ^ 2
        = 16 * (Real.exp (-1)) ^ 2 := by ring
      _ = 16 * Real.exp (-2 * 1) := by rw [h_exp]
      _ ≤ 64 * Real.exp (-2 * 1) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      _ = 2 * Real.exp (-2 * 1) * (2 : ℝ) ^ 2 * 8 := by ring
  have h_min := darkSemigroupDuhamelBound_le_min
    (μ := 1) (C_core := 2) (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2)
    (normHdb := Real.exp (-1) * 4)
    (by norm_num) (by norm_num) (by norm_num) h_hdb
  exact ⟨h_simp, h_ker_nonneg, h_ker_le, h_unif, h_min⟩

/-! ## 3. Concrete Adiabatic Schur-Semigroup and Local Bright Resolvent Consumer -/

/-- Concrete instantiation at `T = 2`, `dStar = 4`, `N = 8`, `ω = 1 / 2`,
`normHdb = 1`, `normHdd = 2`, `normDeltaS = 1`, `Δ = 3`, `Q_card = 4`,
`D_partial = 6`, `μ = 1`, `C_core = 2`, `normWbb = 3`. -/
theorem adiabatic_and_local_resolvent_consumer :
    0 ≤ adiabaticSchurSemigroupBound 2 4 8 (1 / 2) 1 2 1 ∧
    adiabaticSchurSemigroupBound 2 4 8 (1 / 2) 1 2 1 ≤
      ((1 : ℝ) ^ 2 / (4 * (2 : ℝ) ^ 2)) * (1 + 2 + 1 + 1) *
        Real.exp (-(4 / 4 : ℝ) * 8 * (1 / 2) ^ 2) ∧
    (1 / 96 : ℝ) ≤ localBrightResolventFactor 2 6 ∧
    localBrightResolventFactor 2 6 ≤ 1 / 8 ∧
    leadingSchurShiftClusterBound 1 2 2 8 =
      (1 / 4) * (Real.exp (-2 * 1) * (2 : ℝ) ^ 2 / 2 * 8) ∧
    schurShiftResolventPerturbationBound 2 4 8 (1 / 2) 1 3 ≤ 3 / 32 := by
  have h_ad_nonneg := adiabaticSchurSemigroupBound_nonneg
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2)
    (normHdb := 1) (normHdd := 2) (normDeltaS := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h_ad_le := adiabaticSchurSemigroupBound_le_inv_four_T_sq
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2)
    (normHdb := 1) (normHdd := 2) (normDeltaS := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h_sand := localBrightResolventFactor_sandwich
    (T := 2) (Δ := 3) (Q_card := 4) (D_partial := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_low : (1 / 96 : ℝ) ≤ localBrightResolventFactor 2 6 := by
    have h1 := h_sand.1
    linarith
  have h_up : localBrightResolventFactor 2 6 ≤ 1 / 8 := by
    have h2 := h_sand.2
    linarith
  have h_lead := leadingSchurShiftClusterBound_eq_quarter 1 2 2 8
  have h_pert := schurShiftResolventPerturbationBound_le_inv_eight_T_sq
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2) (normHdb := 1) (normWbb := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_pert_val : schurShiftResolventPerturbationBound 2 4 8 (1 / 2) 1 3 ≤ 3 / 32 := by
    linarith
  exact ⟨h_ad_nonneg, h_ad_le, h_low, h_up, h_lead, h_pert_val⟩

/-! ## 4. Axiom Audit -/

#print axioms duhamelSimplexExponent_eq
#print axioms duhamelSecondOrderKernel_nonneg
#print axioms duhamelSecondOrderKernel_le_inv_two_T
#print axioms mul_exp_neg_le_exp_neg_one
#print axioms darkSemigroupExtensiveBound_le_uniformBound
#print axioms darkSemigroupDuhamelBound_le_extensiveBound
#print axioms darkSemigroupDuhamelBound_le_min
#print axioms adiabaticSchurSemigroupBound_nonneg
#print axioms adiabaticSchurSemigroupBound_le_inv_four_T_sq
#print axioms localBrightResolventFactor_sandwich
#print axioms leadingSchurShiftClusterBound_nonneg
#print axioms leadingSchurShiftClusterBound_eq_quarter
#print axioms schurShiftResolventPerturbationBound_nonneg
#print axioms schurShiftResolventPerturbationBound_le_inv_eight_T_sq
#print axioms duhamel_simplex_and_kernel_spec_holds
#print axioms dark_semigroup_decoupling_spec_holds
#print axioms adiabatic_schur_semigroup_spec_holds
#print axioms local_bright_resolvent_and_leading_schur_spec_holds
#print axioms duhamel_and_decoupling_consumer
#print axioms adiabatic_and_local_resolvent_consumer

end Qatlib.Tests.LCHSDarkSemigroupSchur

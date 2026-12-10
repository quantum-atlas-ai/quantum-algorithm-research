module

public import QuantumAlgorithmResearch.TrotterDissipation.PureOutputModel
public import Qatlib.Foundations.ChannelTheory.PureOutput
public import QuantumAlgorithmResearch.TrotterDissipation.SuccessBound
public import Mathlib.Data.Complex.BigOperators

@[expose] public section

open Qatlib.Foundations.ChannelTheory.PureOutput

/-!
# Pure total success output forces each Kraus branch onto the target ray

The proof uses positivity of the actual rank-one sum on an orthogonal
residual. It does not assume branchwise correctness or positive success mass.
-/

namespace QuantumAlgorithmResearch.TrotterDissipation
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[simp]
theorem pureOutput_apply (y z : E) :
    pureOutput y z = inner ℂ y z • y := rfl

private theorem pureOutput_quadratic (y z : E) :
    (inner ℂ z (pureOutput y z)).re = Complex.normSq (inner ℂ y z) := by
  rw [pureOutput_apply, inner_smul_right, ← inner_conj_symm z y,
    Complex.mul_conj, Complex.ofReal_re]

private theorem orthogonal_of_sum_pureOutput {J : Type*} [Fintype J]
    (ys : J → E) (v z : E) (a : ℂ)
    (h : (∑ j, pureOutput (ys j)) = a • pureOutput v)
    (hvz : inner ℂ v z = 0) : ∀ j, inner ℂ (ys j) z = 0 := by
  have heval : (∑ j, pureOutput (ys j)) z = 0 := by
    rw [h]
    simp [hvz]
  have hsum : ∑ j, Complex.normSq (inner ℂ (ys j) z) = 0 := by
    have hquad := congrArg (fun w : E => (inner ℂ z w).re) heval
    simpa only [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum,
      pureOutput_quadratic, inner_zero_right, Complex.zero_re] using hquad
  intro j
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Complex.normSq_nonneg (inner ℂ (ys i) z))).mp hsum j
        (Finset.mem_univ j))

private theorem rays_of_sum_pureOutput {J : Type*} [Fintype J]
    (ys : J → E) (v : E) (a : ℂ)
    (h : (∑ j, pureOutput (ys j)) = a • pureOutput v) :
    ∀ j, ∃ c : ℂ, ys j = c • v := by
  intro j
  by_cases hv : v = 0
  · have hj := orthogonal_of_sum_pureOutput ys v (ys j) a h (by simp [hv]) j
    exact ⟨0, by simpa using (inner_self_eq_zero.mp hj)⟩
  · have hvv : inner ℂ v v ≠ 0 := fun hz => hv (inner_self_eq_zero.mp hz)
    let c : ℂ := inner ℂ v (ys j) / inner ℂ v v
    let z : E := ys j - c • v
    have hvz : inner ℂ v z = 0 := by
      dsimp [z, c]
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hvv, sub_self]
    have hjz := orthogonal_of_sum_pureOutput ys v z a h hvz j
    have hzz : inner ℂ z z = 0 := by
      change inner ℂ (ys j - c • v) z = 0
      rw [inner_sub_left, inner_smul_left, hjz, hvz, mul_zero, sub_zero]
    exact ⟨c, sub_eq_zero.mp (inner_self_eq_zero.mp hzz)⟩

/-- Pure total successful output forces every fixed Kraus branch onto the target ray. -/
theorem rays_of_pureSuccessOutput {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E)
    (h : HasPureSuccessOutput M K) : ∀ j, PreservesTargetRays M (K j) := by
  intro j x
  obtain ⟨a, _, hx⟩ := h x
  exact rays_of_sum_pureOutput (fun i => K i x) (M x) (a : ℂ) hx j

/-- A complex phase disappears from the actual pure-state output operator. -/
theorem pureOutput_smul (c : ℂ) (v : E) :
    pureOutput (c • v) = (Complex.normSq c : ℂ) • pureOutput v := by
  ext z
  simp only [pureOutput_apply, ContinuousLinearMap.smul_apply,
    inner_smul_left, smul_smul]
  congr 1
  rw [mul_right_comm, ← Complex.normSq_eq_conj_mul_self]

/-- Conversely, summing target-ray branches gives a pure total output, including zero. -/
theorem pureSuccessOutput_of_rays {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E)
    (h : ∀ j, PreservesTargetRays M (K j)) : HasPureSuccessOutput M K := by
  classical
  intro x
  choose c hc using fun j => h j x
  refine ⟨∑ j, Complex.normSq (c j),
    Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (c j)), ?_⟩
  simp only [successOutput, hc, pureOutput_smul, Complex.ofReal_sum, Finset.sum_smul]

/-- Total pure-output correctness and branchwise ray correctness are equivalent. -/
theorem pureSuccessOutput_iff_rays {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) :
    HasPureSuccessOutput M K ↔ ∀ j, PreservesTargetRays M (K j) :=
  ⟨rays_of_pureSuccessOutput M K, pureSuccessOutput_of_rays M K⟩

/-- The original pure-output operator is exactly Mathlib's rank-one operator. -/
theorem pureOutput_eq_rankOne (y : E) :
    pureOutput y = InnerProductSpace.rankOne ℂ y y := by
  ext z
  simp only [pureOutput_apply, InnerProductSpace.rankOne_apply]

/-- Compatibility with total rank-one output specified only on unit inputs.
The scalar on the right is arbitrary complex; positivity is recovered from the
actual Kraus sum. This preserves zero spaces and empty successful families. -/
theorem pureSuccessOutput_iff_unit_rankOne {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) :
    HasPureSuccessOutput M K ↔
      ∀ x : E, ‖x‖ = 1 → ∃ r : ℂ,
        (∑ j, InnerProductSpace.rankOne ℂ (K j x) (K j x)) =
          r • InnerProductSpace.rankOne ℂ (M x) (M x) := by
  constructor
  · intro h x _
    obtain ⟨a, _, ha⟩ := h x
    exact ⟨(a : ℂ), by simpa only [successOutput, pureOutput_eq_rankOne] using ha⟩
  · intro h
    apply pureSuccessOutput_of_rays
    intro j x
    by_cases hx : x = 0
    · subst x
      exact ⟨0, by simp⟩
    · let z : ℂ := (‖x‖ : ℂ)⁻¹
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hz : z ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
      have hu : ‖z • x‖ = 1 := by
        dsimp only [z]
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
      obtain ⟨r, hr⟩ := h (z • x) hu
      have hr' : (∑ i, pureOutput (K i (z • x))) = r • pureOutput (M (z • x)) := by
        simpa only [pureOutput_eq_rankOne] using hr
      obtain ⟨c, hc⟩ := rays_of_sum_pureOutput (fun i => K i (z • x))
        (M (z • x)) r hr' j
      refine ⟨c, ?_⟩
      apply smul_right_injective E hz
      calc
        z • K j x = K j (z • x) := (map_smul (K j) z x).symm
        _ = c • M (z • x) := hc
        _ = z • (c • M x) := by rw [map_smul, smul_comm c z]

/-- The imported unit-input definition is equivalent to the original total-output
definition, including zero spaces and empty successful families. -/
theorem pureSuccessOutput_iff_totalPureOutput {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) :
    HasPureSuccessOutput M K ↔ TotalPureOutput M K :=
  pureSuccessOutput_iff_unit_rankOne M K

/-- Compatibility endpoint consumed by the unchanged structured LCHS proof.
This only composes the established equivalence, ray bridge, and success bound. -/
theorem totalPureOutput_success_le_conditionNumber [Nontrivial E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E)
    (K : J → E →L[ℂ] E) (p : ℝ)
    (hK : TotalPureOutput M K) (htrace : TraceContractive K)
    (hsuccess : UniformSuccess K p) : p ≤ (conditionNumber M)⁻¹ ^ 2 :=
  exact_success_le_conditionNumber M K p
    (rays_of_pureSuccessOutput M K ((pureSuccessOutput_iff_totalPureOutput M K).mpr hK))
    htrace hsuccess

end QuantumAlgorithmResearch.TrotterDissipation

/-! Additional frozen unit-input endpoints retained from an earlier research draft. The shared
condition-number endpoint above is defined only once. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J]

/-- Every branch on a unit input lies on the target ray, including zero outputs. -/
theorem totalPureOutput_unit_branch (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E)
    (hK : TotalPureOutput M K) (x : E) (hx : ‖x‖ = 1) (j : J) :
    ∃ c : ℂ, K j x = c • M x := by
  obtain ⟨r, hr⟩ := hK x hx
  have hj := mem_span_of_sum_rankOne_eq_smul_rankOne
    (fun k => K k x) (M x) r hr j
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj
  exact ⟨c, hc.symm⟩

/-- Unit-input correctness implies ray correctness of every branch on all inputs.
The extension to nonzero inputs is proved by an explicit homogeneous rescaling. -/
theorem totalPureOutput_preservesTargetRays (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E)
    (hK : TotalPureOutput M K) : ∀ j, PreservesTargetRays M (K j) := by
  intro j x
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp⟩
  · let z : ℂ := (‖x‖ : ℂ)⁻¹
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hz : z ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
    have hu : ‖z • x‖ = 1 := by
      dsimp only [z]
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
    obtain ⟨c, hc⟩ := totalPureOutput_unit_branch M K hK (z • x) hu j
    refine ⟨c, ?_⟩
    apply smul_right_injective E hz
    calc
      z • K j x = K j (z • x) := (map_smul (K j) z x).symm
      _ = c • M (z • x) := hc
      _ = z • (c • M x) := by rw [map_smul, smul_comm c z]

/-- A single scalar per branch suffices simultaneously on every input. -/
theorem totalPureOutput_scalar_family (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E)
    (hK : TotalPureOutput M K) :
    ∃ c : J → ℂ, ∀ j, K j = c j • M.toContinuousLinearMap := by
  classical
  choose c hc using fun j =>
    (rayCorrect_iff_scalar M (K j)).mp (totalPureOutput_preservesTargetRays M K hK j)
  exact ⟨c, hc⟩

/-- Total success mass is a fixed nonnegative weight times the target norm squared. -/
theorem totalPureOutput_branchMass_eq_weighted_target
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (hK : TotalPureOutput M K) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ x, branchMass K x = w * ‖M x‖ ^ 2 :=
  branchMass_eq_weighted_target M K (totalPureOutput_preservesTargetRays M K hK)

/-- G99: full rigidity and condition-number bound from unit-input total correctness. -/
theorem total_pure_output_rigidity : TotalPureOutputSpecification := by
  constructor
  · intro E _ _ J _ M K hK
    exact ⟨totalPureOutput_preservesTargetRays M K hK,
      totalPureOutput_scalar_family M K hK,
      totalPureOutput_branchMass_eq_weighted_target M K hK⟩
  · intro E _ _ _ J _ M K p hK htrace hsuccess
    exact totalPureOutput_success_le_conditionNumber M K p hK htrace hsuccess

end QuantumAlgorithmResearch.TrotterDissipation

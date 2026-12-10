module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.QueryDerivatives
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Positivity

/-!

# Coherent control on the history register
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open NormedSpace
open scoped InnerProductSpace BigOperators

@[expose] public section

abbrev Amplitudes (A : Type) := EuclideanSpace ℂ A

abbrev AmplitudeOperator (A : Type) := Amplitudes A →L[ℂ] Amplitudes A

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A]

/-- Read the amplitudes of a history, independently of the placement of its registers. -/
def historySlice (layout : I ≃ H × A) (ψ : Amplitudes I) (h : H) : Amplitudes A :=
  WithLp.toLp 2 fun a => ψ (layout.symm (h, a))

omit [Fintype I] [Fintype H] [Fintype A] in
@[simp]
theorem historySlice_apply (layout : I ≃ H × A) (ψ : Amplitudes I) (h : H) (a : A) :
    historySlice layout ψ h a = ψ (layout.symm (h, a)) := rfl

/-- The probability of all histories is the sum of the squared branch norms. -/
theorem norm_sq_history (layout : I ≃ H × A) (ψ : Amplitudes I) :
    ‖ψ‖ ^ 2 = ∑ h, ‖historySlice layout ψ h‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, historySlice_apply]
  rw [← Fintype.sum_prod_type (f := fun j : H × A => ‖ψ (layout.symm j)‖ ^ 2)]
  exact Fintype.sum_equiv layout _ _ fun i => by simp

/-- The inner product is the sum of the branch inner products. -/
theorem inner_history (layout : I ≃ H × A) (ψ φ : Amplitudes I) :
    ⟪ψ, φ⟫_ℂ = ∑ h, ⟪historySlice layout ψ h, historySlice layout φ h⟫_ℂ := by
  simp only [PiLp.inner_apply, historySlice_apply]
  rw [← Fintype.sum_prod_type (f := fun j : H × A =>
    ⟪ψ (layout.symm j), φ (layout.symm j)⟫_ℂ)]
  exact Fintype.sum_equiv layout _ _ fun i => by simp

/-- A classical choice of branch operator is implemented block-diagonally. -/
noncomputable def historyControl (layout : I ≃ H × A) (F : H → AmplitudeOperator A) :
    AmplitudeOperator I :=
  let L : Amplitudes I →ₗ[ℂ] Amplitudes I :=
    { toFun := fun ψ => WithLp.toLp 2 fun i => F (layout i).1
        (historySlice layout ψ (layout i).1) (layout i).2
      map_add' := fun ψ φ => by
        ext i
        change F (layout i).1 (historySlice layout (ψ + φ) (layout i).1) (layout i).2 = _
        rw [show historySlice layout (ψ + φ) (layout i).1 =
          historySlice layout ψ (layout i).1 + historySlice layout φ (layout i).1 from rfl, map_add]
        rfl
      map_smul' := fun c ψ => by
        ext i
        change F (layout i).1 (historySlice layout (c • ψ) (layout i).1) (layout i).2 = _
        rw [show historySlice layout (c • ψ) (layout i).1 =
          c • historySlice layout ψ (layout i).1 from rfl, map_smul]
        rfl }
  L.toContinuousLinearMap

omit [Fintype H] [Fintype A] in
@[simp]
theorem historySlice_control (layout : I ≃ H × A) (F : H → AmplitudeOperator A)
    (ψ : Amplitudes I) (h : H) :
    historySlice layout (historyControl layout F ψ) h = F h (historySlice layout ψ h) := by
  ext a
  simp only [historySlice_apply, historyControl, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]

omit [Fintype I] [Fintype H] [Fintype A] in
private theorem historySlice_injective (layout : I ≃ H × A) (ψ φ : Amplitudes I)
    (h : ∀ j, historySlice layout ψ j = historySlice layout φ j) : ψ = φ := by
  ext i
  simpa only [historySlice_apply, Prod.eta, Equiv.symm_apply_apply] using
    congrArg (fun v : Amplitudes A => v (layout i).2) (h (layout i).1)

private noncomputable def controlLinear (layout : I ≃ H × A) :
    (H → AmplitudeOperator A) →ₗ[ℂ] AmplitudeOperator I where
  toFun := historyControl layout
  map_add' F G := by
    ext ψ i
    exact congrArg (fun v : Amplitudes I => v i) (historySlice_injective layout _ _ fun h => by
      rw [historySlice_control]
      change (F h + G h) (historySlice layout ψ h) =
        historySlice layout (historyControl layout F ψ) h + historySlice layout (historyControl layout G ψ) h
      rw [historySlice_control, historySlice_control, add_apply])
  map_smul' c F := by
    ext ψ i
    exact congrArg (fun v : Amplitudes I => v i) (historySlice_injective layout _ _ fun h => by
      rw [historySlice_control]
      change (c • F h) (historySlice layout ψ h) =
        c • historySlice layout (historyControl layout F ψ) h
      rw [historySlice_control, _root_.smul_apply])

private noncomputable def controlRing (layout : I ≃ H × A) :
    (H → AmplitudeOperator A) →+* AmplitudeOperator I where
  __ := (controlLinear layout).toAddMonoidHom
  map_one' := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply historySlice_injective layout
    intro h
    change historySlice layout (historyControl layout (fun _ => 1) ψ) h = _
    rw [historySlice_control]
    rfl
  map_mul' F G := by
    apply ContinuousLinearMap.ext
    intro ψ
    change historyControl layout (F * G) ψ = (historyControl layout F * historyControl layout G) ψ
    apply historySlice_injective layout
    intro h
    rw [mul_apply_eq_comp, historySlice_control, historySlice_control, historySlice_control]
    rfl

/-- Exponentiating the coherent generator acts as the intended exponential on each history. -/
theorem historySlice_exp (layout : I ≃ H × A) (G : H → AmplitudeOperator A) (θ : ℝ)
    (ψ : Amplitudes I) (h : H) :
    historySlice layout (exp (θ • historyControl layout G) ψ) h =
      exp (θ • G h) (historySlice layout ψ h) := by
  have hScale : historyControl layout (θ • G) = θ • historyControl layout G :=
    ((controlLinear layout).restrictScalars ℝ).map_smul θ G
  let : NormedAlgebra ℚ (AmplitudeOperator A) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (AmplitudeOperator I) := .restrictScalars ℚ ℂ _
  have hExp := map_exp (controlRing layout) (controlLinear layout).toContinuousLinearMap.continuous
    (θ • G)
  change historyControl layout (exp (θ • G)) = exp (historyControl layout (θ • G)) at hExp
  rw [← hScale, ← hExp, historySlice_control, Pi.coe_exp]
  rfl

/-- The maximum branch bound also bounds the full controlled generator. -/
theorem historyControl_contracts (layout : I ≃ H × A) (G : H → AmplitudeOperator A)
    (hG : ∀ h, ‖G h‖ ≤ 1) : ‖historyControl layout G‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ψ
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_history layout _, norm_sq_history layout ψ]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [historySlice_control]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((G h).le_of_opNorm_le (hG h) _ |>.trans_eq (one_mul _)) 2

/-- If each branch generator is skew-adjoint, the controlled generator is too. -/
theorem historyControl_skew (layout : I ≃ H × A) (G : H → AmplitudeOperator A)
    (hG : ∀ h, G h ∈ skewAdjoint (AmplitudeOperator A)) :
    historyControl layout G ∈ skewAdjoint (AmplitudeOperator I) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro ψ φ
  rw [inner_history layout, inner_history layout]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hg := hG h
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hg
  change ⟪-historySlice layout (historyControl layout G ψ) h, historySlice layout φ h⟫_ℂ = _
  rw [historySlice_control, historySlice_control]
  change ⟪(-(G h) : AmplitudeOperator A) (historySlice layout ψ h), historySlice layout φ h⟫_ℂ = _
  rw [← hg, ContinuousLinearMap.adjoint_inner_left]

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

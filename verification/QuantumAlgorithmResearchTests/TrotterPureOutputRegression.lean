import QuantumAlgorithmResearch.TrotterDissipation.PureOutput
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! Complete independent total-output contract, extension beyond unit inputs,
and the zero-space obstruction to dropping the nontrivial-space hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterPureOutput
open QuantumAlgorithmResearch.TrotterDissipation
open scoped BigOperators

def G99 : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (J : Type) [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E),
    TotalPureOutput M K →
    (∀ j, PreservesTargetRays M (K j)) ∧
    (∃ c : J → ℂ, ∀ j, K j = c j • M.toContinuousLinearMap) ∧
    (∃ w : ℝ, 0 ≤ w ∧ ∀ x, branchMass K x = w * ‖M x‖ ^ 2)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      (J : Type) [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (p : ℝ),
    TotalPureOutput M K → TraceContractive K → UniformSuccess K p →
      p ≤ (conditionNumber M)⁻¹ ^ 2)

example : G99 := total_pure_output_rigidity
#print axioms QuantumAlgorithmResearch.TrotterDissipation.total_pure_output_rigidity

/-- The only input correctness premise concerns unit vectors, whereas this
actual branch consumer uses an input with norm two. -/
theorem nonunit_input {J : Type} [Fintype J] (M : ℂ ≃L[ℂ] ℂ)
    (K : J → ℂ →L[ℂ] ℂ) (h : TotalPureOutput M K) (j : J) :
    ‖(2 : ℂ)‖ ≠ 1 ∧ ∃ c : ℂ, K j 2 = c • M 2 := by
  refine ⟨by norm_num, ?_⟩
  exact ((show G99 from total_pure_output_rigidity).1 ℂ J M K h).1 j 2
#print axioms nonunit_input

private theorem zero_total (E J : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype J] (M : E ≃L[ℂ] E) : TotalPureOutput M (fun _ : J => (0 : E →L[ℂ] E)) := by
  intro x _
  refine ⟨0, ?_⟩
  ext y
  simp

/-- Zero successful Kraus maps are admitted without any positive-mass premise. -/
theorem zero_kraus (E J : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype J] (M : E ≃L[ℂ] E) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ x,
      branchMass (fun _ : J => (0 : E →L[ℂ] E)) x = w * ‖M x‖ ^ 2 :=
  ((show G99 from total_pure_output_rigidity).1 E J M _ (zero_total E J M)).2.2

/-- An empty successful family is allowed by the total-output hypothesis and
the global scalar-family conclusion of the actual package. -/
theorem empty_kraus (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E ≃L[ℂ] E) (K : Fin 0 → E →L[ℂ] E) :
    ∃ c : Fin 0 → ℂ, ∀ j, K j = c j • M.toContinuousLinearMap := by
  have h : TotalPureOutput M K := by
    intro x _
    exact ⟨0, by simp⟩
  exact ((show G99 from total_pure_output_rigidity).1 E (Fin 0) M K h).2.1
#print axioms empty_kraus

/-- Identity targets give the usual probability-one cap from total output
correctness, without separately assuming correctness of each branch. -/
theorem identity_success_bound {J : Type} [Fintype J]
    (K : J → ℂ →L[ℂ] ℂ) (p : ℝ)
    (h : TotalPureOutput (ContinuousLinearEquiv.refl ℂ ℂ) K)
    (hc : TraceContractive K) (hp : UniformSuccess K p) : p ≤ 1 := by
  simpa [conditionNumber] using
    (show G99 from total_pure_output_rigidity).2 ℂ J
      (ContinuousLinearEquiv.refl ℂ ℂ) K p h hc hp
#print axioms identity_success_bound

/-- On a zero Hilbert space every homogeneous lower bound is vacuous. Thus
the final condition-number bound really needs a nontrivial input space. -/
theorem zero_space_obstruction :
    let E := EuclideanSpace ℂ (Fin 0)
    let M := ContinuousLinearEquiv.refl ℂ E
    let K := fun _ : Unit => (0 : E →L[ℂ] E)
    TotalPureOutput M K ∧ TraceContractive K ∧ UniformSuccess K 1 ∧
      ¬ (1 : ℝ) ≤ (conditionNumber M)⁻¹ ^ 2 := by
  dsimp only
  let E := EuclideanSpace ℂ (Fin 0)
  have hz : ∀ x : E, x = 0 := fun x => Subsingleton.elim x 0
  have hm : (ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  refine ⟨zero_total E Unit (ContinuousLinearEquiv.refl ℂ E), ?_, ?_, ?_⟩
  · intro x
    simp [branchMass]
  · intro x
    rw [hz x]
    simp [branchMass]
  · have hk : conditionNumber (ContinuousLinearEquiv.refl ℂ E) = 0 := by
      change ‖(ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap‖ *
        ‖(ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap‖ = 0
      simp only [hm, norm_zero, mul_zero]
    rw [hk]
    norm_num
#print axioms zero_space_obstruction

end Qatlib.Tests.TrotterPureOutput

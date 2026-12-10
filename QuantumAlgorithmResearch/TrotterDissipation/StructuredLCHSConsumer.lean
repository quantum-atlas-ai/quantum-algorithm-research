module

public import QuantumAlgorithmResearch.TrotterDissipation.StructuredLCHSModel
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.ExactGram
public import QuantumAlgorithmResearch.TrotterDissipation.PureOutput
public import QuantumAlgorithmResearch.TrotterDissipation.OptimalBranch
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs

@[expose] public section

/-!
# Exact physical target, condition number, and successful-operation optimum

The physical equivalence is the actual attenuated matrix exponential. Its
polynomial representative and explicit inverse give both Euclidean operator
norms. The condition-number optimum therefore applies to arbitrary finite
successful families whose total output is correct only on unit inputs.
The canonical successful operator attains the bound and is unchanged by the
positive common attenuation. No circuit implementation is asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation

open LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A scalar single branch has the required total output, also for a zero scalar. -/
theorem totalPureOutput_scalar_branch (M : E ≃L[ℂ] E) (c : ℂ) :
    TotalPureOutput M (fun _ : Unit => c • M.toContinuousLinearMap) := by
  intro x _
  refine ⟨(starRingEnd ℂ) c * c, ?_⟩
  ext y
  simp only [Fintype.sum_unique, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, InnerProductSpace.rankOne_apply,
    inner_smul_left, smul_smul]
  congr 1
  ring

private theorem unit_smul_toCLM (u : ℂˣ) (M : E ≃L[ℂ] E) :
    (u • M).toContinuousLinearMap = (u : ℂ) • M.toContinuousLinearMap := rfl

end General

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The underlying continuous linear map is the actual matrix exponential. -/
theorem physicalEvolutionEquiv_toCLM (P Q : Matrix I I ℂ) (a ω t : ℝ) :
    (physicalEvolutionEquiv P Q a ω t).toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (physicalEvolution P Q a ω t) := rfl

/-- The explicit inverse polynomial is the actual inverse equivalence map. -/
theorem rescaledTargetEquiv_symm_toCLM (P Q : Matrix I I ℂ) (a ω c s : ℝ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1) :
    (rescaledTargetEquiv P Q a ω c s hP hQ hPQ hcs).symm.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c (-s)) := rfl

/-- The nonzero complex scalar representing the positive physical attenuation. -/
def physicalAttenuationUnit (a t : ℝ) : ℂˣ :=
  Units.mk0 (Real.exp (-a * t) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

/-- The physical cosine and rescaled sine satisfy the normalized scalar relation. -/
theorem physical_scalar_curve (a ω ν t : ℝ) (hν : ν ≠ 0)
    (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    Real.cos (ν * t) ^ 2 + (ω ^ 2 - a ^ 2) *
      (Real.sin (ν * t) / ν) ^ 2 = 1 := by
  rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν)]
  nlinarith [Real.sin_sq_add_cos_sq (ν * t)]

/-- The actual physical equivalence is a positive scalar times the polynomial equivalence. -/
theorem physicalEvolutionEquiv_eq_attenuation_smul
    (P Q : Matrix I I ℂ) (a ω ν t : ℝ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : ν ≠ 0) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    physicalEvolutionEquiv P Q a ω t = physicalAttenuationUnit a t •
      rescaledTargetEquiv P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
        hP hQ hPQ (physical_scalar_curve a ω ν t hν hsq) := by
  apply ContinuousLinearEquiv.ext
  funext x
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (physicalEvolution P Q a ω t) x =
    (Real.exp (-a * t) : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)) x
  rw [physicalEvolution, physical_evolution_closed_form I P Q a ω ν t hP hQ hPQ hν hsq,
    map_smul, ContinuousLinearMap.smul_apply]

/-- G101: exact physical norms, finite-family upper bound, and canonical attainment. -/
theorem structured_lchs_success : StructuredLCHSSpecification := by
  intro I _ _ _ P Q a ω ν t hPh hQh hP hQ hPQ ha haω hν hsq
  let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
  let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sin (ν * t) / ν))
  let κfam := (ω + a) / ν
  let M := physicalEvolutionEquiv P Q a ω t
  have hcurve := physical_scalar_curve a ω ν t hν.ne' hsq
  let N := rescaledTargetEquiv P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    hP hQ hPQ hcurve
  let α := physicalAttenuationUnit a t
  have hM : M = α • N :=
    physicalEvolutionEquiv_eq_attenuation_smul P Q a ω ν t hP hQ hPQ hν.ne' hsq
  have hN : N.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℂ) F := rfl
  have hFnorms := exact_gram_physical_norms P Q a ω ν t
    hPh hQh hP hQ hPQ ha haω hν hsq
  have hNnorm : ‖N.toContinuousLinearMap‖ = R := by
    rw [hN, Matrix.l2_opNorm_toEuclideanCLM]
    exact hFnorms.1
  have hNinvnorm : ‖N.symm.toContinuousLinearMap‖ = R := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (-(Real.sin (ν * t) / ν)))‖ = R
    rw [Matrix.l2_opNorm_toEuclideanCLM,
      ← Matrix.inv_eq_left_inv
        (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_inverse P Q a ω (Real.cos (ν * t))
          (Real.sin (ν * t) / ν) hP hQ hPQ hcurve).1]
    exact hFnorms.2
  have hα : ‖(α : ℂ)‖ = Real.exp (-a * t) := by
    change ‖(Real.exp (-a * t) : ℂ)‖ = Real.exp (-a * t)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hαinv : ‖(↑α⁻¹ : ℂ)‖ = Real.exp (a * t) := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hα, ← Real.exp_neg]
    congr 1
    ring
  have hMnorm : ‖M.toContinuousLinearMap‖ = Real.exp (-a * t) * R := by
    rw [hM, unit_smul_toCLM, norm_smul, hα, hNnorm]
  have hMinvnorm : ‖M.symm.toContinuousLinearMap‖ = Real.exp (a * t) * R := by
    rw [hM, ContinuousLinearEquiv.symm_smul, unit_smul_toCLM,
      norm_smul, hαinv, hNinvnorm]
  have hcancel : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero]
  have hcondition : conditionNumber M = R ^ 2 := by
    unfold conditionNumber
    rw [hMnorm, hMinvnorm]
    calc
      (Real.exp (-a * t) * R) * (Real.exp (a * t) * R) =
          (Real.exp (-a * t) * Real.exp (a * t)) * R ^ 2 := by ring
      _ = R ^ 2 := by rw [hcancel, one_mul]
  have hMclm : M.toContinuousLinearMap =
      (Real.exp (-a * t) : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) F := by
    rw [hM, unit_smul_toCLM, hN]
    rfl
  have hcanonical : optimalBranch M =
      (R⁻¹ : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) F := by
    unfold optimalBranch
    rw [hMclm, optimalBranch_positive_scale
      (Matrix.toEuclideanCLM (𝕜 := ℂ) F) (Real.exp (-a * t)) (Real.exp_pos _),
      Matrix.l2_opNorm_toEuclideanCLM, hFnorms.1]
  have htotal : TotalPureOutput M (fun _ : Unit => optimalBranch M) :=
    totalPureOutput_scalar_branch M (‖M.toContinuousLinearMap‖⁻¹ : ℂ)
  have hattains := optimalBranch_attains M
  have hsuccess : UniformSuccess (fun _ : Unit => optimalBranch M) ((R⁻¹) ^ 4) := by
    simpa only [hcondition, inv_pow, ← pow_mul] using hattains.2.2
  have hRpos : 0 < R := by
    dsimp only [R, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius]
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (abs_nonneg _)
  have hRκ : R ≤ κfam := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_physical_radius a ω ν t ha haω hν hsq
  have hκpos : 0 < κfam := hRpos.trans_le hRκ
  have hinv : κfam⁻¹ ≤ R⁻¹ := inv_anti₀ hRpos hRκ
  have hfour : (κfam⁻¹) ^ 4 ≤ (R⁻¹) ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hκpos.le) hinv 4
  have hsuccessκ : UniformSuccess (fun _ : Unit => optimalBranch M) ((κfam⁻¹) ^ 4) := by
    intro x
    exact (mul_le_mul_of_nonneg_right hfour (sq_nonneg ‖x‖)).trans (hsuccess x)
  refine ⟨rfl, hMnorm, hMinvnorm, hcondition, ?_, htotal,
    hattains.2.1, hsuccess, hsuccessκ, hcanonical⟩
  intro J _ K p htotalK htrace hsuccessK
  have hbound := totalPureOutput_success_le_conditionNumber M K p htotalK htrace hsuccessK
  simpa only [hcondition, inv_pow, ← pow_mul] using hbound

end QuantumAlgorithmResearch.TrotterDissipation

import QuantumAlgorithmResearch.TrotterDissipation.RayRigidity
import QuantumAlgorithmResearch.TrotterDissipation.SuccessBound
import QuantumAlgorithmResearch.TrotterDissipation.OptimalBranch
import QuantumAlgorithmResearch.TrotterDissipation.PureOutputConsumers
import QuantumAlgorithmResearch.TrotterDissipation.DarkState
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FinCases
/-!
Independent complete expected types for the original five frozen goals and the
G38 total-output bridge and G41 dark-state necessary direction, followed by
physical consumers, zero-success cases, complex phase invariance, dephasing,
and an actual noncommuting Hermitian/PSD dark-state counterexample.
No circuit synthesis or exponential closed-form certificate is assumed.
-/

set_option autoImplicit false

namespace Qatlib.Tests.TrotterDissipationRegression

open QuantumAlgorithmResearch.TrotterDissipation

-- G1: retain both directions, arbitrary normed spaces, and the zero branch.
example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E ≃L[ℂ] E) (K : E →L[ℂ] E),
    PreservesTargetRays M K ↔ ∃ c : ℂ, K = c • M.toContinuousLinearMap :=
  @rayCorrect_iff_scalar

-- G2: an empty outcome type is allowed; the global weight must be nonnegative.
example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E),
    (∀ j, PreservesTargetRays M (K j)) →
    ∃ w : ℝ, 0 ≤ w ∧ ∀ x, branchMass K x = w * ‖M x‖ ^ 2 :=
  @branchMass_eq_weighted_target

-- G3: the requested success lower bound is constrained for a whole finite family.
example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (p : ℝ),
    (∀ j, PreservesTargetRays M (K j)) → TraceContractive K →
    UniformSuccess K p → p ≤ (conditionNumber M)⁻¹ ^ 2 :=
  @exact_success_le_conditionNumber

-- G4: attainability retains ray correctness, contraction, and success together.
example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    (M : E ≃L[ℂ] E),
    PreservesTargetRays M (optimalBranch M) ∧
    TraceContractive (fun _ : Unit => optimalBranch M) ∧
    UniformSuccess (fun _ : Unit => optimalBranch M) ((conditionNumber M)⁻¹ ^ 2) :=
  @optimalBranch_attains

-- G5: no injectivity or nonzero-space premise is silently added to cancellation.
example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (s : ℝ), 0 < s →
    (‖(s : ℂ) • T‖⁻¹ : ℂ) • ((s : ℂ) • T) =
      (‖T‖⁻¹ : ℂ) • T :=
  @optimalBranch_positive_scale

-- G38: the independent expected type starts with correctness of total output.
example : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E),
    HasPureSuccessOutput M K → ∀ j, PreservesTargetRays M (K j) :=
  @rays_of_pureSuccessOutput

example : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (p : ℝ),
    HasPureSuccessOutput M K → TraceContractive K → UniformSuccess K p →
      p ≤ (conditionNumber M)⁻¹ ^ 2 :=
  @pureOutput_success_le_conditionNumber

example : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E),
    HasPureSuccessOutput M K ↔ ∀ j, PreservesTargetRays M (K j) :=
  @pureSuccessOutput_iff_rays

-- Exact compatibility with the unit-input, arbitrary-complex-weight interface.
example : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E),
    HasPureSuccessOutput M K ↔
      ∀ x : E, ‖x‖ = 1 → ∃ r : ℂ,
        (∑ j, InnerProductSpace.rankOne ℂ (K j x) (K j x)) =
          r • InnerProductSpace.rankOne ℂ (M x) (M x) :=
  @pureSuccessOutput_iff_unit_rankOne

-- The reverse bridge remains valid when the unit-input condition is vacuous.
example : HasPureSuccessOutput
    (ContinuousLinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin 0)))
    (fun _ : Unit => (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0))) := by
  apply (pureSuccessOutput_iff_unit_rankOne _ _).mpr
  intro x hx
  have hx0 : x = 0 := Subsingleton.elim _ _
  simp [hx0] at hx

example : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    (M : E ≃L[ℂ] E) (p : ℝ),
    (∃ K : E →L[ℂ] E, HasPureSuccessOutput M (fun _ : Unit => K) ∧
      TraceContractive (fun _ : Unit => K) ∧ UniformSuccess (fun _ : Unit => K) p) ↔
      p ≤ (conditionNumber M)⁻¹ ^ 2 :=
  @achievable_pure_uniform_success_iff

-- Empty outcomes and zero success are admitted by the actual operator equality.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E ≃L[ℂ] E) (K : Empty → E →L[ℂ] E) : HasPureSuccessOutput M K := by
  intro x
  refine ⟨0, le_rfl, ?_⟩
  simp [successOutput]

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) :
    HasPureSuccessOutput M (fun _ : J => (0 : E →L[ℂ] E)) := by
  intro x
  refine ⟨0, le_rfl, ?_⟩
  simp [successOutput, pureOutput]

-- A non-real global phase disappears from the unnormalized density operator.
example : pureOutput (Complex.I : ℂ) = pureOutput (1 : ℂ) := by
  apply ContinuousLinearMap.ext
  intro z
  simp [pureOutput_apply, RCLike.inner_apply, smul_eq_mul, mul_assoc]

-- The identity is a nonzero target on the physical one-dimensional Hilbert space.
example : conditionNumber (ContinuousLinearEquiv.refl ℂ ℂ) = 1 := by
  simp [conditionNumber]

example :
    PreservesTargetRays (ContinuousLinearEquiv.refl ℂ ℂ)
      (optimalBranch (ContinuousLinearEquiv.refl ℂ ℂ)) ∧
    TraceContractive (fun _ : Unit => optimalBranch (ContinuousLinearEquiv.refl ℂ ℂ)) ∧
    UniformSuccess (fun _ : Unit => optimalBranch (ContinuousLinearEquiv.refl ℂ ℂ)) 1 := by
  simpa [conditionNumber] using optimalBranch_attains (ContinuousLinearEquiv.refl ℂ ℂ)

example (x : ℂ) :
    branchMass (fun _ : Unit => optimalBranch (ContinuousLinearEquiv.refl ℂ ℂ)) x =
      ‖x‖ ^ 2 := by
  simp [branchMass, optimalBranch]

-- Empty successful-outcome families have zero mass even on a nonzero input.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : Empty → E →L[ℂ] E) (x : E) : branchMass K x = 0 := by
  simp [branchMass]

-- A zero branch preserves every target ray, but cannot have positive success.
example : PreservesTargetRays (ContinuousLinearEquiv.refl ℂ ℂ) (0 : ℂ →L[ℂ] ℂ) := by
  exact (rayCorrect_iff_scalar _ _).2 ⟨0, by simp⟩

example {p : ℝ} (hp : 0 < p) :
    ¬ UniformSuccess (fun _ : Unit => (0 : ℂ →L[ℂ] ℂ)) p := by
  intro h
  have hp0 : p ≤ 0 := by
    simpa [branchMass] using h (1 : ℂ)
  exact (not_le_of_gt hp) hp0

-- The cap excludes a false claim of probability greater than one on identity.
example {J : Type*} [Fintype J] (K : J → ℂ →L[ℂ] ℂ) (p : ℝ)
    (hK : ∀ j, PreservesTargetRays (ContinuousLinearEquiv.refl ℂ ℂ) (K j))
    (htrace : TraceContractive K) (hsuccess : UniformSuccess K p) : p ≤ 1 := by
  simpa [conditionNumber] using
    exact_success_le_conditionNumber (ContinuousLinearEquiv.refl ℂ ℂ) K p hK htrace hsuccess

-- A real exponential attenuation cancels exactly, without an exp(t A) assertion.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (γ t : ℝ) :
    (‖(Real.exp (-(γ * t)) : ℂ) • T‖⁻¹ : ℂ) •
      ((Real.exp (-(γ * t)) : ℂ) • T) = (‖T‖⁻¹ : ℂ) • T :=
  optimalBranch_positive_scale T (Real.exp (-(γ * t))) (Real.exp_pos _)

-- Cancellation also covers the zero operator; it does not require invertibility.
example (s : ℝ) (hs : 0 < s) :
    (‖(s : ℂ) • (0 : ℂ →L[ℂ] ℂ)‖⁻¹ : ℂ) • ((s : ℂ) • (0 : ℂ →L[ℂ] ℂ)) =
      (‖(0 : ℂ →L[ℂ] ℂ)‖⁻¹ : ℂ) • (0 : ℂ →L[ℂ] ℂ) :=
  optimalBranch_positive_scale 0 s hs

section UnequalAttenuation

open scoped Matrix.Norms.L2Operator

-- This target acts on a genuine two-dimensional Euclidean/Hilbert space. The
-- function-space infinity norm is used only to evaluate diagonal matrix norms.
private noncomputable def halfMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 1 / 2]

private noncomputable def doubleMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 2]

private theorem half_mul_double : halfMatrix * doubleMatrix = 1 := by
  rw [halfMatrix, doubleMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]

private theorem double_mul_half : doubleMatrix * halfMatrix = 1 := by
  rw [doubleMatrix, halfMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]

private noncomputable def halfTarget :
    EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse'
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) halfMatrix)
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) doubleMatrix)
    (by
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) halfMatrix *
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) doubleMatrix = 1
      rw [← map_mul, half_mul_double, map_one])
    (by
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) doubleMatrix *
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) halfMatrix = 1
      rw [← map_mul, double_mul_half, map_one])

private theorem halfTarget_norm : ‖halfTarget.toContinuousLinearMap‖ = 1 := by
  change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) halfMatrix‖ = 1
  rw [Matrix.l2_opNorm_toEuclideanCLM, halfMatrix, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro i
    fin_cases i <;> norm_num [norm_div]
  · simpa using norm_le_pi_norm (![1, 1 / 2] : Fin 2 → ℂ) (0 : Fin 2)

private theorem halfTarget_inverse_norm : ‖halfTarget.symm.toContinuousLinearMap‖ = 2 := by
  change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) doubleMatrix‖ = 2
  rw [Matrix.l2_opNorm_toEuclideanCLM, doubleMatrix, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
    intro i
    fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm (![1, 2] : Fin 2 → ℂ) (1 : Fin 2)

private theorem halfTarget_condition : conditionNumber halfTarget = 2 := by
  rw [conditionNumber, halfTarget_norm, halfTarget_inverse_norm]
  norm_num

-- Unlike common scalar attenuation, this relative attenuation has a real cost.
example :
    PreservesTargetRays halfTarget (optimalBranch halfTarget) ∧
    TraceContractive (fun _ : Unit => optimalBranch halfTarget) ∧
    UniformSuccess (fun _ : Unit => optimalBranch halfTarget) (1 / 4) := by
  have h := optimalBranch_attains halfTarget
  norm_num [halfTarget_condition] at h
  exact h

example {J : Type*} [Fintype J]
    (K : J → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (p : ℝ)
    (hK : ∀ j, PreservesTargetRays halfTarget (K j))
    (htrace : TraceContractive K) (hsuccess : UniformSuccess K p) : p ≤ 1 / 4 := by
  have h := exact_success_le_conditionNumber halfTarget K p hK htrace hsuccess
  norm_num [halfTarget_condition] at h
  exact h

-- The same physical two-dimensional cap now needs only total-output correctness.
example {J : Type*} [Fintype J]
    (K : J → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (p : ℝ)
    (hpure : HasPureSuccessOutput halfTarget K)
    (htrace : TraceContractive K) (hsuccess : UniformSuccess K p) : p ≤ 1 / 4 := by
  have h := pureOutput_success_le_conditionNumber halfTarget K p hpure htrace hsuccess
  norm_num [halfTarget_condition] at h
  exact h

example : HasPureSuccessOutput halfTarget (fun _ : Unit => optimalBranch halfTarget) :=
  optimalBranch_hasPureSuccessOutput halfTarget

-- The other research branch's literal interface gives the same physical cap.
example {J : Type*} [Fintype J]
    (K : J → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (p : ℝ)
    (hunit : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → ∃ r : ℂ,
      (∑ j, InnerProductSpace.rankOne ℂ (K j x) (K j x)) =
        r • InnerProductSpace.rankOne ℂ (halfTarget x) (halfTarget x))
    (htrace : TraceContractive K) (hsuccess : UniformSuccess K p) : p ≤ 1 / 4 := by
  have h := pureOutput_success_le_conditionNumber halfTarget K p
    ((pureSuccessOutput_iff_unit_rankOne halfTarget K).mpr hunit) htrace hsuccess
  norm_num [halfTarget_condition] at h
  exact h

-- Dephasing a coherent input gives two noncollinear success branches.
private noncomputable def dephasingKraus (b : Bool) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (Matrix.diagonal (if b then ![1, 0] else ![0, 1]))

example : ¬ HasPureSuccessOutput
    (ContinuousLinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2))) dephasingKraus := by
  intro h
  obtain ⟨c, hc⟩ := rays_of_pureSuccessOutput _ _ h true
    (WithLp.toLp 2 ![1, 1])
  have hc0 : (1 : ℂ) = c := by
    simpa [dephasingKraus, Matrix.mulVec_diagonal] using
      congrArg (fun y : EuclideanSpace ℂ (Fin 2) => y 0) hc
  have hc1 : (0 : ℂ) = c := by
    simpa [dephasingKraus, Matrix.mulVec_diagonal] using
      congrArg (fun y : EuclideanSpace ℂ (Fin 2) => y 1) hc
  exact one_ne_zero (hc0.trans hc1.symm)

end UnequalAttenuation

#print axioms QuantumAlgorithmResearch.TrotterDissipation.rayCorrect_iff_scalar
#print axioms QuantumAlgorithmResearch.TrotterDissipation.branchMass_eq_weighted_target
#print axioms QuantumAlgorithmResearch.TrotterDissipation.exact_success_le_conditionNumber
#print axioms QuantumAlgorithmResearch.TrotterDissipation.optimalBranch_attains
#print axioms QuantumAlgorithmResearch.TrotterDissipation.optimalBranch_positive_scale
#print axioms QuantumAlgorithmResearch.TrotterDissipation.rays_of_pureSuccessOutput
#print axioms QuantumAlgorithmResearch.TrotterDissipation.pureSuccessOutput_of_rays
#print axioms QuantumAlgorithmResearch.TrotterDissipation.pureOutput_success_le_conditionNumber
#print axioms QuantumAlgorithmResearch.TrotterDissipation.achievable_pure_uniform_success_iff
#print axioms QuantumAlgorithmResearch.TrotterDissipation.pureSuccessOutput_iff_unit_rankOne

section DarkState

open Matrix
open scoped ComplexOrder

-- Complete independent types: no Hermitian, PSD, nonempty, or positive-time premise.
example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℂ) (v : n → ℂ) (ω t : ℝ),
    H *ᵥ v = (ω : ℂ) • v → L *ᵥ v = 0 →
    NormedSpace.exp (t • (Complex.I • H - L)) *ᵥ v =
      Complex.exp (Complex.I * (ω * t : ℝ)) • v :=
  @darkState_exp_mulVec

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℂ), HasDarkState H L →
    ∀ t : ℝ, 1 ≤ ‖dissipativeEvolution H L t‖ :=
  @one_le_norm_dissipativeEvolution_of_darkState

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℂ), ExponentiallyStable H L → ¬ HasDarkState H L :=
  @exponentiallyStable_no_darkState

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℂ), HasDarkState H L → ¬ ExponentiallyStable H L :=
  @not_exponentiallyStable_of_darkState

private def darkHamiltonian : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

private def darkLoss : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 2, 0]
private def darkVector : Fin 3 → ℂ := ![0, 0, 1]

private theorem darkHamiltonian_hermitian : darkHamiltonian.IsHermitian := by
  change darkHamiltonian.conjTranspose = darkHamiltonian
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [darkHamiltonian, Matrix.conjTranspose_apply]

private theorem darkLoss_psd : darkLoss.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem dark_noncommuting : darkHamiltonian * darkLoss ≠ darkLoss * darkHamiltonian := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A 0 1) h
  norm_num [darkHamiltonian, darkLoss, Matrix.mul_apply, Fin.sum_univ_succ] at he

private theorem darkVector_ne_zero : darkVector ≠ 0 := by
  intro h
  have he := congrFun h (2 : Fin 3)
  change (1 : ℂ) = 0 at he
  exact one_ne_zero he

private theorem darkHamiltonian_vector : darkHamiltonian *ᵥ darkVector = (1 : ℂ) • darkVector := by
  ext i
  fin_cases i <;>
    norm_num [darkHamiltonian, darkVector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem darkLoss_vector : darkLoss *ᵥ darkVector = 0 := by
  ext i
  fin_cases i <;> norm_num [darkLoss, darkVector, Matrix.mulVec_diagonal]

private theorem physical_dark_state : HasDarkState darkHamiltonian darkLoss :=
  ⟨darkVector, 1, darkVector_ne_zero, darkHamiltonian_vector, darkLoss_vector⟩

-- Physical assumptions and noncommutativity are proved from the literal matrices.
example : darkHamiltonian.IsHermitian ∧ darkLoss.PosSemidef ∧
    darkHamiltonian * darkLoss ≠ darkLoss * darkHamiltonian ∧
    ¬ ExponentiallyStable darkHamiltonian darkLoss :=
  ⟨darkHamiltonian_hermitian, darkLoss_psd, dark_noncommuting,
    not_exponentiallyStable_of_darkState _ _ physical_dark_state⟩

example (t : ℝ) :
    NormedSpace.exp (t • (Complex.I • darkHamiltonian - darkLoss)) *ᵥ darkVector =
      Complex.exp (Complex.I * (t : ℂ)) • darkVector := by
  simpa using darkState_exp_mulVec darkHamiltonian darkLoss darkVector 1 t
    darkHamiltonian_vector darkLoss_vector

example :
    NormedSpace.exp ((-1 : ℝ) • (Complex.I • darkHamiltonian - darkLoss)) *ᵥ darkVector =
      Complex.exp (-Complex.I) • darkVector := by
  simpa using darkState_exp_mulVec darkHamiltonian darkLoss darkVector 1 (-1)
    darkHamiltonian_vector darkLoss_vector

example : 1 ≤ ‖dissipativeEvolution darkHamiltonian darkLoss (-1)‖ :=
  one_le_norm_dissipativeEvolution_of_darkState _ _ physical_dark_state (-1)

-- Every proposed exponential envelope is violated at some nonnegative time.
example (C μ : ℝ) (hC : 1 ≤ C) (hμ : 0 < μ) :
    ∃ t : ℝ, 0 ≤ t ∧ C * Real.exp (-μ * t) <
      ‖dissipativeEvolution darkHamiltonian darkLoss t‖ := by
  by_contra h
  apply not_exponentiallyStable_of_darkState _ _ physical_dark_state
  refine ⟨C, μ, hC, hμ, fun t ht => ?_⟩
  by_contra hbound
  exact h ⟨t, ht, lt_of_not_ge hbound⟩

example {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ) (ω t : ℝ) :
    NormedSpace.exp (t • (Complex.I • H - L)) *ᵥ (0 : n → ℂ) =
      Complex.exp (Complex.I * (ω * t : ℝ)) • (0 : n → ℂ) :=
  darkState_exp_mulVec H L 0 ω t (by simp) (by simp)

example (H L : Matrix (Fin 0) (Fin 0) ℂ) : ¬ HasDarkState H L := by
  rintro ⟨v, _, hv, _, _⟩
  exact hv (Subsingleton.elim _ _)

example (H L : Matrix (Fin 0) (Fin 0) ℂ) : ExponentiallyStable H L := by
  refine ⟨1, 1, le_rfl, by norm_num, ?_⟩
  intro t _
  have hz : dissipativeEvolution H L t = 0 := Subsingleton.elim _ _
  rw [hz, norm_zero]
  positivity

-- A nonzero loss kernel is not itself a dark state.
private def coupledHamiltonian : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def coupledLoss : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 2]

example : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ coupledLoss *ᵥ v = 0 := by
  refine ⟨![1, 0], ?_, ?_⟩
  · intro h
    have he := congrFun h (0 : Fin 2)
    norm_num at he
  · ext i
    fin_cases i <;> norm_num [coupledLoss, Matrix.mulVec_diagonal]

example : ¬ HasDarkState coupledHamiltonian coupledLoss := by
  rintro ⟨v, ω, hv, hH, hL⟩
  have hL1 : (2 : ℂ) * v 1 = 0 := by
    simpa [coupledLoss, Matrix.mulVec_diagonal] using congrFun hL (1 : Fin 2)
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hL1).resolve_left (by norm_num)
  have hv0 : v 0 = 0 := by
    simpa [coupledHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv1] using
      congrFun hH (1 : Fin 2)
  apply hv
  funext i
  fin_cases i <;> simp [hv0, hv1]

end DarkState

#print axioms QuantumAlgorithmResearch.TrotterDissipation.darkState_exp_mulVec
#print axioms QuantumAlgorithmResearch.TrotterDissipation.one_le_norm_dissipativeEvolution_of_darkState
#print axioms QuantumAlgorithmResearch.TrotterDissipation.exponentiallyStable_no_darkState
#print axioms QuantumAlgorithmResearch.TrotterDissipation.not_exponentiallyStable_of_darkState

end Qatlib.Tests.TrotterDissipationRegression

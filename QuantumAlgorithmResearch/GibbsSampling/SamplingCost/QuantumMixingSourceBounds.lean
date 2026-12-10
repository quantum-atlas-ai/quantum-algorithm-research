/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Qatlib.Concepts.GkslBridge.GkslBridge.QuantumMixingSourceBoundsDefs
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.DirichletForm.KmsDirichlet Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Concepts.SchattenDiamond.DiamondNorm

set_option autoImplicit false
set_option maxHeartbeats 512000

noncomputable section

open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.GkslBridge.GkslBridge
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

namespace QuantumAlgorithmResearch.GibbsSampling.SamplingCost

open Matrix
open Qatlib
open scoped Classical BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance ansClmSeminormedRing {D : ℕ} :
    SeminormedRing (Operator D →L[ℂ] Operator D) :=
  ContinuousLinearMap.toSeminormedRing

local instance ansClmNormedAlgebra {D : ℕ} :
    NormedAlgebra ℂ (Operator D →L[ℂ] Operator D) :=
  ContinuousLinearMap.toNormedAlgebra

local instance ansClmIsTopologicalRing {D : ℕ} :
    IsTopologicalRing (Operator D →L[ℂ] Operator D) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

/-- The Schatten one-norm equals the matrix trace norm. -/
private theorem schattenOne_eq_traceNorm {D : ℕ} (A : Operator D) :
    SchattenOne A = Matrix.traceNorm A := by
  have hpsd : (A.conjTranspose * A).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self A
  rw [Matrix.traceNorm, SchattenOne,
    CFC.sqrt_eq_real_sqrt _ (Matrix.PosSemidef.nonneg hpsd),
    cfcₙ_eq_cfc (by fun_prop) (by simp)]
  rfl

/-- The Schatten one-norm is nonnegative. -/
private theorem schattenOne_nonneg {D : ℕ} (A : Operator D) : 0 ≤ SchattenOne A := by
  rw [schattenOne_eq_traceNorm]
  exact Matrix.traceNorm_nonneg A

/-- The Schatten one-norm satisfies the triangle inequality. -/
private theorem schattenOne_add_le {D : ℕ} (A B : Operator D) :
    SchattenOne (A + B) ≤ SchattenOne A + SchattenOne B := by
  rw [schattenOne_eq_traceNorm, schattenOne_eq_traceNorm, schattenOne_eq_traceNorm]
  exact Matrix.traceNorm_add_le A B

/-- Negation leaves the Schatten one-norm unchanged. -/
private theorem schattenOne_neg {D : ℕ} (A : Operator D) :
    SchattenOne (-A) = SchattenOne A := by
  rw [schattenOne_eq_traceNorm, schattenOne_eq_traceNorm, Matrix.traceNorm_neg]

/-- The old simulation specification is satisfied by exact evolution with all recorded resource
counts equal to zero. -/
theorem oldSimulationSpec_allows_free_resources : Qatlib.Concepts.GkslBridge.GkslBridge.ThermalThI2Spec := by
  intro D m G c t ε _hB _ht hε _hε2
  refine ⟨evolveMap G t, 0, 0, 0, ?_, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have h0 : finiteDiamondDistance (evolveMap G t) (evolveMap G t) = 0 := by
    rw [finiteDiamondDistance, sub_self, finiteDiamondNorm_zero]
    simp
  rw [h0]
  exact bot_le

private def refG0 : GKSLData 2 0 := ⟨0, Fin.elim0⟩

private def refRho1 : Operator 2 := Matrix.diagonal ![1, 0]

private def refRho2 : Operator 2 := Matrix.diagonal ![0, 1]

/-- The reference operator `refRho1` is a density operator. -/
private theorem refRho1_density : IsDensityOperator refRho1 := by
  constructor
  · simp only [refRho1, Matrix.posSemidef_diagonal_iff]
    simp
  · simp [refRho1, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- The reference operator `refRho2` is a density operator. -/
private theorem refRho2_density : IsDensityOperator refRho2 := by
  constructor
  · simp only [refRho2, Matrix.posSemidef_diagonal_iff]
    simp
  · simp [refRho2, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- The reference zero GKSL generator maps every operator to zero. -/
private theorem gkslMap_refG0 (ρ : Operator 2) : gkslMap refG0 ρ = 0 := by
  simp [gkslMap, refG0]

/-- The reference density `refRho1` is stationary for `refG0`. -/
private theorem gkslStationary_refRho1 : gkslStationary refG0 refRho1 :=
  ⟨refRho1_density, gkslMap_refG0 refRho1⟩

/-- The continuous linear map associated with `refG0` is zero. -/
private theorem gkslCLM_refG0 : gkslCLM refG0 = 0 := by
  ext ρ
  simp [gkslCLM, gkslMap_refG0]

/-- Evolution under `refG0` leaves every operator unchanged at every time. -/
private theorem evolveAt_refG0 (s : ℝ) (ρ : Operator 2) : evolveAt refG0 s ρ = ρ := by
  have h0 : ((s : ℂ) • gkslCLM refG0) = 0 := by
    rw [gkslCLM_refG0]
    ext x
    simp
  unfold evolveAt
  rw [h0, NormedSpace.exp_zero]
  simp

/-- For a nonzero filter width, box filtering under `refG0` leaves every operator unchanged. -/
private theorem boxFilteredFixedPoint_refG0 {T : ℝ} (hT : T ≠ 0) (ρ : Operator 2) :
    boxFilteredFixedPoint refG0 T ρ = ρ := by
  have hconst : (fun s : ℝ => evolveAt refG0 s ρ) = fun _ : ℝ => ρ :=
    funext fun s => evolveAt_refG0 s ρ
  unfold boxFilteredFixedPoint
  rw [hconst, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ hT, one_smul]

/-- The Schatten one-norm distance between the two reference densities is two. -/
private theorem schattenOne_refDiff : SchattenOne (refRho1 - refRho2) = 2 := by
  have hprod : (refRho1 - refRho2).conjTranspose * (refRho1 - refRho2) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [refRho1, refRho2, Matrix.conjTranspose, Matrix.mul_apply]
  have hsqrt : cfc Real.sqrt (1 : Operator 2) = 1 := by
    have h1 : CFC.sqrt (1 : Operator 2) = 1 :=
      CFC.sqrt_unique (b := 1) (by simp) (by simp)
    rw [CFC.sqrt_eq_real_sqrt _ (by simp)] at h1
    rw [cfcₙ_eq_cfc (by fun_prop) (by simp)] at h1
    exact h1
  unfold SchattenOne
  rw [hprod, hsqrt, Matrix.trace_one]
  simp

/-- The defined thermal mixing time of `refG0` is zero. -/
private theorem thermalMixingTime_refG0 : thermalMixingTime refG0 = 0 := by
  have hempty : {t : ℝ | ∃ ρstar : Operator 2, gkslStationary refG0 ρstar ∧
      ∀ s ∈ Set.Ici t, ∀ ρ : Operator 2, IsDensityOperator ρ →
        SchattenOne (evolveAt refG0 s ρ - ρstar) ≤ 1 / 2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    rw [Set.mem_setOf_eq] at ht
    obtain ⟨ρstar, _, hmix⟩ := ht
    have e1 := hmix t (by simp) refRho1 refRho1_density
    have e2 := hmix t (by simp) refRho2 refRho2_density
    rw [evolveAt_refG0 t refRho1] at e1
    rw [evolveAt_refG0 t refRho2] at e2
    have e2' : SchattenOne (ρstar - refRho2) ≤ 1 / 2 := by
      rw [← neg_sub, schattenOne_neg]
      exact e2
    have htri :=
      (schattenOne_add_le (refRho1 - ρstar) (ρstar - refRho2)).trans (add_le_add e1 e2')
    rw [sub_add_sub_cancel, schattenOne_refDiff] at htri
    linarith
  unfold thermalMixingTime
  rw [hempty, Real.sInf_empty]

/-- The Gibbs density of the zero two-dimensional Hamiltonian is half the identity for every
inverse temperature. -/
private theorem gibbsDensity_refHam0 (β : ℝ) :
    gibbsDensity (0 : Operator 2) β = ((2 : ℂ)⁻¹) • 1 := by
  have hE : NormedSpace.exp (-(β : ℝ) • (0 : Operator 2)) = 1 := by
    rw [smul_zero, NormedSpace.exp_zero]
  unfold gibbsDensity
  rw [hE, Matrix.trace_one]
  simp

/-- The Schatten one-norm distance from `refRho1` to the zero-Hamiltonian Gibbs density at unit
inverse temperature cannot be at most zero. -/
private theorem zero_bound_refutes
    (h : SchattenOne (refRho1 - gibbsDensity (0 : Operator 2) 1) ≤ 0) : False := by
  rw [gibbsDensity_refHam0] at h
  have hnonneg := schattenOne_nonneg (refRho1 - ((2 : ℂ)⁻¹) • 1)
  have hzero : SchattenOne (refRho1 - ((2 : ℂ)⁻¹) • 1) = 0 := le_antisymm h hnonneg
  rw [schattenOne_eq_traceNorm, Matrix.traceNorm_zero_iff] at hzero
  have hentry : (refRho1 - ((2 : ℂ)⁻¹) • 1) 0 0 = 0 := by
    have hfun := congrFun (congrFun hzero 0) 0
    simpa using hfun
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, refRho1,
    Matrix.diagonal_apply] at hentry
  simp at hentry
  norm_num at hentry

/-- The reference generator `refG0` satisfies weak bath detailed balance at unit inverse
temperature. -/
private theorem refDB : WeakBathDetailedBalance refG0 1 :=
  ⟨by simp [Matrix.IsHermitian, refG0], by norm_num, fun a => Fin.elim0 a⟩

/-- The reference generator `refG0` satisfies the Gaussian Metropolis bath predicate at unit
parameters. -/
private theorem refBath : GaussianMetropolisBath refG0 1 1 :=
  ⟨fun i j _ => by simp [refG0], fun a => Fin.elim0 a⟩

/-- Refutes `ThermalThI1Spec` using the zero-generator reference example. -/
theorem refuted_ThermalThI1Spec :
    ¬ Qatlib.Concepts.GkslBridge.GkslBridge.ThermalThI1Spec := by
  intro hspec
  have h := hspec 2 0 refG0 1 1 1 refRho1 refDB (by norm_num) gkslStationary_refRho1
    (le_refl 1)
  rw [boxFilteredFixedPoint_refG0 one_ne_zero refRho1, thermalMixingTime_refG0,
    mul_zero] at h
  exact zero_bound_refutes h

/-- Refutes `ThermalThI3Spec` using the zero-generator reference example. -/
theorem refuted_ThermalThI3Spec :
    ¬ Qatlib.Concepts.GkslBridge.GkslBridge.ThermalThI3Spec := by
  intro hspec
  have h := hspec 2 0 refG0 1 1 1 1 refRho1 refBath (by norm_num) (by norm_num)
    (by norm_num) gkslStationary_refRho1 (le_refl 1)
  rw [boxFilteredFixedPoint_refG0 one_ne_zero refRho1, thermalMixingTime_refG0,
    mul_zero] at h
  exact zero_bound_refutes h

private def refGD : GKSLData 2 0 := ⟨Matrix.diagonal ![0, 1], Fin.elim0⟩

/-- The Hamiltonian of `refGD` is diagonal with entries zero and one. -/
private theorem refGD_ham : refGD.ham = Matrix.diagonal (![0, 1] : Fin 2 → ℂ) := rfl

/-- The reference generator `refGD` satisfies the Gaussian Metropolis bath predicate at unit
parameters. -/
private theorem refBathD : GaussianMetropolisBath refGD 1 1 :=
  ⟨fun i j hij => by simp [refGD, hij], fun a => Fin.elim0 a⟩

private def refr : ℝ := Real.exp (-(1 : ℝ))

private def refz : ℝ := (1 + refr)⁻¹

/-- The reference exponential weight `refr` is strictly positive. -/
private theorem refr_pos : 0 < refr := Real.exp_pos _

/-- The reference normalization factor `refz` is strictly positive. -/
private theorem refz_pos : 0 < refz := inv_pos.mpr (add_pos zero_lt_one refr_pos)

/-- The complex exponential of minus one is the complex embedding of `refr`. -/
private theorem exp_neg_one : NormedSpace.exp (-(1 : ℂ)) = Complex.ofReal refr := by
  have h1 : (-(1 : ℂ)) = Complex.ofReal (-(1 : ℝ)) := by push_cast; simp
  rw [h1, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  rfl

/-- The exponential of the negative reference Hamiltonian is diagonal with entries one and the
exponential of minus one. -/
private theorem exp_refGD :
    NormedSpace.exp (-(1 : ℝ) • refGD.ham) =
      Matrix.diagonal ![1, NormedSpace.exp (-(1 : ℂ))] := by
  have hdiag : (-(1 : ℝ) • refGD.ham) = Matrix.diagonal (![0, -1] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [refGD_ham, Matrix.smul_apply]
  rw [hdiag, Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Scalar multiplication of a diagonal matrix multiplies each diagonal entry by the scalar. -/
private theorem smul_diagonal' {n : ℕ} (c : ℂ) (d : Fin n → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun i => c * d i) := by
  ext i j
  simp [Matrix.smul_apply, Matrix.diagonal_apply]

/-- The reference Gibbs density at unit inverse temperature is diagonal with entries `refz` and
its product with `refr`. -/
private theorem gibbs_refGD :
    gibbsDensity refGD.ham 1 = Matrix.diagonal
      ![Complex.ofReal refz, Complex.ofReal (refz * refr)] := by
  have htr : Matrix.trace (Matrix.diagonal ![1, NormedSpace.exp (-(1 : ℂ))]) =
      1 + NormedSpace.exp (-(1 : ℂ)) := by
    simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  unfold gibbsDensity
  rw [exp_refGD, htr, exp_neg_one, smul_diagonal']
  congr 1
  funext i
  fin_cases i <;>
    rw [refz, Complex.ofReal_inv, Complex.ofReal_mul] <;> push_cast <;> ring

/-- The positive square root of the reference Gibbs density is diagonal with the square roots of
its two weights. -/
private theorem sqrt_refGD :
    CFC.sqrt (gibbsDensity refGD.ham 1) = Matrix.diagonal
      ![Complex.ofReal (Real.sqrt refz), Complex.ofReal (Real.sqrt (refz * refr))] := by
  have hpos : 0 ≤ refz := le_of_lt refz_pos
  have hpos' : 0 ≤ refz * refr := mul_nonneg hpos (le_of_lt refr_pos)
  rw [gibbs_refGD]
  have hpsd : (Matrix.diagonal ![Complex.ofReal refz, Complex.ofReal (refz * refr)]).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · exact Complex.zero_le_real.mpr hpos
    · exact Complex.zero_le_real.mpr hpos'
  rw [CFC.sqrt_eq_real_sqrt _ (Matrix.PosSemidef.nonneg hpsd),
    cfcₙ_eq_cfc (by fun_prop) (by simp)]
  have hform : Matrix.diagonal (![Complex.ofReal refz, Complex.ofReal (refz * refr)] : Fin 2 → ℂ)
      = Matrix.diagonal (fun i => RCLike.ofReal (![refz, refz * refr] i)) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hform, Matrix.cfc_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The reference purified Gibbs vector has the square roots of the two Gibbs weights as its
first entries and zero remaining entries. -/
private theorem v0_refGD :
    purifiedGibbsVector refGD.ham 1 =
      ![Complex.ofReal (Real.sqrt refz), Complex.ofReal (Real.sqrt (refz * refr)), 0, 0] := by
  funext i
  fin_cases i <;> simp [purifiedGibbsVector, sqrt_refGD, purifiedHalfIndex]

private def refa : ℂ := Complex.ofReal (Real.exp (-(1 : ℝ) / 2))

/-- The reference discriminant coefficient `refa` is nonzero. -/
private theorem refa_ne_zero : refa ≠ 0 := by
  rw [refa]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

/-- The zeroth diagonal entry of the reference purified proxy discriminant at unit parameters is
one. -/
private theorem dβ00 : purifiedProxyDiscriminant refGD 1 1 0 0 = 1 := by
  simp [purifiedProxyDiscriminant, refGD, hamEnergy, gaussianJumpWeights,
    purifiedHalfIndex]

/-- The first diagonal entry of the reference purified proxy discriminant at unit parameters is
one. -/
private theorem dβ11 : purifiedProxyDiscriminant refGD 1 1 1 1 = 1 := by
  simp [purifiedProxyDiscriminant, refGD, hamEnergy, gaussianJumpWeights,
    purifiedHalfIndex]

/-- The reference purified proxy discriminant entry in row zero and column one is `refa`. -/
private theorem dβ01 : purifiedProxyDiscriminant refGD 1 1 0 1 = refa := by
  simp [purifiedProxyDiscriminant, refGD, hamEnergy, gaussianJumpWeights,
    purifiedHalfIndex, refa]

/-- The reference purified proxy discriminant entry in row one and column zero is `refa`. -/
private theorem dβ10 : purifiedProxyDiscriminant refGD 1 1 1 0 = refa := by
  simp [purifiedProxyDiscriminant, refGD, hamEnergy, gaussianJumpWeights,
    purifiedHalfIndex, refa]

/-- The reference purified proxy discriminant vanishes in its first two rows and last two
columns. -/
private theorem dβ_off {i j : Fin (2 * 2)} (hi : i.val < 2) (hj : 2 ≤ j.val) :
    purifiedProxyDiscriminant refGD 1 1 i j = 0 := by
  simp only [purifiedProxyDiscriminant, Matrix.of_apply, if_pos hi]
  rw [if_neg (by omega)]
  simp

/-- The zeroth reference purified Gibbs vector entry is the complex embedding of the square root
of `refz`. -/
private theorem v0_0 : purifiedGibbsVector refGD.ham 1 0 = Complex.ofReal (Real.sqrt refz) := by
  rw [v0_refGD]; rfl

/-- The first reference purified Gibbs vector entry is the complex embedding of the square root
of the product of `refz` and `refr`. -/
private theorem v0_1 : purifiedGibbsVector refGD.ham 1 1 = Complex.ofReal (Real.sqrt (refz * refr)) := by
  rw [v0_refGD]; rfl

/-- Applying the reference proxy discriminant to the purified Gibbs vector gives the first
amplitude plus `refa` times the second amplitude in row zero. -/
private theorem mulVec_row0 :
    (purifiedProxyDiscriminant refGD 1 1 *ᵥ purifiedGibbsVector refGD.ham 1) 0 =
      Complex.ofReal (Real.sqrt refz) + refa * Complex.ofReal (Real.sqrt (refz * refr)) := by
  have hsum : (purifiedProxyDiscriminant refGD 1 1 *ᵥ purifiedGibbsVector refGD.ham 1) 0
      = ∑ j : Fin 4, purifiedProxyDiscriminant refGD 1 1 0 j *
          purifiedGibbsVector refGD.ham 1 j := rfl
  rw [hsum, Fin.sum_univ_four, dβ00, dβ01, dβ_off (by norm_num) (by norm_num),
    dβ_off (by norm_num) (by norm_num), v0_refGD]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Applying the reference proxy discriminant to the purified Gibbs vector gives `refa` times
the first amplitude plus the second amplitude in row one. -/
private theorem mulVec_row1 :
    (purifiedProxyDiscriminant refGD 1 1 *ᵥ purifiedGibbsVector refGD.ham 1) 1 =
      refa * Complex.ofReal (Real.sqrt refz) +
        Complex.ofReal (Real.sqrt (refz * refr)) := by
  have hsum : (purifiedProxyDiscriminant refGD 1 1 *ᵥ purifiedGibbsVector refGD.ham 1) 1
      = ∑ j : Fin 4, purifiedProxyDiscriminant refGD 1 1 1 j *
          purifiedGibbsVector refGD.ham 1 j := rfl
  rw [hsum, Fin.sum_univ_four, dβ10, dβ11, dβ_off (by norm_num) (by norm_num),
    dβ_off (by norm_num) (by norm_num), v0_refGD]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Refutes `ThermalThI4Spec` using the reference purified proxy discriminant example. -/
theorem refuted_ThermalThI4Spec :
    ¬ Qatlib.Concepts.GkslBridge.GkslBridge.ThermalThI4Spec := by
  intro hspec
  obtain ⟨lam, γ, ⟨_, _, heig, _, _⟩, _⟩ :=
    hspec 2 0 refGD 1 1 refBathD (by norm_num) (by norm_num)
  have e0 := heig 0
  have e1 := heig 1
  rw [mulVec_row0, v0_0] at e0
  rw [mulVec_row1, v0_1] at e1
  have key : refa * (Complex.ofReal (Real.sqrt (refz * refr)) *
        Complex.ofReal (Real.sqrt (refz * refr)) -
      Complex.ofReal (Real.sqrt refz) * Complex.ofReal (Real.sqrt refz)) = 0 := by
    linear_combination e0 * Complex.ofReal (Real.sqrt (refz * refr)) -
      e1 * Complex.ofReal (Real.sqrt refz)
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h refa_ne_zero
  · have hsq : Complex.ofReal (Real.sqrt (refz * refr)) *
        Complex.ofReal (Real.sqrt (refz * refr)) =
      Complex.ofReal (Real.sqrt refz) * Complex.ofReal (Real.sqrt refz) :=
      sub_eq_zero.mp h
    rw [← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg (le_of_lt refz_pos) (le_of_lt refr_pos)),
      ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt refz_pos)] at hsq
    have hreal : refz * refr = refz := Complex.ofReal_injective hsq
    have hr : refr = 1 :=
      mul_left_cancel₀ (ne_of_gt refz_pos) (hreal.trans (mul_one refz).symm)
    rw [refr] at hr
    have hz : Real.exp (-(1 : ℝ)) = Real.exp 0 := hr.trans (Real.exp_zero).symm
    have hbad := (Real.exp_eq_exp).mp hz
    norm_num at hbad

end QuantumAlgorithmResearch.GibbsSampling.SamplingCost

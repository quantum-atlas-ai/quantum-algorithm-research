module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritScalarModel
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritBasic
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritScalar
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritBlock
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
open Matrix
open scoped ComplexOrder

private def highMass (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : ℝ := ‖ψ 1‖^2+‖ψ 2‖^2
private def highLength (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : ℝ := Real.sqrt (highMass ψ)
private def highRotation (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : Operator 3 :=
  !![1,0,0;
     0, ψ 1/(highLength ψ : ℂ), -(star (ψ 2))/(highLength ψ : ℂ);
     0, ψ 2/(highLength ψ : ℂ), (star (ψ 1))/(highLength ψ : ℂ)]

private theorem highLength_sq (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    highLength ψ ^ 2 = highMass ψ :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem highLength_pos (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    0 < highLength ψ := Real.sqrt_pos.mpr hh

private theorem highRotation_unitary (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    highRotation ψ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (highRotation ψ)ᴴ * highRotation ψ = 1
  have hc : (highLength ψ : ℂ) ≠ 0 := by exact_mod_cast (highLength_pos ψ hh).ne'
  have hs : (highLength ψ : ℂ)^2 = (‖ψ 1‖^2+‖ψ 2‖^2 : ℝ) := by
    exact_mod_cast highLength_sq ψ
  have h1 : star (ψ 1)*ψ 1 = (‖ψ 1‖^2 : ℝ) := by
    simpa only [starRingEnd_apply, Complex.normSq_eq_norm_sq, mul_comm] using Complex.mul_conj (ψ 1)
  have h2 : star (ψ 2)*ψ 2 = (‖ψ 2‖^2 : ℝ) := by
    simpa only [starRingEnd_apply, Complex.normSq_eq_norm_sq, mul_comm] using Complex.mul_conj (ψ 2)
  push_cast at hs h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [highRotation, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  all_goals field_simp [hc]
  all_goals try simp only [starRingEnd_apply]
  all_goals ring_nf
  all_goals linear_combination h1 + h2 - hs

private theorem highRotation_canonical (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    highRotation ψ *ᵥ ![ψ 0, (highLength ψ : ℂ), 0] = ψ := by
  have hc : (highLength ψ : ℂ) ≠ 0 := by exact_mod_cast (highLength_pos ψ hh).ne'
  ext i
  fin_cases i <;> simp [highRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hc]

private def keepVector (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : Qatlib.Foundations.PureStateMath.QState (Fin 3) :=
  ![(keepAmplitude : ℂ)*ψ 0, ψ 1, ψ 2]
private def highProjector : Operator 3 := Matrix.diagonal ![0,1,1]
private def leakage (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : ℝ := jumpProbability*‖ψ 0‖^2/2

private theorem channel_output (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    channel.map (outerProduct ψ) = outerProduct (keepVector ψ) +
      (leakage ψ : ℂ) • highProjector := by
  have hs : (Real.sqrt jumpProbability : ℂ)^2 = (jumpProbability : ℂ) := by
    exact_mod_cast Real.sq_sqrt jumpProbability_nonneg
  have hs2 : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq : (Real.sqrt jumpProbability : ℂ)^2 * (Real.sqrt 2 : ℂ)⁻¹^2 =
      (jumpProbability : ℂ)/2 := by
    rw [inv_pow, hs, hs2]
    norm_num
    ring
  have h0 : ψ 0 * star (ψ 0) = (‖ψ 0‖^2 : ℝ) := by
    simpa only [starRingEnd_apply, Complex.normSq_eq_norm_sq] using Complex.mul_conj (ψ 0)
  push_cast at h0
  rw [channel, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply]
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus, Fin.sum_univ_succ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.single, outerProduct_apply, keepVector,
      highProjector, leakage]
  all_goals ring_nf
  all_goals rw [hsq]
  all_goals simp only [starRingEnd_apply]
  all_goals linear_combination (jumpProbability / 2 : ℂ) * h0

private theorem rotation_keep (ψ χ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    keepVector (highRotation ψ *ᵥ χ) = highRotation ψ *ᵥ keepVector χ := by
  ext i
  fin_cases i <;>
    simp [keepVector, highRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem rotation_target (ψ χ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    targetMatrix *ᵥ (highRotation ψ *ᵥ χ) = highRotation ψ *ᵥ (targetMatrix *ᵥ χ) := by
  ext i
  fin_cases i <;>
    simp [targetMatrix, highRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.diagonal_apply]
  all_goals ring

private theorem rotation_leakage (ψ χ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    leakage (highRotation ψ *ᵥ χ) = leakage χ := by
  simp [leakage, highRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem rotation_highProjector (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    highRotation ψ * highProjector * (highRotation ψ)ᴴ = highProjector := by
  have hproj : highProjector = 1 - outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [highProjector, outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket]
  have hv : highRotation ψ *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3) = Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3) := by
    ext i
    fin_cases i <;> simp [highRotation, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  have he := conjBranch_outerProduct (highRotation ψ) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))
  rw [hv] at he
  have hu : highRotation ψ * (highRotation ψ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (highRotation_unitary ψ hh).2
  rw [hproj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu]
  rw [show highRotation ψ * outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) * (highRotation ψ)ᴴ =
    outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) from he]

private theorem channel_rotation (ψ χ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    channel.map (outerProduct (highRotation ψ *ᵥ χ)) =
      highRotation ψ * channel.map (outerProduct χ) * (highRotation ψ)ᴴ := by
  rw [channel_output, channel_output, rotation_keep, rotation_leakage,
    ← conjBranch_outerProduct, conjBranch_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    rotation_highProjector ψ hh]

private theorem targetMass_rotation (ψ χ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    targetMass (highRotation ψ *ᵥ χ) = targetMass χ := by
  unfold targetMass
  rw [rotation_target]
  simp_rw [← Complex.normSq_eq_norm_sq]
  exact sum_normSq_mulVec_of_mem_unitaryGroup (highRotation_unitary ψ hh) (targetMatrix *ᵥ χ)

private theorem targetDensity_rotation (ψ χ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    targetDensity (highRotation ψ *ᵥ χ) =
      highRotation ψ * targetDensity χ * (highRotation ψ)ᴴ := by
  simp only [targetDensity, targetMass_rotation ψ χ hh, rotation_target,
    ← conjBranch_outerProduct, conjBranch_apply, Matrix.mul_smul, Matrix.smul_mul]

private theorem error_rotation (ψ χ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hh : 0 < highMass ψ) :
    approximationError channel (highRotation ψ *ᵥ χ) = approximationError channel χ := by
  unfold approximationError
  rw [channel_rotation ψ χ hh, targetDensity_rotation ψ χ hh,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hu : (highRotation ψ).Isometry := by
    change (highRotation ψ)ᴴ * highRotation ψ = 1
    simpa only [Matrix.star_eq_conjTranspose] using (highRotation_unitary ψ hh).1
  rw [Matrix.traceNorm_isometry_right (u := highRotation ψ) (by convert hu using 1),
    Matrix.traceNorm_isometry_left (u := highRotation ψ) (by convert hu using 1)]

private def axisInput (α : ℂ) (t : ℝ) : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![α,(t : ℂ),0]
private def errorDiagonal (a : ℝ) : ℝ := a*(keepAmplitude^2-(2-a)⁻¹)
private def errorLeakage (a : ℝ) : ℝ := jumpProbability*a/2
private def errorOffDiagonal (α : ℂ) (t : ℝ) : ℂ :=
  ((keepAmplitude-Real.sqrt 2/(2-‖α‖^2) : ℝ) : ℂ)*α*(t : ℂ)
private def blockMatrix (X R : ℝ) (Z : ℂ) : Operator 3 :=
  !![(X : ℂ),Z,0;star Z,(-X-R : ℝ),0;0,0,(R : ℂ)]

private theorem error_matrix_axis (α : ℂ) (t : ℝ) (hn : Qatlib.Foundations.PureStateMath.Normalized (axisInput α t)) :
    channel.map (outerProduct (axisInput α t)) - targetDensity (axisInput α t) =
      blockMatrix (errorDiagonal (‖α‖^2)) (errorLeakage (‖α‖^2)) (errorOffDiagonal α t) := by
  have hd : 2-‖α‖^2 ≠ 0 := by
    have hp := targetMass_pos (axisInput α t) hn
    rw [targetMass_eq_two_sub _ hn] at hp
    exact hp.ne'
  have hdc : (2 : ℂ)-(‖α‖ : ℂ)^2 ≠ 0 := by exact_mod_cast hd
  have ht : t^2 = 1-‖α‖^2 := by
    have hm := normalized_mass (axisInput α t) hn
    change ‖α‖^2 + ‖(t : ℂ)‖^2 + ‖(0 : ℂ)‖^2 = 1 at hm
    norm_num [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hm
    linarith
  have htc : (t : ℂ)^2 = 1-(‖α‖ : ℂ)^2 := by exact_mod_cast ht
  have hs2 : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hα : α*star α = (‖α‖ : ℂ)^2 := by
    simpa only [starRingEnd_apply, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using Complex.mul_conj α
  rw [channel_output]
  simp only [targetDensity, targetMass_eq_two_sub _ hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockMatrix, axisInput, errorDiagonal, errorLeakage, errorOffDiagonal,
      keepVector, highProjector, leakage, targetMatrix, outerProduct_apply,
      Matrix.mulVec_diagonal, Matrix.smul_apply, Matrix.sub_apply, jumpProbability]
  all_goals try simp only [starRingEnd_apply]
  all_goals field_simp [hdc]
  all_goals ring_nf
  all_goals try simp only [hα, htc, hs2]
  all_goals ring

private def errorResidual (a : ℝ) : ℝ :=
  sharpError^2-sharpError*errorLeakage a-(errorDiagonal a)^2-
    errorLeakage a*errorDiagonal a-a*(1-a)*(keepAmplitude-Real.sqrt 2/(2-a))^2

private theorem residual_cubic (a : ℝ) (hd : 2-a ≠ 0) :
    (2-a)*errorResidual a = cubicPolynomial a := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs4 : (Real.sqrt 2)^4 = (4 : ℝ) := by
    calc
      (Real.sqrt 2)^4 = ((Real.sqrt 2)^2)^2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  have hs6 : (Real.sqrt 2)^6 = (8 : ℝ) := by
    calc
      (Real.sqrt 2)^6 = ((Real.sqrt 2)^2)^3 := by ring
      _ = 8 := by rw [hs2]; norm_num
  unfold errorResidual errorDiagonal errorLeakage cubicPolynomial jumpProbability keepAmplitude
  field_simp
  ring_nf
  simp only [hs2, hs4, hs6]
  ring

private theorem axis_parameter (α : ℂ) (t : ℝ) (hn : Qatlib.Foundations.PureStateMath.Normalized (axisInput α t)) :
    ‖α‖^2+t^2=1 := by
  have hm := normalized_mass (axisInput α t) hn
  change ‖α‖^2 + ‖(t : ℂ)‖^2 + ‖(0 : ℂ)‖^2 = 1 at hm
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero] using hm

private theorem errorOffDiagonal_norm_sq (α : ℂ) (t : ℝ)
    (hn : Qatlib.Foundations.PureStateMath.Normalized (axisInput α t)) :
    ‖errorOffDiagonal α t‖^2 =
      ‖α‖^2*(1-‖α‖^2)*(keepAmplitude-Real.sqrt 2/(2-‖α‖^2))^2 := by
  have ht : t^2=1-‖α‖^2 := by linarith [axis_parameter α t hn]
  simp only [errorOffDiagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, ht]
  ring

private theorem residual_nonneg (hcert : AlgebraicCertificate) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ errorResidual a := by
  have hd : 0 < 2-a := by linarith
  have hf : 0 ≤ 1-factorSlope*a := by
    nlinarith [hcert.slope_nonneg, hcert.slope_le_one]
  have hc : 0 ≤ cubicPolynomial a := by
    rw [hcert.factor a]
    positivity
  rw [← residual_cubic a hd.ne'] at hc
  exact nonneg_of_mul_nonneg_right hc hd

private theorem residual_source_zero (hcert : AlgebraicCertificate) :
    errorResidual sourceMass = 0 := by
  have hd : 2-sourceMass ≠ 0 := by linarith [hcert.source_lt_one]
  have hc : cubicPolynomial sourceMass = 0 := by
    rw [hcert.factor sourceMass]
    simp [hcert.source_pos.ne']
  rw [← residual_cubic sourceMass hd] at hc
  exact (mul_eq_zero.mp hc).resolve_left hd

private theorem leakage_bounds (hcert : AlgebraicCertificate) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ errorLeakage a ∧ errorLeakage a < sharpError := by
  have hp := jumpProbability_nonneg
  unfold errorLeakage
  constructor
  · positivity
  · have hpa : jumpProbability*a ≤ jumpProbability := mul_le_of_le_one_right hp ha1
    linarith [hcert.jump_lt_error]

private theorem canonical_normalized (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hn : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.Normalized (axisInput (ψ 0) (highLength ψ)) := by
  change ∑ i : Fin 3, ‖axisInput (ψ 0) (highLength ψ) i‖^2 = 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change ‖ψ 0‖^2+ (‖(highLength ψ : ℂ)‖^2 + ‖(0 : ℂ)‖^2) = 1
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, highLength_sq, highMass]
  linarith [normalized_mass ψ hn]

private theorem error_canonical (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (_hn : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    approximationError channel ψ = approximationError channel (axisInput (ψ 0) (highLength ψ)) := by
  have hh0 : 0 ≤ highMass ψ := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases hh0.eq_or_lt with hh | hh
  · change 0 = ‖ψ 1‖^2 + ‖ψ 2‖^2 at hh
    have h1 : ψ 1 = 0 := by
      have h : ‖ψ 1‖^2=0 := by nlinarith [sq_nonneg ‖ψ 2‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have h2 : ψ 2 = 0 := by
      have h : ‖ψ 2‖^2=0 := by nlinarith [sq_nonneg ‖ψ 1‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have he : ψ = axisInput (ψ 0) (highLength ψ) := by
      ext i
      fin_cases i <;> simp [axisInput, highLength, highMass, h1, h2]
    rw [← he]
  · have he := error_rotation ψ (axisInput (ψ 0) (highLength ψ)) hh
    change approximationError channel
      (highRotation ψ *ᵥ ![ψ 0, (highLength ψ : ℂ), 0]) = _ at he
    rw [highRotation_canonical ψ hh] at he
    exact he

private def BlockUpperBound : Prop :=
  ∀ (X R δ : ℝ) (Z : ℂ), 0 ≤ R → R ≤ δ →
    0 ≤ δ^2-δ*R-X^2-R*X-‖Z‖^2 →
      (1/2 : ℝ)*Matrix.traceNorm (blockMatrix X R Z) ≤ δ

private def BlockExactBound : Prop :=
  ∀ (X R δ : ℝ) (Z : ℂ), 0 ≤ R → R < δ →
    δ^2-δ*R-X^2-R*X-‖Z‖^2 = 0 →
      (1/2 : ℝ)*Matrix.traceNorm (blockMatrix X R Z) = δ

private theorem axis_error_le (hcert : AlgebraicCertificate) (hblock : BlockUpperBound)
    (α : ℂ) (t : ℝ) (hn : Qatlib.Foundations.PureStateMath.Normalized (axisInput α t)) :
    approximationError channel (axisInput α t) ≤ sharpError := by
  have ha0 : 0 ≤ ‖α‖^2 := sq_nonneg _
  have ha1 : ‖α‖^2 ≤ 1 := by nlinarith [axis_parameter α t hn, sq_nonneg t]
  have hR := leakage_bounds hcert (‖α‖^2) ha0 ha1
  unfold approximationError
  rw [error_matrix_axis α t hn]
  apply hblock _ _ _ _ hR.1 hR.2.le
  rw [errorOffDiagonal_norm_sq α t hn]
  exact residual_nonneg hcert (‖α‖^2) ha0 ha1

private theorem worstInput_error_eq (hcert : AlgebraicCertificate) (hblock : BlockExactBound) :
    approximationError channel worstInput = sharpError := by
  let α : ℂ := (Real.sqrt sourceMass : ℂ)
  let t : ℝ := Real.sqrt (1-sourceMass)
  have hn : Qatlib.Foundations.PureStateMath.Normalized (axisInput α t) := worstInput_normalized hcert
  have ha : ‖α‖^2 = sourceMass := by
    simp only [α, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hcert.source_pos.le]
  have hR := leakage_bounds hcert sourceMass hcert.source_pos.le hcert.source_lt_one.le
  change approximationError channel (axisInput α t) = sharpError
  unfold approximationError
  rw [error_matrix_axis α t hn]
  apply hblock
  · rw [ha]
    exact hR.1
  · rw [ha]
    exact hR.2
  · rw [errorOffDiagonal_norm_sq α t hn, ha]
    exact residual_source_zero hcert

private theorem explicit_channel_optimal_error_of_certificate_and_block
    (hcert : AlgebraicCertificate) (hupper : BlockUpperBound) (hexact : BlockExactBound) :
    ExplicitOptimalSpecification := by
  refine ⟨?_, worstInput_normalized hcert, worstInput_error_eq hcert hexact,
    hcert.error_lower, hcert.error_upper⟩
  intro ψ hψ
  rw [error_canonical ψ hψ]
  exact axis_error_le hcert hupper _ _ (canonical_normalized ψ hψ)

theorem explicit_channel_optimal_error : ExplicitOptimalSpecification := by
  apply explicit_channel_optimal_error_of_certificate_and_block algebraic_certificate
  · intro X R δ Z hR hδ hf
    simpa only [blockMatrix, errorBlock, Complex.ofReal_sub, Complex.ofReal_neg] using
      block_half_traceNorm_le X R δ Z hR hδ hf
  · intro X R δ Z hR hδ hf
    simpa only [blockMatrix, errorBlock, Complex.ofReal_sub, Complex.ofReal_neg] using
      block_half_traceNorm_eq X R δ Z hR hδ hf

theorem explicit_channel_error_le (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    approximationError channel ψ ≤ sharpError :=
  explicit_channel_optimal_error.1 ψ hψ

theorem explicit_channel_error_worstInput : approximationError channel worstInput = sharpError :=
  explicit_channel_optimal_error.2.2.1


end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit

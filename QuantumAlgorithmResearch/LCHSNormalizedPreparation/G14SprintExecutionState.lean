module

public import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers

@[expose] public section

/-!
# G14 measured flag and conditional output state

A measured flag determines both the Born mass and the unnormalized retained data operator.
The state error bound allows a complex scalar in the vector comparison, covering both the
successful block scale and the global phase of the synthesized word.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LchsSimulation.StaticLchs
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

/-- The data amplitude vector on the selected computational-basis flag. -/
def flagVector {A I : Type*} (flag : A) (ψ : QState (A × I)) : QState I :=
  fun i => ψ (flag, i)

/-- The joint computational-basis outcomes with the selected flag. -/
def flagEvent {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A] (flag : A) :
    Finset (A × I) := Finset.univ.filter (fun z => z.1 = flag)

/-- The squared Euclidean norm of an unnormalized accepted amplitude vector. -/
noncomputable def acceptedMass {I : Type*} [Fintype I] (v : QState I) : ℝ :=
  ‖toEuclidean_fromVec v‖ ^ 2

/-- The output operator obtained by dividing an accepted subdensity by its mass. -/
noncomputable def conditionedDensity {I : Type*} (p : ℝ) (M : Matrix I I ℂ) : Matrix I I ℂ :=
  ((p⁻¹ : ℝ) : ℂ) • M

/-- The unnormalized retained data operator after measuring the selected flag and discarding it. -/
noncomputable def flagRetainedOperator {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] (flag : A) (ψ : QState (A × I)) : Matrix I I ℂ :=
  Matrix.traceLeft (outerProduct (Collapse ψ (flagEvent (I := I) flag)))

/-- The retained mass of a flag is its Born probability in the same joint state. -/
theorem acceptedMass_flagVector {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] (flag : A) (ψ : QState (A × I)) :
    acceptedMass (flagVector flag ψ) = MeasureProb ψ (flagEvent flag) := by
  simp only [acceptedMass, norm_toEuclidean_fromVec_sq, MeasureProb, BornProb, flagEvent,
    Finset.sum_filter, Fintype.sum_prod_type, flagVector]
  rw [Finset.sum_comm]
  simp

/-- Extracting a flag is a contraction in the Euclidean norm. -/
theorem flagVector_norm_le {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] (flag : A) (ψ : QState (A × I)) :
    ‖toEuclidean_fromVec (flagVector flag ψ)‖ ≤ ‖toEuclidean_fromVec ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change acceptedMass (flagVector flag ψ) ≤ ‖toEuclidean_fromVec ψ‖ ^ 2
  rw [acceptedMass_flagVector, norm_toEuclidean_fromVec_sq]
  exact measureProb_mono ψ (Finset.subset_univ (flagEvent flag))

/-- A phase-aligned operator-norm bound for the full word controls its actual accepted vector
on every normalized input, without assumptions on the rejected part of the output. -/
theorem flagVector_error_le_of_operator_error {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] (flag : A) (ψ : QState (A × I))
    (hψ : Normalized ψ) (U V : Matrix (A × I) (A × I) ℂ) (c : ℂ) {δ : ℝ}
    (h : ‖U - c • V‖ ≤ δ) :
    ‖toEuclidean_fromVec (flagVector flag (U *ᵥ ψ) - c • flagVector flag (V *ᵥ ψ))‖ ≤ δ := by
  have hv := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le (U - c • V) ψ
  change ‖toEuclidean_fromVec ((U - c • V) *ᵥ ψ)‖ ≤
    ‖U - c • V‖ * ‖toEuclidean_fromVec ψ‖ at hv
  rw [(normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ, mul_one, Matrix.sub_mulVec,
    Matrix.smul_mulVec] at hv
  change ‖toEuclidean_fromVec (flagVector flag (U *ᵥ ψ - c • (V *ᵥ ψ)))‖ ≤ δ
  exact (flagVector_norm_le flag _).trans (hv.trans h)

/-- Measuring a fixed flag and discarding the measured register leaves the slice outer product. -/
theorem flagRetainedOperator_eq {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] (flag : A) (ψ : QState (A × I)) :
    flagRetainedOperator flag ψ = outerProduct (flagVector flag ψ) := by
  ext i j
  simp only [flagRetainedOperator, Matrix.traceLeft, Matrix.of_apply, outerProduct_apply,
    collapse_apply, flagEvent, Finset.mem_filter, Finset.mem_univ, true_and, flagVector]
  rw [Finset.sum_eq_single flag]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- The trace of the unnormalized pure output is the accepted mass. -/
theorem trace_outerProduct_eq_acceptedMass {I : Type*} [Fintype I] (v : QState I) :
    Matrix.trace (outerProduct v) = (acceptedMass v : ℂ) := by
  rw [trace_outerProduct, acceptedMass, norm_toEuclidean_fromVec_sq]

/-- Positive-mass conditioning of a positive accepted operator produces a density operator. -/
theorem conditionedDensity_is_density {I : Type*} [Fintype I] {p : ℝ} {M : Matrix I I ℂ}
    (hp : 0 < p) (hM : M.PosSemidef) (htrace : Matrix.trace M = (p : ℂ)) :
    (conditionedDensity p M).PosSemidef ∧ Matrix.trace (conditionedDensity p M) = 1 := by
  have hinv : (0 : ℂ) ≤ ((p⁻¹ : ℝ) : ℂ) := RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hp.le)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨Matrix.PosSemidef.smul hM hinv, ?_⟩
  rw [conditionedDensity, Matrix.trace_smul, htrace, smul_eq_mul, Complex.ofReal_inv,
    inv_mul_cancel₀ hpC]

/-- Scaling a state by a complex scalar scales its outer product by the squared modulus. -/
private theorem outerProduct_smul_mass {I : Type*} (c : ℂ) (v : QState I) :
    outerProduct (c • v) = ((‖c‖ ^ 2 : ℝ) : ℂ) • outerProduct v := by
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj c
  ext i j
  change (c * v i) * star (c * v j) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (v i * star (v j))
  rw [star_mul, ← hc]
  ring

/-- The trace-normalized rank-one operator is the norm-normalized output density. -/
theorem conditionedDensity_outerProduct {I : Type} [Fintype I] [DecidableEq I]
    (v : QState I) : conditionedDensity (acceptedMass v) (outerProduct v) =
      staticLchsOutputDensity v := by
  rw [staticLchsOutputDensity, outerProduct_smul_mass]
  unfold conditionedDensity acceptedMass
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow]

/-- The unnormalized pure operator is its normalized output density weighted by its mass. -/
theorem outerProduct_eq_acceptedMass_smul_density {I : Type} [Fintype I] [DecidableEq I]
    (v : QState I) : outerProduct v = (acceptedMass v : ℂ) • staticLchsOutputDensity v := by
  by_cases hv : v = 0
  · subst v
    have hz : outerProduct (0 : QState I) = 0 := by
      ext i j
      simp [outerProduct_apply]
    simp only [← conditionedDensity_outerProduct, conditionedDensity, hz, smul_zero]
  · have hn : 0 < ‖toEuclidean_fromVec v‖ := norm_pos_iff.mpr
      (fun hz => hv ((WithLp.toLp_eq_zero 2).mp hz))
    have hmass : 0 < acceptedMass v := pow_pos hn _
    have hmassC : (acceptedMass v : ℂ) ≠ 0 := by exact_mod_cast hmass.ne'
    rw [← conditionedDensity_outerProduct, conditionedDensity, smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ hmassC, one_smul]

/-- A scalar-multiple amplification branch keeps the same conditional error and has
unnormalized trace-norm defect at most its own accepted mass times that error. -/
theorem scaledAcceptedOperator_traceNorm_le {I : Type} [Fintype I] [DecidableEq I]
    (v : QState I) (ρ : Matrix I I ℂ) (b : ℂ) {ε : ℝ}
    (h : Matrix.traceNorm (staticLchsOutputDensity v - ρ) ≤ ε) :
    Matrix.traceNorm (outerProduct (b • v) - (acceptedMass (b • v) : ℂ) • ρ) ≤
      acceptedMass (b • v) * ε := by
  by_cases hb : b = 0
  · subst b
    rw [outerProduct_smul_mass]
    simp [acceptedMass, toEuclidean_fromVec, Matrix.traceNorm_zero]
  · rw [outerProduct_eq_acceptedMass_smul_density, static_lchs_output_density_smul v b hb,
      ← smul_sub, Matrix.traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ acceptedMass (b • v) from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- An accepted operator at trace-norm defect at most `p * ε` from a mass-matched target has
conditional full trace-norm error at most `ε`. -/
theorem conditionedDensity_of_relative_defect {I : Type*} [Fintype I]
    {p ε : ℝ} {M ρ : Matrix I I ℂ} (hp : 0 < p)
    (h : Matrix.traceNorm (M - (p : ℂ) • ρ) ≤ p * ε) :
    Matrix.traceNorm (conditionedDensity p M - ρ) ≤ ε := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hscale : ((p⁻¹ : ℝ) : ℂ) • (M - (p : ℂ) • ρ) = conditionedDensity p M - ρ := by
    simp only [conditionedDensity, smul_sub, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hpC,
      one_smul]
  rw [← hscale, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ p⁻¹ * (p * ε) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- A lower norm bound for the scaled ideal branch and a phase-aligned vector error imply
positive Born mass and full trace-norm accuracy for the actual accepted density. -/
theorem acceptedState_traceNorm_le {I : Type} [Fintype I] [DecidableEq I]
    (v x : QState I) (c : ℂ) {τ δ ε : ℝ} (hτ : 0 < τ)
    (hτx : τ ≤ ‖toEuclidean_fromVec (c • x)‖) (hδ : 0 ≤ δ) (hδτ : δ ≤ τ / 2)
    (hbudget : 4 * δ ≤ ε * τ) (hclose : ‖toEuclidean_fromVec (v - c • x)‖ ≤ δ) :
    0 < acceptedMass v ∧
      Matrix.traceNorm (conditionedDensity (acceptedMass v) (outerProduct v) -
        staticLchsOutputDensity x) ≤ ε := by
  have hc : c ≠ 0 := by
    intro hz
    simp [hz, toEuclidean_fromVec] at hτx
    exact (not_le_of_gt hτ) hτx
  have hε : 4 * δ / τ ≤ ε := (div_le_iff₀ hτ).2 hbudget
  have hv : v ≠ 0 ∧ Matrix.traceNorm (staticLchsOutputDensity v -
      staticLchsOutputDensity (c • x)) ≤ 4 * δ / τ := by
    by_cases hzero : δ = 0
    · have hnorm : ‖toEuclidean_fromVec (v - c • x)‖ = 0 :=
        le_antisymm (hclose.trans_eq hzero) (norm_nonneg _)
      have heq : v = c • x := sub_eq_zero.mp
        ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hnorm))
      subst v
      refine ⟨?_, by simp [hzero, Matrix.traceNorm_zero]⟩
      intro hz
      simp [hz, toEuclidean_fromVec] at hτx
      exact (not_le_of_gt hτ) hτx
    · exact static_lchs_output_density_error_of_vector_error (c • x) v δ τ
        (lt_of_le_of_ne hδ (Ne.symm hzero)) hτ hδτ hτx hclose
  have hnorm : 0 < ‖toEuclidean_fromVec v‖ := norm_pos_iff.mpr
    (fun hz => hv.1 ((WithLp.toLp_eq_zero 2).mp hz))
  refine ⟨pow_pos hnorm _, ?_⟩
  rw [conditionedDensity_outerProduct, ← static_lchs_output_density_smul x c hc]
  exact hv.2.trans hε

/-- The selected flag vector of a prepared amplification iterate is a scalar multiple of the
base flag vector when the actual unitary is also used for the conjugate reflection. -/
theorem preparedAAFlagVector_collinear {A I : Type} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] (U : Matrix (A × I) (A × I) ℂ) (source : A × I)
    (flag : A) (hU : U ∈ Matrix.unitaryGroup (A × I) ℂ) (k : ℕ) :
    ∃ b : ℂ, flagVector flag (ApplyGate ((preparedAAIterate U source (flagEvent flag)) ^ k)
        (preparedAAState U source)) = b • flagVector flag (preparedAAState U source) := by
  let S := flagEvent (I := I) flag
  let ψ := preparedAAState U source
  let good := Collapse ψ S
  let bad := ψ - good
  let p := MeasureProb ψ S
  let G := preparedAAIterate U source S
  have hspan (n : ℕ) : ∃ a b : ℂ, ApplyGate (G ^ n) ψ = a • bad + b • good := by
    induction n with
    | zero =>
      refine ⟨1, 1, ?_⟩
      simp [bad]
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      obtain ⟨hbad, hgood⟩ := prepared_aa_two_component_step U source S hU
      change ApplyGate G bad = ((1 - 2 * p : ℝ) : ℂ) • bad +
        ((2 * (1 - p) : ℝ) : ℂ) • good at hbad
      change ApplyGate G good = ((-2 * p : ℝ) : ℂ) • bad +
        ((1 - 2 * p : ℝ) : ℂ) • good at hgood
      refine ⟨a * ((1 - 2 * p : ℝ) : ℂ) + b * ((-2 * p : ℝ) : ℂ),
        a * ((2 * (1 - p) : ℝ) : ℂ) + b * ((1 - 2 * p : ℝ) : ℂ), ?_⟩
      rw [pow_succ', applyGate_mul, hab]
      simp only [ApplyGate, Matrix.mulVec_add, Matrix.mulVec_smul] at hbad hgood ⊢
      rw [hbad, hgood]
      module
  obtain ⟨a, b, hab⟩ := hspan k
  refine ⟨b, ?_⟩
  change flagVector flag (ApplyGate (G ^ k) ψ) = b • flagVector flag ψ
  rw [hab]
  funext i
  simp [flagVector, bad, good, collapse_apply, S, flagEvent]

/-- Exact amplification using the actual adjoint keeps the accepted state error budget for every
iteration, with the unnormalized operator weighted by that iteration's own Born mass. -/
theorem preparedAAFlagOperator_traceNorm_le {A I : Type} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] (U : Matrix (A × I) (A × I) ℂ) (source : A × I)
    (flag : A) (hU : U ∈ Matrix.unitaryGroup (A × I) ℂ) (k : ℕ) (ρ : Matrix I I ℂ)
    {ε : ℝ} (h : Matrix.traceNorm
      (staticLchsOutputDensity (flagVector flag (preparedAAState U source)) - ρ) ≤ ε) :
    let y := ApplyGate ((preparedAAIterate U source (flagEvent flag)) ^ k)
      (preparedAAState U source)
    let p := MeasureProb y (flagEvent flag)
    Matrix.traceNorm (flagRetainedOperator flag y - (p : ℂ) • ρ) ≤ p * ε := by
  dsimp only
  rw [flagRetainedOperator_eq, ← acceptedMass_flagVector]
  obtain ⟨b, hb⟩ := preparedAAFlagVector_collinear U source flag hU k
  rw [hb]
  exact scaledAcceptedOperator_traceNorm_le _ _ b h

/-- A relative phase error can preserve the measured success probability and change the
conditional data density, even with two qubits and a fixed accepting flag. -/
theorem relativePhase_same_mass_distinct_density :
    let plus : QState (Bool × Bool) := fun _ => ((1 / 2 : ℝ) : ℂ)
    let minus : QState (Bool × Bool) := fun z =>
      ((if z.1 && z.2 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) : ℂ)
    Normalized plus ∧ Normalized minus ∧
      MeasureProb plus (flagEvent true) = 1 / 2 ∧
      MeasureProb minus (flagEvent true) = 1 / 2 ∧
      conditionedDensity (1 / 2) (flagRetainedOperator true plus) ≠
        conditionedDensity (1 / 2) (flagRetainedOperator true minus) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Normalized, Fintype.sum_prod_type, Fintype.sum_bool, Complex.norm_real,
      Real.norm_eq_abs]
  · norm_num [Normalized, Fintype.sum_prod_type, Fintype.sum_bool, Complex.norm_real,
      Real.norm_eq_abs]
  · rw [← acceptedMass_flagVector]
    norm_num [flagVector, acceptedMass, norm_toEuclidean_fromVec_sq, Fintype.sum_bool,
      Complex.norm_real, Real.norm_eq_abs]
  · rw [← acceptedMass_flagVector]
    norm_num [flagVector, acceptedMass, norm_toEuclidean_fromVec_sq, Fintype.sum_bool,
      Complex.norm_real, Real.norm_eq_abs]
  · intro h
    simp only [flagRetainedOperator_eq] at h
    have hentry := congrArg (fun M : Matrix Bool Bool ℂ => (M false true).re) h
    norm_num [conditionedDensity, Matrix.smul_apply, smul_eq_mul, outerProduct_apply,
      flagVector, starRingEnd_apply, Complex.star_def, Complex.mul_re, Complex.mul_im] at hentry

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

import QuantumAlgorithmResearch.LCHSCommutatorScaling.GlobalCertificateBarrier
/-!
# Strict Regression and Concrete Consumer Tests for Global Positive Certificate Volume Barrier

Independent full-type expectations, `#print axioms` checks, and concrete multi-product
schedule / quadrature rule consumers for `GlobalCertificateBarrierModel.lean` and
`GlobalCertificateBarrier.lean` (`thm:global-certificate-barrier`,
`cor:weak-global-certificate-barrier`, `cor:optimal-kernel-barrier-invariance`, and
`prop:global-certificate-upper`).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSGlobalCertificateBarrier

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

/-- Independent full-type contract for the quadrature mass floor `15 / 16 ≤ quadratureMass w`. -/
def QuadratureMassFloorSpec : Prop :=
  ∀ {K : ℕ} {w k : Fin K → ℝ} {F0 F1 : ℝ},
    TwoPointScalarTransferContract w k F0 F1 →
    (15 / 16 : ℝ) ≤ quadratureMass w

/-- Independent full-type contract for the first-moment floor `1 / 2 < quadratureMoment w k 1`. -/
def FirstMomentFloorSpec : Prop :=
  ∀ {K : ℕ} {w k : Fin K → ℝ} {F0 F1 : ℝ},
    TwoPointScalarTransferContract w k F0 F1 →
    (1 / 2 : ℝ) < quadratureMoment w k 1

/-- Independent full-type contract for the weighted Hölder moment hierarchy. -/
def MomentHierarchySpec : Prop :=
  ∀ {K : ℕ} (w k : Fin K → ℝ) {m : ℕ},
    (∀ i : Fin K, 0 ≤ w i) → 1 ≤ m →
    (quadratureMoment w k 1) ^ m ≤
      (quadratureMass w) ^ (m - 1) * quadratureMoment w k m

/-- Independent full-type contract for `MultiProductSchedule.one_le_bMax_pow_mul_mpfBeta`. -/
def MpfBetaFloorSpec : Prop :=
  ∀ {m : ℕ} (sched : MultiProductSchedule m),
    (1 : ℝ) ≤ (sched.bMax : ℝ) ^ (2 * m) * mpfBeta sched.a sched.b m

/-- Independent full-type contract for Theorem `thm:global-certificate-barrier` (stepBudget). -/
def GlobalCertificateStepBudgetBarrierSpec : Prop :=
  ∀ {K m : ℕ} {w k dBar : Fin K → ℝ} {F0 F1 c N T : ℝ}
    (sched : MultiProductSchedule m),
    TwoPointScalarTransferContract w k F0 F1 →
    LinearCommutatorGrowth k dBar c N →
    0 ≤ c → 0 ≤ N → 0 ≤ T →
    globalCertificateTopTerm w sched.a sched.b dBar T sched.r m < 6 * quadratureMass w →
    c * N * T ^ 3 < 3 * quadratureMass w * (sched.stepBudget : ℝ) ^ 3

/-- Independent full-type contract for Theorem `thm:global-certificate-barrier` (charged). -/
def GlobalCertificateChargedBarrierSpec : Prop :=
  ∀ {K m : ℕ} {w k dBar : Fin K → ℝ} {F0 F1 c N T : ℝ}
    (sched : MultiProductSchedule m),
    TwoPointScalarTransferContract w k F0 F1 →
    LinearCommutatorGrowth k dBar c N →
    0 ≤ c → 0 ≤ N → 0 ≤ T →
    quadratureMass w ≤ sched.C →
    globalCertificateTopTerm w sched.a sched.b dBar T sched.r m < 6 * quadratureMass w →
    (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3) < (sched.C * (sched.stepBudget : ℝ)) ^ 3

/-- Independent full-type contract for Corollary `cor:weak-global-certificate-barrier`. -/
def WeakCouplingChargedBarrierSpec : Prop :=
  ∀ {K m : ℕ} {w k dBar : Fin K → ℝ} {F0 F1 e0 d2 N ω T : ℝ}
    (sched : MultiProductSchedule m),
    TwoPointScalarTransferContract w k F0 F1 →
    QuadraticCommutatorGrowth k dBar d2 N ω →
    0 ≤ e0 → 16 * e0 ≤ d2 → 0 ≤ N → 0 ≤ ω → 0 ≤ T →
    quadratureMass w ≤ sched.C →
    globalCertificateTopTerm w sched.a sched.b dBar T sched.r m < 6 * quadratureMass w →
    (5 / 2 : ℝ) * e0 * N * ω * T ^ 3 < (sched.C * (sched.stepBudget : ℝ)) ^ 3

/-- Independent full-type contract for Corollary `cor:optimal-kernel-barrier-invariance`. -/
def OptimalKernelBarrierInvarianceSpec : Prop :=
  ∀ {K m : ℕ} {w k dBar_lin dBar_quad : Fin K → ℝ}
    {F0 F1 C_alpha c e0 d2 N ω T : ℝ} (sched : MultiProductSchedule m),
    TwoPointScalarTransferContract w k F0 F1 →
    StripExponentialMomentBound w k C_alpha →
    LinearCommutatorGrowth k dBar_lin c N →
    QuadraticCommutatorGrowth k dBar_quad d2 N ω →
    0 ≤ c → 0 ≤ e0 → 16 * e0 ≤ d2 →
    0 ≤ N → 0 ≤ ω → 0 ≤ T →
    quadratureMass w ≤ sched.C →
    globalCertificateTopTerm w sched.a sched.b dBar_lin T sched.r m < 6 * quadratureMass w →
    globalCertificateTopTerm w sched.a sched.b dBar_quad T sched.r m < 6 * quadratureMass w →
    (∀ q : ℕ, 1 ≤ q → quadratureMoment w k q ≤ (C_alpha * (q : ℝ)) ^ q) ∧
    (1 / 2 : ℝ) < quadratureMoment w k 1 ∧
    (15 / 16 : ℝ) ^ 2 * T ^ 3 * (c * N / 3) < (sched.C * (sched.stepBudget : ℝ)) ^ 3 ∧
    (5 / 2 : ℝ) * e0 * N * ω * T ^ 3 < (sched.C * (sched.stepBudget : ℝ)) ^ 3

/-- Independent full-type contract for Proposition `prop:global-certificate-upper`. -/
def GlobalCertificateUpperSpec : Prop :=
  ∀ {K m : ℕ} {w dBar : Fin K → ℝ} {T dStar : ℝ} (sched : MultiProductSchedule m),
    (∀ i : Fin K, 0 ≤ w i) → 0 ≤ T →
    (∀ i : Fin K, 0 ≤ dBar i ∧ dBar i ≤ dStar) →
    globalCertificateTopTerm w sched.a sched.b dBar T sched.r m ≤
      (6 * mpfBeta sched.a sched.b m * T ^ (3 * m)) /
        ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (sched.r : ℝ) ^ (3 * m - 1)) *
        (quadratureMass w * (2 * dStar) ^ m)

example : QuadratureMassFloorSpec := @quadratureMass_ge_fifteen_sixteenths
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.quadratureMass_ge_fifteen_sixteenths
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.exp_neg_one_lt_three_eighths

example : FirstMomentFloorSpec := @quadratureMoment_one_gt_half
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.quadratureMoment_one_gt_half
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.scalarTransferIncrement_le_first_moment

example : MomentHierarchySpec := @quadratureMoment_one_pow_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.quadratureMoment_one_pow_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.half_pow_le_quadratureMoment
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.half_pow_two_mul_le_quadratureMoment

example : MpfBetaFloorSpec := @MultiProductSchedule.one_le_bMax_pow_mul_mpfBeta
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.MultiProductSchedule.index_add_one_le_b
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.MultiProductSchedule.m_le_bMax
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.MultiProductSchedule.factorial_le_bMax_pow
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.MultiProductSchedule.one_le_mpfCoefficientMass
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.MultiProductSchedule.one_le_bMax_pow_mul_mpfBeta

example : GlobalCertificateStepBudgetBarrierSpec := @global_certificate_stepBudget_barrier
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.global_certificate_stepBudget_barrier

example : GlobalCertificateChargedBarrierSpec := @global_certificate_charged_barrier
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.global_certificate_charged_barrier

example : WeakCouplingChargedBarrierSpec := @weak_coupling_charged_barrier
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.weak_coupling_stepBudget_barrier
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.weak_coupling_charged_barrier

example : OptimalKernelBarrierInvarianceSpec := @optimal_kernel_barrier_invariance
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.optimal_kernel_barrier_invariance

example : GlobalCertificateUpperSpec := @globalCertificateTopTerm_le_of_dBar_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.globalCertificateTopTerm_le_of_dBar_le

/-! ## Concrete 2-Branch Multi-Product Schedule and Quadrature Consumer -/

/-- A concrete 2-branch (`m = 2`) Richardson / MPF schedule with `b = ![1, 2]`,
`a = ![-1 / 3, 4 / 3]`, `r = 2`, `bMax = 2`, and `C = 1`. -/
def concreteSchedule : MultiProductSchedule 2 where
  r := 2
  a := ![-1 / 3, 4 / 3]
  b := ![1, 2]
  bMax := 2
  C := 1
  hr := by decide
  hm := by decide
  ha_sum := by
    simp [Fin.sum_univ_two]
    norm_num
  hb_pos := by
    intro j
    fin_cases j <;> decide
  hb_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  hb_max := by
    intro j
    fin_cases j <;> decide

/-- Concrete verification of `MultiProductSchedule.one_le_bMax_pow_mul_mpfBeta` on `concreteSchedule`. -/
example : (1 : ℝ) ≤ (concreteSchedule.bMax : ℝ) ^ 4 * mpfBeta concreteSchedule.a concreteSchedule.b 2 :=
  concreteSchedule.one_le_bMax_pow_mul_mpfBeta

/-- Concrete 1-node quadrature rule (`K = 1`) with `w = ![1]`, `k = ![1]`, `F0 = 1`, `F1 = exp (-1)`. -/
def concreteWeights : Fin 1 → ℝ := ![1]
def concreteNodes : Fin 1 → ℝ := ![1]

theorem concreteTransferContract :
    TwoPointScalarTransferContract concreteWeights concreteNodes 1 (Real.exp (-1)) where
  nonneg_weights := by
    intro i
    fin_cases i
    norm_num [concreteWeights]
  zero_transfer_le_mass := by
    simp [quadratureMass, concreteWeights]
  zero_target_error := by norm_num
  unit_target_error := by norm_num
  increment_le_first_moment := by
    simp [quadratureMoment, concreteWeights, concreteNodes]
    have h1 : 0 ≤ 1 - Real.exp (-1) := by
      linarith [exp_neg_one_lt_three_eighths]
    rw [abs_sub_comm, abs_of_nonneg h1]
    linarith [Real.exp_pos (-1)]

/-- Concrete consumer of `quadratureMoment_one_gt_half` and `quadratureMass_ge_fifteen_sixteenths`. -/
example : (15 / 16 : ℝ) ≤ quadratureMass concreteWeights ∧
    (1 / 2 : ℝ) < quadratureMoment concreteWeights concreteNodes 1 :=
  ⟨quadratureMass_ge_fifteen_sixteenths concreteTransferContract,
   quadratureMoment_one_gt_half concreteTransferContract⟩

end Qatlib.Tests.LCHSGlobalCertificateBarrier

module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerReadout
public import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Tactic.Linarith

/-! # Physical conditional-state lower bound for adaptive G14 preparations -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol

/-- G14's target density is the actual normalized output of the filter applied to the
designated column of the complete preparation unitary. -/
noncomputable def g14TargetDensity {n : ℕ} (K U : Operator n) (source : Fin n) : Operator n :=
  staticLchsOutputDensity (ApplyGate K (ApplyGate U (Ket source)))

/-- Scaling a normalized ray by a positive real changes its filtered mass but not its
normalized output density. -/
theorem g14TargetDensity_ray {n : ℕ} (K U : Operator n) (source : Fin n)
    (ray : QState (Fin n)) (hray : Normalized ray) {r : ℝ} (hr : 0 < r)
    (he : ApplyGate K (ApplyGate U (Ket source)) = (r : ℂ) • ray) :
    g14TargetDensity K U source = outerProduct ray := by
  have hsmul : toEuclidean_fromVec ((r : ℂ) • ray) = (r : ℂ) • toEuclidean_fromVec ray := by
    ext i
    simp [toEuclidean_fromVec_apply]
  have hn := (normalized_iff_norm_toEuclidean_fromVec ray).mp hray
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [g14TargetDensity, staticLchsOutputDensity, he, hsmul, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hr.le, hn, mul_one, Complex.ofReal_inv,
    smul_smul, inv_mul_cancel₀ hr', one_smul]

/-- The reported success mass and its normalized trace error refer to the same retained
output subdensity. -/
def G14AcceptedCorrect {n : ℕ} (A ideal : Operator n) (p0 ε : ℝ) : Prop :=
  let p := (Matrix.trace A).re
  p0 ≤ p ∧ Matrix.traceNorm (((p : ℂ)⁻¹) • A - ideal) ≤ ε

/-- The norm-one signed measurement estimates the target's statistic with the same
trace-norm error as the normalized output. -/
private theorem g14AcceptedContrast {n : ℕ} (Z A ideal : Operator n) {p0 ε : ℝ}
    (hZ : ‖Z‖ ≤ 1) (hp0 : 0 < p0) (hc : G14AcceptedCorrect A ideal p0 ε) :
    let p := (Matrix.trace A).re
    |(Matrix.trace (Z * A)).re - p * (Matrix.trace (Z * ideal)).re| ≤ p * ε := by
  let p := (Matrix.trace A).re
  let D := ((p : ℂ)⁻¹) • A
  have hp : 0 < p := hp0.trans_le hc.1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hnorm : |(Matrix.trace (Z * D)).re - (Matrix.trace (Z * ideal)).re| ≤ ε := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← mul_sub]
    exact (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
      ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
        ((mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) hZ).trans hc.2)))
  have hA : (p : ℂ) • D = A := by
    change (p : ℂ) • ((p : ℂ)⁻¹ • A) = A
    rw [smul_smul, mul_inv_cancel₀ hp', one_smul]
  have hpair : p * (Matrix.trace (Z * D)).re = (Matrix.trace (Z * A)).re := by
    calc
      _ = (Matrix.trace (Z * ((p : ℂ) • D))).re := by
        have ht : Matrix.trace (Z * ((p : ℂ) • D)) = (p : ℂ) * Matrix.trace (Z * D) := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        rw [ht, Complex.mul_re (p : ℂ) (Matrix.trace (Z * D)),
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := by rw [hA]
  change |(Matrix.trace (Z * A)).re - p * (Matrix.trace (Z * ideal)).re| ≤ p * ε
  rw [← hpair, ← mul_sub, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left hnorm hp.le

/-- The spectral contrast is separated on the two actual accepted data densities. -/
theorem g14AcceptedContrast_gap {n : ℕ} (A B : Operator n)
    (u v : QState (Fin n)) (hu : Normalized u) (hv : Normalized v) (hor : Inner u v = 0)
    {p0 ε : ℝ} (hp0 : 0 < p0) (hε : ε < 1)
    (hA : G14AcceptedCorrect A (outerProduct u) p0 ε)
    (hB : G14AcceptedCorrect B (outerProduct v) p0 ε) :
    let Z := outerProduct u - outerProduct v
    2 * (p0 * (1 - ε)) ≤ (Matrix.trace (Z * A)).re - (Matrix.trace (Z * B)).re := by
  let M := outerProduct u
  let N := outerProduct v
  have hM : IsOrthogonalProjector M := isOrthogonalProjector_outerProduct hu
  have hN : IsOrthogonalProjector N := isOrthogonalProjector_outerProduct hv
  have hMN : M * N = 0 := g14OrthogonalEffects_mul u v hor
  have hNM : N * M = 0 := g14OrthogonalEffects_mul_rev M N hM hN hMN
  have hZ := g14OrthogonalEffects_norm M N hM hN hMN
  have h₁ : (Matrix.trace ((M-N)*M)).re = 1 := by
    rw [sub_mul, hM.1, hNM, sub_zero, (outerProduct_density hu).2, Complex.one_re]
  have h₂ : (Matrix.trace ((M-N)*N)).re = -1 := by
    rw [sub_mul, hMN, hN.1, zero_sub, Matrix.trace_neg, (outerProduct_density hv).2,
      Complex.neg_re, Complex.one_re]
  have ha := g14AcceptedContrast (M-N) A M hZ hp0 hA
  have hb := g14AcceptedContrast (M-N) B N hZ hp0 hB
  dsimp only at ha hb
  rw [h₁, mul_one] at ha
  rw [h₂, mul_neg_one] at hb
  have ha' := (abs_le.mp ha).1
  have hb' := (abs_le.mp hb).2
  have ha0 := mul_le_mul_of_nonneg_right hA.1 (sub_pos.mpr hε).le
  have hb0 := mul_le_mul_of_nonneg_right hB.1 (sub_pos.mpr hε).le
  dsimp only at ha0 hb0 ⊢
  linarith

/-- Every successful adaptive implementation of the physical invertible filter must make
condition-number many queries in worst-case expectation over complete preparation unitaries.
Its only application-specific premises are the actual success, conditional trace accuracy,
and expected query budget on each legal completion. -/
theorem g14PhysicalExpectedLower {n a d R : ℕ} [Nontrivial (Fin n)]
    (K : Operator n) (hK : IsUnit K) (source : Fin n)
    (layout : Fin n × Fin a ≃ Fin d) (S : ℝ → Fin R) (P : Program d R)
    (ρ : Operator d) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (accepted : Path P → Bool) {p0 ε Q : ℝ} (hp0 : 0 < p0) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14AcceptedData layout (prepQueryChannel (g14WorkspaceLift layout U)
          (g14WorkspaceLift_unitary layout U hU)) S P ρ accepted)
        (g14TargetDensity K U source) p0 ε)
    (hbudget : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      prepProtocolQueries (prepQueryChannel (g14WorkspaceLift layout U)
        (g14WorkspaceLift_unitary layout U hU)) S P ρ ≤ Q) :
    (p0 * (1-ε)) ^ 2 * g14Condition K / 8 ≤ Q := by
  obtain ⟨U, ray, r, hχ, hr, hU, hray, hor, he, hd⟩ := g14PhysicalHardPair K hK source
  let M := outerProduct (ray true)
  let N := outerProduct (ray false)
  let ML := g14WorkspaceLift layout M
  let NL := g14WorkspaceLift layout N
  have hM : IsOrthogonalProjector ML :=
    g14WorkspaceLift_projector layout M (isOrthogonalProjector_outerProduct (hray true))
  have hN : IsOrthogonalProjector NL :=
    g14WorkspaceLift_projector layout N (isOrthogonalProjector_outerProduct (hray false))
  have hMN : ML * NL = 0 := by
    change g14WorkspaceLift layout M * g14WorkspaceLift layout N = 0
    rw [← g14WorkspaceLift_mul, g14OrthogonalEffects_mul _ _ hor, g14WorkspaceLift_zero]
  let T := g14AppendReadout P ML NL hM hN hMN
  let f := g14AppendReadoutScore P accepted ML NL hM hN hMN
  let O (b : Bool) := prepQueryChannel (g14WorkspaceLift layout (U b))
    (g14WorkspaceLift_unitary layout (U b) (hU b))
  let A (b : Bool) := g14AcceptedData layout (O b) S P ρ accepted
  have hc (b : Bool) : G14AcceptedCorrect (A b) (outerProduct (ray b)) p0 ε := by
    rw [← g14TargetDensity_ray K (U b) source (ray b) (hray b) hr (he b)]
    exact hcorrect (U b) (hU b)
  have hcon := g14AcceptedContrast_gap (A true) (A false) (ray true) (ray false)
    (hray true) (hray false) hor hp0 hε (hc true) (hc false)
  have hread (b : Bool) : prepProtocolScore (O b) S T ρ f =
      (1 + (Matrix.trace ((M-N) * A b)).re) / 2 := by
    unfold T f
    rw [g14AppendReadout_expectation, htrace]
    dsimp only [ML, NL, A, g14AcceptedData]
    simp only [sub_mul, Matrix.trace_sub, g14WorkspaceLift_trace]
  have hgood : p0 * (1-ε) ≤ prepProtocolScore (O true) S T ρ f -
      prepProtocolScore (O false) S T ρ f := by
    rw [hread true, hread false]
    change 2 * (p0 * (1-ε)) ≤ (Matrix.trace ((M-N)*(A true))).re -
      (Matrix.trace ((M-N)*(A false))).re at hcon
    linarith
  have hQ (b : Bool) : prepProtocolQueries (O b) S T ρ ≤ Q := by
    dsimp only [T]
    rw [g14AppendReadout_queries]
    exact hbudget (U b) (hU b)
  have hdist := (g14WorkspaceLift_distance layout (U true) (U false)).trans hd
  exact prepProtocolExpectedLowerOneTail _ _ _ _ (zero_lt_one.trans_le hχ)
    (mul_pos hp0 (sub_pos.mpr hε)) hdist S T ρ hρ htrace f
    (g14AppendReadoutScore_bounds P accepted ML NL hM hN hMN) hgood (hQ true)

/-- The exact physical propagator for the convention `e^{t(iH-L)}`. -/
noncomputable def g14ExactPropagator {n : ℕ} (H L : Operator n) (t : ℝ) : Operator n :=
  NormedSpace.exp ((t : ℂ) • (Complex.I • H - L))

/-- Every exponential G14 propagator is invertible, including critical and coherent
multi-block instances. -/
theorem g14ExactPropagator_isUnit {n : ℕ} (H L : Operator n) (t : ℝ) :
    IsUnit (g14ExactPropagator H L t) := by
  let : NormedAlgebra ℚ (Operator n) := NormedAlgebra.restrictScalars ℚ ℂ (Operator n)
  exact NormedSpace.isUnit_exp _

/-- Literal matrix-exponential specialization with the original tolerances
`Pr[accept] ≥ 1 - ζ` and conditional trace norm at most `ε`. -/
theorem g14PropagatorExpectedLower {n a d R : ℕ} [Nontrivial (Fin n)]
    (H L : Operator n) (t : ℝ) (source : Fin n)
    (layout : Fin n × Fin a ≃ Fin d) (S : ℝ → Fin R) (P : Program d R)
    (ρ : Operator d) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (accepted : Path P → Bool) {ζ ε Q : ℝ} (hζ : ζ < 1) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14AcceptedData layout (prepQueryChannel (g14WorkspaceLift layout U)
          (g14WorkspaceLift_unitary layout U hU)) S P ρ accepted)
        (g14TargetDensity (g14ExactPropagator H L t) U source) (1-ζ) ε)
    (hbudget : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      prepProtocolQueries (prepQueryChannel (g14WorkspaceLift layout U)
        (g14WorkspaceLift_unitary layout U hU)) S P ρ ≤ Q) :
    ((1-ζ) * (1-ε)) ^ 2 * g14Condition (g14ExactPropagator H L t) / 8 ≤ Q :=
  g14PhysicalExpectedLower _ (g14ExactPropagator_isUnit H L t) source layout S P
    ρ hρ htrace accepted (sub_pos.mpr hζ) hε hcorrect hbudget

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

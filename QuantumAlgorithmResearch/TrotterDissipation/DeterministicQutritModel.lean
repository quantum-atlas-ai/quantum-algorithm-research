module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelityDefs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# A fixed qutrit target and its algebraic deterministic approximation

The input is one unknown normalized complex vector. The target is the actual
normalized image under diag(1,sqrt 2,sqrt 2), and the error is the actual half
Matrix.traceNorm. Competing channels can have mixed outputs. The algebraic
parameter is constructed internally by IVT; no root, spectral, error or Choi
certificate is supplied by the caller. The three Kraus operators retain all
outputs through Instrument.ofKraus/forget.

The finite-input dual and exact rational certificate are documented in the
qutrit-deterministic research route. These definitions do not assume either
optimal-error endpoint. No general dimension, copy count or circuit cost is
claimed here.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
open Matrix

def rootPolynomial (v : ℝ) : ℝ :=
  729*v^15-2835*v^14+162*v^13+7866*v^12+7128*v^11-33032*v^10-
  7440*v^9+54192*v^8+24528*v^7-86256*v^6-15712*v^5+84512*v^4-
  16640*v^3-27392*v^2+8704*v+1536

def rootLowerBound : ℝ := 13142798879564 / 10^13
def rootUpperBound : ℝ := 13142798879566 / 10^13

theorem algebraic_parameter_exists : ∃ v : ℝ,
    v ∈ Set.Icc rootLowerBound rootUpperBound ∧ rootPolynomial v = 0 := by
  have hc : ContinuousOn rootPolynomial (Set.Icc rootLowerBound rootUpperBound) := by
    unfold rootPolynomial
    fun_prop
  have hs : (0 : ℝ) ∈ Set.Icc (rootPolynomial rootLowerBound)
      (rootPolynomial rootUpperBound) := by
    constructor <;> norm_num [rootPolynomial, rootLowerBound, rootUpperBound]
  exact intermediate_value_Icc (by norm_num [rootLowerBound, rootUpperBound]) hc hs

def algebraicParameter : ℝ := Classical.choose algebraic_parameter_exists

theorem algebraicParameter_mem :
    algebraicParameter ∈ Set.Icc rootLowerBound rootUpperBound :=
  (Classical.choose_spec algebraic_parameter_exists).1

theorem algebraicParameter_zero : rootPolynomial algebraicParameter = 0 :=
  (Classical.choose_spec algebraic_parameter_exists).2

def keepAmplitude : ℝ := algebraicParameter / Real.sqrt 2

theorem keepAmplitude_sq : keepAmplitude^2 = algebraicParameter^2/2 := by
  rw [keepAmplitude, div_pow, Real.sq_sqrt (by norm_num)]

theorem sqrt_two_mul_keepAmplitude : Real.sqrt 2*keepAmplitude = algebraicParameter := by
  unfold keepAmplitude
  exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

theorem keepAmplitude_bounds : 0 ≤ keepAmplitude ∧ keepAmplitude ≤ 1 := by
  have hv0 : 0 < algebraicParameter :=
    lt_of_lt_of_le (by norm_num [rootLowerBound]) algebraicParameter_mem.1
  have hv1 : algebraicParameter < Real.sqrt 2 := by
    have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hb : algebraicParameter ≤ (13142798879566 : ℝ) / 10^13 :=
      algebraicParameter_mem.2
    nlinarith
  exact ⟨div_nonneg hv0.le (Real.sqrt_nonneg _),
    (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr hv1.le⟩

def jumpProbability : ℝ := 1 - keepAmplitude^2

theorem jumpProbability_nonneg : 0 ≤ jumpProbability := by
  unfold jumpProbability
  have hb := keepAmplitude_bounds
  nlinarith

def sourceNumerator (v : ℝ) : ℝ :=
  -2*(27*v^6-129*v^5+254*v^4-206*v^3-56*v^2+184*v-64)

def sourceDenominator (v : ℝ) : ℝ :=
  27*v^7-18*v^6-72*v^5-126*v^4+388*v^3-28*v^2-320*v+144

def sourceMass : ℝ := sourceNumerator algebraicParameter / sourceDenominator algebraicParameter

def sharpError : ℝ :=
  (sourceMass^2*algebraicParameter^3-sourceMass^2*algebraicParameter-
    2*sourceMass*algebraicParameter^3+7*sourceMass*algebraicParameter-
    4*sourceMass-4*algebraicParameter+4)/(algebraicParameter*(sourceMass-2))

def witnessDiagonal : ℝ := (algebraicParameter^2/2)*sourceMass-sourceMass/(2-sourceMass)

def testRatioSquared : ℝ :=
  (sharpError-witnessDiagonal-(1-algebraicParameter^2/2)*sourceMass/2)/
    (sharpError+witnessDiagonal)

def testRatio : ℝ := Real.sqrt testRatioSquared

def targetMatrix : Operator 3 :=
  Matrix.diagonal ![1, (Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ)]

def kraus : Fin 3 → Operator 3 :=
  ![Matrix.diagonal ![(keepAmplitude : ℂ), 1, 1],
    Matrix.single 1 0 (Real.sqrt (jumpProbability/2) : ℂ),
    Matrix.single 2 0 (Real.sqrt (jumpProbability/2) : ℂ)]

theorem kraus_complete : ∑ j : Fin 3, (kraus j)ᴴ * kraus j = 1 := by
  have hs : keepAmplitude^2 + 2*(Real.sqrt (jumpProbability/2))^2 = 1 := by
    rw [Real.sq_sqrt (div_nonneg jumpProbability_nonneg (by norm_num))]
    unfold jumpProbability
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kraus, Fin.sum_univ_succ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.single]
  have hs' : keepAmplitude*keepAmplitude+
      Real.sqrt (jumpProbability/2)*Real.sqrt (jumpProbability/2)+
      Real.sqrt (jumpProbability/2)*Real.sqrt (jumpProbability/2) = 1 := by
    nlinarith
  simp only [Real.sqrt_div jumpProbability_nonneg, add_assoc] at hs'
  exact_mod_cast hs'

def channel : QuantumChannel 3 3 := (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus kraus kraus_complete).forget

def targetMass (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : ℝ := ∑ i : Fin 3, ‖(targetMatrix *ᵥ ψ) i‖^2

def targetDensity (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : Operator 3 :=
  ((targetMass ψ)⁻¹ : ℂ) • outerProduct (targetMatrix *ᵥ ψ)

def approximationError (Φ : QuantumChannel 3 3) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) : ℝ :=
  (1/2 : ℝ)*Matrix.traceNorm (Φ.map (outerProduct ψ)-targetDensity ψ)

def worstInput : Qatlib.Foundations.PureStateMath.QState (Fin 3) :=
  ![(Real.sqrt sourceMass : ℂ), (Real.sqrt (1-sourceMass) : ℂ), 0]

def ExplicitOptimalSpecification : Prop :=
  (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError channel ψ ≤ sharpError) ∧
  Qatlib.Foundations.PureStateMath.Normalized worstInput ∧ approximationError channel worstInput = sharpError ∧
  (1397/10000 : ℝ) < sharpError ∧ sharpError < (699/5000 : ℝ)

def LowerBoundSpecification : Prop :=
  ∀ (Φ : QuantumChannel 3 3) (δ : ℝ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError Φ ψ ≤ δ) → sharpError ≤ δ

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit

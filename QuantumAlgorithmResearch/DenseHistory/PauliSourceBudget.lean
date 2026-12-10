import QuantumAlgorithmResearch.DenseHistory.PauliDyadicWeights
import QuantumAlgorithmResearch.DenseHistory.PauliChainNormalizationComparison
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite input/source precision allocation at a supplied positive rational
kappa. Actual coefficient rounding uses kappa/2. The actual packet scale
then determines PREPARE precision with 2*a*2^(-kH) <= kappa/4, leaving a
further kappa/4 for later fixed-alphabet compilation.

The conditional bias-composition theorems below are norm-budget algebra.
They do not construct signed-Pauli SELECT, prove a source implementation bias,
or claim a compiled source exists. No previous full-budget inputPrecision or
rounded_clock_budget theorem is used for the newly selected coefficient bits.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliSourceBudget

open Matrix
open FilteredEvolution FilteredEvolution.PauliChain
open scoped Classical Matrix.Norms.L2Operator

def coefficientBits (R : ℕ) (κ : ℚ) : ℕ :=
  Clock.coefficientBits (R+(R-1)) (κ/2)

/-- Actual cached finite coefficients at the newly allocated input precision. -/
def packet (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) : PauliDyadicWeights.Packet n :=
  PauliDyadicWeights.produce n R hRn (coefficientBits R κ) h J

def sourceScale (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) : ℚ :=
  PauliDyadicWeights.scale (packet n R hRn κ h J)

/-- A finite precision selector; no norm or real-normalization reader. -/
def prepareBits (a κ : ℚ) : ℕ := Clock.dyadicBits (8*a/κ)

def preparePrecision (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) : ℕ :=
  prepareBits (sourceScale n R hRn κ h J) κ

/-- The producer captures the actual packet once before deriving its precision. -/
def prepareInstructions (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :=
  let p := packet n R hRn κ h J
  let k := prepareBits (PauliDyadicWeights.scale p) κ
  TaylorPreparationError.automaticInstructions (PauliDyadicWeights.weights p) k

noncomputable def originalCut (n R : ℕ) (h J : ℕ → ℚ) : Spin n :=
  cut n R (fun j => (h j:ℝ)) (fun j => (J j:ℝ))

noncomputable def roundedCut (n R : ℕ) (κ : ℚ) (h J : ℕ → ℚ) : Spin n :=
  cut n R (fun j => (roundedCoefficient (coefficientBits R κ) h j:ℝ))
    (fun j => (roundedCoefficient (coefficientBits R κ) J j:ℝ))

theorem sourceScale_nonneg (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    0 ≤ sourceScale n R hRn κ h J := by
  unfold sourceScale PauliDyadicWeights.scale
  positivity

theorem sourceScale_eq_existing (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    sourceScale n R hRn κ h J=roundedNormalization R (coefficientBits R κ) h J :=
  PauliDyadicWeights.scale_eq_roundedNormalization n R hRn (coefficientBits R κ) h J

/-- The new actual coefficient precision spends only half of kappa. -/
theorem rounding_half (n R : ℕ) (κ : ℚ) (h J : ℕ → ℚ) (hκ : 0<κ) :
    ‖originalCut n R h J-roundedCut n R κ h J‖≤(κ:ℝ)/2 := by
  have he := cut_rounding_error n R (coefficientBits R κ) h J
  have hs := Clock.coefficientBits_budget (R+(R-1)) (κ/2) (by positivity)
  have hc := (Rat.cast_le (K := ℝ)).2 hs
  push_cast at hc
  exact he.trans (by simpa only [coefficientBits,Nat.cast_add] using hc)

/-- This is the same actual rounded cut bounded by the actual packet scale. -/
theorem rounded_norm_le_sourceScale (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    ‖roundedCut n R κ h J‖≤(sourceScale n R hRn κ h J:ℝ) :=
  PauliDyadicWeights.rounded_cut_norm_le_scale n R hRn (coefficientBits R κ) h J

private theorem sourceScale_real_eq (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    (sourceScale n R hRn κ h J:ℝ)=normalization R
      (fun j => (roundedCoefficient (coefficientBits R κ) h j:ℝ))
      (fun j => (roundedCoefficient (coefficientBits R κ) J j:ℝ)) := by
  rw [sourceScale_eq_existing]
  simp only [roundedNormalization,rationalNormalization,normalization,
    Rat.cast_add,Rat.cast_sum,Rat.cast_abs]

/-- Compare the actual rounded encoding scale to the original same-cut norm
bound. The additive kappa is required; original and rounded are not identified. -/
theorem sourceScale_le_original (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) (α : ℝ) (hα : ‖originalCut n R h J‖≤α) :
    (sourceScale n R hRn κ h J:ℝ)≤2*α+(κ:ℝ) := by
  have hr := rounding_half n R κ h J hκ
  have hrr : ‖roundedCut n R κ h J-originalCut n R h J‖≤(κ:ℝ)/2 := by
    rw [norm_sub_rev]
    exact hr
  have hL : ‖roundedCut n R κ h J‖≤α+(κ:ℝ)/2 := by
    calc
      _ = ‖(roundedCut n R κ h J-originalCut n R h J)+originalCut n R h J‖ := by
        congr 1
        abel
      _ ≤ ‖roundedCut n R κ h J-originalCut n R h J‖+‖originalCut n R h J‖ := norm_add_le _ _
      _ ≤ (κ:ℝ)/2+α := add_le_add hrr hα
      _ = _ := by ring
  have hm := PauliChainNormalizationComparison.normalization_le_twice_norm n R
    (fun j => (roundedCoefficient (coefficientBits R κ) h j:ℝ))
    (fun j => (roundedCoefficient (coefficientBits R κ) J j:ℝ)) hRn
  rw [← sourceScale_real_eq n R hRn κ h J] at hm
  change (sourceScale n R hRn κ h J:ℝ)≤2*‖roundedCut n R κ h J‖ at hm
  linarith

theorem common_clock_bound (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) (α : ℝ) (hα : ‖originalCut n R h J‖≤α) :
    (sourceScale n R hRn κ h J:ℝ)+(κ:ℝ)≤2*α+2*(κ:ℝ) := by
  have hs := sourceScale_le_original n R hRn κ h J hκ α hα
  linarith

/-- A rational arithmetic consequence of the actual dyadic selector. It also
holds at a=0, where no positive-mass preparation consumer should be called. -/
theorem prepare_budget_rat (a κ : ℚ) (hκ : 0<κ) :
    2*a*(1/(2:ℚ)^(prepareBits a κ))≤κ/4 := by
  have hb := Clock.dyadicBits_bound (8*a/κ)
  have hh : 8*a≤(2:ℚ)^(prepareBits a κ)*κ := by
    exact (div_le_iff₀ hκ).mp hb
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity : (0:ℚ)<(2:ℚ)^(prepareBits a κ))).mpr
  nlinarith

theorem prepare_budget_real (a κ : ℚ) (hκ : 0<κ) :
    2*(a:ℝ)*(1/(2:ℝ)^(prepareBits a κ))≤(κ:ℝ)/4 := by
  have hc := (Rat.cast_le (K := ℝ)).2 (prepare_budget_rat a κ hκ)
  push_cast at hc
  exact hc

/-- The automatically selected precision for the real emitted packet. -/
theorem actual_prepare_budget (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) :
    2*(sourceScale n R hRn κ h J:ℝ)*(1/(2:ℝ)^(preparePrecision n R hRn κ h J))≤(κ:ℝ)/4 :=
  prepare_budget_real (sourceScale n R hRn κ h J) κ hκ

/-- The actual finite PREPARE output is certified at that same selected kH.
This is a state-preparation bound, not a signed-Pauli source bias theorem. -/
theorem actual_prepare_error (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hW : 0 < PauliDyadicWeights.mass (packet n R hRn κ h J)) :
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile ((prepareInstructions n R hRn κ h J).map
        TaylorFiniteInstructions.interpret)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))-
        TaylorPreparationError.targetState (PauliDyadicWeights.weights (packet n R hRn κ h J)))‖≤
      1/(2:ℝ)^(preparePrecision n R hRn κ h J) :=
  PauliDyadicWeights.prepare_consumer n R hRn (coefficientBits R κ)
    (preparePrecision n R hRn κ h J) h J hW

/-- Conditional budget algebra only. A real source theorem must supply this
explicit bias estimate for its actual implementation; it is not derived here. -/
theorem compose_source_bias_budget (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) (A : Spin n)
    (hsource : ‖roundedCut n R κ h J-A‖≤
      2*(sourceScale n R hRn κ h J:ℝ)*(1/(2:ℝ)^(preparePrecision n R hRn κ h J))) :
    ‖originalCut n R h J-A‖≤3*(κ:ℝ)/4 := by
  have hr := rounding_half n R κ h J hκ
  have hp := hsource.trans (actual_prepare_budget n R hRn κ h J hκ)
  calc
    _ = ‖(originalCut n R h J-roundedCut n R κ h J)+(roundedCut n R κ h J-A)‖ := by
      congr 1
      abel
    _ ≤ ‖originalCut n R h J-roundedCut n R κ h J‖+‖roundedCut n R κ h J-A‖ := norm_add_le _ _
    _ ≤ 3*(κ:ℝ)/4 := by linarith

/-- The final quarter is explicitly reserved for a later actual compiler.
Both bias premises are still obligations of their respective physical words. -/
theorem compose_compiled_source_budget (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) (A B : Spin n)
    (hsource : ‖roundedCut n R κ h J-A‖≤
      2*(sourceScale n R hRn κ h J:ℝ)*(1/(2:ℝ)^(preparePrecision n R hRn κ h J)))
    (hcompiler : ‖A-B‖≤(κ:ℝ)/4) : ‖originalCut n R h J-B‖≤(κ:ℝ) := by
  have hs := compose_source_bias_budget n R hRn κ h J hκ A hsource
  calc
    _ = ‖(originalCut n R h J-A)+(A-B)‖ := by congr 1; abel
    _ ≤ ‖originalCut n R h J-A‖+‖A-B‖ := norm_add_le _ _
    _ ≤ (κ:ℝ) := by linarith

end QuantumAlgorithmResearch.DenseHistory.PauliSourceBudget

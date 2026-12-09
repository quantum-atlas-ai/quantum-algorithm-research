import QuantumAlgorithmResearch.DenseHistory.ClockWeightPhysical
import QuantumAlgorithmResearch.DenseHistory.RationalClockParameters
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Paid threshold precision for the three finite clock coefficient corners.
Here q is the raw clock width and b is the independent threshold output width.
The actual arithmetic/comparison/adjoint program is the existing
clockWeightProgram and q1ComputedMeanSteps, with no supplied threshold law.

The norm estimate below combines the actual diagonal coefficient corners
against bounded operator families, with coefficients gT, gS, gS. It stops at
this weighted-corner layer: no evolved-observable signal circuit, purification,
Hadamard test, AE law or native comparison-gate extraction is asserted.
All physical program resources remain those of clock_weight_resources and
q1_computed_mean_physical_paid_resources at the selected b.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- A finite rational choice, distinct from the quadrature clock width q.
It is total even when the weighted duration is zero. -/
def thresholdPrecision (g T S ε : ℚ) : ℕ := dyadicBits (32*g*(T+2*S)/ε)

/-- The same existing finite arithmetic producer, at the selected precision. -/
def thresholdBudgetProgram (q m d : ℕ) (g T S ε : ℚ) (primitive : Bool) :
    BooleanDAGWord q (thresholdPrecision g T S ε) :=
  clockWeightProgram q m d (thresholdPrecision g T S ε) primitive

theorem thresholdPrecision_budget_rat (g T S ε : ℚ) (hε : 0 < ε) :
    g*(T+2*S)*(2/(2:ℚ)^(thresholdPrecision g T S ε)) ≤ ε/16 := by
  have hb := dyadicBits_bound (32*g*(T+2*S)/ε)
  change 32*g*(T+2*S)/ε ≤ (2:ℚ)^(thresholdPrecision g T S ε) at hb
  have hh := (div_le_iff₀ hε).mp hb
  have hp : (0:ℚ) < (2:ℚ)^(thresholdPrecision g T S ε) := by positivity
  calc
    _ = (2*(g*(T+2*S)))/(2:ℚ)^(thresholdPrecision g T S ε) := by ring
    _ ≤ ε/16 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith

theorem thresholdPrecision_budget (g T S ε : ℚ) (hε : 0 < ε) :
    (g:ℝ)*((T:ℝ)+2*(S:ℝ))*(2/(2:ℝ)^(thresholdPrecision g T S ε)) ≤ (ε:ℝ)/16 := by
  have h := (Rat.cast_le (K := ℝ)).mpr (thresholdPrecision_budget_rat g T S ε hε)
  push_cast at h
  exact h

/-- Actual arithmetic output read by the actual comparison mean circuit. -/
noncomputable def thresholdActualWeight (q m d b : ℕ) (primitive : Bool)
    (x : Reg q) : ℝ :=
  q1ComparisonValue b
    (q1ComputedMeanWord (clockWeightProgram q m d b primitive) x)

/-- The complete arithmetic/comparison/adjoint coefficient corner. -/
noncomputable def thresholdActualCorner (q m d b : ℕ) (primitive : Bool) :
    Matrix (Reg q) (Reg q) ℂ :=
  let p := clockWeightProgram q m d b primitive
  (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) *
    q1ComputedMeanFrame p

theorem thresholdActualCorner_diagonal (q m d b : ℕ) (primitive : Bool) :
    thresholdActualCorner q m d b primitive =
      Matrix.diagonal (fun x => (thresholdActualWeight q m d b primitive x : ℂ)) :=
  q1_computed_mean_corner q b (clockWeightProgram q m d b primitive)

/-- This is precisely the existing actual corner error, not a new action premise.
In particular the +1 clipping endpoint remains charged. -/
theorem thresholdActualCorner_error (q m d b : ℕ) (hd : Odd d) (primitive : Bool) :
    ‖Matrix.diagonal (fun x : Reg q => (rationalClockWeight q m d primitive x : ℂ)) -
      thresholdActualCorner q m d b primitive‖ ≤ 2/(2:ℝ)^b :=
  clock_weight_corner_error q m d b hd primitive

/-- Extract the actual scalar coefficient bound from the whole diagonal
operator bound. There is no entrywise-to-operator loss or dimension factor. -/
theorem thresholdActualWeight_error (q m d b : ℕ) (hd : Odd d)
    (primitive : Bool) (x : Reg q) :
    |(rationalClockWeight q m d primitive x : ℝ)-
      thresholdActualWeight q m d b primitive x| ≤ 2/(2:ℝ)^b := by
  have h := thresholdActualCorner_error q m d b hd primitive
  rw [thresholdActualCorner_diagonal, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal] at h
  have hx := (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2/(2:ℝ)^b)).mp h x
  change ‖(rationalClockWeight q m d primitive x : ℂ)-
    (thresholdActualWeight q m d b primitive x : ℂ)‖ ≤ _ at hx
  rw [← Complex.ofReal_ratCast (rationalClockWeight q m d primitive x),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx
  exact hx

section WeightedCorners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual uniform denominators are card(Reg q) and card(Reg q × Reg q).
The second primitive clock index is a spectator for coefficient arithmetic. -/
noncomputable def thresholdCombination (q : ℕ) (g T S : ℝ)
    (wD wP : Reg q → ℝ) (FD : Reg q → E) (FP FQ : Reg q × Reg q → E) : E :=
  g • (T • signal wD FD +
    S • (signal (fun j : Reg q × Reg q => wP j.1) FQ -
      signal (fun j : Reg q × Reg q => wP j.1) FP))

noncomputable def thresholdIdealCombination (q m d : ℕ) (g T S : ℝ)
    (FD : Reg q → E) (FP FQ : Reg q × Reg q → E) : E :=
  thresholdCombination q g T S
    (fun x => (rationalClockWeight q m d false x : ℝ))
    (fun x => (rationalClockWeight q m d true x : ℝ)) FD FP FQ

noncomputable def thresholdActualCombination (q m d b : ℕ) (g T S : ℝ)
    (FD : Reg q → E) (FP FQ : Reg q × Reg q → E) : E :=
  thresholdCombination q g T S
    (thresholdActualWeight q m d b false)
    (thresholdActualWeight q m d b true) FD FP FQ

private theorem threshold_signal_weight_error {C : Type*} [Fintype C] [Nonempty C]
    (w w' : C → ℝ) (F : C → E) (δ R : ℝ) (hδ : 0 ≤ δ)
    (hw : ∀ j, |w j-w' j| ≤ δ) (hF : ∀ j, ‖F j‖ ≤ R) :
    ‖signal w F-signal w' F‖ ≤ δ*R := by
  apply uniformMean_error
  intro j
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hw j) (hF j) (norm_nonneg _) hδ

/-- The same actual threshold corner error is paid once at each of gT,gS,gS.
Only bounded operator families are compared; no physical signal success law
or reset property is introduced as a premise. -/
theorem thresholdCombination_error (q m d b : ℕ) (hd : Odd d)
    (g T S R : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (FD : Reg q → E) (FP FQ : Reg q × Reg q → E)
    (hD : ∀ j, ‖FD j‖ ≤ R) (hP : ∀ j, ‖FP j‖ ≤ R) (hQ : ∀ j, ‖FQ j‖ ≤ R) :
    ‖thresholdIdealCombination q m d g T S FD FP FQ -
      thresholdActualCombination q m d b g T S FD FP FQ‖ ≤
        g*(T+2*S)*(2/(2:ℝ)^b)*R := by
  let δ : ℝ := 2/(2:ℝ)^b
  let D := signal (fun x => (rationalClockWeight q m d false x : ℝ)) FD -
    signal (thresholdActualWeight q m d b false) FD
  let P := signal (fun j : Reg q × Reg q => (rationalClockWeight q m d true j.1 : ℝ)) FP -
    signal (fun j : Reg q × Reg q => thresholdActualWeight q m d b true j.1) FP
  let Q := signal (fun j : Reg q × Reg q => (rationalClockWeight q m d true j.1 : ℝ)) FQ -
    signal (fun j : Reg q × Reg q => thresholdActualWeight q m d b true j.1) FQ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hdD : ‖D‖ ≤ δ*R := threshold_signal_weight_error _ _ _ δ R hδ
    (thresholdActualWeight_error q m d b hd false) hD
  have hdP : ‖P‖ ≤ δ*R := threshold_signal_weight_error _ _ _ δ R hδ
    (fun j => thresholdActualWeight_error q m d b hd true j.1) hP
  have hdQ : ‖Q‖ ≤ δ*R := threshold_signal_weight_error _ _ _ δ R hδ
    (fun j => thresholdActualWeight_error q m d b hd true j.1) hQ
  have he : thresholdIdealCombination q m d g T S FD FP FQ -
      thresholdActualCombination q m d b g T S FD FP FQ =
      g • (T • D+S • (Q-P)) := by
    dsimp [thresholdIdealCombination, thresholdActualCombination, thresholdCombination, D, P, Q]
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
  calc
    _ ≤ g*(T*‖D‖+S*(‖Q‖+‖P‖)) := by
      apply mul_le_mul_of_nonneg_left _ hg
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hT, abs_of_nonneg hS]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hS)
    _ ≤ g*(T*(δ*R)+S*(δ*R+δ*R)) := by gcongr
    _ = _ := by dsimp [δ]; ring

/-- Finite rational parameters spend at most epsilon/16 on threshold clipping
for contracting operator families. q is unchanged by this precision choice. -/
theorem thresholdCombination_selected_budget (q m d : ℕ) (hd : Odd d)
    (g T S ε : ℚ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hε : 0 < ε)
    (FD : Reg q → E) (FP FQ : Reg q × Reg q → E)
    (hD : ∀ j, ‖FD j‖ ≤ 1) (hP : ∀ j, ‖FP j‖ ≤ 1) (hQ : ∀ j, ‖FQ j‖ ≤ 1) :
    ‖thresholdIdealCombination q m d g T S FD FP FQ -
      thresholdActualCombination q m d (thresholdPrecision g T S ε) g T S FD FP FQ‖ ≤
        (ε:ℝ)/16 := by
  have h := thresholdCombination_error q m d (thresholdPrecision g T S ε) hd
    g T S 1 (by exact_mod_cast hg) (by exact_mod_cast hT) (by exact_mod_cast hS)
    FD FP FQ hD hP hQ
  calc
    _ ≤ (g:ℝ)*((T:ℝ)+2*(S:ℝ))*(2/(2:ℝ)^(thresholdPrecision g T S ε)) := by
      simpa only [mul_one] using h
    _ ≤ _ := thresholdPrecision_budget g T S ε hε

end WeightedCorners

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

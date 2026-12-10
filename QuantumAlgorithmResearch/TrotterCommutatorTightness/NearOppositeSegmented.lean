import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeTransport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! Same-word, signed-parameter, all-step error bounds at every even order. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem stepScale_nonneg (k : ℕ) (t : ℝ) (r : ℕ) : 0 ≤ stepScale k t r := by
  unfold stepScale
  positivity

theorem stepScale_identity (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    (r : ℝ)*|t/(r : ℝ)|^(2*k+3)=stepScale k t r := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r),div_pow,stepScale]
  have hp : (r : ℝ)^(2*k+3)=(r : ℝ)^(2*k+2)*(r : ℝ) := by
    rw [show 2*k+3=(2*k+2)+1 by omega,pow_succ]
  rw [hp]
  field_simp

theorem stepScale_remainder_identity (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    (r : ℝ)^2*|t/(r : ℝ)|^(2*k+4)=|t| *stepScale k t r := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have ht : (r : ℝ)*|t/(r : ℝ)| =|t| := by
    rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r),mul_div_cancel₀ _ hr0]
  rw [show 2*k+4=(2*k+3)+1 by omega,pow_succ (|t/(r : ℝ)|) (2*k+3)]
  calc
    _ = ((r : ℝ)*|t/(r : ℝ)|)*((r : ℝ)*|t/(r : ℝ)|^(2*k+3)) := by ring
    _ = _ := by rw [ht,stepScale_identity k r t hr]

theorem stepScale_le_abs (k r : ℕ) (t : ℝ) (hr : 0 < r) (ht : |t| ≤ 1) :
    stepScale k t r ≤ |t| := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hp : 1 ≤ (r : ℝ)^(2*k+2) := one_le_pow₀ hr1
  calc
    _ ≤ |t|^(2*k+3) := div_le_self (by positivity) hp
    _ ≤ |t| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg t) ht (show 1 ≤ 2*k+3 by omega)

/-- Centered transport about the same actual normalized coefficient, not just
an accumulated scalar local-error estimate. Both signs of epsilon and time remain. -/
theorem original_near_centered_transport (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ 1) (ht : |t| ≤ 1/coefficientMassBound k) :
    ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
        NormedSpace.exp (t • (nearA ε+nearB ε)) -
          ((r : ℝ)*(t/(r : ℝ))^(2*k+3)) • normalizedDefect k ε‖ ≤
      |ε| *transportMassBound k*|t| *stepScale k t r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hs : |t/(r : ℝ)| ≤ 1/coefficientMassBound k := by
    rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r)]
    exact (div_le_self (abs_nonneg t) hr1).trans ht
  have he := near_centered_power k r ε (t/(r : ℝ)) hr hε hs
  rw [pf_segment_ideal_pow (ε • axisY) t r hr] at he
  have hm : |ε| *transportMassBound k*(r : ℝ)^2*|t/(r : ℝ)|^(2*k+4)=
      |ε| *transportMassBound k*|t| *stepScale k t r := by
    calc
      _ = (|ε| *transportMassBound k)*((r : ℝ)^2*|t/(r : ℝ)|^(2*k+4)) := by ring
      _ = _ := by rw [stepScale_remainder_identity k r t hr]; ring
  rw [hm] at he
  simpa only [recursiveSuzukiWord,pf_segment_word_prod,near_sum] using he

theorem original_near_leading_norm (k r : ℕ) (ε t : ℝ) (hr : 0 < r) :
    ‖((r : ℝ)*(t/(r : ℝ))^(2*k+3)) • normalizedDefect k ε‖ =
      stepScale k t r*‖normalizedDefect k ε‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r),abs_pow]
  rw [stepScale_identity k r t hr]

/-- Original P9: explicit windows depend only on order, never on the number of
segments or the perturbation. No monotonicity of the actual error is assumed. -/
theorem original_near_segmented_two_sided (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    |ε| *leadingConstant k/4*stepScale k t r ≤
        ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
          NormedSpace.exp (t • (nearA ε+nearB ε))‖ ∧
      ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
          NormedSpace.exp (t • (nearA ε+nearB ε))‖ ≤
        |ε| *simulationMassBound k*stepScale k t r := by
  have he1 := hε.trans (perturbationWindow_le_one k)
  have ht1 : |t| ≤ 1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htM : |t| ≤ 1/coefficientMassBound k :=
    ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htT : |t| ≤ leadingConstant k/(4*transportMassBound k) :=
    ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT := transportMassBound_pos k
  have hcoef : transportMassBound k*|t| ≤ leadingConstant k/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*transportMassBound k)).mp htT
    nlinarith only [h]
  have hs := stepScale_nonneg k t r
  have hc := original_near_centered_transport k r ε t hr he1 htM
  have hn := original_near_leading_norm k r ε t hr
  obtain ⟨hlo,hhi⟩ := normalizedDefect_two_sided k ε hε
  let E := (recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
    NormedSpace.exp (t • (nearA ε+nearB ε))
  let D := ((r : ℝ)*(t/(r : ℝ))^(2*k+3)) • normalizedDefect k ε
  have hl : ‖D‖-‖E‖ ≤ ‖E-D‖ := by simpa only [norm_sub_rev] using norm_sub_norm_le D E
  have hu : ‖E‖ ≤ ‖E-D‖+‖D‖ := by
    calc
      _ = ‖(E-D)+D‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  change ‖E-D‖ ≤ _ at hc
  change ‖D‖ = _ at hn
  rw [hn] at hl hu
  have hremLow : |ε| *transportMassBound k*|t| *stepScale k t r ≤
      |ε| *leadingConstant k/4*stepScale k t r := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (abs_nonneg ε)) hs
    nlinarith only [h]
  have hremUp : |ε| *transportMassBound k*|t| *stepScale k t r ≤
      |ε| *transportMassBound k*stepScale k t r := by
    calc
      _ ≤ |ε| *transportMassBound k*1*stepScale k t r := by gcongr
      _ = _ := by ring
  have hdl := mul_le_mul_of_nonneg_left hlo hs
  have hdu := mul_le_mul_of_nonneg_left hhi hs
  constructor
  · change _ ≤ ‖E‖
    nlinarith only [hl,hc,hremLow,hdl]
  · change ‖E‖ ≤ _
    unfold simulationMassBound
    nlinarith only [hu,hc,hremUp,hdu]

theorem original_near_segmented_small (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
      NormedSpace.exp (t • (nearA ε+nearB ε))‖ ≤ 1/8 := by
  have he1 := hε.trans (perturbationWindow_le_one k)
  have ht1 : |t| ≤ 1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htV : |t| ≤ 1/(8*simulationMassBound k) :=
    ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV := simulationMassBound_pos k
  have hscale := stepScale_le_abs k r t hr ht1
  have hs0 := stepScale_nonneg k t r
  have hb : simulationMassBound k*|t| ≤ 1/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*simulationMassBound k)).mp htV
    nlinarith only [h]
  exact (original_near_segmented_two_sided k r ε t hr hε ht).2.trans (by
    calc
      _ ≤ 1*simulationMassBound k*|t| := by gcongr
      _ ≤ _ := by simpa using hb)

/-- On the punctured explicit windows no positive number of repetitions can
accidentally cancel the entire actual error. -/
theorem original_near_segmented_ne (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (he0 : ε ≠ 0) (ht0 : t ≠ 0) (hε : |ε| ≤ perturbationWindow k)
    (ht : |t| ≤ totalTimeWindow k) :
    (recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod ≠
      NormedSpace.exp (t • (nearA ε+nearB ε)) := by
  apply sub_ne_zero.mp
  apply norm_ne_zero_iff.mp
  apply ne_of_gt
  have hscale : 0 < stepScale k t r := by
    unfold stepScale
    have he : 0 < |t| := abs_pos.mpr ht0
    have hrr : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  have he : 0 < |ε| := abs_pos.mpr he0
  have hc := leadingConstant_pos k
  exact (show 0 < |ε| *leadingConstant k/4*stepScale k t r by positivity).trans_le
    (original_near_segmented_two_sided k r ε t hr hε ht).1

#print axioms stepScale_identity
#print axioms stepScale_remainder_identity
#print axioms stepScale_le_abs
#print axioms original_near_centered_transport
#print axioms original_near_leading_norm
#print axioms original_near_segmented_two_sided
#print axioms original_near_segmented_small
#print axioms original_near_segmented_ne
end TrotterNearOppositeResearch

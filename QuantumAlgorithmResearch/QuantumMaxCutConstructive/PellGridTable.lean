import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRationalSelection
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalPiApproximation
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Mathlib.Data.Nat.Log
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Certified rational coordinates of the actual Pell ZYZ grid

Machin's rational pi and the pinned finite Cayley squaring backend generate
the coordinates. No trigonometric values or grid-error certificates are inputs.
Arithmetic operation counts are not TM0 bit-complexity claims.
-/

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridTable
open FixedGateExecution LocalMacroCompiler PellGateParameters PellAxisApproximation PellRationalSelection

def smallAngle (q : ℕ) (j : ℤ) (d : ℕ) : ℚ := -piRatApprox d * j / (8 * q)
def phaseData (q : ℕ) (j : ℤ) (d : ℕ) : GaussianRat :=
  (squareLoop (countedCayleyPhase (smallAngle q j d) d).1 3).1
def scalePair (a : ℚ) (z : GaussianRat) : GaussianRat := (a * z.1, a * z.2)
def conjPair (z : GaussianRat) : GaussianRat := (z.1, -z.2)

def table (k d : ℕ) (i : Triple k) : RationalQubit :=
  let z := phaseData (denominator k) (i.2.1 : ℤ) d
  let a := scalePair z.1 (phaseData (denominator k) ((i.1 : ℤ) + i.2.2) d)
  let b := scalePair z.2 (phaseData (denominator k) ((i.1 : ℤ) - i.2.2) d)
  fun u v => if u = 0 then (if v = 0 then a else b)
    else if v = 0 then -conjPair b else conjPair a

def tablePrecision (k : ℕ) : ℕ := Nat.clog 2 (18000 * denominator k ^ 2)
def certifiedTable (k : ℕ) : Triple k → RationalQubit := table k (tablePrecision k)
def codes (k : ℕ) (A : RationalQubit) : List OneQubitOpcode := selectedCodes k A (certifiedTable k)

noncomputable section

def idealPhase (q : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (((-Real.pi * (j : ℝ) / q : ℝ) : ℂ) * Complex.I)

theorem idealPhase_norm (q : ℕ) (j : ℤ) : ‖idealPhase q j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phaseData_value (q : ℕ) (j : ℤ) (d : ℕ) :
    gaussianRatComplex (phaseData q j d) =
      gaussianRatComplex (countedCayleyPhase (smallAngle q j d) d).1 ^ 8 := by
  exact (squareLoop_value_and_counts _ 3).1

theorem phaseData_norm (q : ℕ) (j : ℤ) (d : ℕ) : ‖gaussianRatComplex (phaseData q j d)‖ = 1 := by
  rw [phaseData_value, norm_pow, gaussianRatComplex_countedCayleyPhase_norm, one_pow]

theorem unit_pow_error (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : z ^ (n + 1) - w ^ (n + 1) = (z ^ n - w ^ n) * z + w ^ n * (z - w) := by
      rw [pow_succ, pow_succ]
      ring
    rw [he]
    have h := norm_add_le ((z ^ n - w ^ n) * z) (w ^ n * (z - w))
    simp only [norm_mul, norm_pow, hz, hw, one_pow, mul_one, one_mul] at h
    push_cast
    nlinarith

theorem smallAngle_bound (q : ℕ) (hq : 0 < q) (j : ℤ) (hj : |(j : ℝ)| ≤ 2 * q) (d : ℕ) :
    |(smallAngle q j d : ℝ)| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp := rational_machin_pi_computed_precision.2 d
  have hp0 : (0 : ℝ) < (piRatApprox d : ℚ) := by exact_mod_cast hp.1
  have hp4 : ((piRatApprox d : ℚ) : ℝ) < 4 := by exact_mod_cast hp.2.1
  unfold smallAngle
  push_cast
  rw [abs_div, abs_mul, abs_neg, abs_of_pos hp0, abs_of_pos (by positivity : 0 < 8 * (q : ℝ))]
  apply (div_le_iff₀ (by positivity : 0 < 8 * (q : ℝ))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hj hp0.le]

theorem phaseData_error (q : ℕ) (hq : 0 < q) (j : ℤ) (hj : |(j : ℝ)| ≤ 2 * q) (d : ℕ) :
    ‖gaussianRatComplex (phaseData q j d) - idealPhase q j‖ ≤ 9 * ((2 : ℝ) ⁻¹) ^ d := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let x := smallAngle q j d
  have hx := smallAngle_bound q hq j hj d
  have hpow := unit_pow_error (gaussianRatComplex (countedCayleyPhase x d).1)
    (Complex.exp ((x : ℂ) * Complex.I)) (gaussianRatComplex_countedCayleyPhase_norm _ _)
    (by exact_mod_cast Complex.norm_exp_ofReal_mul_I (x : ℝ)) 8
  have hc := (rational_cayley_explicit_precision x d hx).2
  have hexp : Complex.exp ((x : ℂ) * Complex.I) ^ 8 =
      Complex.exp (((8 * (x : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have ha : |8 * (x : ℝ) - -Real.pi * (j : ℝ) / q| ≤ 2 * ((2 : ℝ) ⁻¹) ^ (d + 2) := by
    have he : 8 * (x : ℝ) - -Real.pi * (j : ℝ) / q =
        -(((piRatApprox d : ℚ) : ℝ) - Real.pi) * (j : ℝ) / q := by
      dsimp [x, smallAngle]
      push_cast
      ring
    rw [he, abs_div, abs_mul, abs_neg, abs_of_pos hqR]
    apply (div_le_iff₀ hqR).mpr
    have hpi := (rational_machin_pi_computed_precision.2 d).2.2
    nlinarith [mul_le_mul hpi hj (abs_nonneg _) (by positivity : 0 ≤ ((2 : ℝ) ⁻¹) ^ (d + 2))]
  have he := (norm_exp_mul_I_sub_le (8 * (x : ℝ)) (-Real.pi * (j : ℝ) / q)).trans ha
  rw [phaseData_value]
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (gaussianRatComplex (countedCayleyPhase x d).1 ^ 8)
    (Complex.exp (((8 * (x : ℝ) : ℝ) : ℂ) * Complex.I)) (idealPhase q j)
  change ‖Complex.exp (((8 * (x : ℝ) : ℝ) : ℂ) * Complex.I) - idealPhase q j‖ ≤ _ at he
  have hb := ht.trans (add_le_add (hpow.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) he)
  rw [pow_add] at hb
  norm_num at hb
  change ‖gaussianRatComplex (countedCayleyPhase x d).1 ^ 8 - idealPhase q j‖ ≤ 9 * ((2 : ℝ) ⁻¹) ^ d
  rw [inv_eq_one_div]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d]

def form (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun u v =>
  if u = 0 then (if v = 0 then a else b) else if v = 0 then -star b else star a

theorem idealPhase_add (q : ℕ) (j l : ℤ) :
    idealPhase q (j + l) = idealPhase q j * idealPhase q l := by
  unfold idealPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem idealPhase_neg (q : ℕ) (j : ℤ) : idealPhase q (-j) = star (idealPhase q j) := by
  unfold idealPhase
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp
  ring

theorem idealPhase_sub (q : ℕ) (j l : ℤ) :
    idealPhase q (j - l) = idealPhase q j * star (idealPhase q l) := by
  rw [sub_eq_add_neg, idealPhase_add, idealPhase_neg]

theorem grid_form (k : ℕ) (i : Triple k) : grid k i = form
    (((idealPhase (denominator k) (i.2.1 : ℤ)).re : ℂ) *
      idealPhase (denominator k) ((i.1 : ℤ) + i.2.2))
    (((idealPhase (denominator k) (i.2.1 : ℤ)).im : ℂ) *
      idealPhase (denominator k) ((i.1 : ℤ) - i.2.2)) := by
  have hh (r : Fin (denominator k)) : gridAngle k r / 2 =
      -Real.pi * (r : ℝ) / denominator k := by unfold gridAngle; ring
  have he (r : Fin (denominator k)) :
      Complex.exp (((gridAngle k r / 2 : ℝ) : ℂ) * Complex.I) =
        idealPhase (denominator k) (r : ℤ) := by rw [hh]; rfl
  have hn (r : Fin (denominator k)) :
      Complex.exp (-((gridAngle k r / 2 : ℝ) : ℂ) * Complex.I) =
        star (idealPhase (denominator k) (r : ℤ)) := by
    rw [← he, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hsRe : (idealPhase (denominator k) (i.2.1 : ℤ)).re = Real.cos (gridAngle k i.2.1 / 2) := by
    rw [← he, Complex.exp_ofReal_mul_I_re]
  have hsIm : (idealPhase (denominator k) (i.2.1 : ℤ)).im = Real.sin (gridAngle k i.2.1 / 2) := by
    rw [← he, Complex.exp_ofReal_mul_I_im]
  have hg : grid k i = relabelGate boolEquivFin2
      (qubitEulerPhase (gridAngle k i.1) * qubitEulerRotation (gridAngle k i.2.1) *
        qubitEulerPhase (gridAngle k i.2.2)) := by
    simp only [grid, gridMesh, gridZ, gridY, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
  rw [hg]
  ext u v
  fin_cases u <;> fin_cases v
  · change (qubitEulerPhase (gridAngle k i.1) * qubitEulerRotation (gridAngle k i.2.1) *
      qubitEulerPhase (gridAngle k i.2.2)) false false = _
    norm_num only [form, Fin.ext_iff, Fin.val_zero, if_true, if_false]
    rw [eulerPRP_ff, he, he, hsRe, idealPhase_add]
    ring
  · change (qubitEulerPhase (gridAngle k i.1) * qubitEulerRotation (gridAngle k i.2.1) *
      qubitEulerPhase (gridAngle k i.2.2)) false true = _
    norm_num only [form, Fin.ext_iff, Fin.val_zero, if_true, if_false]
    rw [eulerPRP_ft, he, hn, hsIm, idealPhase_sub]
    ring
  · change (qubitEulerPhase (gridAngle k i.1) * qubitEulerRotation (gridAngle k i.2.1) *
      qubitEulerPhase (gridAngle k i.2.2)) true false = _
    norm_num only [form, Fin.ext_iff, Fin.val_zero, if_true, if_false]
    rw [eulerPRP_tf, hn, he, hsIm, idealPhase_sub]
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · change (qubitEulerPhase (gridAngle k i.1) * qubitEulerRotation (gridAngle k i.2.1) *
      qubitEulerPhase (gridAngle k i.2.2)) true true = _
    norm_num only [form, Fin.ext_iff, Fin.val_zero, if_true, if_false]
    rw [eulerPRP_tt, hn, hn, hsRe, idealPhase_add]
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
    ring

theorem gaussianRatComplex_scale (a : ℚ) (z : GaussianRat) :
    gaussianRatComplex (scalePair a z) = (a : ℂ) * gaussianRatComplex z := by
  unfold scalePair gaussianRatComplex
  push_cast
  ring

theorem gaussianRatComplex_conj (z : GaussianRat) :
    gaussianRatComplex (conjPair z) = star (gaussianRatComplex z) := by
  simp [gaussianRatComplex, conjPair, RCLike.star_def]

theorem gaussianRatComplex_neg (z : GaussianRat) :
    gaussianRatComplex (-z) = -gaussianRatComplex z := by
  simp [gaussianRatComplex]
  ring

theorem table_form (k d : ℕ) (i : Triple k) (u v : Fin 2) :
    gaussianRatComplex (table k d i u v) = form
      (((phaseData (denominator k) (i.2.1 : ℤ) d).1 : ℂ) *
        gaussianRatComplex (phaseData (denominator k) ((i.1 : ℤ) + i.2.2) d))
      (((phaseData (denominator k) (i.2.1 : ℤ) d).2 : ℂ) *
        gaussianRatComplex (phaseData (denominator k) ((i.1 : ℤ) - i.2.2) d)) u v := by
  fin_cases u <;> fin_cases v <;>
    simp [table, form, gaussianRatComplex_neg, gaussianRatComplex_scale, gaussianRatComplex_conj]

theorem coefficient_error (x y : ℝ) (z w : ℂ) (hz : ‖z‖ = 1) (hy : |y| ≤ 1) :
    ‖(x : ℂ) * z - (y : ℂ) * w‖ ≤ |x - y| + ‖z - w‖ := by
  have he : (x : ℂ) * z - (y : ℂ) * w = ((x - y : ℝ) : ℂ) * z + (y : ℂ) * (z - w) := by
    push_cast
    ring
  rw [he]
  have h := norm_add_le (((x - y : ℝ) : ℂ) * z) ((y : ℂ) * (z - w))
  simp only [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hy))

theorem form_error (a b c d : ℂ) (ε : ℝ) (ha : ‖a - c‖ ≤ ε) (hb : ‖b - d‖ ≤ ε)
    (u v : Fin 2) : ‖form a b u v - form c d u v‖ ≤ ε := by
  fin_cases u <;> fin_cases v <;> norm_num only [form, Fin.ext_iff, Fin.val_zero, if_true, if_false]
  · exact ha
  · exact hb
  · simpa only [neg_sub_neg, ← star_sub, norm_star, norm_sub_rev] using hb
  · simpa only [← star_sub, norm_star] using ha

theorem table_entry_error (k d : ℕ) (i : Triple k) (u v : Fin 2) :
    ‖gaussianRatComplex (table k d i u v) - grid k i u v‖ ≤ 18 * ((2 : ℝ) ⁻¹) ^ d := by
  have hq := (positive_and_range k).1
  have hr : (0 : ℝ) ≤ (i.1 : ℕ) := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ (i.2.1 : ℕ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (i.2.2 : ℕ) := Nat.cast_nonneg _
  have hr' : ((i.1 : ℕ) : ℝ) < denominator k := by exact_mod_cast i.1.isLt
  have hs' : ((i.2.1 : ℕ) : ℝ) < denominator k := by exact_mod_cast i.2.1.isLt
  have ht' : ((i.2.2 : ℕ) : ℝ) < denominator k := by exact_mod_cast i.2.2.isLt
  have hj : |((i.2.1 : ℤ) : ℝ)| ≤ 2 * denominator k := by
    push_cast
    rw [abs_of_nonneg hs]
    linarith
  have hj' : |(((i.1 : ℤ) + i.2.2 : ℤ) : ℝ)| ≤ 2 * denominator k := by
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ ((i.1 : ℕ) : ℝ) + (i.2.2 : ℕ))]
    linarith
  have hj'' : |(((i.1 : ℤ) - i.2.2 : ℤ) : ℝ)| ≤ 2 * denominator k := by
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he := phaseData_error (denominator k) hq (i.2.1 : ℤ) hj d
  have ha := phaseData_error (denominator k) hq ((i.1 : ℤ) + i.2.2) hj' d
  have hb := phaseData_error (denominator k) hq ((i.1 : ℤ) - i.2.2) hj'' d
  have hre := (Complex.abs_re_le_norm _).trans he
  have him := (Complex.abs_im_le_norm _).trans he
  simp only [Complex.sub_re, Complex.sub_im, gaussianRatComplex, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  have hca := coefficient_error ((phaseData (denominator k) (i.2.1 : ℤ) d).1 : ℝ)
    (idealPhase (denominator k) (i.2.1 : ℤ)).re
    (gaussianRatComplex (phaseData (denominator k) ((i.1 : ℤ) + i.2.2) d))
    (idealPhase (denominator k) ((i.1 : ℤ) + i.2.2)) (phaseData_norm _ _ _)
    ((Complex.abs_re_le_norm _).trans_eq (idealPhase_norm _ _))
  have hcb := coefficient_error ((phaseData (denominator k) (i.2.1 : ℤ) d).2 : ℝ)
    (idealPhase (denominator k) (i.2.1 : ℤ)).im
    (gaussianRatComplex (phaseData (denominator k) ((i.1 : ℤ) - i.2.2) d))
    (idealPhase (denominator k) ((i.1 : ℤ) - i.2.2)) (phaseData_norm _ _ _)
    ((Complex.abs_im_le_norm _).trans_eq (idealPhase_norm _ _))
  push_cast at hca hcb
  have hca' := hca.trans (add_le_add hre ha)
  have hcb' := hcb.trans (add_le_add him hb)
  rw [table_form, grid_form]
  apply form_error
  · convert hca' using 1
    ring
  · convert hcb' using 1
    ring

theorem tablePrecision_scale (k : ℕ) :
    18000 * denominator k ^ 2 ≤ 2 ^ tablePrecision k ∧
      2 ^ tablePrecision k < 36000 * denominator k ^ 2 := by
  constructor
  · exact Nat.le_pow_clog (by norm_num) _
  · have hq := (positive_and_range k).1
    have hN : 1 < 18000 * denominator k ^ 2 := by nlinarith
    have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hN
    have hd : 0 < tablePrecision k := by
      exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by simpa using hN)
    have he : tablePrecision k = tablePrecision k - 1 + 1 := by omega
    have hpow : 2 ^ tablePrecision k = 2 ^ (tablePrecision k - 1) * 2 := by
      calc
        2 ^ tablePrecision k = 2 ^ (tablePrecision k - 1 + 1) := congrArg (fun n : ℕ => 2 ^ n) he
        _ = _ := Nat.pow_succ _ _
    rw [hpow]
    change 2 ^ (tablePrecision k - 1) < _ at h
    nlinarith

/-- The grid coordinates needed by rational selection are generated internally. -/
theorem certifiedTable_approximates (k : ℕ) (i : Triple k) :
    Approximates (certifiedTable k i) (grid k i) (scoreTolerance k) := by
  have hq : (0 : ℝ) < denominator k := by exact_mod_cast (positive_and_range k).1
  have hs : 18000 * (denominator k : ℝ) ^ 2 ≤ (2 : ℝ) ^ tablePrecision k := by
    exact_mod_cast (tablePrecision_scale k).1
  have hbound : 18 * ((2 : ℝ) ⁻¹) ^ tablePrecision k ≤ scoreTolerance k := by
    rw [scoreTolerance, inv_pow, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ tablePrecision k)
      (by positivity : (0 : ℝ) < 1000 * (denominator k : ℝ) ^ 2)).mpr
    nlinarith
  intro u v
  have he := (table_entry_error k (tablePrecision k) i u v).trans hbound
  constructor
  · simpa [certifiedTable, gaussianRatComplex] using (Complex.abs_re_le_norm _).trans he
  · simpa [certifiedTable, gaussianRatComplex] using (Complex.abs_im_le_norm _).trans he

/-- Only the target's rational coordinates remain inputs: the entire grid table
and its approximation proof are generated by the finite backend above. -/
theorem compile_precision (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (hA : Approximates A U (scoreTolerance (precisionIndex ζ))) :
    let k := precisionIndex ζ
    ‖selectedPhase k A (certifiedTable k)‖ = 1 ∧
      ‖oneWordMatrix (codes k A) - selectedPhase k A (certifiedTable k) • U‖ < (ζ : ℝ) ∧
      ((codes k A).length : ℚ) < 288 / ζ :=
  selected_precision ζ hζ hζ1 U hU hdet A _ hA (certifiedTable_approximates _)

theorem compile_wire_density {n : ℕ} (w : Fin n) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (hA : Approximates A U (scoreTolerance (precisionIndex ζ)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    let k := precisionIndex ζ
    (outerProduct (Run 1 (fixedCircuit (onWire w (codes k A))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm < 2 * (ζ : ℝ) :=
  selected_wire_density w ζ hζ hζ1 U hU hdet A _ hA (certifiedTable_approximates _) ψ hψ

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridTable

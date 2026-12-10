import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridTable
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalDirectionIntervals
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ScaledSqrt.SqrtBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! # Executed rational coordinates of normalized-direction spinor frames

The chart decision uses the sign of the original rational coordinate.
Executed square-root brackets supply normalization and the stable chart
denominator. The upper radius and precision fuel are computed internally;
the nonfallback norm lower bound is an input condition. Coordinate accuracy
is derived. Bracket-call reuse and all bit costs remain unpaid.
-/

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalFrameCoordinates
open GaussianPairModel RationalDirectionIntervals PellRationalSelection

def fuel (ρ R δ : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (8 * (R / ρ + 1) / δ))
def scaled (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) (i : Fin 3) : ℚ := x i / upperNorm x R k
def chartSquare (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) : ℚ := 2 * (1 + |scaled x R k 2|)
def chartUpper (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) : ℚ :=
  (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (chartSquare x R k) 2 k).2.1

def spinorData (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) : Fin 2 → GaussianRat :=
  let v := scaled x R k
  let D := chartUpper x R k
  if 0 ≤ x 2 then
    fun i => if i = 0 then (D / 2, 0) else (v 0 / D, v 1 / D)
  else fun i => if i = 0 then (v 0 / D, -(v 1 / D)) else (D / 2, 0)

def frameData (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) : RationalQubit :=
  let ψ := spinorData x R k
  fun i j => if i = 0 then (if j = 0 then ψ 0 else -PellGridTable.conjPair (ψ 1))
    else if j = 0 then ψ 1 else PellGridTable.conjPair (ψ 0)

def radius (x : Fin 3 → ℚ) : ℚ := 1 + ∑ i, |x i|
def data (x : Fin 3 → ℚ) (ρ δ : ℚ) : RationalQubit :=
  frameData x (radius x) (fuel ρ (radius x) δ)
def coordinatePrecision (ζ : ℚ) : ℚ :=
  1 / (1000 * (PellGateParameters.denominator (PellGateParameters.precisionIndex ζ) : ℚ) ^ 2)
def codes (ζ ρ : ℚ) (x : Fin 3 → ℚ) : List FixedGateExecution.OneQubitOpcode :=
  PellGridTable.codes (PellGateParameters.precisionIndex ζ) (data x ρ (coordinatePrecision ζ))
def signedRaw (x : Fin 3 → ℚ) (label : Fin 2) : Fin 3 → ℚ :=
  if label = 0 then x else fun j => -x j

noncomputable section

def chartRoot (t : ℝ) : ℝ := Real.sqrt (2 * (1 + |t|))

theorem chartRoot_one_le (t : ℝ) : 1 ≤ chartRoot t := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + |t|))
  have hn := Real.sqrt_nonneg (2 * (1 + |t|))
  dsimp [chartRoot]
  nlinarith [abs_nonneg t]

theorem chartRoot_lipschitz (s t : ℝ) : |chartRoot s - chartRoot t| ≤ |s - t| := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + |s|))
  have ht := Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + |t|))
  have hsum : 2 ≤ chartRoot s + chartRoot t := by linarith [chartRoot_one_le s, chartRoot_one_le t]
  have he : (chartRoot s - chartRoot t) * (chartRoot s + chartRoot t) = 2 * (|s| - |t|) := by
    dsimp [chartRoot]
    nlinarith
  have ha := congrArg abs he
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ chartRoot s + chartRoot t), abs_mul] at ha
  norm_num at ha
  have hab := abs_abs_sub_abs_le_abs_sub s t
  have hm := mul_nonneg (abs_nonneg (chartRoot s - chartRoot t)) (sub_nonneg.mpr hsum)
  nlinarith

theorem quotient_error (x y p q : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hy : |y| ≤ 1) :
    |x / p - y / q| ≤ |x - y| + |p - q| := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have he : x / p - y / q = (x - y) / p + y * (q - p) / (p * q) := by field_simp; ring
  rw [he]
  have hfirst : |(x - y) / p| ≤ |x - y| := by
    rw [abs_div, abs_of_pos hp0]
    exact div_le_self (abs_nonneg _) hp
  have hsecond : |y * (q - p) / (p * q)| ≤ |p - q| := by
    rw [abs_div, abs_mul, abs_sub_comm q p, abs_of_pos (mul_pos hp0 hq0)]
    apply (div_le_iff₀ (mul_pos hp0 hq0)).mpr
    have hprod : 1 ≤ p * q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (abs_nonneg (p - q)),
      mul_le_mul_of_nonneg_right hy (abs_nonneg (p - q))]
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

theorem fuel_precision (ρ R δ : ℚ) (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ) :
    R / (2 : ℚ) ^ fuel ρ R δ ≤ δ * ρ / 8 ∧
      2 / (2 : ℚ) ^ fuel ρ R δ ≤ δ / 4 := by
  have hceil : 8 * (R / ρ + 1) / δ ≤ (Nat.ceil (8 * (R / ρ + 1) / δ) : ℚ) := Nat.le_ceil _
  have hpow : (Nat.ceil (8 * (R / ρ + 1) / δ) : ℚ) ≤ (2 : ℚ) ^ fuel ρ R δ := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (8 * (R / ρ + 1) / δ))
  have h := (div_le_iff₀ hδ).mp (hceil.trans hpow)
  have he : 8 * (R / ρ + 1) * ρ = 8 * R + 8 * ρ := by field_simp
  have hm := mul_le_mul_of_nonneg_right h hρ.le
  rw [he] at hm
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ fuel ρ R δ)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ fuel ρ R δ)).mpr
    have hr : 0 ≤ R / ρ := div_nonneg hR.le hρ.le
    linarith

theorem scaled_cast (x : Fin 3 → ℚ) (R : ℚ) (k : ℕ) (i : Fin 3) :
    (scaled x R k i : ℝ) = upperScaledVector x R k i := by
  simp [scaled, upperScaledVector, realVector, div_eq_mul_inv, mul_comm]

theorem scaled_bounds (x : Fin 3 → ℚ) (ρ R δ : ℚ) (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hhi : rationalNormSq x ≤ R ^ 2) :
    let k := fuel ρ R δ
    (∀ i, |(scaled x R k i : ℝ)| ≤ 1) ∧
      (∀ i, |(scaled x R k i : ℝ) - exactDirection x i| ≤ (δ : ℝ) / 4) := by
  intro k
  have h := upperScaledVector_bounds x ρ R δ k hρ hR hδ hlo hhi (fuel_precision ρ R δ hρ hR hδ).1
  constructor
  · intro i
    rw [scaled_cast, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans h.1
  · intro i
    rw [scaled_cast]
    change |(upperScaledVector x R k - direction (realVector x)) i| ≤ _
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans h.2

theorem direction_sign (x : Fin 3 → ℚ) (ρ R : ℚ) (k : ℕ) (hρ : 0 < ρ) (hR : 0 < R)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hhi : rationalNormSq x ≤ R ^ 2) :
    (0 ≤ exactDirection x 2 ↔ 0 ≤ x 2) := by
  have h := (upperNorm_bounds x ρ R k hρ hR hlo hhi).1
  have hp : (0 : ℝ) < ‖realVector x‖ := lt_of_lt_of_le (by exact_mod_cast (half_pos hρ)) h
  have hx : realVector x ≠ 0 := norm_ne_zero_iff.mp hp.ne'
  have he : exactDirection x 2 = (x 2 : ℝ) / ‖realVector x‖ := by
    change direction (realVector x) 2 = _
    rw [direction, if_neg hx]
    simp [realVector, div_eq_mul_inv, mul_comm]
  rw [he, le_div_iff₀ hp]
  norm_num

theorem chartUpper_bounds (x : Fin 3 → ℚ) (ρ R δ : ℚ) (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hhi : rationalNormSq x ≤ R ^ 2) :
    let k := fuel ρ R δ
    1 ≤ (chartUpper x R k : ℝ) ∧
      |(chartUpper x R k : ℝ) - chartRoot (exactDirection x 2)| ≤ (δ : ℝ) / 2 := by
  intro k
  have hv := scaled_bounds x ρ R δ hρ hR hδ hlo hhi
  have hsq : (0 : ℚ) ≤ chartSquare x R k := by unfold chartSquare; positivity
  have hsq4 : chartSquare x R k ≤ (2 : ℚ) * 2 := by
    have h := hv.1 2
    have hQ : |scaled x R k 2| ≤ 1 := by exact_mod_cast h
    unfold chartSquare
    linarith
  obtain ⟨hl, _, _, _, _, hw, _, hloS, hhiS⟩ := Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1
    (chartSquare x R k) 2 k (by norm_num) hsq hsq4
  have hcast : ((chartSquare x R k : ℚ) : ℝ) = 2 * (1 + |(scaled x R k 2 : ℝ)|) := by
    simp [chartSquare]
  rw [hcast] at hloS hhiS
  have hgap : (chartUpper x R k : ℝ) - chartRoot (scaled x R k 2 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by
    have hwR : ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (chartSquare x R k) 2 k).2.1 : ℝ) -
        (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (chartSquare x R k) 2 k).1 = 2 / (2 : ℝ) ^ k := by
      have hh := congrArg (fun r : ℚ => (r : ℝ)) hw
      norm_num only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hh
      exact hh
    dsimp only [chartUpper, chartRoot]
    linarith
  have hge : chartRoot (scaled x R k 2 : ℝ) ≤ (chartUpper x R k : ℝ) := hhiS
  refine ⟨(chartRoot_one_le _).trans hge, ?_⟩
  have hg : |(chartUpper x R k : ℝ) - chartRoot (scaled x R k 2 : ℝ)| ≤ 2 / (2 : ℝ) ^ k := by
    rwa [abs_of_nonneg (sub_nonneg.mpr hge)]
  have hroot := (chartRoot_lipschitz (scaled x R k 2 : ℝ) (exactDirection x 2)).trans (hv.2 2)
  have hf : 2 / (2 : ℝ) ^ k ≤ (δ : ℝ) / 4 := by
    have hh : ((2 / (2 : ℚ) ^ fuel ρ R δ : ℚ) : ℝ) ≤ ((δ / 4 : ℚ) : ℝ) := by
      exact_mod_cast (fuel_precision ρ R δ hρ hR hδ).2
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hh
    exact hh
  have ht := abs_sub_le (chartUpper x R k : ℝ) (chartRoot (scaled x R k 2 : ℝ))
    (chartRoot (exactDirection x 2))
  linarith

theorem sqrt_half_common (t : ℝ) : Real.sqrt (t / 2) = Real.sqrt (2 * t) / 2 := by
  have h : Real.sqrt (2 * t) = 2 * Real.sqrt (t / 2) := by
    calc
      Real.sqrt (2 * t) = Real.sqrt (4 * (t / 2)) := by congr 1; ring
      _ = Real.sqrt 4 * Real.sqrt (t / 2) := Real.sqrt_mul (by norm_num) _
      _ = _ := by norm_num
  linarith

def exactCoordinates (a : Fin 3 → ℝ) : Fin 2 → ℝ × ℝ :=
  let D := chartRoot (a 2)
  if 0 ≤ a 2 then fun i => if i = 0 then (D / 2, 0) else (a 0 / D, a 1 / D)
  else fun i => if i = 0 then (a 0 / D, -(a 1 / D)) else (D / 2, 0)

theorem exactCoordinates_eq (a : Fin 3 → ℝ) (i : Fin 2) :
    exactCoordinates a i = ((cartesianSpinor a i).re, (cartesianSpinor a i).im) := by
  by_cases h : 0 ≤ a 2
  · have hr : chartRoot (a 2) = Real.sqrt (2 * (1 + a 2)) := by
      simp only [chartRoot, abs_of_nonneg h]
    have hh : Real.sqrt ((1 + a 2) / 2) = chartRoot (a 2) / 2 := by rw [hr, sqrt_half_common]
    simp only [cartesianSpinor, if_pos h]
    rw [hh, ← hr]
    fin_cases i <;> simp [exactCoordinates, h]
  · have hr : chartRoot (a 2) = Real.sqrt (2 * (1 - a 2)) := by
      simp only [chartRoot, abs_of_neg (lt_of_not_ge h), sub_eq_add_neg]
    have hh : Real.sqrt ((1 - a 2) / 2) = chartRoot (a 2) / 2 := by rw [hr, sqrt_half_common]
    simp only [cartesianSpinor, if_neg h]
    rw [hh, ← hr]
    fin_cases i
    · simp [exactCoordinates, h, neg_div]
    · simp [exactCoordinates, h]

theorem spinorData_accuracy (x : Fin 3 → ℚ) (ρ R δ : ℚ) (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hhi : rationalNormSq x ≤ R ^ 2) (i : Fin 2) :
    let k := fuel ρ R δ
    |((spinorData x R k i).1 : ℝ) - (cartesianSpinor (exactDirection x) i).re| ≤ (δ : ℝ) ∧
      |((spinorData x R k i).2 : ℝ) - (cartesianSpinor (exactDirection x) i).im| ≤ (δ : ℝ) := by
  intro k
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hv := scaled_bounds x ρ R δ hρ hR hδ hlo hhi
  have hd := chartUpper_bounds x ρ R δ hρ hR hδ hlo hhi
  have ha (j : Fin 3) : |exactDirection x j| ≤ 1 := by
    change |direction (realVector x) j| ≤ 1
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ j).trans_eq (norm_direction _)
  have hquot (j : Fin 3) : |((scaled x R k j / chartUpper x R k : ℚ) : ℝ) -
      exactDirection x j / chartRoot (exactDirection x 2)| ≤ (δ : ℝ) := by
    push_cast
    have h := quotient_error (scaled x R k j : ℝ) (exactDirection x j)
      (chartUpper x R k : ℝ) (chartRoot (exactDirection x 2)) hd.1 (chartRoot_one_le _) (ha j)
    have ht := h.trans (add_le_add (hv.2 j) hd.2)
    linarith
  have hneg (j : Fin 3) : |-((scaled x R k j / chartUpper x R k : ℚ) : ℝ) -
      -(exactDirection x j / chartRoot (exactDirection x 2))| ≤ (δ : ℝ) := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hquot j
  have hdiag : |((chartUpper x R k / 2 : ℚ) : ℝ) - chartRoot (exactDirection x 2) / 2| ≤ (δ : ℝ) := by
    push_cast
    rw [← sub_div, abs_div]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    have h := div_le_div_of_nonneg_right hd.2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hc := exactCoordinates_eq (exactDirection x) i
  have hcR : (exactCoordinates (exactDirection x) i).1 = (cartesianSpinor (exactDirection x) i).re :=
    congrArg Prod.fst hc
  have hcI : (exactCoordinates (exactDirection x) i).2 = (cartesianSpinor (exactDirection x) i).im :=
    congrArg Prod.snd hc
  rw [← hcR, ← hcI]
  by_cases h : 0 ≤ x 2
  · have h' := (direction_sign x ρ R k hρ hR hlo hhi).mpr h
    fin_cases i
    · simpa [spinorData, exactCoordinates, h, h'] using And.intro hdiag hδR.le
    · simpa [spinorData, exactCoordinates, h, h'] using And.intro (hquot 0) (hquot 1)
  · have h' : ¬0 ≤ exactDirection x 2 := by rwa [direction_sign x ρ R k hρ hR hlo hhi]
    fin_cases i
    · simpa [spinorData, exactCoordinates, h, h'] using And.intro (hquot 0) (hneg 1)
    · simpa [spinorData, exactCoordinates, h, h'] using And.intro hdiag hδR.le

theorem frameData_accuracy (x : Fin 3 → ℚ) (ρ R δ : ℚ) (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (hhi : rationalNormSq x ≤ R ^ 2) :
    Approximates (frameData x R (fuel ρ R δ)) (spinorFrame (exactDirection x)) (δ : ℝ) := by
  have h := spinorData_accuracy x ρ R δ hρ hR hδ hlo hhi
  have hn (a b : ℝ) : |-a + b| = |a - b| := by rw [show -a + b = -(a - b) by ring, abs_neg]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [frameData, spinorFrame, frameFromSpinor] using h 0
  · simpa [frameData, spinorFrame, frameFromSpinor, PellGridTable.conjPair, hn] using h 1
  · simpa [frameData, spinorFrame, frameFromSpinor] using h 1
  · simpa [frameData, spinorFrame, frameFromSpinor, PellGridTable.conjPair, hn] using h 0

theorem radius_pos (x : Fin 3 → ℚ) : 0 < radius x := by unfold radius; positivity

theorem radius_bound (x : Fin 3 → ℚ) : rationalNormSq x ≤ radius x ^ 2 := by
  simp only [rationalNormSq, radius, Fin.sum_univ_three]
  nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), abs_nonneg (x 0),
    abs_nonneg (x 1), abs_nonneg (x 2),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

/-- The radius is computed from the input coordinates, not supplied as a
numerical upper-bound certificate. -/
theorem data_accuracy (x : Fin 3 → ℚ) (ρ δ : ℚ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) :
    Approximates (data x ρ δ) (spinorFrame (exactDirection x)) (δ : ℝ) :=
  frameData_accuracy x ρ (radius x) δ hρ (radius_pos x) hδ hlo (radius_bound x)

theorem coordinatePrecision_pos (ζ : ℚ) : 0 < coordinatePrecision ζ := by
  have hq := (PellGateParameters.positive_and_range (PellGateParameters.precisionIndex ζ)).1
  unfold coordinatePrecision
  positivity

theorem coordinatePrecision_cast (ζ : ℚ) :
    (coordinatePrecision ζ : ℝ) = scoreTolerance (PellGateParameters.precisionIndex ζ) := by
  simp [coordinatePrecision, scoreTolerance]

def phase (ζ ρ : ℚ) (x : Fin 3 → ℚ) : ℂ :=
  let k := PellGateParameters.precisionIndex ζ
  selectedPhase k (data x ρ (coordinatePrecision ζ)) (PellGridTable.certifiedTable k)

/-- The actual frame word is generated from rational raw coordinates and the
positive fallback radius. No target-coordinate, grid or operator certificate. -/
theorem compile_frame (x : Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) :
    ‖phase ζ ρ x‖ = 1 ∧
      ‖LocalMacroCompiler.oneWordMatrix (codes ζ ρ x) - phase ζ ρ x • spinorFrame (exactDirection x)‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x).length : ℚ) < 288 / ζ := by
  have hA := data_accuracy x ρ (coordinatePrecision ζ) hρ (coordinatePrecision_pos ζ) hlo
  rw [coordinatePrecision_cast] at hA
  exact PellGridTable.compile_precision ζ hζ hζ1 _
    (spinorFrame_correct _ (exactDirection_unit x)).1 (UPMMacroPreparation.spinorFrame_det _ (exactDirection_unit x))
    (data x ρ (coordinatePrecision ζ)) hA

theorem compile_wire_density {n : ℕ} (w : Fin n) (x : Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ) (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (Run 1 (FixedGateExecution.fixedCircuit
      (LocalMacroCompiler.onWire w (codes ζ ρ x))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w (spinorFrame (exactDirection x))) ψ)).traceNorm <
        2 * (ζ : ℝ) := by
  have hA := data_accuracy x ρ (coordinatePrecision ζ) hρ (coordinatePrecision_pos ζ) hlo
  rw [coordinatePrecision_cast] at hA
  exact PellGridTable.compile_wire_density w ζ hζ hζ1 _
    (spinorFrame_correct _ (exactDirection_unit x)).1 (UPMMacroPreparation.spinorFrame_det _ (exactDirection_unit x))
    (data x ρ (coordinatePrecision ζ)) hA ψ hψ

/-- Every nonfallback tape, including tapes outside the Gaussian coupling good
event, supplies its own norm lower bound to the actual local frame compiler. -/
theorem compile_projected_frame
    (T ρ ζ : ℚ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (bits : Reg (3 * n * b)) (hfallback : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat bits ρ = false)
    (v : Fin n) :
    let x := ActualGaussianProjection.rationalProjection T N K hN b Bhat bits v
    ‖phase ζ ρ x‖ = 1 ∧
      ‖LocalMacroCompiler.oneWordMatrix (codes ζ ρ x) - phase ζ ρ x •
        spinorFrame (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits v)‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x).length : ℚ) < 288 / ζ := by
  intro x
  have hlo : ρ ^ 2 / 4 ≤ rationalNormSq x := by
    have hnot := decide_eq_false_iff_not.mp hfallback
    exact le_of_not_gt (fun h => hnot ⟨v, h⟩)
  exact compile_frame x ζ ρ hζ hζ1 hρ hlo

theorem exactDirection_signed (x : Fin 3 → ℚ) (ρ : ℚ) (hρ : 0 < ρ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (label : Fin 2) :
    exactDirection (signedRaw x label) = if label = 0 then exactDirection x else fun j => -exactDirection x j := by
  by_cases h : label = 0
  · simp [signedRaw, h]
  · simp only [signedRaw, if_neg h]
    have hlow := (upperNorm_bounds x ρ (radius x) 0 hρ (radius_pos x) hlo (radius_bound x)).1
    have hp : (0 : ℝ) < ‖realVector x‖ := lt_of_lt_of_le (by exact_mod_cast half_pos hρ) hlow
    have hx : realVector x ≠ 0 := norm_ne_zero_iff.mp hp.ne'
    have hneg : realVector (fun j => -x j) = -realVector x := by ext j; simp [realVector]
    funext j
    change direction (realVector (fun j => -x j)) j = -direction (realVector x) j
    rw [hneg, direction_neg_of_ne_zero _ hx]
    rfl

/-- Both singleton labels use the same raw input with its exact rational sign
choice; antipodal chart phases are preserved by the original singletonGate. -/
theorem compile_singleton (x : Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (label : Fin 2) :
    let y := signedRaw x label
    ‖phase ζ ρ y‖ = 1 ∧
      ‖LocalMacroCompiler.oneWordMatrix (codes ζ ρ y) - phase ζ ρ y •
        UPMMacroPreparation.singletonGate (exactDirection x) label‖ < (ζ : ℝ) ∧
      ((codes ζ ρ y).length : ℚ) < 288 / ζ := by
  intro y
  have hnorm : rationalNormSq y = rationalNormSq x := by
    dsimp [y, signedRaw]
    split_ifs <;> simp [rationalNormSq]
  have h := compile_frame y ζ ρ hζ hζ1 hρ (by rwa [hnorm])
  rw [show exactDirection y = if label = 0 then exactDirection x else fun j => -exactDirection x j from
    exactDirection_signed x ρ hρ hlo label] at h
  exact h

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalFrameCoordinates

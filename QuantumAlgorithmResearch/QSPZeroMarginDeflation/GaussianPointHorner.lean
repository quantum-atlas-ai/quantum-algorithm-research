import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

/-! Exact shared-denominator evaluation of the actual finite coefficient list. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation


open scoped BigOperators

theorem gaussian_point_value_fraction (x : GaussianDyadicScalar) (D : ℕ) :
    gaussianPointValue ⟨x,D⟩ = gaussianRatComplex (gaussianFractionValue x D) := by
  simp only [gaussianPointValue,gaussianRatComplex,gaussianFractionValue,
    Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]

theorem gaussian_point_value_one (x : GaussianDyadicScalar) :
    gaussianPointValue ⟨x,1⟩ = gaussianScalarDecode 0 x := by
  apply Complex.ext <;> simp [gaussianPointValue,gaussianScalarDecode]

theorem gaussian_point_horner_cons (c : GaussianDyadicScalar) (cs : List GaussianDyadicScalar)
    (z : GaussianDyadicScalar) (D : ℕ) :
    (gaussianPointHorner z D (c::cs)).value =
      ⟨gaussianScalarAdd (gaussianIntegerScale ((gaussianPointHorner z D cs).value.denominator*D) c)
        (gaussianIntegerMul (gaussianPointHorner z D cs).value.numerator z),
        (gaussianPointHorner z D cs).value.denominator*D⟩ := by
  simp only [gaussianPointHorner,gaussian_scan_nat_mul_value,gaussianScanNatCast,
    gaussian_scan_complex_mul_value,gaussian_scan_int_mul_value,gaussianScanIntAdd,
    gaussianIntegerScale,gaussianScalarAdd]

theorem gaussian_point_horner_denominator (cs : List GaussianDyadicScalar)
    (z : GaussianDyadicScalar) (D : ℕ) :
    (gaussianPointHorner z D cs).value.denominator = D^cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [gaussian_point_horner_cons,ih,List.length_cons,pow_succ]

private theorem point_horner_step_value (c x z : GaussianDyadicScalar) (E D : ℕ)
    (hE : 0<E) (hD : 0<D) :
    gaussianPointValue ⟨gaussianScalarAdd (gaussianIntegerScale (E*D) c) (gaussianIntegerMul x z),E*D⟩ =
    gaussianScalarDecode 0 c+gaussianPointValue ⟨x,E⟩*gaussianPointValue ⟨z,D⟩ := by
  simp only [gaussian_point_value_fraction,gaussian_fraction_add,complex_gadd,
    gaussian_fraction_mul,complex_gmul]
  have hc := gaussian_fraction_scale c (E*D) 1 (Nat.mul_pos hE hD)
  simp only [Nat.mul_one] at hc
  rw [hc,← gaussian_point_value_fraction,gaussian_point_value_one]

/-- G545: all finite coefficients enter the exact same Horner value. -/
theorem gaussian_point_horner_correct : ∀ (n : ℕ) (c : Fin n → GaussianDyadicScalar)
    (z : GaussianDyadicScalar) (D : ℕ), 0<D →
    let r := gaussianPointHorner z D (List.ofFn c)
    r.value.denominator = D^n ∧
    gaussianPointValue r.value = ∑ i : Fin n,
      gaussianScalarDecode 0 (c i)*(gaussianPointValue ⟨z,D⟩)^i.val := by
  intro n c z D hD
  refine ⟨by simp only [gaussian_point_horner_denominator,List.length_ofFn],?_⟩
  induction n with
  | zero => simp [List.ofFn_zero,gaussianPointHorner,gaussianPointValue]
  | succ n ih =>
    rw [List.ofFn_succ,gaussian_point_horner_cons,point_horner_step_value]
    · rw [ih,Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.sum_mul]
      apply congrArg (fun v => gaussianScalarDecode 0 (c 0)+v)
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [gaussian_point_horner_denominator]
      exact Nat.pow_pos hD
    · exact hD

private theorem point_value_den_mul (x : GaussianDyadicScalar) (D E : ℕ) :
    gaussianPointValue ⟨x,D*E⟩ = gaussianPointValue ⟨x,E⟩/(D:ℂ) := by
  simp only [gaussianPointValue,Nat.cast_mul]
  ring

private theorem point_coefficient_decode (d : ℕ) (a : GaussianDyadicArray d) (i : Fin (d+1)) :
    gaussianDyadicDecode (gaussianArrayInput a) i =
      gaussianScalarDecode 0 a.coefficients[i.val]/(2:ℂ)^a.precision := by
  change gaussianScalarDecode a.precision a.coefficients[i.val] = _
  have h (b : ℕ) (x : GaussianDyadicScalar) : gaussianScalarDecode b x =
      gaussianScalarDecode 0 x / Complex.ofReal ((2:ℝ)^b) := by
    apply Complex.ext <;> simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,
      gaussianScalarDecode,pow_zero,div_one]
  calc
    _ = _ := h a.precision a.coefficients[i.val]
    _ = _ := by rw [Complex.ofReal_pow]; rfl

/-- G547: exact evaluation and a positive integer denominator, with no word oracle. -/
theorem gaussian_point_array_correct : ∀ (d : ℕ) (a : GaussianDyadicArray d)
    (z : GaussianIntegerFraction), 0<z.denominator →
    let r := gaussianPointArrayEval d a z
    r.value.denominator = 2^a.precision*z.denominator^(d+1) ∧
    0<r.value.denominator ∧
    gaussianPointValue r.value =
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).eval (gaussianPointValue z) := by
  intro d a z hD
  have h := gaussian_point_horner_correct (d+1)
    (fun i => a.coefficients[i.val]) z.numerator z.denominator hD
  dsimp only at h
  dsimp only [gaussianPointArrayEval]
  simp only [gaussian_scan_nat_mul_value,gaussian_scan_pow2_value]
  refine ⟨by rw [h.1],by rw [h.1]; positivity,?_⟩
  rw [point_value_den_mul,h.2,generalFloorInput,laurentCoefficientPolynomial_eval]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [point_coefficient_decode]
  ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

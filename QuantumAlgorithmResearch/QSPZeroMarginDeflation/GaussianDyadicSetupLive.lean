import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupLiveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTPrimitivePipeline
set_option backward.isDefEq.respectTransparency false
/-! Actual paid setup words preserve the entire current numerical execution. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G351: seven encoded words, not the values of their exponential powers. -/
theorem gaussian_outer_setup_words_bound (p : GaussianParameterValues) :
    gaussianOuterSetupWords (gaussianOuterSetupScan p).value ≤
      4 * (p.k + p.s + p.first + p.log + p.half + p.last + 16) := by
  rw [gaussian_outer_setup_scan_value]
  have hs : (2 * p.first + p.s).size ≤ 2 * p.first + p.s := Nat.size_le.mpr Nat.lt_two_pow_self
  have hb : (p.s + 2).size ≤ p.s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [gaussianOuterSetupWords, gaussianOuterSetupReference, Nat.size_pow]
  omega

theorem gaussian_prepared_setup_live_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedSetupLiveRun d p source).previous = generalFloorPreparedFFTPrimitiveRun d p source := by
  have pad (w : GaussianOuterSetupValues p.k) :
      (gaussianBoundaryPad d w.count source).values.cast w.count_eq =
        (gaussianBoundaryPad d (2 ^ p.k) source).values := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_cast, gaussian_boundary_pad_values, Vector.getElem_ofFn]
  have charge (w : GaussianOuterSetupValues p.k) :
      (gaussianBoundaryPad d w.count source).charge = (gaussianBoundaryPad d (2 ^ p.k) source).charge := by
    rw [w.count_eq]
  dsimp only [generalFloorPreparedSetupLiveRun]
  rw [pad, charge]
  simp only [gaussian_outer_setup_scan_value, gaussianOuterSetupReference]
  rfl

theorem gaussian_parameter_setup_live_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterSetupLiveRun d t input).previous = generalFloorParameterFFTPrimitiveRun d t input := by
  dsimp only [generalFloorParameterSetupLiveRun, generalFloorParameterFFTPrimitiveRun]
  rw [gaussian_prepared_setup_live_previous]

/-- G352: both earlier records are projections of the newly driven run. -/
theorem gaussian_setup_live_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedSetupLiveRun d p source).previous = generalFloorPreparedFFTPrimitiveRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterSetupLiveRun d t input).previous = generalFloorParameterFFTPrimitiveRun d t input) :=
  ⟨gaussian_prepared_setup_live_previous, gaussian_parameter_setup_live_previous⟩

/-- G353: original parameter generation controls both the fee and returned words. -/
theorem gaussian_setup_live_plan_bounds (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorParameterSetupLiveRun d t input
    r.setupCharge = (gaussianOuterSetupScan (gaussianParameterScan d t).value).charge ∧
    r.setupWords = gaussianOuterSetupWords (gaussianOuterSetupScan (gaussianParameterScan d t).value).value ∧
    r.setupCharge ≤ (2 : ℕ) ^ 20 * (k + s + v + 16) ∧
    r.setupWords ≤ 1024 * (k + s + v + 16) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact gaussian_parameter_outer_setup_charge d t input
  · change gaussianOuterSetupWords (gaussianOuterSetupScan (gaussianParameterScan d t).value).value ≤ _
    rw [gaussian_parameter_scan_value]
    have hb := gaussian_outer_setup_words_bound (gaussianParameterReference d t)
    have hp := gaussian_optimized_precision_envelope (gaussianSqrtGrid d (t + 5))
      (t + 5) (t + 5 + (d + 1).size + 2)
    apply hb.trans
    dsimp only [gaussianParameterReference] at hp ⊢
    omega

/-- G354: keep the same seven setup words throughout the FFT windows. -/
theorem gaussian_setup_live_peak (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorParameterSetupLiveRun d t input
    r.fftSetupWordPeak = r.previous.fftWordPeak + r.setupWords ∧
    r.fftSetupWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
      (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) := by
  refine ⟨rfl, ?_⟩
  have hw := (gaussian_setup_live_plan_bounds d t input).2.2.2
  have hp := (gaussian_parameter_fft_primitive_bounds d t input hd hP).2
  rw [← gaussian_parameter_setup_live_previous] at hp
  exact Nat.add_le_add hp hw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

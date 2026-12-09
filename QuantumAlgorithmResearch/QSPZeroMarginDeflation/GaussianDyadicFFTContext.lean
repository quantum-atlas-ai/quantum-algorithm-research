import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTContextFootprints
set_option backward.isDefEq.respectTransparency false
/-! Same-run FFT-phase residency: the enclosing data buffers are added to
local vector lifetimes without rerunning a reference producer for values. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_prepared_fft_context_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedFFTContextRun d p source).previous = generalFloorPreparedFFTLifetimeRun d p source := rfl

theorem gaussian_parameter_fft_context_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterFFTContextRun d t input).previous = generalFloorParameterFFTLifetimeRun d t input := by
  dsimp only [generalFloorParameterFFTContextRun, generalFloorParameterFFTLifetimeRun]
  rw [gaussian_prepared_fft_context_previous]

/-- G325: every old public field, scan fee and local peak is unchanged. -/
theorem gaussian_fft_context_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedFFTContextRun d p source).previous = generalFloorPreparedFFTLifetimeRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterFFTContextRun d t input).previous = generalFloorParameterFFTLifetimeRun d t input) :=
  ⟨gaussian_prepared_fft_context_previous, gaussian_parameter_fft_context_previous⟩

private theorem context_peak_lower (T S a b D U c d e f g p1 p2 p3 p4 : ℕ) :
    T + S + max p1 (max p2 (max p3 p4)) ≤
      gaussianFFTContextPeak T S a b D U c d e f g p1 p2 p3 p4 := by
  dsimp only [gaussianFFTContextPeak]
  omega

private theorem context_peak_upper (T S a b D U c d e f g p1 p2 p3 p4 M C : ℕ)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M)
    (he : e ≤ M) (hf : f ≤ M) (hg : g ≤ M)
    (h1 : p1 ≤ M) (h2 : p2 ≤ M) (h3 : p3 ≤ M) (h4 : p4 ≤ M)
    (hD : D ≤ 4 * b + C) (hU : U ≤ D) :
    gaussianFFTContextPeak T S a b D U c d e f g p1 p2 p3 p4 ≤
      T + S + 20 * M + 3 * C := by
  dsimp only [gaussianFFTContextPeak]
  omega

private theorem context_actual_defects (n b s : ℕ) (xs : Vector GaussianDyadicScalar n) :
    let setup := gaussianBinaryDefectSetup b s
    let ds := xs.map (gaussianBinaryDefectCore setup.scale setup.dc)
    let us := (ds.map (fun z => gaussianScanIntToNat z.value)).map (fun z => z.value)
    gaussianIntVectorFootprint (ds.map (fun z => z.value)) ≤
      4 * gaussianVectorFootprint xs + n * (2 * b + s + 8) ∧
    gaussianNatVectorFootprint us ≤ gaussianIntVectorFootprint (ds.map (fun z => z.value)) := by
  simp only [Vector.map_map, Function.comp_def, gaussianScanIntToNat,
    gaussianBinaryDefectSetup, gaussian_binary_defect_core_value]
  simpa only [Vector.map_map, Function.comp_def] using gaussian_fft_context_defect_buffers n b s xs

/-- G326: preserved buffers and all four local peaks occur in one execution. -/
theorem gaussian_prepared_fft_context_envelope : ∀ (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)),
    let r := generalFloorPreparedFFTContextRun d p source
    let tables := gaussianFourStoredTableFootprint p
    tables + gaussianVectorFootprint source + r.previous.fftVectorPeak ≤ r.fftContextPeak ∧
    r.fftContextPeak ≤ tables + gaussianVectorFootprint source +
      20 * r.previous.fftVectorPeak + 3 * 2 ^ p.k * (2 * p.first + p.s + 8) := by
  intro d p source
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := gaussianScanFFTStorage P.first k
  let t2 := gaussianScanFFTStorage P.log k
  let t3 := gaussianScanFFTStorage P.half k
  let t4 := gaussianScanFFTStorage P.last k
  let padding := gaussianBoundaryPad d (2 ^ k) source
  let padded := padding.values
  let first := gaussianFFTLifetimePositive (2 ^ P.first) k t1.previous.previous padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.previous.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianScanLogArray (2 * P.first + s) P.log us
  let logValues := logs.values
  let second := gaussianFFTLifetime (2 ^ P.log) k t2.previous.previous logValues
  let bins := gaussianBinaryHalfBins k second.previous.binary.run.values
  let third := gaussianFFTLifetimePositive (2 ^ P.half) k t3.previous.previous bins.values
  let samples := gaussianControlledSplitArray P.half (s + 2) P.last third.previous.binary.run.values
  let sampleValues := samples.previous.previous.previous.previous.previous.values
  let fourth := gaussianFFTLifetime (2 ^ P.last) k t4.previous.previous sampleValues
  let M := max first.peak (max second.peak (max third.peak fourth.peak))
  have h1 : first.peak ≤ M := le_max_left _ _
  have h2 : second.peak ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : third.peak ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h4 : fourth.peak ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have b1 := (gaussian_fft_lifetime_resident_bounds (2 ^ P.first) k t1.previous.previous padded).2
  have b2 := (gaussian_fft_lifetime_resident_bounds (2 ^ P.log) k t2.previous.previous logValues).1
  have b3 := (gaussian_fft_lifetime_resident_bounds (2 ^ P.half) k t3.previous.previous bins.values).2
  have b4 := (gaussian_fft_lifetime_resident_bounds (2 ^ P.last) k t4.previous.previous sampleValues).1
  have hd := context_actual_defects (2 ^ k) P.first s first.previous.binary.run.values
  dsimp only [generalFloorPreparedFFTContextRun]
  constructor
  · exact context_peak_lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · have h := context_peak_upper (gaussianFourStoredTableFootprint p)
      (gaussianVectorFootprint source) _ _ _ _ _ _ _ _ _ _ _ _ _ M
      (2 ^ k * (2 * P.first + s + 8)) (b1.1.trans h1) (b1.2.trans h1)
      (b2.1.trans h2) (b2.2.trans h2) (b3.1.trans h3) (b3.2.trans h3)
      (b4.1.trans h4) h1 h2 h3 h4 hd.1 hd.2
    apply h.trans
    rw [Nat.mul_assoc]
    exact le_refl _

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

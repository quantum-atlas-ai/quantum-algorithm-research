import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedPlan
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimePipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierEndpoint
set_option backward.isDefEq.respectTransparency false
/-! All numerical fields are transported from the same paid child calls, not
from a second invocation of either old producer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem retained_table_read (b k : ℕ) :
    gaussianFFTTableRead (gaussianTableExpStorage b k).previous.previous.previous =
      gaussianDirectTwiddles b k := by
  rw [table_exp_storage_previous,gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]
  exact (gaussian_fft_direct_storage_correct b k).2

private theorem retained_positive_fft (b k : ℕ) (xs : Vector GaussianDyadicScalar (2^k)) :
    (gaussianFFTPrimitiveLivePositive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs).previous.previous.binary.run =
      gaussianDyadicPositiveFFT b k (gaussianDirectTwiddles b k) (fun j => xs[j.val]) := by
  rw [gaussian_fft_primitive_positive_previous,gaussian_fft_lifetime_positive_previous,
    gaussian_fft_control_positive_value,gaussian_binary_positive_value,retained_table_read]
  change gaussianSharedPositiveFFT (((2:ℕ)^b):ℤ) k (gaussianDirectTwiddles b k) _ = _
  simp only [Nat.cast_ofNat]
  exact gaussian_shared_positive_fft_eq b k _ _

private theorem retained_negative_fft (b k : ℕ) (xs : Vector GaussianDyadicScalar (2^k)) :
    (gaussianFFTPrimitiveLive ((2:ℕ)^b) k
      (gaussianTableExpStorage b k).previous.previous.previous xs).previous.previous.binary.run =
      gaussianDyadicFFT b k (gaussianDirectTwiddles b k) (fun j => xs[j.val]) := by
  rw [gaussian_fft_primitive_previous,gaussian_fft_lifetime_previous,
    gaussian_fft_control_value,gaussian_binary_fft_value,retained_table_read]
  change gaussianSharedFFT (((2:ℕ)^b):ℤ) k (gaussianDirectTwiddles b k) _ = _
  simp only [Nat.cast_ofNat]
  exact gaussian_shared_fft_eq b k _ _

private theorem retained_source_values (d b k : ℕ) (input : GaussianDyadicArray d) :
    (fun j : Fin (2^k) => (gaussianBoundaryPad d (2^k)
      (gaussianBinarySourceArray d b input).values).values[j.val]) =
    (fun j => if h : j.val<d+1 then gaussianShortShiftReencode (gaussianArrayInput input) b ⟨j.val,h⟩ else (0,0)) := by
  funext j
  rw [gaussian_boundary_pad_values,gaussian_binary_source_array_value,Vector.getElem_ofFn]
  split_ifs <;> simp only [Vector.getElem_ofFn]

private theorem retained_exp_values (a B b m : ℕ) (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous.values =
      xs.map (fun x => gaussianSplitExp a x B b) := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous,gaussian_reduction_split_array_previous,
    gaussian_pi_split_array_previous,gaussian_extended_split_array_previous,
    gaussian_loop_scan_split_array_values]
  simp only [gaussian_optimized_split_core_value]

private theorem retained_extract_input (d k E : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hfit : d+1≤2^k) :
    gaussianArrayInput (gaussianBinaryExtract d k E xs).output =
      (⟨E,fun i => xs[(Fin.ofNat (2^k) i.val).val].1,
        fun i => xs[(Fin.ofNat (2^k) i.val).val].2⟩ : GaussianDyadicInput d) := by
  rw [(gaussian_binary_extract_certificate d k E xs hfit).1,gaussian_array_input_materialize]

private def retainedPrepared (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :
    StrictFiniteFourierRun d p.k :=
  let k := p.k
  let count := (2:ℕ)^k
  let firstDen := (2:ℕ)^p.first
  let logDen := (2:ℕ)^p.log
  let halfDen := (2:ℕ)^p.half
  let lastDen := (2:ℕ)^p.last
  let logScale := gaussianScanNatAdd p.first p.first
  let splitBound := gaussianScanNatAdd p.s 2
  let dc := (2:ℤ)^logScale.value
  let source := gaussianBinarySourceArray d p.first input
  let table1 := gaussianTableExpStorage p.first k
  let table2 := gaussianTableExpStorage p.log k
  let table3 := gaussianTableExpStorage p.half k
  let table4 := gaussianTableExpStorage p.last k
  let padding := gaussianBoundaryPad d count source.values
  let first := gaussianFFTPrimitiveLivePositive firstDen k table1.previous.previous.previous padding.values
  let firstData := first.previous.previous.binary.run
  let defectRuns := firstData.values.map (gaussianDefectCoreLive 1 dc)
  let defects := defectRuns.map (fun x => x.previous)
  let copies := defects.map (fun x => gaussianScanIntToNat x.value)
  let us := copies.map (fun x => x.value)
  let logs := strictFiniteRetainedLogArray logScale.value p.log us
  let logValues := logs.2.previous.values
  let second := gaussianFFTPrimitiveLive logDen k table2.previous.previous.previous logValues
  let secondData := second.previous.previous.binary.run
  let bins := gaussianBinaryHalfBins k secondData.values
  let third := gaussianFFTPrimitiveLivePositive halfDen k table3.previous.previous.previous bins.values
  let thirdData := third.previous.previous.binary.run
  let samples := gaussianExpLiveSplitArray p.half splitBound.value p.last thirdData.values
  let control := samples.previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  let split := exp.previous
  let fourth := gaussianFFTPrimitiveLive lastDen k table4.previous.previous.previous split.values
  let fourthData := fourth.previous.previous.binary.run
  let extracted := gaussianBinaryExtract d k p.exponent fourthData.values
  let logRun : StrictFiniteLogRun k := ⟨p.first,firstData,defects,logs.1,logValues⟩
  let halfRun : StrictFiniteHalfRun k := ⟨p.log,p.half,logRun,secondData,bins.values,thirdData⟩
  let previous : StrictFiniteFourierRun d k :=
    ⟨p.precisions,halfRun,split.values,fourthData,gaussianArrayInput extracted.output⟩
  previous

private def retainedReference (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :
    StrictFiniteFourierRun d p.k :=
  let first := generalFloorIntegerSamples d p.k p.first (gaussianDirectTwiddles p.first p.k)
    (gaussianShortShiftReencode (gaussianArrayInput input) p.first)
  let defects := first.values.map (gaussianBinaryDefectCore 1 ((2:ℤ)^(p.first+p.first)))
  let logs := defects.map (fun x => gaussianIntegerLogLive (p.first+p.first) x.value.toNat p.log)
  let logValues := logs.map (fun x => x.previous.value.value)
  let second := gaussianDyadicFFT p.log p.k (gaussianDirectTwiddles p.log p.k) (fun j => logValues[j.val])
  let bins := gaussianHalfBins p.k second.values
  let third := gaussianDyadicPositiveFFT p.half p.k (gaussianDirectTwiddles p.half p.k) (fun j => bins[j.val])
  let samples := third.values.map (fun x => gaussianSplitExp p.half x (p.s+2) p.last)
  let fourth := gaussianDyadicFFT p.last p.k (gaussianDirectTwiddles p.last p.k) (fun j => samples[j.val])
  let output : GaussianDyadicInput d := ⟨p.exponent,
    fun i => fourth.values[(Fin.ofNat (2^p.k) i.val).val].1,
    fun i => fourth.values[(Fin.ofNat (2^p.k) i.val).val].2⟩
  let logRun : StrictFiniteLogRun p.k := ⟨p.first,first,defects,logs,logValues⟩
  let halfRun : StrictFiniteHalfRun p.k := ⟨p.log,p.half,logRun,second,bins,third⟩
  ⟨p.precisions,halfRun,samples,fourth,output⟩

private theorem retained_prepared_eq (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d)
    (hfit : d+1≤2^p.k) : retainedPrepared d p input = retainedReference d p input := by
  simp only [retainedPrepared,retainedReference,gaussianScanNatAdd,
    retained_positive_fft,retained_negative_fft,retained_source_values,
    gaussian_defect_live_previous,gaussianScanIntToNat,strictFiniteRetainedLogArray,
    Vector.map_map,Function.comp_def,gaussian_binary_half_value,retained_exp_values,
    retained_extract_input _ _ _ _ hfit,generalFloorIntegerSamples]

private theorem retained_reference_eq (d u t : ℕ) (input : GaussianDyadicArray d) :
    retainedReference d (strictFiniteRetainedPlanReference d u t) input =
      strictFiniteFourierRun d (strictGramUniformGrid d u (t+2)) u
        (t+(d+1).size+4) (gaussianArrayInput input) := by
  simp only [retainedReference,strictFiniteRetainedPlanReference,strictFiniteFourierRun,
    strictFiniteHalfRun,strictFiniteLogRun,gaussianOptimizedPrecisions,gaussianFFTPrecision,
    generalFloorIntegerSamples,GaussianParameterValues.precisions,Nat.two_mul]

private theorem retained_prepared_transport (d : ℕ) (p q : GaussianParameterValues)
    (input : GaussianDyadicArray d) (h : p=q) :
    HEq (retainedPrepared d p input) (retainedPrepared d q input) := by
  cases h
  rfl

/-- Exact full numerical record, including live-log return records and all FFT counters. -/
theorem strict_finite_retained_core_erasure (d u t : ℕ) (input : GaussianDyadicArray d) :
    HEq (strictFiniteRetainedRun d u t input).previous
      (strictFiniteFourierRun d (strictGramUniformGrid d u (t+2)) u
        (t+(d+1).size+4) (gaussianArrayInput input)) := by
  change HEq (retainedPrepared d (strictFiniteRetainedPlan d u t).value input) _
  have h := retained_prepared_transport d _ _ input (strict_finite_retained_plan_value d u t)
  have hg := strict_gram_uniform_grid_size d u (t+2)
  have hfit : d+1≤2^(strictGramUniformGrid d u (t+2)) := by omega
  have he := retained_prepared_eq d (strictFiniteRetainedPlanReference d u t) input hfit
  exact h.trans (he.trans (retained_reference_eq d u t input)).heq

private theorem retained_output_projection (d k l : ℕ) (x : StrictFiniteFourierRun d k)
    (y : StrictFiniteFourierRun d l) (hk : k=l) (h : HEq x y) : x.output=y.output := by
  subst l
  exact congrArg StrictFiniteFourierRun.output (eq_of_heq h)

/-- The same extracted vector is sealed, never materialized by another producer. -/
theorem strict_finite_retained_array_erasure (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictFiniteRetainedRun d u t input).output =
      strictFiniteOutput d u t (gaussianArrayInput input) := by
  have hseal : (strictFiniteRetainedRun d u t input).output =
      gaussianArrayMaterialize (strictFiniteRetainedRun d u t input).previous.output := by
    dsimp only [strictFiniteRetainedRun]
    rw [(gaussian_boundary_seal_certificate _ _).1,gaussian_array_materialize_input]
  have hk : (strictFiniteRetainedPlan d u t).value.k = strictGramUniformGrid d u (t+2) :=
    congrArg GaussianParameterValues.k (strict_finite_retained_plan_value d u t)
  rw [hseal,retained_output_projection _ _ _ _ _ hk (strict_finite_retained_core_erasure d u t input)]
  rfl

/-- G506: full data erasure and all seventeen retained entries from this execution. -/
theorem strict_finite_retained_execution_certificate : ∀ (d u t : ℕ) (input : GaussianDyadicArray d),
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  let r := strictFiniteRetainedRun d u t input
  r.plan = strictFiniteRetainedPlan d u t ∧
  HEq r.previous (strictFiniteFourierRun d k u v (gaussianArrayInput input)) ∧
  r.output = strictFiniteOutput d u t (gaussianArrayInput input) ∧
  r.ledger.previous = r.previous ∧ r.entries.length = 17 ∧
  r.entries.sum = r.ledger.retainedCharge := by
  intro d u t input
  refine ⟨rfl,strict_finite_retained_core_erasure d u t input,
    strict_finite_retained_array_erasure d u t input,rfl,rfl,?_⟩
  dsimp only [strictFiniteRetainedRun]
  simp only [List.sum_cons,List.sum_nil]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

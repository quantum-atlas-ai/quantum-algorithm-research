import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioPlan
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedErasure
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpComplexLifetime
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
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


private def paidRatioPrepared (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : StrictFiniteRatioRun d p.k :=
  let k := p.k
  let count := (2:ℕ)^k
  let firstDen := (2:ℕ)^p.first
  let logDen := (2:ℕ)^p.log
  let halfDen := (2:ℕ)^p.half
  let sampleScale := gaussianScanNatAdd p.first p.last
  let lastDen := (2:ℕ)^sampleScale.value
  let logScale := gaussianScanNatAdd p.first p.first
  let splitBound := gaussianScanNatAdd p.s 2
  let dc := (2:ℤ)^logScale.value
  let source := gaussianBinarySourceArray d p.first input
  let table1 := gaussianTableExpStorage p.first k
  let table2 := gaussianTableExpStorage p.log k
  let table3 := gaussianTableExpStorage p.half k
  let table4 := gaussianTableExpStorage sampleScale.value k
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
  let negativeRuns := thirdData.values.map paidFiniteRatioNegConj
  let negativeValues := negativeRuns.map (fun x => x.value)
  let samples := gaussianExpLiveSplitArray p.half splitBound.value p.last negativeValues
  let control := samples.previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  let split := exp.previous
  let productRuns := Vector.ofFn (fun j : Fin (2^k) =>
    gaussianScanComplexMulLive firstData.values[j.val] split.values[j.val])
  let productValues := productRuns.map (fun x => x.previous.value)
  let fourth := gaussianFFTPrimitiveLive lastDen k table4.previous.previous.previous productValues
  let fourthData := fourth.previous.previous.binary.run
  let extracted := gaussianBinaryExtract d k p.exponent fourthData.values
  let logRun : StrictFiniteLogRun k := ⟨p.first,firstData,defects,logs.1,logValues⟩
  let halfRun : StrictFiniteHalfRun k := ⟨p.log,p.half,logRun,secondData,bins.values,thirdData⟩
  let previous : StrictFiniteRatioRun d k :=
    ⟨p.last,sampleScale.value,halfRun,split.values,productValues,fourthData,extracted.output⟩
  previous

private def referenceHalf (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : StrictFiniteHalfRun p.k :=
  let first := generalFloorIntegerSamples d p.k p.first (gaussianDirectTwiddles p.first p.k)
    (gaussianShortShiftReencode (gaussianArrayInput input) p.first)
  let defects := first.values.map (gaussianBinaryDefectCore 1 ((2:ℤ)^(p.first+p.first)))
  let logs := defects.map (fun x => gaussianIntegerLogLive (p.first+p.first) x.value.toNat p.log)
  let logValues := logs.map (fun x => x.previous.value.value)
  let second := gaussianDyadicFFT p.log p.k (gaussianDirectTwiddles p.log p.k) (fun j => logValues[j.val])
  let bins := gaussianHalfBins p.k second.values
  let third := gaussianDyadicPositiveFFT p.half p.k (gaussianDirectTwiddles p.half p.k) (fun j => bins[j.val])
  let logRun : StrictFiniteLogRun p.k := ⟨p.first,first,defects,logs,logValues⟩
  ⟨p.log,p.half,logRun,second,bins,third⟩


private theorem paid_ratio_extract_array (d k E : ℕ) (xs : Vector GaussianDyadicScalar (2^k)) (hfit : d+1≤2^k) :
    (gaussianBinaryExtract d k E xs).output =
      (⟨E,Vector.ofFn (fun i : Fin (d+1) => xs[(Fin.ofNat (2^k) i.val).val])⟩ : GaussianDyadicArray d) := by
  rw [(gaussian_binary_extract_certificate d k E xs hfit).1]
  rfl

private theorem paid_ratio_product_values (k : ℕ) (xs ys : Vector GaussianDyadicScalar (2^k)) :
    (Vector.ofFn (fun j : Fin (2^k) => gaussianScanComplexMulLive xs[j.val] ys[j.val])).map (fun x => x.previous.value) =
      Vector.ofFn (fun j : Fin (2^k) => gaussianIntegerMul xs[j.val] ys[j.val]) := by
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_map,Vector.getElem_ofFn,gaussian_scan_complex_mul_live_previous,gaussian_scan_complex_mul_value]

private def paidRatioReference (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : StrictFiniteRatioRun d p.k :=
  let half := referenceHalf d p input
  let es := half.third.values.map (fun x => gaussianSplitExp p.half (strictFiniteRatioNegConj x) (p.s+2) p.last)
  let xs := Vector.ofFn (fun j : Fin (2^p.k) => gaussianIntegerMul half.logRun.first.values[j.val] es[j.val])
  let last := gaussianDyadicFFT (p.first+p.last) p.k (gaussianDirectTwiddles (p.first+p.last) p.k) (fun j => xs[j.val])
  let out : GaussianDyadicArray d := ⟨p.exponent,Vector.ofFn (fun i : Fin (d+1) => last.values[(Fin.ofNat (2^p.k) i.val).val])⟩
  ⟨p.last,p.first+p.last,half,es,xs,last,out⟩

private theorem paid_ratio_prepared_eq (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d)
    (hfit : d+1≤2^p.k) : paidRatioPrepared d p input=paidRatioReference d p input := by
  simp only [paidRatioPrepared,paidRatioReference,referenceHalf,gaussianScanNatAdd,
    retained_positive_fft,retained_negative_fft,retained_source_values,gaussian_defect_live_previous,
    gaussianScanIntToNat,strictFiniteRetainedLogArray,Vector.map_map,Function.comp_def,
    gaussian_binary_half_value,retained_exp_values,paid_ratio_product_values,
    paidFiniteRatioNegConj,gaussianScanIntSub,zero_sub,strictFiniteRatioNegConj,
    paid_ratio_extract_array _ _ _ _ hfit,generalFloorIntegerSamples]

private theorem paid_ratio_exp_precision_shift (k u v : ℕ) :
    strictFiniteRatioExpPrecision k u v=(gaussianOptimizedPrecisions k u (v+2*(u+1)+4)).last := by
  dsimp only [strictFiniteRatioExpPrecision,gaussianOptimizedPrecisions,gaussianFFTPrecision]
  omega

private theorem paid_ratio_reference_eq (d u t : ℕ) (input : GaussianDyadicArray d) :
    paidRatioReference d (paidFiniteRatioPlanReference d u t) input =
      strictFiniteRatioRun d (strictFiniteRatioGrid d u t) u (t+2) (gaussianArrayInput input) := by
  simp only [paidRatioReference,referenceHalf,paidFiniteRatioPlanReference,strictFiniteRatioRun,
    paid_ratio_exp_precision_shift,strictFiniteHalfRun,strictFiniteLogRun,
    gaussianOptimizedPrecisions,gaussianFFTPrecision,generalFloorIntegerSamples,Nat.two_mul]

private theorem paid_ratio_prepared_transport (d : ℕ) (p q : GaussianParameterValues) (input : GaussianDyadicArray d) (h : p=q) :
    HEq (paidRatioPrepared d p input) (paidRatioPrepared d q input) := by
  cases h
  rfl

theorem paid_finite_ratio_core_erasure (d u t : ℕ) (input : GaussianDyadicArray d) :
    HEq (paidFiniteRatioRun d u t input).previous
      (strictFiniteRatioRun d (strictFiniteRatioGrid d u t) u (t+2) (gaussianArrayInput input)) := by
  change HEq (paidRatioPrepared d (paidFiniteRatioPlan d u t).value input) _
  have ht := paid_ratio_prepared_transport d _ _ input (paid_finite_ratio_plan_value d u t)
  have hg := strict_gram_dyadic_grid_size d u (t+u+10)
  have hfit : d+1≤2^(strictFiniteRatioGrid d u t) := by change d+1≤2^(strictGramDyadicGrid d u (t+u+10)); omega
  have hp := paid_ratio_prepared_eq d (paidFiniteRatioPlanReference d u t) input hfit
  exact ht.trans (hp.trans (paid_ratio_reference_eq d u t input)).heq

private theorem paid_ratio_output_projection (d k l : ℕ) (x : StrictFiniteRatioRun d k) (y : StrictFiniteRatioRun d l)
    (hk : k=l) (h : HEq x y) : x.output=y.output := by
  subst l
  exact congrArg StrictFiniteRatioRun.output (eq_of_heq h)

theorem paid_finite_ratio_array_erasure (d u t : ℕ) (input : GaussianDyadicArray d) :
    (paidFiniteRatioRun d u t input).output=strictFiniteRatioOutput d u t (gaussianArrayInput input) := by
  have hseal : (paidFiniteRatioRun d u t input).output=(paidFiniteRatioRun d u t input).previous.output := by
    dsimp only [paidFiniteRatioRun]
    exact (gaussian_boundary_seal_certificate _ _).1
  have hk : (paidFiniteRatioPlan d u t).value.k=strictFiniteRatioGrid d u t :=
    congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  exact hseal.trans (paid_ratio_output_projection d _ _ _ _ hk (paid_finite_ratio_core_erasure d u t input))

/-- G531: the original full finite ratio, produced by its own paid execution. -/
theorem paid_finite_ratio_execution_certificate : ∀ (d u t : ℕ) (input : GaussianDyadicArray d),
  let r := paidFiniteRatioRun d u t input
  r.plan.value=paidFiniteRatioPlanReference d u t ∧
  HEq r.previous (strictFiniteRatioRun d (strictFiniteRatioGrid d u t) u (t+2) (gaussianArrayInput input)) ∧
  r.output=strictFiniteRatioOutput d u t (gaussianArrayInput input) ∧
  r.ledger.previous=r.previous ∧ r.entries.length=19 ∧ r.entries.sum=r.ledger.retainedCharge := by
  intro d u t input
  refine ⟨paid_finite_ratio_plan_value d u t,paid_finite_ratio_core_erasure d u t input,
    paid_finite_ratio_array_erasure d u t input,rfl,rfl,?_⟩
  simp only [paidFiniteRatioRun,List.sum_cons,List.sum_nil]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

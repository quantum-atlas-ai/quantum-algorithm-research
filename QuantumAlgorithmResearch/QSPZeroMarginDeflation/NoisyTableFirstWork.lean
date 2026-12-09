import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableFirstLog
set_option backward.isDefEq.respectTransparency false
/-! # Source conversion and the actual first FFT's recursive integer work

The first WHOLE control record is identified before charging its binary and
structural scans. Raw source and generated-table bounds supply the recursive
integer audit; a returned-sample norm alone would not do so. These are supplied-
input source/one-FFT scopes, not all four FFTs, table/setup generation, heap or
host Lean/GMP/GC execution costs.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem first_work_stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous=gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]

/-- WHOLE actual first record, preserving both numerical and structural fees.
No table/source accuracy, positivity or observed-unit-norm premise is assumed. -/
theorem table_exp_prepared_first_record (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
      if h : j.val<d+1 then source[j.val]'h else (0,0))
    (tableExpPreparedStages d p source).first=
      gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins := by
  dsimp only [tableExpPreparedStages]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [first_work_stored_table,gaussian_boundary_pad_values,
    gaussian_fft_primitive_positive_previous,gaussian_fft_lifetime_positive_previous]

/-- Both source and first record belong to the same retained execution.
This is a proof erasure, not a second producer used to supply a fee. -/
theorem table_exp_retained_first_source (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let source := gaussianBinarySourceArray d p.first input
    let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
      if h : j.val<d+1 then source.values[j.val]'h else (0,0))
    w.previous.previous.1.2.1=source ∧
      (tableExpRetainedStages d t input).first=
        gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins := by
  dsimp only
  refine ⟨rfl,?_⟩
  rw [table_exp_retained_stages_value]
  exact table_exp_prepared_first_record d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values

private theorem noisy_source_raw_bound (d a : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ1 : δ≤1) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ) :
    ∀ i : Fin (d+1), GaussianScalarBound (gaussianBinarySourceArray d a input).values[i.val] (2^(a+2)) := by
  let pw := gaussianDyadicDecode (gaussianArrayInput input)
  have hw : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pw).eval z‖≤2 := by
    intro z hz
    have he := general_input_circle_error d (fun i : Fin (d+1) => P.coeff i.val) pw z hz
    rw [general_floor_input_of_coefficients d P hdegree] at he
    have hdist := he.trans hnoise
    rw [norm_sub_rev] at hdist
    have hh := norm_le_norm_sub_add ((generalFloorInput pw).eval z) (P.eval z)
    linarith [hP z hz]
  intro i
  have hc := general_floor_input_coefficient_bound_of_bound d pw 2 (by norm_num) hw i
  have he : ‖gaussianScalarDecode a (gaussianShortShiftReencode (gaussianArrayInput input) a i)-pw i‖≤2/(2:ℝ)^a :=
    gaussian_optimized_reencode_error d a (gaussianArrayInput input) i
  have hsmall : (2:ℝ)/2^a≤2 := by
    simpa only [div_one] using div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
      (by norm_num : (0:ℝ)<1) (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : (1:ℝ)≤2^a)
  have hx : ‖gaussianScalarDecode a (gaussianShortShiftReencode (gaussianArrayInput input) a i)‖≤(4:ℝ) := by
    have hh := norm_le_norm_sub_add
      (gaussianScalarDecode a (gaussianShortShiftReencode (gaussianArrayInput input) a i)) (pw i)
    linarith
  have hnum := gaussian_scalar_numerator_bound a 4 (gaussianShortShiftReencode (gaussianArrayInput input) a i) hx
  rw [gaussian_binary_source_array_value]
  simpa only [Vector.getElem_ofFn,GaussianScalarBound,show (2:ℕ)^(a+2)=2^a*4 by rw [pow_add];norm_num] using hnum

private theorem noisy_first_recursive_bound (a k : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBound xs[j.val] (2^(a+2))) :
    let W := 2*a+2*k+5
    GaussianFFTIntegerBounded ((2:ℤ)^a) k (gaussianDirectTwiddles a k)
      (fun j => gaussianScalarConj xs[j.val]) (2^W-1) ∧
    (gaussianFFTControlPositive (2^a) k (gaussianFFTDirectStorage a k) xs).binary.charge+
      (gaussianFFTControlPositive (2^a) k (gaussianFFTDirectStorage a k) xs).controlCharge≤
        16384*(k+1)*2^k*(W+k+2)^2 := by
  let W := 2*a+2*k+5
  have hconj : ∀ j : Fin (2^k), GaussianScalarBound (gaussianScalarConj xs[j.val]) (2^(a+2)) := by
    intro j
    exact gaussian_scalar_bound_conj _ _ (hx j)
  have hraw : GaussianFFTIntegerBounded ((2:ℤ)^a) k (gaussianDirectTwiddles a k)
      (fun j => gaussianScalarConj xs[j.val]) (2^W-1) := by
    have h := gaussian_shared_fft_integer_bits a k (2^(a+2)) (gaussianDirectTwiddles a k)
      (fun j => gaussianScalarConj xs[j.val]) (one_le_pow₀ (by decide : (1:ℕ)≤2)) hconj
      (fun l j => (gaussian_direct_twiddles_error a k l j).2)
    simpa only [Nat.size_pow,show a+2+1=a+3 by omega,
      show a+2*k+(a+3)+2=W by dsimp [W];omega] using h
  have hstored : GaussianFFTIntegerBounded ((2^a:ℕ):ℤ) k
      (gaussianFFTTableRead (gaussianFFTDirectStorage a k))
      (fun j => gaussianScalarConj xs[j.val]) (2^W-1) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,(gaussian_fft_direct_storage_correct a k).2] using hraw
  exact ⟨hraw,(gaussian_fft_control_certificate (2^a) k W (gaussianFFTDirectStorage a k) xs
    (gaussian_fft_direct_storage_correct a k).1).2 hstored⟩

/-- The same actual source and first FFT have a raw recursive audit and
component fee bounds. Initial denominator/table construction, padding and the
other three FFT/control calls remain outside this source/one-FFT conclusion. -/
theorem table_exp_noisy_first_work (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (_hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let source := gaussianBinarySourceArray d p.first input
    let stages := tableExpRetainedStages d t input
    let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
      if h : j.val<d+1 then source.values[j.val]'h else (0,0))
    let W := 2*p.first+2*p.k+5
    w.previous.previous.1.2.1=source ∧
    stages.first=gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins ∧
    source.values=Vector.ofFn (gaussianShortShiftReencode (gaussianArrayInput input) p.first) ∧
    (∀ i : Fin (d+1), GaussianScalarBound source.values[i.val] (2^(p.first+2))) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBound (gaussianScalarConj bins[j.val]) (2^(p.first+2))) ∧
    (∀ (l : Fin p.k) (j : Fin (2^l.val)), GaussianScalarBound (gaussianDirectTwiddles p.first p.k l j) (2^p.first)) ∧
    GaussianFFTIntegerBounded ((2:ℤ)^p.first) p.k (gaussianDirectTwiddles p.first p.k)
      (fun j => gaussianScalarConj bins[j.val]) (2^W-1) ∧
    source.charge≤8192*(gaussianArrayPayload input+p.first+8)^2 ∧
    stages.first.binary.charge+stages.first.controlCharge≤16384*(p.k+1)*2^p.k*(W+p.k+2)^2 ∧
    source.charge+stages.first.binary.charge+stages.first.controlCharge≤
      8192*(gaussianArrayPayload input+p.first+8)^2+16384*(p.k+1)*2^p.k*(W+p.k+2)^2 := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let source := gaussianBinarySourceArray d p.first input
  let stages := tableExpRetainedStages d t input
  let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
    if h : j.val<d+1 then source.values[j.val]'h else (0,0))
  let W := 2*p.first+2*p.k+5
  have hδ1 : δ≤1 := hbudget.trans (by
    simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : (1:ℝ)≤2^(p.s+p.log+7)))
  have hs := noisy_source_raw_bound d p.first input P δ hδ1 hdegree hP hnoise
  have hb : ∀ j : Fin (2^p.k), GaussianScalarBound bins[j.val] (2^(p.first+2)) := by
    intro j
    dsimp only [bins]
    simp only [Vector.getElem_ofFn]
    split_ifs with hj
    · exact hs ⟨j.val,hj⟩
    · simp [GaussianScalarBound]
  have hraw := noisy_first_recursive_bound p.first p.k bins hb
  have hrecords := table_exp_retained_first_source d t input
  have hfirst : stages.first=gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins := hrecords.2
  have hfeeEq : stages.first.binary.charge+stages.first.controlCharge=
      (gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins).binary.charge+
        (gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins).controlCharge :=
    congrArg (fun r : GaussianFFTControlRun p.k => r.binary.charge+r.controlCharge) hfirst
  have hfee : stages.first.binary.charge+stages.first.controlCharge≤16384*(p.k+1)*2^p.k*(W+p.k+2)^2 :=
    hfeeEq.trans_le hraw.2
  have hsource := gaussian_binary_source_array_certificate d p.first input
  refine ⟨hrecords.1,hfirst,hsource.1,hs,?_,?_,hraw.1,hsource.2,hfee,?_⟩
  · intro j
    exact gaussian_scalar_bound_conj _ _ (hb j)
  · intro l j
    exact (gaussian_direct_twiddles_error p.first p.k l j).2
  · exact (Nat.add_assoc _ _ _).trans_le (Nat.add_le_add hsource.2 hfee)

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

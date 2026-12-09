import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpRetained
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralInputAccuracy
set_option backward.isDefEq.respectTransparency false
/-! # Noisy finite input through the same first FFT and finite log

The precision selector and integer program are unchanged. Its unused guard bit
pays half the sample tolerance; coefficient noise pays the other half. The
original polynomial remains the benchmark. No observed-word unit norm, accurate
sample/table callback, rescaling or runtime rejection is supplied by a caller.
Only the first FFT/defect/log prefix is certified, not the final complement or
an extension of the complete retained resource certificate to noisy words.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The existing selector already reserves one more bit than its old bound
uses. This strengthens the budget, not the executable precision. -/
theorem gaussian_fft_precision_half_budget (k B r : ℕ) :
    let a := gaussianFFTPrecision k B r
    (3:ℝ)^k*(2/(2:ℝ)^a+(k:ℝ)*((B:ℝ)+1)*(2/(2:ℝ)^a))≤1/(2:ℝ)^(r+1) := by
  let a := gaussianFFTPrecision k B r
  have h3 : (3:ℕ)^k≤2^(2*k) := by
    calc
      _ ≤ ((2:ℕ)^2)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = _ := by rw [←pow_mul]
  have hc : 1+k*(B+1)≤(k+1)*(B+1) := by nlinarith
  have hsize : (k+1)*(B+1)≤2^(k+1).size*2^(B+1).size :=
    Nat.mul_le_mul (Nat.lt_size_self (k+1)).le (Nat.lt_size_self (B+1)).le
  have hm := Nat.mul_le_mul h3 (hc.trans hsize)
  have hnum : 2*(3:ℕ)^k*(1+k*(B+1))*2^(r+1)≤2^a := by
    calc
      _ = 2*(3^k*(1+k*(B+1)))*2^(r+1) := by ring
      _ ≤ 2*(2^(2*k)*(2^(k+1).size*2^(B+1).size))*2^(r+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)
      _ = 2^a := by simp only [a,gaussianFFTPrecision,pow_add,pow_one];ring
  have hr : 2*(3:ℝ)^k*(1+(k:ℝ)*((B:ℝ)+1))*(2:ℝ)^(r+1)≤(2:ℝ)^a := by
    exact_mod_cast hnum
  calc
    _ = (2*(3:ℝ)^k*(1+(k:ℝ)*((B:ℝ)+1)))/(2:ℝ)^a := by ring
    _ ≤ 1/(2:ℝ)^(r+1) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hr)

/-- Raising the proof's coefficient cap from one to two does not change even
one integer word in the selected precision. -/
theorem noisy_first_precision_cap_eq (k r : ℕ) :
    gaussianFFTPrecision k 2 r=gaussianFFTPrecision k 1 r := by
  simp [gaussianFFTPrecision,show (2:ℕ).size=2 by decide,show (3:ℕ).size=2 by decide]

/-- Generated tables and actual finite reencoding supply all local accuracy.
Noise is transported AFTER the numerical FFT, so it is not amplified by 3^k. -/
theorem noisy_word_first_samples (d k r : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (_hδ : 0≤δ) (hδ1 : δ≤1)
    (hfit : d+1≤2^k) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ) :
    let a := gaussianFFTPrecision k 1 r
    let first := generalFloorIntegerSamples d k a (gaussianDirectTwiddles a k)
      (gaussianShortShiftReencode (gaussianArrayInput input) a)
    ∀ j : Fin (2^k),
      let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
      ‖gaussianScalarDecode a first.values[j.val]-P.eval z‖≤δ+1/(2:ℝ)^(r+1) := by
  dsimp only
  let a := gaussianFFTPrecision k 1 r
  let pw := gaussianDyadicDecode (gaussianArrayInput input)
  let x := gaussianShortShiftReencode (gaussianArrayInput input) a
  let bins : Fin (2^k) → GaussianDyadicScalar :=
    fun j => if h : j.val<d+1 then x ⟨j.val,h⟩ else (0,0)
  have heval (z : ℂ) (hz : ‖z‖=1) : ‖P.eval z-(generalFloorInput pw).eval z‖≤δ := by
    have he := general_input_circle_error d (fun i : Fin (d+1) => P.coeff i.val) pw z hz
    rw [general_floor_input_of_coefficients d P hdegree] at he
    exact he.trans hnoise
  have hw2 : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pw).eval z‖≤2 := by
    intro z hz
    have he := heval z hz
    rw [norm_sub_rev] at he
    have hn := norm_le_norm_sub_add ((generalFloorInput pw).eval z) (P.eval z)
    linarith [hP z hz]
  have hf : ∀ i : Fin (2^k), ‖generalFloorInputBins pw k i‖≤(2:ℝ) := by
    intro i
    unfold generalFloorInputBins
    split_ifs with hi
    · exact general_floor_input_coefficient_bound_of_bound d pw 2 (by norm_num) hw2 ⟨i.val,hi⟩
    · simp
  have hx : ∀ i : Fin (2^k), ‖gaussianScalarDecode a (bins i)-generalFloorInputBins pw k i‖≤2/(2:ℝ)^a := by
    intro i
    dsimp only [bins,generalFloorInputBins]
    split_ifs with hi
    · exact gaussian_optimized_reencode_error d a (gaussianArrayInput input) ⟨i.val,hi⟩
    · simp only [gaussian_scalar_decode_real,Int.cast_zero,zero_div,Complex.ofReal_zero,sub_self,norm_zero]
      positivity
  intro j
  let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
  have hz : ‖z‖=1 := by dsimp [z];rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
  have ha : 1≤a := by dsimp [a,gaussianFFTPrecision];omega
  have hfft := gaussian_dyadic_positive_fft_error a k (gaussianDirectTwiddles a k)
    bins (generalFloorInputBins pw k) 2 (2/(2:ℝ)^a) ha (by norm_num) (by positivity)
    hf hx (fun l j => (gaussian_direct_twiddles_error a k l j).1) j
  have hbudget := gaussian_fft_precision_half_budget k 2 r
  rw [noisy_first_precision_cap_eq] at hbudget
  have he := hfft.trans hbudget
  change ‖gaussianScalarDecode a
    (generalFloorIntegerSamples d k a (gaussianDirectTwiddles a k) x).values[j.val]-
    (generalFloorRun pw 0 k).inputSamples j‖≤_ at he
  rw [general_floor_input_samples d k pw hfit j] at he
  have hpw := heval z hz
  rw [norm_sub_rev] at hpw
  calc
    _ ≤ ‖gaussianScalarDecode a
        (generalFloorIntegerSamples d k a (gaussianDirectTwiddles a k) x).values[j.val]-
          (generalFloorInput pw).eval z‖+‖(generalFloorInput pw).eval z-P.eval z‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (gaussianScalarDecode a (generalFloorIntegerSamples d k a (gaussianDirectTwiddles a k) x).values[j.val])
        ((generalFloorInput pw).eval z) (P.eval z)
    _ ≤ 1/(2:ℝ)^(r+1)+δ := add_le_add he hpw
    _ = _ := by ring

/-- Structural view of the four FFT records from ONE actual live-table run.
This does not execute an older producer to supply values or charges. -/
def tableExpPreparedStages (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) : GaussianFFTControlStages d p.k :=
  let r := (generalFloorPreparedTableExpRun d p source).previous.previous.previous.previous.previous
  r.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages

private theorem noisy_stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous=gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]

/-- The actual returned first FFT equals the generated-table integer kernel.
All table/source identities here are exact, not supplied accuracy hypotheses. -/
theorem table_exp_prepared_first_value (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    (tableExpPreparedStages d p source).first.binary.run=
      generalFloorIntegerSamples d p.k p.first (gaussianDirectTwiddles p.first p.k)
        (fun i => source[i.val]) := by
  dsimp only [tableExpPreparedStages]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [noisy_stored_table,gaussian_boundary_pad_values,gaussian_fft_primitive_positive_previous,
    gaussian_fft_lifetime_positive_previous,gaussian_fft_control_positive_value,
    (gaussian_fft_direct_storage_correct _ _).2,gaussian_binary_positive_value,
    Nat.cast_pow,Nat.cast_ofNat,gaussian_shared_positive_fft_eq,Vector.getElem_ofFn,generalFloorIntegerSamples]

/-- The finite log values obtained from the SAME returned first FFT are
exactly the values fed to this run's second FFT. They are not a separately
stored input vector or an oracle. This identity needs no positivity premise. -/
theorem table_exp_prepared_second_value (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let stages := tableExpPreparedStages d p source
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    stages.second.binary.run=gaussianDyadicFFT p.log p.k (gaussianDirectTwiddles p.log p.k)
      (fun j => logs[j.val]) := by
  dsimp only
  rw [table_exp_prepared_first_value]
  dsimp only [tableExpPreparedStages]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [noisy_stored_table,gaussian_boundary_pad_values,
    gaussian_fft_primitive_positive_previous,gaussian_fft_primitive_previous,
    gaussian_fft_lifetime_positive_previous,gaussian_fft_lifetime_previous,
    gaussian_fft_control_positive_value,gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2,gaussian_binary_positive_value,gaussian_binary_fft_value,
    Nat.cast_pow,Nat.cast_ofNat,gaussian_shared_positive_fft_eq,gaussian_shared_fft_eq,
    gaussian_scan_log_array_values,gaussian_counted_integer_log_value,
    gaussianBinaryDefectSetup,gaussian_binary_defect_core_value,gaussianScanIntToNat,
    Vector.getElem_ofFn,Vector.getElem_map,Vector.map_map,Function.comp_def,generalFloorIntegerSamples]

/-- The unchanged optimized first precision and an explicit input-noise
budget certify the SAME integer defect and finite log against the true P.
Only this prefix is certified; no later FFT or final complement is inferred. -/
theorem noisy_word_first_log (d k s v : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hfit : d+1≤2^k)
    (hdegree : P.natDegree≤d) (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^(s+(gaussianOptimizedPrecisions k s v).log+7)) :
    let prec := gaussianOptimizedPrecisions k s v
    let first := generalFloorIntegerSamples d k prec.first (gaussianDirectTwiddles prec.first k)
      (gaussianShortShiftReencode (gaussianArrayInput input) prec.first)
    let logs := first.values.map (fun x =>
      gaussianDyadicLog (2*prec.first+s) (gaussianIntegerDefect prec.first s x).toNat prec.log)
    ∀ j : Fin (2^k),
      let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
      let D := gaussianIntegerDefect prec.first s first.values[j.val]
      ‖gaussianScalarDecode prec.first first.values[j.val]-P.eval z‖≤1/(2:ℝ)^(s+prec.log+6) ∧
      0<D ∧ (D.toNat:ℤ)=D ∧ (1/(2:ℝ)^s)/2≤(D:ℝ)/(2:ℝ)^(2*prec.first+s) ∧
      ‖gaussianScalarDecode prec.log logs[j.val]-
        ((Real.log (1+1/(2:ℝ)^s-‖P.eval z‖^2):ℝ):ℂ)‖≤2/(2:ℝ)^prec.log := by
  dsimp only
  let prec := gaussianOptimizedPrecisions k s v
  let r := s+prec.log+6
  have hδ1 : δ≤1 := hbudget.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hb : δ≤1/(2:ℝ)^(r+1) := by
    simpa only [r,show s+prec.log+6+1=s+prec.log+7 by omega] using hbudget
  have ha : prec.first=gaussianFFTPrecision k 1 r := rfl
  have hhalf : 1/(2:ℝ)^(r+1)+1/(2:ℝ)^(r+1)=1/(2:ℝ)^r := by
    rw [pow_succ]
    field_simp
    norm_num
  have hsum : δ+1/(2:ℝ)^(r+1)≤1/(2:ℝ)^r := by linarith
  intro j
  let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
  have hz : ‖z‖=1 := by dsimp [z];rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
  have he := (noisy_word_first_samples d k r input P δ hδ hδ1 hfit hdegree hP hnoise j).trans hsum
  rw [←ha] at he
  let u := (generalFloorIntegerSamples d k prec.first (gaussianDirectTwiddles prec.first k)
    (gaussianShortShiftReencode (gaussianArrayInput input) prec.first)).values[j.val]
  have hlog := gaussian_integer_log_of_sample prec.first s prec.log u (P.eval z) (hP z hz) he
  have hcoarse : ‖gaussianScalarDecode prec.first u-P.eval z‖≤1/(2:ℝ)^(s+4) :=
    he.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by dsimp [r];omega)))
  have hp := gaussian_integer_defect_positive prec.first s u (P.eval z) (hP z hz) hcoarse
  exact ⟨he,hlog.1,Int.toNat_of_nonneg hlog.1.le,hp.2.1,by simpa only [Vector.getElem_map] using hlog.2⟩

/-- Structural projection from the retained table execution's own prepared
record. No old producer is used to recover the first or second FFT. -/
def tableExpRetainedStages (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianFFTControlStages d (gramCauchyDegreePlan d t).value.k :=
  let w := tableExpRetainedRun d t input
  let prep := w.previous.previous.1
  let view := prep.2.2.previous.previous.previous.previous
  view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages

theorem table_exp_retained_stages_value (d t : ℕ) (input : GaussianDyadicArray d) :
    tableExpRetainedStages d t input=tableExpPreparedStages d (gramCauchyDegreePlan d t).value
      (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values := rfl

/-- The complete ACTUAL first/defect/toNat/log-to-second dataflow on noisy
finite words. The source noise must meet THIS fixed run's log precision.
No observed-word unit bound, accurate intermediate or free table is assumed.
Only structural seventeen-entry coverage is retained unconditionally here;
old full-output/resource bounds are NOT imported under weakened hypotheses. -/
theorem table_exp_noisy_first_log (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let first := stages.first.binary.run
    let logs := first.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    p.s=t+5 ∧ p.precisions=gaussianOptimizedPrecisions p.k p.s p.v ∧
    first=generalFloorIntegerSamples d p.k p.first (gaussianDirectTwiddles p.first p.k)
      (gaussianShortShiftReencode (gaussianArrayInput input) p.first) ∧
    stages.second.binary.run=gaussianDyadicFFT p.log p.k (gaussianDirectTwiddles p.log p.k)
      (fun j => logs[j.val]) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ j : Fin (2^p.k),
      let z := (Complex.exp ((2*Real.pi/(2^p.k:ℕ):ℝ)*Complex.I))^j.val
      let D := gaussianIntegerDefect p.first p.s first.values[j.val]
      ‖gaussianScalarDecode p.first first.values[j.val]-P.eval z‖≤1/(2:ℝ)^(p.s+p.log+6) ∧
      0<D ∧ (D.toNat:ℤ)=D ∧ (1/(2:ℝ)^p.s)/2≤(D:ℝ)/(2:ℝ)^(2*p.first+p.s) ∧
      ‖gaussianScalarDecode p.log logs[j.val]-
        ((Real.log (1+1/(2:ℝ)^p.s-‖P.eval z‖^2):ℝ):ℂ)‖≤2/(2:ℝ)^p.log := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  have hs : p.s=t+5 := by dsimp only [p];rw [(gram_cauchy_degree_plan_values d t).2.1];rfl
  have hp : p.precisions=gaussianOptimizedPrecisions p.k p.s p.v := by
    dsimp only [p]
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    rfl
  have hfirst : stages.first.binary.run=
      generalFloorIntegerSamples d p.k p.first (gaussianDirectTwiddles p.first p.k)
        (gaussianShortShiftReencode (gaussianArrayInput input) p.first) := by
    dsimp only [stages,p]
    rw [table_exp_retained_stages_value,table_exp_prepared_first_value,gaussian_binary_source_array_value]
    simp only [Vector.getElem_ofFn]
  have hsecond := table_exp_prepared_second_value d p (gaussianBinarySourceArray d p.first input).values
  rw [←table_exp_retained_stages_value] at hsecond
  refine ⟨hs,hp,hfirst,hsecond,table_exp_retained_coverage d t input,?_⟩
  have hb : δ≤1/(2:ℝ)^(p.s+(gaussianOptimizedPrecisions p.k p.s p.v).log+7) := by
    rw [←hp]
    exact hbudget
  have h := noisy_word_first_log d p.k p.s p.v input P δ hδ (degree_exp_grid_fit d t) hdegree hP hnoise hb
  rw [←hp] at h
  simpa only [GaussianParameterValues.precisions,←hfirst] using h

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

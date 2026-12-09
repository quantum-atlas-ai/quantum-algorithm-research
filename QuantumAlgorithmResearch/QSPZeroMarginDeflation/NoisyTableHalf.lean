import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableFirstLog
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual noisy second FFT, exact half projection and third FFT

The already proved finite-log error is consumed internally. No old source-to-
true-coefficient two-ulp premise or caller half-accuracy certificate is used.
All references are the original P's floored log, not the noisy word polynomial.
Only these numeric stages and structural coverage are extended here.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem noisy_half_stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous=gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]

/-- The third FFT consumes the SAME second FFT's exact half-bin values.
The half vector is a body-local feed, not an invented returned field. -/
theorem table_exp_prepared_third_value (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let stages := tableExpPreparedStages d p source
    stages.third.binary.run=gaussianDyadicPositiveFFT p.half p.k (gaussianDirectTwiddles p.half p.k)
      (fun j => (gaussianHalfBins p.k stages.second.binary.run.values)[j.val]) := by
  dsimp only
  rw [table_exp_prepared_second_value,table_exp_prepared_first_value]
  dsimp only [tableExpPreparedStages]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [noisy_half_stored_table,gaussian_boundary_pad_values,
    gaussian_fft_primitive_positive_previous,gaussian_fft_primitive_previous,
    gaussian_fft_lifetime_positive_previous,gaussian_fft_lifetime_previous,
    gaussian_fft_control_positive_value,gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2,gaussian_binary_positive_value,gaussian_binary_fft_value,
    Nat.cast_pow,Nat.cast_ofNat,gaussian_shared_positive_fft_eq,gaussian_shared_fft_eq,
    gaussian_scan_log_array_values,gaussian_counted_integer_log_value,
    gaussianBinaryDefectSetup,gaussian_binary_defect_core_value,gaussian_binary_half_value,gaussianScanIntToNat,
    Vector.getElem_ofFn,Vector.getElem_map,Vector.map_map,Function.comp_def,generalFloorIntegerSamples]

/-- The actual retained second/half/third prefix on all compatible original P.
The fixed source-noise budget is exactly the first/log contract's budget.
No observed-word unit norm or accurate half output is a caller premise. -/
theorem table_exp_noisy_half (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let U := p.last+2*(p.s+1)+3
    let R := gaussianFFTPrecision p.k (p.s+1) U
    let L := generalFloorLogReference p.k p.s (fun i : Fin (d+1) => P.coeff i.val)
    let coeff := (radixTwoNormalisedFourier p.k L).1
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    p.log=gaussianFFTPrecision p.k (p.s+1) R ∧ p.half=p.log+p.k+1 ∧
    stages.third.binary.run=gaussianDyadicPositiveFFT p.half p.k (gaussianDirectTwiddles p.half p.k)
      (fun j => bins[j.val]) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ j : Fin (2^p.k),
      ‖gaussianScalarDecode (p.log+p.k) stages.second.binary.run.values[j.val]-coeff j‖≤1/(2:ℝ)^(R+p.k) ∧
      gaussianScalarDecode p.half bins[j.val]=
        gaussianHalfReference p.k (fun i => gaussianScalarDecode (p.log+p.k) stages.second.binary.run.values[i.val]) j ∧
      ‖gaussianScalarDecode p.half bins[j.val]-gaussianHalfReference p.k coeff j‖≤1/(2:ℝ)^(R+p.k) ∧
      ‖gaussianScalarDecode p.half stages.third.binary.run.values[j.val]-(sampleHalfProjectionRun p.k L).1 j‖≤1/(2:ℝ)^U ∧
      |(gaussianScalarDecode p.half stages.third.binary.run.values[j.val]).re|≤(p.s:ℝ)+2 := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let U := p.last+2*(p.s+1)+3
  let R := gaussianFFTPrecision p.k (p.s+1) U
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  let L := generalFloorLogReference p.k p.s pt
  let coeff := (radixTwoNormalisedFourier p.k L).1
  let bins := gaussianHalfBins p.k stages.second.binary.run.values
  let f := gaussianHalfReference p.k coeff
  let D : ℝ := 2/(2:ℝ)^R
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by
    simpa only [hpoly] using hP
  obtain ⟨hs,hprec,hfirst,hsecond,hcoverage,hlogs⟩ :=
    table_exp_noisy_first_log d t input P δ hδ hdegree hP hnoise hbudget
  have hb : p.log=gaussianFFTPrecision p.k (p.s+1) R := by
    dsimp only [R,U,p]
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    rfl
  have hc : p.half=p.log+p.k+1 := by
    dsimp only [p]
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    rfl
  have hthird := table_exp_prepared_third_value d p (gaussianBinarySourceArray d p.first input).values
  rw [←table_exp_retained_stages_value] at hthird
  let logs := stages.first.binary.run.values.map (fun x =>
    gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
  have hsecondValue : stages.second.binary.run=gaussianDyadicFFT p.log p.k
      (gaussianDirectTwiddles p.log p.k) (fun j => logs[j.val]) := hsecond
  have hL : ∀ j, ‖L j‖≤((p.s+1:ℕ):ℝ) := gaussian_floor_log_reference_bound d p.k p.s pt hpt
  have hlog : ∀ j : Fin (2^p.k), ‖gaussianScalarDecode p.log logs[j.val]-L j‖≤2/(2:ℝ)^p.log := by
    intro j
    have he := (hlogs j).2.2.2.2
    simpa only [L,generalFloorLogReference,hpoly] using he
  have hsecondError : ∀ j : Fin (2^p.k),
      ‖gaussianScalarDecode (p.log+p.k) stages.second.binary.run.values[j.val]-coeff j‖≤1/(2:ℝ)^(R+p.k) := by
    intro j
    have he := (gaussian_dyadic_fft_precision p.k (p.s+1) R
      (gaussianDirectTwiddles p.log p.k) (fun i => logs[i.val]) L)
    rw [←hb] at he
    have ht (l : Fin p.k) (i : Fin (2^l.val)) := (gaussian_direct_twiddles_error p.log p.k l i).1
    have hx := (he hL hlog ht j).2.2
    rw [hsecondValue]
    exact hx
  have hcb : R≤p.half := by
    rw [hc,hb]
    dsimp only [R,U]
    unfold gaussianFFTPrecision
    omega
  have hc1 : 1≤p.half := by rw [hc];omega
  have hlocal : 2/(2:ℝ)^p.half≤D := gaussian_round_budget_mono R p.half hcb
  have hprev : 1/(2:ℝ)^(R+p.k)≤D := by
    calc
      _ ≤ 1/(2:ℝ)^R := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) (by positivity)
  have hhalfExact (j : Fin (2^p.k)) : gaussianScalarDecode p.half bins[j.val]=
      gaussianHalfReference p.k (fun i => gaussianScalarDecode (p.log+p.k) stages.second.binary.run.values[i.val]) j := by
    rw [hc]
    exact gaussian_half_bins_exact (p.log+p.k) p.k stages.second.binary.run.values j
  have hhalfError (j : Fin (2^p.k)) : ‖gaussianScalarDecode p.half bins[j.val]-f j‖≤1/(2:ℝ)^(R+p.k) := by
    rw [hhalfExact]
    exact gaussian_half_reference_error p.k _ coeff _ (by positivity) hsecondError j
  have hf : ∀ j, ‖f j‖≤((p.s+1:ℕ):ℝ) :=
    gaussian_half_reference_norm p.k coeff (p.s+1:ℕ) (by positivity)
      (gaussian_normalised_fft_norm p.k L (p.s+1:ℕ) hL)
  have hthirdError : ∀ j : Fin (2^p.k),
      ‖gaussianScalarDecode p.half stages.third.binary.run.values[j.val]-(sampleHalfProjectionRun p.k L).1 j‖≤1/(2:ℝ)^U := by
    intro j
    rw [hthird]
    have he := gaussian_dyadic_positive_fft_error p.half p.k (gaussianDirectTwiddles p.half p.k)
      (fun i => bins[i.val]) f (p.s+1:ℕ) D hc1 (by positivity) (by dsimp [D];positivity)
      hf (fun i => (hhalfError i).trans hprev) (fun l i => (gaussian_direct_twiddles_error p.half p.k l i).1) j
    apply he.trans
    calc
      _ ≤ (3:ℝ)^p.k*(D+(p.k:ℝ)*(((p.s+1:ℕ):ℝ)+1)*D) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (le_refl D) (mul_le_mul_of_nonneg_left hlocal (by positivity))
      _ ≤ _ := gaussian_fft_precision_budget p.k (p.s+1) U
  refine ⟨hb,hc,hthird,hcoverage,?_⟩
  intro j
  have hreal := gaussian_real_abs_transfer _ _ ((p.s:ℝ)+1) _
    (gaussian_floor_half_real_bound d p.k p.s pt hpt j) (hthirdError j)
  have hE : 1/(2:ℝ)^U≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  exact ⟨hsecondError j,hhalfExact j,hhalfError j,hthirdError j,by linarith⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

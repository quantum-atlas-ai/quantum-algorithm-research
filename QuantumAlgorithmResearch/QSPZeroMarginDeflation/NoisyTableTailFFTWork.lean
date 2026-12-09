import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableExp
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableFirstWork
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual second/third/fourth FFT records and recursive work

Negative log FFT, positive half-bin FFT and negative exponential FFT retain
whole control records before fee transport. Producer, table/setup/padding and
whole-window costs remain separate from the three call scopes.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem tail_work_stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous=gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]

/-- Whole actual negative second call. The log vector is this execution's
same first/defect/toNat/log value feed, not an accurate-vector assumption. -/
theorem table_exp_prepared_second_record (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let stages := tableExpPreparedStages d p source
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    stages.second=gaussianFFTControl (2^p.log) p.k (gaussianFFTDirectStorage p.log p.k) logs := by
  dsimp only
  rw [table_exp_prepared_first_value]
  dsimp only [tableExpPreparedStages]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [tail_work_stored_table,gaussian_boundary_pad_values,
    gaussian_fft_primitive_positive_previous,gaussian_fft_primitive_previous,
    gaussian_fft_lifetime_positive_previous,gaussian_fft_lifetime_previous,
    gaussian_fft_control_positive_value,(gaussian_fft_direct_storage_correct _ _).2,
    gaussian_binary_positive_value,Nat.cast_pow,Nat.cast_ofNat,gaussian_shared_positive_fft_eq,
    gaussian_scan_log_array_values,gaussian_counted_integer_log_value,
    gaussianBinaryDefectSetup,gaussian_binary_defect_core_value,gaussianScanIntToNat,
    Vector.getElem_ofFn,Vector.map_map,Function.comp_def,generalFloorIntegerSamples]

/-- Whole positive third call, on the same second output's exact half bins. -/
theorem table_exp_prepared_third_record (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let stages := tableExpPreparedStages d p source
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    stages.third=gaussianFFTControlPositive (2^p.half) p.k (gaussianFFTDirectStorage p.half p.k) bins := by
  dsimp only
  rw [table_exp_prepared_second_value,table_exp_prepared_first_value]
  dsimp only [tableExpPreparedStages]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [tail_work_stored_table,gaussian_boundary_pad_values,
    gaussian_fft_primitive_positive_previous,gaussian_fft_primitive_previous,
    gaussian_fft_lifetime_positive_previous,gaussian_fft_lifetime_previous,
    gaussian_fft_control_positive_value,gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2,gaussian_binary_positive_value,gaussian_binary_fft_value,
    Nat.cast_pow,Nat.cast_ofNat,gaussian_shared_positive_fft_eq,gaussian_shared_fft_eq,
    gaussian_scan_log_array_values,gaussian_counted_integer_log_value,
    gaussianBinaryDefectSetup,gaussian_binary_defect_core_value,gaussian_binary_half_value,gaussianScanIntToNat,
    Vector.getElem_ofFn,Vector.getElem_map,Vector.map_map,Function.comp_def,generalFloorIntegerSamples]

/-- Whole negative fourth call on the SAME LIVE array's actual returned
values. A scalar value identity simplifies the proof, not the runtime feed. -/
theorem table_exp_prepared_fourth_record (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let stages := tableExpPreparedStages d p source
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    stages.fourth=gaussianFFTControl (2^p.last) p.k (gaussianFFTDirectStorage p.last p.k) values := by
  dsimp only
  rw [table_exp_setup_split_bound,table_exp_live_split_values]
  rw [table_exp_prepared_third_value,table_exp_prepared_second_value,table_exp_prepared_first_value]
  dsimp only [tableExpPreparedStages]
  rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
  simp only [tail_work_stored_table,gaussian_boundary_pad_values,
    gaussian_fft_primitive_positive_previous,gaussian_fft_primitive_previous,
    gaussian_fft_lifetime_positive_previous,gaussian_fft_lifetime_previous,
    gaussian_fft_control_positive_value,gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2,gaussian_binary_positive_value,gaussian_binary_fft_value,
    Nat.cast_pow,Nat.cast_ofNat,gaussian_shared_positive_fft_eq,gaussian_shared_fft_eq,
    gaussian_controlled_split_array_previous,gaussian_assembly_split_array_previous,
    gaussian_reduction_split_array_previous,gaussian_pi_split_array_previous,
    gaussian_extended_split_array_previous,gaussian_loop_scan_split_array_values,
    gaussian_optimized_split_core_value,
    gaussian_scan_log_array_values,gaussian_counted_integer_log_value,
    gaussianBinaryDefectSetup,gaussian_binary_defect_core_value,gaussian_binary_half_value,gaussianScanIntToNat,
    Vector.getElem_ofFn,Vector.getElem_map,Vector.map_map,Function.comp_def,generalFloorIntegerSamples]

/-- Three whole retained control records on this execution's actual feeds. -/
theorem table_exp_retained_tail_records (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    stages.second=gaussianFFTControl (2^p.log) p.k (gaussianFFTDirectStorage p.log p.k) logs ∧
    stages.third=gaussianFFTControlPositive (2^p.half) p.k (gaussianFFTDirectStorage p.half p.k) bins ∧
    stages.fourth=gaussianFFTControl (2^p.last) p.k (gaussianFFTDirectStorage p.last p.k) values := by
  dsimp only
  rw [table_exp_retained_stages_value]
  exact ⟨table_exp_prepared_second_record d _ _,table_exp_prepared_third_record d _ _,
    table_exp_prepared_fourth_record d _ _⟩

private theorem tail_round_le (m n : ℕ) : (m : ℝ) / (2 : ℝ) ^ n ≤ (m : ℝ) := by
  simpa only [div_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))
    (by norm_num : (0 : ℝ) < 1) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ n)

private theorem tail_raw_nat (a B : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x‖≤(B:ℝ)) : GaussianScalarBound x (2^(a+B)) := by
  have hn := gaussian_scalar_numerator_bound a B x hx
  have hp : (2:ℕ)^a*B≤2^(a+B) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le : B≤2^B)
  exact ⟨hn.1.trans hp,hn.2.trans hp⟩

private theorem tail_raw_power (a r : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x‖≤(2:ℝ)^r) : GaussianScalarBound x (2^(a+r)) := by
  have hn := gaussian_scalar_numerator_bound a (2^r) x (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hx)
  simpa only [GaussianScalarBound,pow_add] using hn

private theorem tail_log_raw (b s : ℕ) (x : GaussianDyadicScalar) (y : ℂ)
    (hy : ‖y‖≤((s+1:ℕ):ℝ)) (he : ‖gaussianScalarDecode b x-y‖≤2/(2:ℝ)^b) :
    GaussianScalarBound x (2^(b+s+3)) := by
  have hx : ‖gaussianScalarDecode b x‖≤((s+3:ℕ):ℝ) := by
    have hh := norm_le_norm_sub_add (gaussianScalarDecode b x) y
    have hr := tail_round_le 2 b
    norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hy ⊢
    linarith
  simpa only [Nat.add_assoc] using tail_raw_nat b (s+3) x hx

private theorem tail_half_raw (c s q : ℕ) (x : GaussianDyadicScalar) (y : ℂ)
    (hy : ‖y‖≤((s+1:ℕ):ℝ)) (he : ‖gaussianScalarDecode c x-y‖≤1/(2:ℝ)^q) :
    GaussianScalarBound x (2^(c+s+2)) := by
  have hx : ‖gaussianScalarDecode c x‖≤((s+2:ℕ):ℝ) := by
    have hh := norm_le_norm_sub_add (gaussianScalarDecode c x) y
    have hr := tail_round_le 1 q
    norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hy hr ⊢
    linarith
  simpa only [Nat.add_assoc] using tail_raw_nat c (s+2) x hx

private theorem tail_exp_raw (a s : ℕ) (x : GaussianDyadicScalar) (y : ℂ)
    (hy : ‖y‖≤(2:ℝ)^(2*(s+1))) (he : ‖gaussianScalarDecode a x-y‖≤3/(2:ℝ)^a) :
    GaussianScalarBound x (2^(a+2*s+3)) := by
  have hM : (4:ℝ)≤2^(2*(s+1)) := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 2≤2*(s+1) by omega)
  have hx : ‖gaussianScalarDecode a x‖≤(2:ℝ)^(2*s+3) := by
    have hh := norm_le_norm_sub_add (gaussianScalarDecode a x) y
    have hr := tail_round_le 3 a
    rw [show 2*s+3=2*(s+1)+1 by omega,pow_succ]
    norm_num only [Nat.cast_ofNat] at hr
    linarith
  simpa only [Nat.add_assoc] using tail_raw_power a (2*s+3) x hx

private theorem tail_fft_raw (a k r W : ℕ) (hW : a+2*k+r+3=W)
    (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBound xs[j.val] (2^r)) :
    GaussianFFTIntegerBounded ((2:ℤ)^a) k (gaussianDirectTwiddles a k)
      (fun j => xs[j.val]) (2^W-1) := by
  have h := gaussian_shared_fft_integer_bits a k (2^r) (gaussianDirectTwiddles a k)
    (fun j => xs[j.val]) (one_le_pow₀ (by decide : (1:ℕ)≤2)) hx
    (fun l j => (gaussian_direct_twiddles_error a k l j).2)
  have hs : a+2*k+(2^r:ℕ).size+2=W := by rw [Nat.size_pow];omega
  simpa only [hs] using h

private theorem tail_fft_both (a k r W : ℕ) (hW : a+2*k+r+3=W)
    (xs : Vector GaussianDyadicScalar (2^k))
    (hx : ∀ j : Fin (2^k), GaussianScalarBound xs[j.val] (2^r)) :
    (GaussianFFTIntegerBounded ((2:ℤ)^a) k (gaussianDirectTwiddles a k)
      (fun j => xs[j.val]) (2^W-1) ∧
      (gaussianFFTControl (2^a) k (gaussianFFTDirectStorage a k) xs).binary.charge+
        (gaussianFFTControl (2^a) k (gaussianFFTDirectStorage a k) xs).controlCharge≤16384*(k+1)*2^k*(W+k+2)^2) ∧
    (GaussianFFTIntegerBounded ((2:ℤ)^a) k (gaussianDirectTwiddles a k)
      (fun j => gaussianScalarConj xs[j.val]) (2^W-1) ∧
      (gaussianFFTControlPositive (2^a) k (gaussianFFTDirectStorage a k) xs).binary.charge+
        (gaussianFFTControlPositive (2^a) k (gaussianFFTDirectStorage a k) xs).controlCharge≤16384*(k+1)*2^k*(W+k+2)^2) := by
  have hn := tail_fft_raw a k r W hW xs hx
  have hp0 := tail_fft_raw a k r W hW (xs.map gaussianScalarConj)
    (by intro j;simpa only [Vector.getElem_map] using gaussian_scalar_bound_conj _ _ (hx j))
  have hp : GaussianFFTIntegerBounded ((2:ℤ)^a) k (gaussianDirectTwiddles a k)
      (fun j => gaussianScalarConj xs[j.val]) (2^W-1) := by simpa only [Vector.getElem_map] using hp0
  have hnStored : GaussianFFTIntegerBounded ((2^a:ℕ):ℤ) k
      (gaussianFFTTableRead (gaussianFFTDirectStorage a k)) (fun j => xs[j.val]) (2^W-1) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,(gaussian_fft_direct_storage_correct a k).2] using hn
  have hpStored : GaussianFFTIntegerBounded ((2^a:ℕ):ℤ) k
      (gaussianFFTTableRead (gaussianFFTDirectStorage a k)) (fun j => gaussianScalarConj xs[j.val]) (2^W-1) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,(gaussian_fft_direct_storage_correct a k).2] using hp
  have hcert := gaussian_fft_control_certificate (2^a) k W (gaussianFFTDirectStorage a k) xs
    (gaussian_fft_direct_storage_correct a k).1
  exact ⟨⟨hn,hcert.1 hnStored⟩,⟨hp,hcert.2 hpStored⟩⟩

private theorem tail_actual_log_raw (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    ∀ j : Fin (2^p.k), GaussianScalarBound logs[j.val] (2^(p.log+p.s+3)) := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let logs := stages.first.binary.run.values.map (fun x =>
    gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  let L := generalFloorLogReference p.k p.s pt
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by simpa only [hpoly] using hP
  have hL : ∀ j, ‖L j‖≤((p.s+1:ℕ):ℝ) := gaussian_floor_log_reference_bound d p.k p.s pt hpt
  obtain ⟨_hs,_hp,_hfirst,_hsecond,_hcov,hlog⟩ := table_exp_noisy_first_log d t input P δ hδ hdegree hP hnoise hbudget
  intro j
  have he : ‖gaussianScalarDecode p.log logs[j.val]-L j‖≤2/(2:ℝ)^p.log := by
    simpa only [L,generalFloorLogReference,hpoly] using (hlog j).2.2.2.2
  exact tail_log_raw p.log p.s logs[j.val] (L j) (hL j) he

private theorem tail_actual_half_raw (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    p.half=p.log+p.k+1 ∧
      ∀ j : Fin (2^p.k), GaussianScalarBound bins[j.val] (2^(p.half+p.s+2)) := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let bins := gaussianHalfBins p.k stages.second.binary.run.values
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  let L := generalFloorLogReference p.k p.s pt
  let coeff := (radixTwoNormalisedFourier p.k L).1
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by simpa only [hpoly] using hP
  have hL : ∀ j, ‖L j‖≤((p.s+1:ℕ):ℝ) := gaussian_floor_log_reference_bound d p.k p.s pt hpt
  obtain ⟨_hb,hc,_hthird,_hcov,hhalf⟩ := table_exp_noisy_half d t input P δ hδ hdegree hP hnoise hbudget
  refine ⟨hc,?_⟩
  intro j
  have hf : ‖gaussianHalfReference p.k coeff j‖≤((p.s+1:ℕ):ℝ) :=
    gaussian_half_reference_norm p.k coeff (p.s+1:ℕ) (by positivity)
      (gaussian_normalised_fft_norm p.k L (p.s+1:ℕ) hL) j
  exact tail_half_raw p.half p.s _ bins[j.val] (gaussianHalfReference p.k coeff j) hf ((hhalf j).2.2.1)

private theorem tail_actual_exp_raw (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    ∀ j : Fin (2^p.k), GaussianScalarBound values[j.val] (2^(p.last+2*p.s+3)) := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let setup := (gaussianOuterSetupLifetime p).previous.value
  let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
  let values := samples.previous.previous.previous.previous.previous.previous.values
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  let L := generalFloorLogReference p.k p.s pt
  let f := fun j => Complex.exp ((sampleHalfProjectionRun p.k L).1 j)
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by simpa only [hpoly] using hP
  obtain ⟨_hB,_hMap,_hfourth,_hLast,_hOut,_hcov,hexp⟩ := table_exp_noisy_exp_fourier d t input P δ hδ hdegree hP hnoise hbudget
  intro j
  have hf : ‖f j‖≤(2:ℝ)^(2*(p.s+1)) := by
    dsimp only [f]
    rw [Complex.norm_exp]
    calc
      _ ≤ Real.exp ((p.s+1:ℕ):ℝ) := Real.exp_le_exp.mpr
        ((le_abs_self _).trans (by simpa only [Nat.cast_add,Nat.cast_one] using
          gaussian_floor_half_real_bound d p.k p.s pt hpt j))
      _ ≤ _ := gaussian_exp_nat_real_bound (p.s+1)
  exact tail_exp_raw p.last p.s values[j.val] (f j) hf ((hexp j).1)

/-- Three actual FFT calls have raw inputs, full recursive audits and whole
binary+control charges. Input producers (logs/half-bins/live-exp), table/setup,
padding, other ledger components and whole-program peaks are NOT included. -/
theorem table_exp_noisy_tail_fft_work (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    let W₂ := 2*p.log+2*p.k+p.s+6
    let W₃ := 2*p.half+2*p.k+p.s+5
    let W₄ := 2*p.last+2*p.k+2*p.s+6
    p.half=p.log+p.k+1 ∧
    (stages.second=gaussianFFTControl (2^p.log) p.k (gaussianFFTDirectStorage p.log p.k) logs ∧
      stages.third=gaussianFFTControlPositive (2^p.half) p.k (gaussianFFTDirectStorage p.half p.k) bins ∧
      stages.fourth=gaussianFFTControl (2^p.last) p.k (gaussianFFTDirectStorage p.last p.k) values) ∧
    ((∀ j : Fin (2^p.k), GaussianScalarBound logs[j.val] (2^(p.log+p.s+3))) ∧
      GaussianFFTIntegerBounded ((2:ℤ)^p.log) p.k (gaussianDirectTwiddles p.log p.k)
        (fun j => logs[j.val]) (2^W₂-1) ∧
      stages.second.binary.charge+stages.second.controlCharge≤16384*(p.k+1)*2^p.k*(W₂+p.k+2)^2) ∧
    ((∀ j : Fin (2^p.k), GaussianScalarBound bins[j.val] (2^(p.half+p.s+2))) ∧
      GaussianFFTIntegerBounded ((2:ℤ)^p.half) p.k (gaussianDirectTwiddles p.half p.k)
        (fun j => gaussianScalarConj bins[j.val]) (2^W₃-1) ∧
      stages.third.binary.charge+stages.third.controlCharge≤16384*(p.k+1)*2^p.k*(W₃+p.k+2)^2) ∧
    ((∀ j : Fin (2^p.k), GaussianScalarBound values[j.val] (2^(p.last+2*p.s+3))) ∧
      GaussianFFTIntegerBounded ((2:ℤ)^p.last) p.k (gaussianDirectTwiddles p.last p.k)
        (fun j => values[j.val]) (2^W₄-1) ∧
      stages.fourth.binary.charge+stages.fourth.controlCharge≤16384*(p.k+1)*2^p.k*(W₄+p.k+2)^2) := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let logs := stages.first.binary.run.values.map (fun x =>
    gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
  let bins := gaussianHalfBins p.k stages.second.binary.run.values
  let setup := (gaussianOuterSetupLifetime p).previous.value
  let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
  let values := samples.previous.previous.previous.previous.previous.previous.values
  let W₂ := 2*p.log+2*p.k+p.s+6
  let W₃ := 2*p.half+2*p.k+p.s+5
  let W₄ := 2*p.last+2*p.k+2*p.s+6
  have hraw₂ : ∀ j : Fin (2^p.k), GaussianScalarBound logs[j.val] (2^(p.log+p.s+3)) :=
    tail_actual_log_raw d t input P δ hδ hdegree hP hnoise hbudget
  obtain ⟨hc,hraw₃⟩ := tail_actual_half_raw d t input P δ hδ hdegree hP hnoise hbudget
  have hraw₄ : ∀ j : Fin (2^p.k), GaussianScalarBound values[j.val] (2^(p.last+2*p.s+3)) :=
    tail_actual_exp_raw d t input P δ hδ hdegree hP hnoise hbudget
  have work₂ := (tail_fft_both p.log p.k (p.log+p.s+3) W₂ (by dsimp [W₂];omega) logs hraw₂).1
  have work₃ := (tail_fft_both p.half p.k (p.half+p.s+2) W₃ (by dsimp [W₃];omega) bins hraw₃).2
  have work₄ := (tail_fft_both p.last p.k (p.last+2*p.s+3) W₄ (by dsimp [W₄];omega) values hraw₄).1
  have hrecords := table_exp_retained_tail_records d t input
  have fee₂ := congrArg (fun r : GaussianFFTControlRun p.k => r.binary.charge+r.controlCharge) hrecords.1
  have fee₃ := congrArg (fun r : GaussianFFTControlRun p.k => r.binary.charge+r.controlCharge) hrecords.2.1
  have fee₄ := congrArg (fun r : GaussianFFTControlRun p.k => r.binary.charge+r.controlCharge) hrecords.2.2
  exact ⟨hc,hrecords,⟨hraw₂,work₂.1,fee₂.trans_le work₂.2⟩,
    ⟨hraw₃,work₃.1,fee₃.trans_le work₃.2⟩,⟨hraw₄,work₄.1,fee₄.trans_le work₄.2⟩⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

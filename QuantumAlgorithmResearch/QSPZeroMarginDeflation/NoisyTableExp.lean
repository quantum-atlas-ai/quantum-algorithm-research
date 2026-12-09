import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableHalf
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual live split-array values and the noisy fourth FFT

The same actual third words feed the live split array; its returned values
feed the same fourth FFT. All accuracy is derived from the original P and the
fixed source-noise budget, without an accurate exponential-vector callback.
The final coefficient extraction, continuous alias, residual and numerical
resource bounds are not inferred from these discrete-stage statements.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Exact returned values of the real live split-array, including empty input.
The scalar expression is a value identity, not a replacement producer. -/
theorem table_exp_live_split_values (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous.values=
      xs.map (fun x => gaussianSplitExp a x B b) := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous,gaussian_reduction_split_array_previous,
    gaussian_pi_split_array_previous,gaussian_extended_split_array_previous,
    gaussian_loop_scan_split_array_values]
  simp only [gaussian_optimized_split_core_value]

/-- The bound comes from this actual setup's returned word, not a new choice. -/
theorem table_exp_setup_split_bound (p : GaussianParameterValues) :
    (gaussianOuterSetupLifetime p).previous.value.splitBound=p.s+2 := by
  rw [gaussian_outer_setup_lifetime_previous,gaussian_outer_setup_scan_value]
  rfl

private theorem noisy_exp_stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous=gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous,gaussian_pi_fft_storage_previous]

/-- The actual fourth FFT receives the returned LIVE array's values on the
SAME third words, with the SAME actual setup bound. No accuracy is assumed.
These array values are body-local feed values, not an invented stored field. -/
theorem table_exp_prepared_fourth_value (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d+1)) :
    let stages := tableExpPreparedStages d p source
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    setup.splitBound=p.s+2 ∧
    values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x (p.s+2) p.last) ∧
    stages.fourth.binary.run=gaussianDyadicFFT p.last p.k (gaussianDirectTwiddles p.last p.k)
      (fun j => values[j.val]) := by
  dsimp only
  refine ⟨table_exp_setup_split_bound p,?_,?_⟩
  · rw [table_exp_setup_split_bound]
    exact table_exp_live_split_values p.half (p.s+2) p.last _
  · rw [table_exp_setup_split_bound,table_exp_live_split_values]
    rw [table_exp_prepared_third_value,table_exp_prepared_second_value,table_exp_prepared_first_value]
    dsimp only [tableExpPreparedStages]
    rw [table_exp_prepared_previous,degree_exp_prepared_setup,gaussian_prepared_setup_live_previous]
    dsimp only [generalFloorPreparedFFTPrimitiveRun,GaussianParameterValues.precisions]
    simp only [noisy_exp_stored_table,gaussian_boundary_pad_values,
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

private theorem noisy_exp_normalized_fft (k s v a : ℕ)
    (ha : a=gaussianFFTPrecision k (2^(2*(s+1))) v+1)
    (values : Vector GaussianDyadicScalar (2^k)) (f : Fin (2^k) → ℂ)
    (hf : ∀ j, ‖f j‖≤((2^(2*(s+1)):ℕ):ℝ))
    (he : ∀ j, ‖gaussianScalarDecode a values[j.val]-f j‖≤3/(2:ℝ)^a) :
    ∀ j : Fin (2^k),
      ‖gaussianScalarDecode (a+k) (gaussianDyadicFFT a k (gaussianDirectTwiddles a k)
        (fun i => values[i.val])).values[j.val]-(radixTwoNormalisedFourier k f).1 j‖≤1/(2:ℝ)^(v+k) := by
  let M := 2^(2*(s+1))
  let b₀ := gaussianFFTPrecision k M v
  have hab : a=b₀+1 := ha
  have hE (j : Fin (2^k)) : ‖gaussianScalarDecode a values[j.val]-f j‖≤2/(2:ℝ)^b₀ := by
    apply (he j).trans
    rw [ha,pow_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) b₀]
  have hd : 2/(2:ℝ)^a≤2/(2:ℝ)^b₀ := gaussian_round_budget_mono b₀ a (by omega)
  have hneg : ∀ j : Fin (2^k),
      ‖gaussianScalarDecode a (gaussianDyadicFFT a k (gaussianDirectTwiddles a k)
        (fun i => values[i.val])).values[j.val]-(radixTwoFourier k f).1 j‖≤1/(2:ℝ)^v := by
    intro j
    have hh := gaussian_dyadic_fft_error a k (gaussianDirectTwiddles a k)
      (fun i => values[i.val]) f M (2/(2:ℝ)^b₀) (by omega) (by positivity) (by positivity)
      hf hE (fun l i => (gaussian_direct_twiddles_error a k l i).1) j
    apply hh.trans
    calc
      _ ≤ (3:ℝ)^k*(2/(2:ℝ)^b₀+(k:ℝ)*((M:ℝ)+1)*(2/(2:ℝ)^b₀)) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hd
          (by positivity : 0≤(k:ℝ)*((M:ℝ)+1)))
      _ ≤ _ := gaussian_fft_precision_budget k M v
  intro j
  simpa only [pow_add,div_div] using gaussian_dyadic_normalised_fft_transport a k
    (gaussianDirectTwiddles a k) (fun i => values[i.val]) f (1/(2:ℝ)^v) hneg j

/-- Original-P accuracy of the actual live exponential feed and the actual
fourth normalized FFT. Source precision and runtime metadata are unchanged.
Only structural ledger coverage, not the old conditional numeric bill, is
carried here. The reference is discrete, not a continuous factor oracle. -/
theorem table_exp_noisy_exp_fourier (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    let L := generalFloorLogReference p.k p.s (fun i : Fin (d+1) => P.coeff i.val)
    let f : Fin (2^p.k) → ℂ := fun j => Complex.exp ((sampleHalfProjectionRun p.k L).1 j)
    let M := 2^(2*(p.s+1))
    let b₀ := gaussianFFTPrecision p.k M p.v
    setup.splitBound=p.s+2 ∧
    values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x (p.s+2) p.last) ∧
    stages.fourth.binary.run=gaussianDyadicFFT p.last p.k (gaussianDirectTwiddles p.last p.k)
      (fun j => values[j.val]) ∧
    p.last=b₀+1 ∧ p.exponent=p.last+p.k ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ j : Fin (2^p.k),
      ‖gaussianScalarDecode p.last values[j.val]-f j‖≤3/(2:ℝ)^p.last ∧
      ‖gaussianScalarDecode p.exponent stages.fourth.binary.run.values[j.val]-
        (radixTwoNormalisedFourier p.k f).1 j‖≤1/(2:ℝ)^(p.v+p.k) := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let setup := (gaussianOuterSetupLifetime p).previous.value
  let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
  let values := samples.previous.previous.previous.previous.previous.previous.values
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  let L := generalFloorLogReference p.k p.s pt
  let f : Fin (2^p.k) → ℂ := fun j => Complex.exp ((sampleHalfProjectionRun p.k L).1 j)
  let M := 2^(2*(p.s+1))
  let b₀ := gaussianFFTPrecision p.k M p.v
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by simpa only [hpoly] using hP
  obtain ⟨_hb,_hc,_hthird,hcoverage,hhalf⟩ := table_exp_noisy_half d t input P δ hδ hdegree hP hnoise hbudget
  have hvalues := table_exp_prepared_fourth_value d p (gaussianBinarySourceArray d p.first input).values
  rw [←table_exp_retained_stages_value] at hvalues
  have hlast : p.last=b₀+1 := by
    dsimp only [p,b₀,M]
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    dsimp only [gramCauchyDegreePlanValues,gaussianOptimizedPrecisions,gaussianFFTPrecision]
    rw [gaussian_size_pow_add_one _ (by omega)]
    omega
  have hout : p.exponent=p.last+p.k := by
    dsimp only [p]
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    rfl
  have hvalueMap : values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x (p.s+2) p.last) := hvalues.2.1
  have hfourth : stages.fourth.binary.run=gaussianDyadicFFT p.last p.k (gaussianDirectTwiddles p.last p.k)
      (fun j => values[j.val]) := hvalues.2.2
  have he : ∀ j : Fin (2^p.k), ‖gaussianScalarDecode p.last values[j.val]-f j‖≤3/(2:ℝ)^p.last := by
    intro j
    rw [hvalueMap,Vector.getElem_map]
    exact gaussian_split_exp_of_half_approx d p.k p.s p.half p.last pt hpt j _ ((hhalf j).2.2.2.1)
  have hf (j : Fin (2^p.k)) : ‖f j‖≤(M:ℝ) := by
    dsimp only [f]
    rw [Complex.norm_exp]
    calc
      _ ≤ Real.exp ((p.s+1:ℕ):ℝ) := Real.exp_le_exp.mpr
        ((le_abs_self _).trans (by simpa only [Nat.cast_add,Nat.cast_one] using
          gaussian_floor_half_real_bound d p.k p.s pt hpt j))
      _ ≤ _ := by simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using gaussian_exp_nat_real_bound (p.s+1)
  have hfourier := noisy_exp_normalized_fft p.k p.s p.v p.last hlast values f hf he
  refine ⟨hvalues.1,hvalueMap,hfourth,hlast,hout,hcoverage,?_⟩
  intro j
  refine ⟨he j,?_⟩
  rw [hout,hfourth]
  exact hfourier j

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableTailFFTWork
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitResources
set_option backward.isDefEq.respectTransparency false
/-! # Same third-output words and the exposed split-exp arithmetic work

The positive FFT's output conjugation preserves encoded numerator sizes. This
connects its recursive audit to the actual third output, not just its input
bins. Together with the actual real-part bound, it eliminates the imaginary
word-size parameter in split work. No operation ledger, primitive-internal
space, allocated trace or whole-producer fee follows from this word audit.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem split_positive_output_bits (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2^k))
    (h : GaussianFFTIntegerBounded (D:ℤ) k (gaussianFFTTableRead t)
      (fun j => gaussianScalarConj xs[j.val]) (2^W-1)) :
    ∀ j : Fin (2^k), GaussianScalarBits
      (gaussianFFTControlPositive D k t xs).binary.run.values[j.val] W := by
  intro j
  have ho := gaussian_fft_audit_output_bits (D:ℤ) k W (gaussianFFTTableRead t)
    (fun i => gaussianScalarConj xs[i.val]) h j
  rw [gaussian_fft_control_positive_value,gaussian_binary_positive_value]
  simpa only [gaussianSharedPositiveFFT,Vector.getElem_map,GaussianScalarBits,
    gaussianScalarConj,Int.natAbs_neg] using ho

/-- Both numerator bit sizes of THIS third positive FFT's actual output.
The recursive audit is on conjugated input bins; the output is not bounded
by directly reusing the bin-input cap or by assuming an imaginary part zero. -/
theorem table_exp_noisy_third_output_bits (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let W := 2*p.half+2*p.k+p.s+5
    ∀ j : Fin (2^p.k), GaussianScalarBits stages.third.binary.run.values[j.val] W := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let bins := gaussianHalfBins p.k stages.second.binary.run.values
  let W := 2*p.half+2*p.k+p.s+5
  have h := table_exp_noisy_tail_fft_work d t input P δ hδ hdegree hP hnoise hbudget
  have ha : GaussianFFTIntegerBounded ((2^p.half:ℕ):ℤ) p.k
      (gaussianFFTTableRead (gaussianFFTDirectStorage p.half p.k))
      (fun j => gaussianScalarConj bins[j.val]) (2^W-1) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,(gaussian_fft_direct_storage_correct p.half p.k).2]
      using h.2.2.2.1.2.1
  have hthird : stages.third=gaussianFFTControlPositive (2^p.half) p.k
      (gaussianFFTDirectStorage p.half p.k) bins := h.2.1.2.1
  have ho := split_positive_output_bits (2^p.half) p.k W (gaussianFFTDirectStorage p.half p.k) bins ha
  intro j
  have hv : stages.third.binary.run.values[j.val]=
      (gaussianFFTControlPositive (2^p.half) p.k (gaussianFFTDirectStorage p.half p.k) bins).binary.run.values[j.val] :=
    congrArg (fun r : GaussianFFTControlRun p.k => r.binary.run.values[j.val]) hthird
  exact hv.symm ▸ ho j

private theorem split_work_size_bound (c s b W : ℕ) (x : GaussianDyadicScalar)
    (hx : GaussianScalarBits x W) : gaussianSplitSize c (s+2) b x≤c+b+s+W+82 := by
  dsimp only [gaussianSplitSize]
  have hi := hx.2
  omega

private theorem split_work_parameter_bound (c s b W : ℕ) (x : GaussianDyadicScalar)
    (hx : GaussianScalarBits x W) (hr : |(gaussianScalarDecode c x).re|≤((s+2:ℕ):ℝ)) :
    GaussianSplitAllWorkBounded c x (s+2) b (65536*(c+b+s+W+82)^3) := by
  have h := gaussian_split_all_work_bits c (s+2) b x hr
  apply gaussian_split_all_work_mono c (s+2) b _ _ x h
  exact Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left (split_work_size_bound c s b W x hx) 3)

/-- Full exposed split arithmetic-data word audit on THIS actual third
output and setup bound. The LIVE array value readback identifies the same
producer/feed, not its fee. No split operation count or peak bound is claimed. -/
theorem table_exp_noisy_split_work (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    let W := 2*p.half+2*p.k+p.s+5
    let S := p.half+p.last+p.s+W+82
    p.half=p.log+p.k+1 ∧ setup.splitBound=p.s+2 ∧
    values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x setup.splitBound p.last) ∧
    ∀ j : Fin (2^p.k),
      let x := stages.third.binary.run.values[j.val]
      GaussianScalarBits x W ∧
      |(gaussianScalarDecode p.half x).re|≤((p.s+2:ℕ):ℝ) ∧
      gaussianSplitSize p.half setup.splitBound p.last x≤S ∧
      GaussianSplitAllWorkBounded p.half x setup.splitBound p.last (65536*S^3) := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let setup := (gaussianOuterSetupLifetime p).previous.value
  let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
  let values := samples.previous.previous.previous.previous.previous.previous.values
  let W := 2*p.half+2*p.k+p.s+5
  let S := p.half+p.last+p.s+W+82
  obtain ⟨_hb,hc,_hthird,_hcoverage,hhalf⟩ := table_exp_noisy_half d t input P δ hδ hdegree hP hnoise hbudget
  have hbits : ∀ j : Fin (2^p.k), GaussianScalarBits stages.third.binary.run.values[j.val] W :=
    table_exp_noisy_third_output_bits d t input P δ hδ hdegree hP hnoise hbudget
  have hsetup : setup.splitBound=p.s+2 := table_exp_setup_split_bound p
  have hvalues : values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x setup.splitBound p.last) :=
    table_exp_live_split_values p.half setup.splitBound p.last stages.third.binary.run.values
  refine ⟨hc,hsetup,hvalues,?_⟩
  intro j
  let x := stages.third.binary.run.values[j.val]
  have hr : |(gaussianScalarDecode p.half x).re|≤((p.s+2:ℕ):ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (hhalf j).2.2.2.2
  have hsize : gaussianSplitSize p.half setup.splitBound p.last x≤S := by
    rw [hsetup]
    exact split_work_size_bound p.half p.s p.last W x (hbits j)
  have hwork : GaussianSplitAllWorkBounded p.half x setup.splitBound p.last (65536*S^3) := by
    rw [hsetup]
    exact split_work_parameter_bound p.half p.s p.last W x (hbits j) hr
  exact ⟨hbits j,hr,hsize,hwork⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

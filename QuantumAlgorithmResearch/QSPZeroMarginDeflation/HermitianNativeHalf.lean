import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeLog
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # The same finite log words through two native half-spectrum transforms

The negative FFT is decoded at t+k, and exact integer half bins at t+k+1.
DC has half weight, Nyquist has full weight. The next positive FFT uses that
same latter precision. A rejected log run retains its prefix and runs neither
transform. These are linear-stage accuracy statements, not exp/tail residuals,
complete bit/live fees, automatic parameter selection or Python equivalence.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure HermitianNativeHalfData (k : ℕ) where
  coefficients : GaussianDyadicFFTRun k
  bins : Vector GaussianDyadicScalar (2^k)
  samples : GaussianDyadicFFTRun k

/-- Two actual transforms and exact integer half projection, with own tables. -/
def hermitianNativeHalfTransforms (t k : ℕ) (logs : Vector GaussianDyadicScalar (2^k)) :
    HermitianNativeHalfData k :=
  let coefficients := gaussianDyadicFFT t k (gaussianDirectTwiddles t k) (fun j => logs[j.val])
  let bins := gaussianHalfBins k coefficients.values
  let samples := gaussianDyadicPositiveFFT (t+k+1) k (gaussianDirectTwiddles (t+k+1) k)
    (fun j => bins[j.val])
  ⟨coefficients,bins,samples⟩

structure HermitianNativeHalfRun (k : ℕ) where
  logRun : HermitianNativeLogRun k
  projection : Option (HermitianNativeHalfData k)

def hermitianNativeHalfContinue (t k : ℕ) (logged : HermitianNativeLogRun k) :
    HermitianNativeHalfRun k :=
  ⟨logged, logged.logs.map (hermitianNativeHalfTransforms t k)⟩

/-- The caller supplies rational data, not accurate logarithms or coefficients. -/
def hermitianNativeHalf {n : ℕ} (b k t : ℕ) (a : Vector GaussianRat (n+1)) :
    HermitianNativeHalfRun k :=
  hermitianNativeHalfContinue t k (hermitianNativeLog b k t a)

structure NoisyProfileNativeHalfRun (k : ℕ) where
  source : NoisyContactProfileResult
  transform : HermitianNativeHalfRun k

/-- Continue THIS once-computed source/log run, not a recomputed source wrapper. -/
def noisyProfileNativeHalf (xs : List GaussianRat) (d m : ℕ) (κ B ρ : ℚ) (b k t : ℕ) :
    NoisyProfileNativeHalfRun k :=
  let logged := noisyProfileNativeLog xs d m κ B ρ b k t
  ⟨logged.source, hermitianNativeHalfContinue t k logged.transform⟩

noncomputable section

def hermitianNativeLogWindow (α β : ℝ) : ℝ := max |Real.log α| |Real.log β|

def hermitianNativeLogBudget (k b t : ℕ) (M α : ℝ) : ℝ :=
  2/(2:ℝ)^t+hermitianNativeSampleBudget k b M/(α-hermitianNativeSampleBudget k b M)

def hermitianNativeCoefficientBudget (k t : ℕ) (L η : ℝ) : ℝ :=
  ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k

def hermitianNativeHalfBudget (k t : ℕ) (L η : ℝ) : ℝ :=
  (3:ℝ)^k*(hermitianNativeCoefficientBudget k t L η+
    (k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))

/-- A positive input interval bounds the true real log, including values above 1. -/
private theorem log_window_bound (α β y : ℝ) (hα : 0<α) (hy : α≤y) (hβ : y≤β) :
    ‖((Real.log y:ℝ):ℂ)‖≤hermitianNativeLogWindow α β := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hlo := Real.log_le_log hα hy
  have hhi := Real.log_le_log (hα.trans_le hy) hβ
  have hleft : |Real.log α|≤hermitianNativeLogWindow α β := le_max_left _ _
  have hright : |Real.log β|≤hermitianNativeLogWindow α β := le_max_right _ _
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log α)], by linarith [le_abs_self (Real.log β)]⟩

private theorem half_transforms_error (k t : ℕ) (logs : Vector GaussianDyadicScalar (2^k))
    (f : Fin (2^k) → ℂ) (L η : ℝ) (ht : 1≤t) (hL : 0≤L) (hη : 0≤η)
    (hf : ∀ j, ‖f j‖≤L) (he : ∀ j, ‖gaussianScalarDecode t logs[j.val]-f j‖≤η) :
    let data := hermitianNativeHalfTransforms t k logs
    ∀ j : Fin (2^k),
      ‖gaussianScalarDecode (t+k) data.coefficients.values[j.val]-
        (radixTwoNormalisedFourier k f).1 j‖≤hermitianNativeCoefficientBudget k t L η ∧
      ‖gaussianScalarDecode (t+k+1) data.samples.values[j.val]-
        (sampleHalfProjectionRun k f).1 j‖≤hermitianNativeHalfBudget k t L η := by
  dsimp only
  let second := gaussianDyadicFFT t k (gaussianDirectTwiddles t k) (fun j => logs[j.val])
  let coeff := (radixTwoNormalisedFourier k f).1
  let D := hermitianNativeCoefficientBudget k t L η
  have hD : 0≤D := by dsimp [D,hermitianNativeCoefficientBudget]; positivity
  have hraw := gaussian_dyadic_fft_error t k (gaussianDirectTwiddles t k)
    (fun j => logs[j.val]) f L η ht hL hη hf he
    (fun l j => (gaussian_direct_twiddles_error t k l j).1)
  have hcoeff := gaussian_dyadic_normalised_fft_transport t k (gaussianDirectTwiddles t k)
    (fun j => logs[j.val]) f _ hraw
  have hbins (j : Fin (2^k)) :
      ‖gaussianScalarDecode (t+k+1) (gaussianHalfBins k second.values)[j.val]-
        gaussianHalfReference k coeff j‖≤D := by
    rw [gaussian_half_bins_exact]
    exact gaussian_half_reference_error k (fun i => gaussianScalarDecode (t+k) second.values[i.val])
      coeff D hD hcoeff j
  have hbound : ∀ j, ‖gaussianHalfReference k coeff j‖≤L :=
    gaussian_half_reference_norm k coeff L hL (gaussian_normalised_fft_norm k f L hf)
  have hhalf := gaussian_dyadic_positive_fft_error (t+k+1) k
    (gaussianDirectTwiddles (t+k+1) k) (fun j => (gaussianHalfBins k second.values)[j.val])
    (gaussianHalfReference k coeff) L D (by omega) hL hD hbound hbins
    (fun l j => (gaussian_direct_twiddles_error (t+k+1) k l j).1)
  intro j
  exact ⟨hcoeff j,hhalf j⟩

/-- All log/coefficient errors come from this actual producer, not a supplied
accuracy record. The exact reference is the full sampleHalfProjectionRun. -/
theorem hermitian_native_half_correct (n k b t : ℕ) (a : Vector GaussianRat (n+1))
    (M α β : ℝ) (hb : 1≤b) (ht : 1≤t) (hM : 0≤M)
    (ha : ∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M) (hfit : 2*n<2^k)
    (hprofile : ∀ z : ℂ, ‖z‖=1 →
      α≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤β)
    (hguard : hermitianNativeSampleBudget k b M<α) :
    let run := hermitianNativeHalf b k t a
    let f := fun j : Fin (2^k) => ((Real.log (complexLaurentEval
      (fun i : Fin (n+1) => gaussianRatComplex a[i.val])
      ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)
    let L := hermitianNativeLogWindow α β
    let η := hermitianNativeLogBudget k b t M α
    ∃ logs : Vector GaussianDyadicScalar (2^k), ∃ data : HermitianNativeHalfData k,
      run.logRun.logs=some logs ∧ run.projection=some data ∧
      data=hermitianNativeHalfTransforms t k logs ∧
      ∀ j : Fin (2^k),
        ‖gaussianScalarDecode (t+k) data.coefficients.values[j.val]-
          (radixTwoNormalisedFourier k f).1 j‖≤hermitianNativeCoefficientBudget k t L η ∧
        ‖gaussianScalarDecode (t+k+1) data.samples.values[j.val]-
          (sampleHalfProjectionRun k f).1 j‖≤hermitianNativeHalfBudget k t L η := by
  dsimp only
  let f := fun j : Fin (2^k) => ((Real.log (complexLaurentEval
    (fun i : Fin (n+1) => gaussianRatComplex a[i.val])
    ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)
  let L := hermitianNativeLogWindow α β
  let η := hermitianNativeLogBudget k b t M α
  have hE : 0≤hermitianNativeSampleBudget k b M := by dsimp [hermitianNativeSampleBudget]; positivity
  have hα : 0<α := hE.trans_lt hguard
  have hL : 0≤L := (abs_nonneg (Real.log α)).trans (le_max_left _ _)
  have hη : 0≤η := by dsimp [η,hermitianNativeLogBudget]; exact add_nonneg (by positivity) (div_nonneg hE (sub_pos.mpr hguard).le)
  obtain ⟨logs,hlogs,hlogerror⟩ := hermitian_native_log_correct n k b t a M α hb hM ha hfit
    (fun z hz => (hprofile z hz).1) hguard
  have hf (j : Fin (2^k)) : ‖f j‖≤L := by
    have hz : ‖(Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val‖=1 := by
      rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
    exact log_window_bound α β _ hα (hprofile _ hz).1 (hprofile _ hz).2
  have he (j : Fin (2^k)) : ‖gaussianScalarDecode t logs[j.val]-f j‖≤η := (hlogerror j).2
  refine ⟨logs,hermitianNativeHalfTransforms t k logs,hlogs,?_,rfl,?_⟩
  · change Option.map (hermitianNativeHalfTransforms t k) (hermitianNativeLog b k t a).logs=_
    rw [hlogs]; rfl
  · exact half_transforms_error k t logs f L η ht hL hη hf he

private theorem half_source_mass (n : ℕ) (q : Fin (n+1) → GaussianRat) (i : Fin (n+1)) :
    ‖gaussianRatComplex (Vector.ofFn q)[i.val]‖≤∑ j, ‖gaussianRatComplex (q j)‖ := by
  have hi : ‖gaussianRatComplex (q i)‖≤∑ j, ‖gaussianRatComplex (q j)‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (gaussianRatComplex (q j))) (Finset.mem_univ i)
  simpa only [Vector.getElem_ofFn] using hi

/-- The original finite-Hermitian source supplies both bounds of the log window.
No accurate log, Fourier coefficients, factor or tail certificate is an input. -/
theorem noisy_profile_native_half_correct
    (d m b k t : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hκ : 0<κ) (hκB : κ≤B) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hτ : ‖τ‖=1) (h0 : (h 0).im=0)
    (hdist : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ))
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ))
    (hbudget : (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4)
    (hb : 1≤b) (ht : 1≤t) (hfit : 2*(d-m)<2^k) :
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeHalf xs d m κ B ρ b k t
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let L := hermitianNativeLogWindow ((κ:ℝ)/2) ((B:ℝ)+(Γ:ℝ))
    let η := hermitianNativeLogBudget k b t M ((κ:ℝ)/2)
    let f := fun j : Fin (2^k) => ((Real.log (complexLaurentEval c
      ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)
    Γ≤κ/2 → hermitianNativeSampleBudget k b M<(κ:ℝ)/2 →
    out.source=noisyContactProfile xs d m κ B ρ ∧
    ∃ logs : Vector GaussianDyadicScalar (2^k), ∃ data : HermitianNativeHalfData k,
      out.transform.logRun.logs=some logs ∧ out.transform.projection=some data ∧
      data=hermitianNativeHalfTransforms t k logs ∧
      ∀ j : Fin (2^k),
        ‖gaussianScalarDecode (t+k) data.coefficients.values[j.val]-
          (radixTwoNormalisedFourier k f).1 j‖≤hermitianNativeCoefficientBudget k t L η ∧
        ‖gaussianScalarDecode (t+k+1) data.samples.values[j.val]-
          (sampleHalfProjectionRun k f).1 j‖≤hermitianNativeHalfBudget k t L η := by
  dsimp only
  intro hΓ hguard
  let source := noisyContactProfile xs d m κ B ρ
  let q : Fin (d-m+1) → GaussianRat := fun i => source.half.getD i.val gzero
  have hg := noisy_profile_gamma_correct d m xs κ B ρ δ P τ h hlen hm hmd hκ hκB
    hρ hρ1 hδ hdegree hτ h0 hdist hdef hH hbudget
  have hlo := hg.2.2.2.2.2 hΓ
  have hhi := hg.2.2.2.2.1
  let Γ : ℚ := ((2*d).choose (2*m):ℚ)*
    ((2*(noisyPacketMass d xs+δ)+δ)*δ+(2*d-m:ℕ)*(1+(noisyPacketMass d xs+δ)^2)*ρ)
  have hr := hermitian_native_half_correct (d-m) k b t (Vector.ofFn q)
    (∑ i, ‖gaussianRatComplex (q i)‖) ((κ:ℝ)/2)
    ((B:ℝ)+(Γ:ℝ))
    hb ht (Finset.sum_nonneg (fun i _ => norm_nonneg (gaussianRatComplex (q i))))
    (half_source_mass (d-m) q) hfit
    (by
      intro z hz
      simpa only [Vector.getElem_ofFn,q,source] using And.intro (hlo z hz) (hhi z hz).2.2)
    (by simpa only [noisyProfileNativeHalf,noisyProfileNativeLog,q,source] using hguard)
  refine ⟨rfl,?_⟩
  simpa only [noisyProfileNativeHalf,noisyProfileNativeLog,Vector.getElem_ofFn,q,source,
    hermitianNativeHalf] using hr

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

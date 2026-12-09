import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSplitExp
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSelectedSource
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! # Counted split exp coupled to the original source and final output

The source and selected split run are each computed once. The old carrier
continuation consumes only the same split value projection; the counted run
is retained, not rerun or discarded. Returned-value sharing is not a heap,
trace, total bit/live or automatic original-target theorem.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

structure NoisyProfileNativeSplitCompletionRun (d m k : ℕ) where
  split : HermitianNativeSplitRun (d-m) k
  run : HermitianNativeCompletionRun d m k

def noisyProfileNativeSplitCompletion (xs : List GaussianRat) (d m : ℕ) (κ B ρ δ : ℚ)
    (k s v : ℕ) : NoisyProfileNativeSplitCompletionRun d m k :=
  let source := noisyContactProfile xs d m κ B ρ
  let Γ := noisyProfileNativeGamma xs d m ρ δ
  let a := Vector.ofFn (fun i : Fin (d-m+1) => source.half.getD i.val gzero)
  let split := hermitianNativeSplitExp k s a (κ/2) (B+Γ)
  let previous : NoisyProfileNativeExpRun (d-m) k :=
    ⟨source,⟨split.halfRun,split.tail.map (fun data => data.value)⟩⟩
  ⟨split,hermitianNativeCompletionContinue d m k v previous⟩

noncomputable section

/-- Complete original-source consumer for the NEW counted split algorithm.
All source/Gamma/locator and normalized-annulus/alias conditions survive.
No numerical accuracy, tail/position oracle or caller word-height certificate
is substituted for the actual same execution. Counts concern scalar series only. -/
theorem noisy_profile_native_split_completion_correct
    (d m k s v : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ) (r εa : ℝ)
    (hlen : xs.length=d+1) (hm : 1 ≤ m) (hmd : m≤d)
    (hκ : 0<κ) (hκB : κ≤B) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hτ : ‖τ‖=1) (h0 : (h 0).im=0)
    (hdist : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ))
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ))
    (hbudget : (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4)
    (hk : 1≤k) (hfit : 2*(d-m)<2^k) (hr : 1<r) (hr2 : r≤2) (hε : 0≤εa) (hεhalf : εa≤1/2) :
    let Γ := noisyProfileNativeGamma xs d m ρ δ
    let out := noisyProfileNativeSplitCompletion xs d m κ B ρ δ k s v
    let p := out.split.parameters
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.run.previous.source.half.getD i.val gzero)
    let K := hermitianNativeProofScale c
    let ε := hermitianNativeSelectedCircleBudget (d-m) k s K εa+(Γ:ℝ)
    Γ≤κ/2 →
    Real.cosh (((d-m:ℕ):ℝ)*Real.log r)-1≤(((κ:ℝ)/2)/K)/2 →
    4*(Real.log (2/(((κ:ℝ)/2)/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    out.run.previous.source=noisyContactProfile xs d m κ B ρ ∧
    p=hermitianNativeSplitPrecisions k s
      (Vector.ofFn (fun i : Fin (d-m+1) => out.run.previous.source.half.getD i.val gzero)) (κ/2) (B+Γ) ∧
    out.run.previous.transform.halfRun=out.split.halfRun ∧
    out.run.previous.transform.tail=out.split.tail.map (fun data => data.value) ∧
    ∃ half : HermitianNativeHalfData k, ∃ tail : HermitianNativeSplitExpData (d-m) k,
    ∃ data : HermitianNativeCompletionData d,
      out.split.halfRun.projection=some half ∧ out.split.tail=some tail ∧
      tail=hermitianNativeSplitExpTransforms (d-m) p.logarithm k p.logCap p.finalFFT half ∧
      out.run.previous.transform.tail=some tail.value ∧ out.run.completion=some data ∧
      data=hermitianNativeCompletionTransforms d m v out.run.previous.source.encodedSelected tail.value.output ∧
      tail.value.output.precision=p.finalFFT+k ∧
      (∀ j : Fin (2^k), tail.value.exponentials[j.val]=tail.scalarRuns[j.val].value ∧
        tail.scalarRuns[j.val].value=gaussianSplitExp (p.logarithm+k+1) half.samples.values[j.val] (p.logCap+1) p.finalFFT) ∧
      hermitianNativeSplitSeries tail≤2^k*(6*s+24*k+36*p.logCap+8*(k+1).size+
        2*(p.logCap+1).size+2*p.logCap.size+196) ∧
      0<data.inserted.output.denominator ∧ data.inserted.output.coefficients.length=d+1 ∧
      boundaryReinsertionPolynomial data.inserted.output=
        (X-C (gaussianPointValue out.run.previous.source.encodedSelected))^m*hermitianNativeArrayPolynomial tail.value.output ∧
      data.output.precision=v ∧ (hermitianNativeArrayPolynomial data.output).natDegree≤d ∧
      ∀ z : ℂ, ‖z‖=1 →
        circleResidual P (hermitianNativeArrayPolynomial data.output) z≤
          hermitianNativeFinalResidualBudget d m v ε (B:ℝ) (ρ:ℝ) ∧
        ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
          circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤
          hermitianNativeFinalResidualBudget d m v ε (B:ℝ) (ρ:ℝ) := by
  dsimp only
  intro hΓ hannulus halias
  let source := noisyContactProfile xs d m κ B ρ
  let Γ := noisyProfileNativeGamma xs d m ρ δ
  let a := Vector.ofFn (fun i : Fin (d-m+1) => source.half.getD i.val gzero)
  let split := hermitianNativeSplitExp k s a (κ/2) (B+Γ)
  let p := hermitianNativeSplitPrecisions k s a (κ/2) (B+Γ)
  let c := fun i : Fin (d-m+1) => gaussianRatComplex (source.half.getD i.val gzero)
  let K := hermitianNativeProofScale c
  let ε := hermitianNativeSelectedCircleBudget (d-m) k s K εa+(Γ:ℝ)
  let previous : NoisyProfileNativeExpRun (d-m) k :=
    ⟨source,⟨split.halfRun,split.tail.map (fun data => data.value)⟩⟩
  have hg := noisy_profile_gamma_correct d m xs κ B ρ δ P τ h hlen hm hmd hκ hκB hρ hρ1
    hδ hdegree hτ h0 hdist hdef hH hbudget
  have hlo := hg.2.2.2.2.2 hΓ
  have hhi := hg.2.2.2.2.1
  obtain ⟨hloc,hrpos,hrval,hsrcpos,hsrclen,hsrcval,hqpos,hqlen,hqval,
    hjslen,hjsval,hprofpos,hproflen,hprofval,hhalflen,hhalfcoeff,hDC⟩ :=
    noisy_contact_profile_algebra d m xs κ B ρ hlen hmd
  have hc0 : (c 0).im=0 := hDC
  have hα : (0:ℚ)<κ/2 := by positivity
  have hprofile : ∀ z : ℂ, ‖z‖=1 →
      ((κ/2:ℚ):ℝ)≤(complexLaurentEval (fun i : Fin (d-m+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (d-m+1) => gaussianRatComplex a[i.val]) z).re≤((B+Γ:ℚ):ℝ) := by
    intro z hz
    simpa only [a,Vector.getElem_ofFn,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,source,Γ,noisyProfileNativeGamma]
      using And.intro (hlo z hz) (hhi z hz).2.2
  obtain ⟨half,tail,hparams,hhalf,htail,htailid,hprecision,hcoeff,hvalues,hseries⟩ :=
    hermitian_native_split_exp_correct (d-m) k s a (κ/2) (B+Γ) hα hfit hprofile
  have harray := hermitian_native_array_circle_of_fft_error (d-m) k p.finalFFT tail.value.output c
    ((κ:ℝ)/2) r εa (1/(2:ℝ)^(s+k)) hc0 (by exact_mod_cast hα)
    (fun z hz => hlo z hz) hk hfit hr hr2 hε hεhalf (by positivity) hprecision
    (by intro i;simpa only [a,Vector.getElem_ofFn,c] using (hcoeff i).2) hannulus halias
  have htrue (z : ℂ) (hz : ‖z‖=1) :
      |‖(hermitianNativeArrayPolynomial tail.value.output).eval z‖^2-(complexLaurentEval h z).re|≤ε := by
    have he : ‖complexLaurentEval c z-complexLaurentEval h z‖≤(Γ:ℝ) := by
      rw [← complex_laurent_sub]
      exact (hermitian_profile_circle_norm (fun i => c i-h i) z hz).trans hg.2.2.2.1
    have hre : |(complexLaurentEval c z).re-(complexLaurentEval h z).re|≤(Γ:ℝ) := by
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm _).trans he
    calc
      _ = |(‖(hermitianNativeArrayPolynomial tail.value.output).eval z‖^2-(complexLaurentEval c z).re)+
          ((complexLaurentEval c z).re-(complexLaurentEval h z).re)| := by congr 1;ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (harray.2 z hz) hre
  have hpoint : 0<source.encodedSelected.denominator ∧ ‖gaussianPointValue source.encodedSelected‖=1 :=
    ⟨hrpos,by rw [hrval];exact hg.1⟩
  have hnear : ‖gaussianPointValue source.encodedSelected-τ‖≤(ρ:ℝ) := by rw [hrval];exact hg.2.1.le
  have hΓ0 : (0:ℝ)≤Γ := by
    have hq : (0:ℚ)≤Γ := by dsimp [Γ,noisyProfileNativeGamma,noisyPacketMass];positivity
    exact_mod_cast hq
  have hε0 : 0≤ε := by dsimp [ε,hermitianNativeSelectedCircleBudget];positivity
  have hκ0 : (0:ℝ)≤κ := by exact_mod_cast hκ.le
  have hpost := hermitian_native_completion_transport d m v tail.value.output source.encodedSelected P τ
    (fun z => (complexLaurentEval h z).re) (B:ℝ) (ρ:ℝ) ε hmd hpoint hτ hnear
    (by exact_mod_cast (hκ.trans_le hκB).le) (by exact_mod_cast hρ.le) hε0 hdef
    (by intro z hz;exact ⟨hκ0.trans (hH z hz).1,(hH z hz).2⟩) htrue
  have hprev : previous.transform.tail=some tail.value := by
    change Option.map (fun data => data.value) split.tail=some tail.value
    rw [htail];rfl
  have hcount := hseries.trans (hermitian_native_split_series_parameter_bound k p.logCap s)
  refine ⟨rfl,hparams,rfl,rfl,half,tail,
    hermitianNativeCompletionTransforms d m v source.encodedSelected tail.value.output,
    hhalf,htail,htailid,hprev,?_,rfl,hprecision,hvalues,hcount,
    hpost.1,hpost.2.1,hpost.2.2.1,hpost.2.2.2.1,hpost.2.2.2.2.1,hpost.2.2.2.2.2⟩
  change Option.map _ previous.transform.tail=_
  rw [hprev];rfl

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

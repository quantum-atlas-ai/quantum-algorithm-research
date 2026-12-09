import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeHalf
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianLogModel
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Finite exp, final FFT and materialized coefficients for the same profile

R is an explicit natural magnitude/precision control, not an accurate factor or
output-error witness. Correctness derives its applicability from the input's
log interval and the closed previous-stage error budget. A failed upstream log
guard retains its prefix and produces no tail. The output is a literal n+1 word
array at precision u+k. The guarantee is discrete coefficient error, not yet a
whole-circle alias/residual or source reinsertion/phase/resource theorem.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure HermitianNativeExpData (n k : ℕ) where
  exponentials : Vector GaussianDyadicScalar (2^k)
  coefficients : GaussianDyadicFFTRun k
  output : GaussianDyadicArray n

/-- Execute finite exp on THIS third FFT, then the last FFT and actual copying
of only n+1 word pairs. Its normalization is an exact denominator shift. -/
def hermitianNativeExpTransforms (n t k R u : ℕ) (half : HermitianNativeHalfData k) :
    HermitianNativeExpData n k :=
  let exponentials := half.samples.values.map (fun x => gaussianDyadicExp (t+k+1) x (R+1) u)
  let coefficients := gaussianDyadicFFT u k (gaussianDirectTwiddles u k) (fun j => exponentials[j.val])
  let output : GaussianDyadicArray n := ⟨u+k, Vector.ofFn (fun i : Fin (n+1) =>
    coefficients.values[(Fin.ofNat (2^k) i.val).val])⟩
  ⟨exponentials,coefficients,output⟩

structure HermitianNativeExpRun (n k : ℕ) where
  halfRun : HermitianNativeHalfRun k
  tail : Option (HermitianNativeExpData n k)

def hermitianNativeExpContinue (n t k R u : ℕ) (half : HermitianNativeHalfRun k) :
    HermitianNativeExpRun n k :=
  ⟨half,half.projection.map (hermitianNativeExpTransforms n t k R u)⟩

def hermitianNativeExp {n : ℕ} (b k t R u : ℕ) (a : Vector GaussianRat (n+1)) :
    HermitianNativeExpRun n k :=
  hermitianNativeExpContinue n t k R u (hermitianNativeHalf b k t a)

structure NoisyProfileNativeExpRun (n k : ℕ) where
  source : NoisyContactProfileResult
  transform : HermitianNativeExpRun n k

/-- Use the same once-computed native source/half run, not a supplied profile. -/
def noisyProfileNativeExp (xs : List GaussianRat) (d m : ℕ) (κ B ρ : ℚ) (b k t R u : ℕ) :
    NoisyProfileNativeExpRun (d-m) k :=
  let half := noisyProfileNativeHalf xs d m κ B ρ b k t
  ⟨half.source,hermitianNativeExpContinue (d-m) t k R u half.transform⟩

noncomputable section

def hermitianNativeFinalBudget (k R u : ℕ) : ℝ :=
  ((3:ℝ)^k*(2/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*R)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k

private theorem final_transforms_error (n k t R u : ℕ) (half : HermitianNativeHalfData k)
    (f : Fin (2^k) → ℂ) (L H : ℝ) (hu : 1≤u)
    (hf : ∀ j, ‖f j‖≤L) (hL : 0≤L) (hR : (2:ℝ)^k*L≤(R:ℝ))
    (hH : H≤1/(2:ℝ)^(u+2*R+4))
    (he : ∀ j, ‖gaussianScalarDecode (t+k+1) half.samples.values[j.val]-
      (sampleHalfProjectionRun k f).1 j‖≤H) :
    let data := hermitianNativeExpTransforms n t k R u half
    data.output.precision=u+k ∧
    (∀ j : Fin (2^k), ‖gaussianScalarDecode u data.exponentials[j.val]-
      Complex.exp ((sampleHalfProjectionRun k f).1 j)‖≤2/(2:ℝ)^u) ∧
    (∀ i : Fin (n+1),
      ‖gaussianScalarDecode (u+k) data.output.coefficients[i.val]-
        (radixTwoNormalisedFourier k (fun j => Complex.exp ((sampleHalfProjectionRun k f).1 j))).1
          (Fin.ofNat (2^k) i.val)‖≤hermitianNativeFinalBudget k R u) := by
  dsimp only
  let z := (sampleHalfProjectionRun k f).1
  have hz (j : Fin (2^k)) : ‖z j‖≤(R:ℝ) := by
    have hn := gaussian_normalised_fft_norm k f L hf
    have hp := gaussian_half_reference_norm k (radixTwoNormalisedFourier k f).1 L hL hn
    exact (gaussian_positive_fft_norm k (gaussianHalfReference k
      (radixTwoNormalisedFourier k f).1) L hp j).trans hR
  have hexp (j : Fin (2^k)) :
      ‖gaussianScalarDecode u (hermitianNativeExpTransforms n t k R u half).exponentials[j.val]-
        Complex.exp (z j)‖≤2/(2:ℝ)^u := by
    simp only [hermitianNativeExpTransforms,Vector.getElem_map]
    exact gaussian_exp_of_approximate_input (t+k+1) R u half.samples.values[j.val] (z j)
      (hz j) ((he j).trans hH)
  have hnorm (j : Fin (2^k)) : ‖Complex.exp (z j)‖≤(2:ℝ)^(2*R) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using gaussian_exp_norm_nat_bound R (z j) (hz j)
  let data := hermitianNativeExpTransforms n t k R u half
  have hraw := gaussian_dyadic_fft_error u k (gaussianDirectTwiddles u k)
    (fun j => data.exponentials[j.val]) (fun j => Complex.exp (z j))
    ((2:ℝ)^(2*R)) (2/(2:ℝ)^u) hu (by positivity) (by positivity) hnorm hexp
    (fun l j => (gaussian_direct_twiddles_error u k l j).1)
  have hfinal := gaussian_dyadic_normalised_fft_transport u k (gaussianDirectTwiddles u k)
    (fun j => data.exponentials[j.val]) (fun j => Complex.exp (z j)) _ hraw
  refine ⟨rfl,hexp,?_⟩
  intro i
  simpa only [data,z,hermitianNativeExpTransforms,hermitianNativeFinalBudget,Vector.getElem_ofFn] using
    hfinal (Fin.ofNat (2^k) i.val)

/-- Complete finite exp/fourth FFT coefficient accuracy from original rational
half-data. The magnitude/precision conditions are closed input-derived scalar
budgets, not assumptions about an intermediate or final output's accuracy. -/
theorem hermitian_native_exp_correct (n k b t R u : ℕ) (a : Vector GaussianRat (n+1))
    (M α β : ℝ) (hb : 1≤b) (ht : 1≤t) (hu : 1≤u) (hM : 0≤M)
    (ha : ∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M) (hfit : 2*n<2^k)
    (hprofile : ∀ z : ℂ, ‖z‖=1 →
      α≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤β)
    (hguard : hermitianNativeSampleBudget k b M<α)
    (hR : (2:ℝ)^k*hermitianNativeLogWindow α β≤(R:ℝ))
    (hprec : hermitianNativeHalfBudget k t (hermitianNativeLogWindow α β)
      (hermitianNativeLogBudget k b t M α)≤1/(2:ℝ)^(u+2*R+4)) :
    let run := hermitianNativeExp b k t R u a
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData n k,
      run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeExpTransforms n t k R u half ∧ data.output.precision=u+k ∧
      ∀ i : Fin (n+1), i.val<2^k ∧
        ‖gaussianScalarDecode (u+k) data.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤hermitianNativeFinalBudget k R u := by
  dsimp only
  obtain ⟨logs,half,hlogs,hhalf,hdata,herror⟩ :=
    hermitian_native_half_correct n k b t a M α β hb ht hM ha hfit hprofile hguard
  let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
  let f := fun j : Fin (2^k) => ((Real.log (complexLaurentEval c
    ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)
  let L := hermitianNativeLogWindow α β
  have hE : 0≤hermitianNativeSampleBudget k b M := by dsimp [hermitianNativeSampleBudget]; positivity
  have hα : 0<α := hE.trans_lt hguard
  have hL : 0≤L := (abs_nonneg (Real.log α)).trans (le_max_left _ _)
  have hf (j : Fin (2^k)) : ‖f j‖≤L := by
    have hz : ‖(Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val‖=1 := by
      rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
    have hlo := Real.log_le_log hα (hprofile _ hz).1
    have hhi := Real.log_le_log (hα.trans_le (hprofile _ hz).1) (hprofile _ hz).2
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp [L,hermitianNativeLogWindow]; linarith [neg_abs_le (Real.log α),le_max_left |Real.log α| |Real.log β|],
      by dsimp [L,hermitianNativeLogWindow]; linarith [le_abs_self (Real.log β),le_max_right |Real.log α| |Real.log β|]⟩
  have hfinished := final_transforms_error n k t R u half f L _ hu hf hL hR hprec
    (fun j => (herror j).2)
  refine ⟨half,hermitianNativeExpTransforms n t k R u half,hhalf,?_,rfl,hfinished.1,?_⟩
  · change Option.map (hermitianNativeExpTransforms n t k R u)
      (hermitianNativeHalf b k t a).projection=_
    rw [hhalf];rfl
  · intro i
    refine ⟨by have := i.isLt; omega, ?_⟩
    exact hfinished.2.2 i

private theorem exp_source_mass (n : ℕ) (q : Fin (n+1) → GaussianRat) (i : Fin (n+1)) :
    ‖gaussianRatComplex (Vector.ofFn q)[i.val]‖≤∑ j, ‖gaussianRatComplex (q j)‖ := by
  have hi : ‖gaussianRatComplex (q i)‖≤∑ j, ‖gaussianRatComplex (q j)‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (gaussianRatComplex (q j))) (Finset.mem_univ i)
  simpa only [Vector.getElem_ofFn] using hi

/-- All original-source/Gamma hypotheses survive the last finite nonlinear
stage. R is a sufficient natural control; automatic selection and the actual
output's full-circle residual/reinsertion remain separate obligations. -/
theorem noisy_profile_native_exp_correct
    (d m b k t R u : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hκ : 0<κ) (hκB : κ≤B) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hτ : ‖τ‖=1) (h0 : (h 0).im=0)
    (hdist : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ))
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ))
    (hbudget : (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4)
    (hb : 1≤b) (ht : 1≤t) (hu : 1≤u) (hfit : 2*(d-m)<2^k) :
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeExp xs d m κ B ρ b k t R u
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let L := hermitianNativeLogWindow ((κ:ℝ)/2) ((B:ℝ)+(Γ:ℝ))
    let η := hermitianNativeLogBudget k b t M ((κ:ℝ)/2)
    Γ≤κ/2 → hermitianNativeSampleBudget k b M<(κ:ℝ)/2 →
    (2:ℝ)^k*L≤(R:ℝ) → hermitianNativeHalfBudget k t L η≤1/(2:ℝ)^(u+2*R+4) →
    out.source=noisyContactProfile xs d m κ B ρ ∧
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData (d-m) k,
      out.transform.halfRun.projection=some half ∧ out.transform.tail=some data ∧
      data=hermitianNativeExpTransforms (d-m) t k R u half ∧ data.output.precision=u+k ∧
      ∀ i : Fin (d-m+1), i.val<2^k ∧
        ‖gaussianScalarDecode (u+k) data.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤hermitianNativeFinalBudget k R u := by
  dsimp only
  intro hΓ hguard hR hprec
  let source := noisyContactProfile xs d m κ B ρ
  let q : Fin (d-m+1) → GaussianRat := fun i => source.half.getD i.val gzero
  let Γ : ℚ := ((2*d).choose (2*m):ℚ)*
    ((2*(noisyPacketMass d xs+δ)+δ)*δ+(2*d-m:ℕ)*(1+(noisyPacketMass d xs+δ)^2)*ρ)
  have hg := noisy_profile_gamma_correct d m xs κ B ρ δ P τ h hlen hm hmd hκ hκB hρ hρ1
    hδ hdegree hτ h0 hdist hdef hH hbudget
  have hlo := hg.2.2.2.2.2 hΓ
  have hhi := hg.2.2.2.2.1
  have hr := hermitian_native_exp_correct (d-m) k b t R u (Vector.ofFn q)
    (∑ i, ‖gaussianRatComplex (q i)‖) ((κ:ℝ)/2) ((B:ℝ)+(Γ:ℝ)) hb ht hu
    (Finset.sum_nonneg (fun i _ => norm_nonneg (gaussianRatComplex (q i))))
    (exp_source_mass (d-m) q) hfit
    (by intro z hz;simpa only [Vector.getElem_ofFn,q,source] using And.intro (hlo z hz) (hhi z hz).2.2)
    (by simpa only [noisyProfileNativeExp,noisyProfileNativeHalf,noisyProfileNativeLog,q,source] using hguard)
    hR
    (by simpa only [noisyProfileNativeExp,noisyProfileNativeHalf,noisyProfileNativeLog,q,source] using hprec)
  refine ⟨rfl,?_⟩
  simpa only [noisyProfileNativeExp,noisyProfileNativeHalf,noisyProfileNativeLog,
    hermitianNativeExp,hermitianNativeHalf,Vector.getElem_ofFn,q,source] using hr

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

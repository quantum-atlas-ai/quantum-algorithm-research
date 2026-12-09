import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeExp
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianFFTAccuracy
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Whole-circle energy for the same native finite Hermitian output

A positive real scale is used ONLY in the proof to discharge the existing
analytic theorem's aggregate-mass hypothesis. The runtime, integer arrays,
rounding and twiddles are unchanged. No circle-sup bound is substituted for a
coefficient-mass premise, and no accurate factor is an execution input.
Original-source reinsertion, final rounding, parameter selection and all-stage
bit/live/phase claims remain separate.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- Semantic interpretation of the actual finite common-denominator array. -/
def hermitianNativeArrayPolynomial {n : ℕ} (a : GaussianDyadicArray n) : Polynomial ℂ :=
  generalFloorInput (fun i : Fin (n+1) => gaussianScalarDecode a.precision a.coefficients[i.val])

/-- Proof-only scale; it is not evaluated by the native producer. -/
def hermitianNativeProofScale {n : ℕ} (c : Fin (n+1) → ℂ) : ℝ := max 1 (hermitianProfileMass c)

/-- Exact DISCRETE FFT scaling; no claim that finite rounded outputs commute
with scaling or that a runtime square root has been introduced. -/
theorem hermitian_profile_fft_real_scale (n k : ℕ) (c : Fin (n+1) → ℂ) (K : ℝ)
    (hK : 0<K) (hpositive : ∀ z : ℂ, ‖z‖=1 → 0<(complexLaurentEval c z).re)
    (j : Fin (2^k)) :
    hermitianProfileFFT c k j=(Real.sqrt K:ℂ)*
      hermitianProfileFFT (fun i => c i/(K:ℂ)) k j := by
  let L := fun l : Fin (2^k) => ((Real.log (complexLaurentEval c
    ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^l.val)).re:ℝ):ℂ)
  let A := fun l : Fin (2^k) => ((Real.log (complexLaurentEval (fun i => c i/(K:ℂ))
    ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^l.val)).re:ℝ):ℂ)
  have hlogs : A=fun l => L l+(-(Real.log K:ℂ)) := by
    funext l
    let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^l.val
    have hz : ‖z‖=1 := by dsimp [z];rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
    have hp := hpositive z hz
    change ((Real.log (complexLaurentEval (fun i => c i/(K:ℂ)) z).re:ℝ):ℂ)=_
    rw [complex_laurent_div_real]
    simp only [Complex.div_ofReal_re]
    rw [Real.log_div hp.ne' hK.ne']
    push_cast
    rfl
  have hsamples : (fun l => (Real.sqrt K:ℂ)*Complex.exp ((sampleHalfProjectionRun k A).1 l))=
      fun l => Complex.exp ((sampleHalfProjectionRun k L).1 l) := by
    funext l
    rw [hlogs,gaussian_half_projection_add_constant,gaussian_exp_scale_cancel K hK]
  change (radixTwoNormalisedFourier k (fun l => Complex.exp ((sampleHalfProjectionRun k L).1 l))).1 j=
    (Real.sqrt K:ℂ)*(radixTwoNormalisedFourier k (fun l => Complex.exp ((sampleHalfProjectionRun k A).1 l))).1 j
  rw [← gaussian_normalised_fft_mul,hsamples]

private theorem normalized_mass (n : ℕ) (c : Fin (n+1) → ℂ) (K : ℝ) (hK : 0<K) :
    hermitianProfileMass (fun i => c i/(K:ℂ))=hermitianProfileMass c/K := by
  unfold hermitianProfileMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hn : ‖(K:ℂ)‖=K := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
  by_cases hi : i.val=0
  · simp only [hi,if_true,norm_div,hn]
  · simp only [hi,if_false,norm_div,hn];ring

/-- The old normalized analytic result is transported to arbitrary finite
positive profiles using a proof-only mass scale, not an unjustified sup premise. -/
private theorem scaled_factor_accuracy (n k : ℕ) (c : Fin (n+1) → ℂ) (K α r εa : ℝ)
    (hK : 0<K) (hmass : hermitianProfileMass c≤K) (h0 : (c 0).im=0)
    (hα : 0<α) (hcircle : ∀ z : ℂ, ‖z‖=1 → α≤(complexLaurentEval c z).re)
    (hr : 1<r) (hr2 : r≤2)
    (hannulus : Real.cosh ((n:ℝ)*Real.log r)-1≤(α/K)/2)
    (hk : 1≤k) (hfit : 2*n<2^k) (hε : 0≤εa) (hεhalf : εa≤1/2)
    (halias : 4*(Real.log (2/(α/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa) :
    ∃ T : Polynomial ℂ, T.natDegree≤n ∧
      (∀ z : ℂ, ‖z‖=1 → ‖T.eval z‖≤Real.sqrt K ∧
        ‖T.eval z‖^2=(complexLaurentEval c z).re) ∧
      (∀ i : Fin (n+1), ‖hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)-T.coeff i.val‖≤
        2*Real.sqrt K*εa) := by
  let d := fun i : Fin (n+1) => c i/(K:ℂ)
  have hmassd : hermitianProfileMass d≤1 := by
    rw [normalized_mass n c K hK]
    exact (div_le_one hK).mpr hmass
  have hαK : α≤K := by
    have hlo := hcircle 1 (by norm_num)
    have hn := (Complex.re_le_norm (complexLaurentEval c 1)).trans
      ((hermitian_profile_circle_norm c 1 (by norm_num)).trans hmass)
    exact hlo.trans hn
  have hd0 : (d 0).im=0 := by dsimp [d];simp [Complex.div_ofReal_im,h0]
  have hdlo (z : ℂ) (hz : ‖z‖=1) : α/K≤(complexLaurentEval d z).re := by
    dsimp [d]
    rw [complex_laurent_div_real,Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right (hcircle z hz) hK.le
  obtain ⟨R,hdeg,hre,him,hclosed,henergy,hcoeff,houtdeg,houterror⟩ :=
    hermitian_profile_fft_accuracy n k d (α/K) r εa hd0 (div_pos hα hK)
      ((div_le_one hK).mpr hαK) hr hr2 hmassd hdlo hannulus hk hfit hε hεhalf halias
  let T : Polynomial ℂ := C (Real.sqrt K:ℂ)*R
  have hsqrt : 0≤Real.sqrt K := Real.sqrt_nonneg K
  have hnormsqrt : ‖(Real.sqrt K:ℂ)‖=Real.sqrt K := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hsqrt]
  have hdegree : T.natDegree≤n := (Polynomial.natDegree_C_mul_le _ R).trans hdeg
  have hRnorm (z : ℂ) (hz : ‖z‖=1) : ‖R.eval z‖≤1 := by
    have hid : (complexLaurentEval d z).re=‖R.eval z‖^2 := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re (henergy z hz)
    have hn := (Complex.re_le_norm (complexLaurentEval d z)).trans
      ((hermitian_profile_circle_norm d z hz).trans hmassd)
    rw [hid] at hn
    nlinarith [norm_nonneg (R.eval z)]
  have hTeval (z : ℂ) : T.eval z=(Real.sqrt K:ℂ)*R.eval z := by simp [T]
  refine ⟨T,hdegree,?_,?_⟩
  · intro z hz
    rw [hTeval,norm_mul,hnormsqrt]
    refine ⟨by nlinarith [hRnorm z hz],?_⟩
    have hid : (complexLaurentEval c z).re/K=‖R.eval z‖^2 := by
      have he := congrArg Complex.re (henergy z hz)
      simpa only [d,complex_laurent_div_real,Complex.div_ofReal_re,Complex.ofReal_re] using he
    rw [mul_pow,Real.sq_sqrt hK.le,← hid,mul_div_cancel₀ _ hK.ne']
  · intro i
    rw [hermitian_profile_fft_real_scale n k c K hK (fun z hz => hα.trans_le (hcircle z hz)),
      show T.coeff i.val=(Real.sqrt K:ℂ)*R.coeff i.val by simp [T],← mul_sub,norm_mul,hnormsqrt]
    exact (mul_le_mul_of_nonneg_left (hcoeff i) hsqrt).trans_eq (by ring)

private theorem array_degree (n : ℕ) (a : GaussianDyadicArray n) :
    (hermitianNativeArrayPolynomial a).natDegree≤n := by
  simpa only [hermitianNativeArrayPolynomial,generalFloorInput,Nat.add_sub_cancel] using
    laurentCoefficientPolynomial_degree (fun i : Fin (n+1) => gaussianScalarDecode a.precision a.coefficients[i.val])

private theorem array_circle_transfer (n : ℕ) (a : GaussianDyadicArray n) (T : Polynomial ℂ)
    (K C : ℝ) (hC : 0≤C) (hT : T.natDegree≤n)
    (hcoeff : ∀ i : Fin (n+1), ‖gaussianScalarDecode a.precision a.coefficients[i.val]-T.coeff i.val‖≤C)
    (hnorm : ∀ z : ℂ, ‖z‖=1 → ‖T.eval z‖≤Real.sqrt K)
    (z : ℂ) (hz : ‖z‖=1) :
    |‖(hermitianNativeArrayPolynomial a).eval z‖^2-‖T.eval z‖^2|≤
      ((n+1:ℕ):ℝ)*C*(2*Real.sqrt K+((n+1:ℕ):ℝ)*C) := by
  have he := general_input_circle_error n
    (fun i : Fin (n+1) => gaussianScalarDecode a.precision a.coefficients[i.val])
    (fun i : Fin (n+1) => T.coeff i.val) z hz
  rw [general_floor_input_of_coefficients n T hT] at he
  have hsum : (∑ i : Fin (n+1), ‖gaussianScalarDecode a.precision a.coefficients[i.val]-T.coeff i.val‖)≤
      ((n+1:ℕ):ℝ)*C := by
    calc
      _ ≤ ∑ _i : Fin (n+1), C := Finset.sum_le_sum (fun i _ => hcoeff i)
      _ = _ := by simp
  have he' : ‖T.eval z-(hermitianNativeArrayPolynomial a).eval z‖≤((n+1:ℕ):ℝ)*C := by
    rw [norm_sub_rev];exact he.trans hsum
  have hs := squared_norm_error_of_norm_error (T.eval z) ((hermitianNativeArrayPolynomial a).eval z)
    (Real.sqrt K) (((n+1:ℕ):ℝ)*C) (by positivity) (hnorm z hz) he'
  exact hs.trans_eq (by ring)

private theorem array_coeff_transport (n k u : ℕ) (a : GaussianDyadicArray n)
    (c : Fin (n+1) → ℂ) (T : Polynomial ℂ) (F A : ℝ) (hp : a.precision=u+k)
    (hnative : ∀ i : Fin (n+1),
      ‖gaussianScalarDecode (u+k) a.coefficients[i.val]-hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤F)
    (hanalytic : ∀ i : Fin (n+1),
      ‖hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)-T.coeff i.val‖≤A)
    (i : Fin (n+1)) :
    ‖gaussianScalarDecode a.precision a.coefficients[i.val]-T.coeff i.val‖≤F+A := by
  rw [hp]
  calc
    _ = ‖(gaussianScalarDecode (u+k) a.coefficients[i.val]-hermitianProfileFFT c k (Fin.ofNat (2^k) i.val))+
        (hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)-T.coeff i.val)‖ := by congr 1;ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (hnative i) (hanalytic i)

/-- Generic mathematical bridge for THIS materialized array. A program
consumer must derive its coefficient-error premise from its own execution;
no equality between different finite exp algorithms is assumed. -/
theorem hermitian_native_array_circle_of_fft_error (n k u : ℕ) (a : GaussianDyadicArray n)
    (c : Fin (n+1) → ℂ) (α r εa F : ℝ) (hzero : (c 0).im=0)
    (hα : 0<α) (hcircle : ∀ z : ℂ, ‖z‖=1 → α≤(complexLaurentEval c z).re)
    (hk : 1≤k) (hfit : 2*n<2^k) (hr : 1<r) (hr2 : r≤2)
    (hε : 0≤εa) (hεhalf : εa≤1/2) (hF : 0≤F) (hp : a.precision=u+k)
    (hnative : ∀ i : Fin (n+1), ‖gaussianScalarDecode (u+k) a.coefficients[i.val]-
      hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤F) :
    let K := hermitianNativeProofScale c
    let Δ := ((n+1:ℕ):ℝ)*(F+2*Real.sqrt K*εa)
    Real.cosh ((n:ℝ)*Real.log r)-1≤(α/K)/2 →
    4*(Real.log (2/(α/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    (hermitianNativeArrayPolynomial a).natDegree≤n ∧
    ∀ z : ℂ, ‖z‖=1 →
      |‖(hermitianNativeArrayPolynomial a).eval z‖^2-(complexLaurentEval c z).re|≤Δ*(2*Real.sqrt K+Δ) := by
  dsimp only
  intro hannulus halias
  let K := hermitianNativeProofScale c
  have hK : 0<K := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)
  obtain ⟨T,hdegree,henergy,hcoeff⟩ := scaled_factor_accuracy n k c K α r εa hK
    (le_max_right _ _) hzero hα hcircle hr hr2 hannulus hk hfit hε hεhalf halias
  have hc := array_coeff_transport n k u a c T F (2*Real.sqrt K*εa) hp hnative hcoeff
  refine ⟨array_degree n a,?_⟩
  intro z hz
  have he := array_circle_transfer n a T K (F+2*Real.sqrt K*εa) (by positivity)
    hdegree hc (fun z hz => (henergy z hz).1) z hz
  rw [(henergy z hz).2] at he
  exact he

def hermitianNativeCircleBudget (n k R u : ℕ) (K εa : ℝ) : ℝ :=
  let Δ := ((n+1:ℕ):ℝ)*(hermitianNativeFinalBudget k R u+2*Real.sqrt K*εa)
  Δ*(2*Real.sqrt K+Δ)

/-- The SAME actual finite array satisfies whole-circle profile energy error.
All numerical errors and the normalized analytic factor are derived internally;
no factor, circle-error or accurately sampled profile certificate is supplied. -/
theorem hermitian_native_circle_correct (n k b t R u : ℕ) (a : Vector GaussianRat (n+1))
    (M α β r εa : ℝ) (hb : 1≤b) (ht : 1≤t) (hu : 1≤u) (hk : 1≤k) (hM : 0≤M)
    (ha : ∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M)
    (hzero : (gaussianRatComplex a[0]).im=0) (hfit : 2*n<2^k)
    (hprofile : ∀ z : ℂ, ‖z‖=1 →
      α≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤β)
    (hguard : hermitianNativeSampleBudget k b M<α)
    (hR : (2:ℝ)^k*hermitianNativeLogWindow α β≤(R:ℝ))
    (hprec : hermitianNativeHalfBudget k t (hermitianNativeLogWindow α β)
      (hermitianNativeLogBudget k b t M α)≤1/(2:ℝ)^(u+2*R+4))
    (hr : 1<r) (hr2 : r≤2) (hε : 0≤εa) (hεhalf : εa≤1/2) :
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    let K := hermitianNativeProofScale c
    Real.cosh ((n:ℝ)*Real.log r)-1≤(α/K)/2 →
    4*(Real.log (2/(α/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    let run := hermitianNativeExp b k t R u a
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData n k,
      run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeExpTransforms n t k R u half ∧ data.output.precision=u+k ∧
      (hermitianNativeArrayPolynomial data.output).natDegree≤n ∧
      ∀ z : ℂ, ‖z‖=1 →
        |‖(hermitianNativeArrayPolynomial data.output).eval z‖^2-(complexLaurentEval c z).re|≤
          hermitianNativeCircleBudget n k R u K εa := by
  dsimp only
  intro hannulus halias
  let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
  let K := hermitianNativeProofScale c
  have hK : 0<K := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)
  have hmass : hermitianProfileMass c≤K := le_max_right _ _
  have hE : 0≤hermitianNativeSampleBudget k b M := by dsimp [hermitianNativeSampleBudget];positivity
  have hα : 0<α := hE.trans_lt hguard
  obtain ⟨T,hdegree,hcircle,hTcoeff⟩ := scaled_factor_accuracy n k c K α r εa hK hmass hzero
    hα (fun z hz => (hprofile z hz).1) hr hr2 hannulus hk hfit hε hεhalf halias
  obtain ⟨half,data,hhalf,htail,hdata,hprecision,hnative⟩ :=
    hermitian_native_exp_correct n k b t R u a M α β hb ht hu hM ha hfit hprofile hguard hR hprec
  let C := hermitianNativeFinalBudget k R u+2*Real.sqrt K*εa
  have hC : 0≤C := by dsimp [C,hermitianNativeFinalBudget];positivity
  have hcoeff := array_coeff_transport n k u data.output c T (hermitianNativeFinalBudget k R u)
    (2*Real.sqrt K*εa) hprecision (fun i => (hnative i).2) hTcoeff
  refine ⟨half,data,hhalf,htail,hdata,hprecision,array_degree n data.output,?_⟩
  intro z hz
  have he := array_circle_transfer n data.output T K C hC hdegree hcoeff
    (fun z hz => (hcircle z hz).1) z hz
  rw [(hcircle z hz).2] at he
  exact he

private theorem circle_source_mass (n : ℕ) (q : Fin (n+1) → GaussianRat) (i : Fin (n+1)) :
    ‖gaussianRatComplex (Vector.ofFn q)[i.val]‖≤∑ j, ‖gaussianRatComplex (q j)‖ := by
  have hi : ‖gaussianRatComplex (q i)‖≤∑ j, ‖gaussianRatComplex (q j)‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (gaussianRatComplex (q j))) (Finset.mem_univ i)
  simpa only [Vector.getElem_ofFn] using hi

/-- Original-source circle energy for the SAME finite tail array. The comparison
with the true Hermitian profile additionally pays Gamma. This is not yet the
carrier/reinsertion/final-rounding guarantee for the original polynomial. -/
theorem noisy_profile_native_circle_correct
    (d m b k t R u : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ) (r εa : ℝ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hκ : 0<κ) (hκB : κ≤B) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hτ : ‖τ‖=1) (h0 : (h 0).im=0)
    (hdist : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ))
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ))
    (hbudget : (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4)
    (hb : 1≤b) (ht : 1≤t) (hu : 1≤u) (hk : 1≤k) (hfit : 2*(d-m)<2^k)
    (hr : 1<r) (hr2 : r≤2) (hε : 0≤εa) (hεhalf : εa≤1/2) :
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeExp xs d m κ B ρ b k t R u
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let K := hermitianNativeProofScale c
    let L := hermitianNativeLogWindow ((κ:ℝ)/2) ((B:ℝ)+(Γ:ℝ))
    let η := hermitianNativeLogBudget k b t M ((κ:ℝ)/2)
    Γ≤κ/2 → hermitianNativeSampleBudget k b M<(κ:ℝ)/2 →
    (2:ℝ)^k*L≤(R:ℝ) → hermitianNativeHalfBudget k t L η≤1/(2:ℝ)^(u+2*R+4) →
    Real.cosh (((d-m:ℕ):ℝ)*Real.log r)-1≤(((κ:ℝ)/2)/K)/2 →
    4*(Real.log (2/(((κ:ℝ)/2)/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    out.source=noisyContactProfile xs d m κ B ρ ∧
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData (d-m) k,
      out.transform.halfRun.projection=some half ∧ out.transform.tail=some data ∧
      data=hermitianNativeExpTransforms (d-m) t k R u half ∧ data.output.precision=u+k ∧
      (hermitianNativeArrayPolynomial data.output).natDegree≤d-m ∧
      ∀ z : ℂ, ‖z‖=1 →
        |‖(hermitianNativeArrayPolynomial data.output).eval z‖^2-(complexLaurentEval c z).re|≤
          hermitianNativeCircleBudget (d-m) k R u K εa ∧
        |‖(hermitianNativeArrayPolynomial data.output).eval z‖^2-(complexLaurentEval h z).re|≤
          hermitianNativeCircleBudget (d-m) k R u K εa+(Γ:ℝ) := by
  dsimp only
  intro hΓ hguard hR hprec hannulus halias
  let source := noisyContactProfile xs d m κ B ρ
  let q : Fin (d-m+1) → GaussianRat := fun i => source.half.getD i.val gzero
  let Γ : ℚ := ((2*d).choose (2*m):ℚ)*
    ((2*(noisyPacketMass d xs+δ)+δ)*δ+(2*d-m:ℕ)*(1+(noisyPacketMass d xs+δ)^2)*ρ)
  have hg := noisy_profile_gamma_correct d m xs κ B ρ δ P τ h hlen hm hmd hκ hκB hρ hρ1
    hδ hdegree hτ h0 hdist hdef hH hbudget
  have hlo := hg.2.2.2.2.2 hΓ
  have hhi := hg.2.2.2.2.1
  have hs := noisy_profile_native_sampling d m b k xs κ B ρ hlen hmd hb hfit
  have hd0 : (gaussianRatComplex (Vector.ofFn q)[0]).im=0 := by
    simpa only [Vector.getElem_ofFn,q,source,Fin.val_zero] using hs.2.2.1
  have hc := hermitian_native_circle_correct (d-m) k b t R u (Vector.ofFn q)
    (∑ i, ‖gaussianRatComplex (q i)‖) ((κ:ℝ)/2) ((B:ℝ)+(Γ:ℝ)) r εa hb ht hu hk
    (Finset.sum_nonneg (fun i _ => norm_nonneg (gaussianRatComplex (q i))))
    (circle_source_mass (d-m) q) hd0 hfit
    (by intro z hz;simpa only [Vector.getElem_ofFn,q,source] using And.intro (hlo z hz) (hhi z hz).2.2)
    (by simpa only [noisyProfileNativeExp,noisyProfileNativeHalf,noisyProfileNativeLog,q,source] using hguard)
    hR
    (by simpa only [noisyProfileNativeExp,noisyProfileNativeHalf,noisyProfileNativeLog,q,source] using hprec)
    hr hr2 hε hεhalf
    (by simpa only [noisyProfileNativeExp,noisyProfileNativeHalf,noisyProfileNativeLog,Vector.getElem_ofFn,q,source] using hannulus)
    (by simpa only [noisyProfileNativeExp,noisyProfileNativeHalf,noisyProfileNativeLog,Vector.getElem_ofFn,q,source] using halias)
  simp only [Vector.getElem_ofFn] at hc
  obtain ⟨half,data,hhalf,htail,hdata,hprecision,hdeg,hcircle⟩ := hc
  refine ⟨rfl,half,data,hhalf,htail,hdata,hprecision,hdeg,?_⟩
  intro z hz
  have hfirst := hcircle z hz
  have he : ‖complexLaurentEval (fun i => gaussianRatComplex (q i)) z-complexLaurentEval h z‖≤(Γ:ℝ) := by
    rw [← complex_laurent_sub]
    exact (hermitian_profile_circle_norm (fun i => gaussianRatComplex (q i)-h i) z hz).trans hg.2.2.2.1
  have hre : |(complexLaurentEval (fun i => gaussianRatComplex (q i)) z).re-(complexLaurentEval h z).re|≤(Γ:ℝ) := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm _).trans he
  refine ⟨hfirst,?_⟩
  calc
    _ = |(‖(hermitianNativeArrayPolynomial data.output).eval z‖^2-
        (complexLaurentEval (fun i => gaussianRatComplex (q i)) z).re)+
        ((complexLaurentEval (fun i => gaussianRatComplex (q i)) z).re-(complexLaurentEval h z).re)| := by congr 1;ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hfirst hre

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

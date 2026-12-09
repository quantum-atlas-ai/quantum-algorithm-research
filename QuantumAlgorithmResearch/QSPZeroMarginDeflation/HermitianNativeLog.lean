import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSampling
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyProfileGamma
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

/-! # Checked native real-log samples from the same Hermitian first FFT

The program checks the actual integer real words, not a real-valued oracle or
an accuracy certificate. A failed guard retains the first FFT and produces no
log array. The positive-source theorem derives success from the original noisy
source family and the independent Gamma/sample budgets. No later FFT, half-exp,
tail, complete resource bill or Python-centered-locator equivalence is asserted.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure HermitianNativeLogRun (k : ℕ) where
  samples : GaussianDyadicFFTRun k
  logs : Option (Vector GaussianDyadicScalar (2^k))

/-- Read only the same materialized FFT's integer real components. In particular,
no negative word is silently clipped to zero and then accepted as a log input. -/
def hermitianNativeLog {n : ℕ} (b k t : ℕ) (a : Vector GaussianRat (n+1)) :
    HermitianNativeLogRun k :=
  let samples := hermitianNativeSamples b k a
  let logs := if ∀ j : Fin (2^k), 0<samples.values[j.val].1 then
    some (samples.values.map (fun v => gaussianDyadicLog b v.1.toNat t)) else none
  ⟨samples, logs⟩

structure NoisyProfileNativeLogRun (k : ℕ) where
  source : NoisyContactProfileResult
  transform : HermitianNativeLogRun k

/-- Compute the old native noisy source/profile ONCE and use its own half-data.
The true source, contact and Hermitian profile are never execution inputs. -/
def noisyProfileNativeLog (xs : List GaussianRat) (d m : ℕ) (κ B ρ : ℚ) (b k t : ℕ) :
    NoisyProfileNativeLogRun k :=
  let source := noisyContactProfile xs d m κ B ρ
  let half := Vector.ofFn (fun i : Fin (d-m+1) => source.half.getD i.val gzero)
  ⟨source, hermitianNativeLog b k t half⟩

noncomputable section

/-- Proof-only closed error expression, not a runtime accuracy field. -/
def hermitianNativeSampleBudget (k b : ℕ) (M : ℝ) : ℝ :=
  (3:ℝ)^k * (2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))

private theorem real_word_log (b t : ℕ) (v : GaussianDyadicScalar) (y α E : ℝ)
    (hE : 0≤E) (hguard : E<α) (hy : α≤y)
    (he : |(gaussianScalarDecode b v).re-y|≤E) :
    0<v.1 ∧
    ‖gaussianScalarDecode t (gaussianDyadicLog b v.1.toNat t)-((Real.log y:ℝ):ℂ)‖ ≤
      2/(2:ℝ)^t+E/(α-E) := by
  have hgap : 0<α-E := sub_pos.mpr hguard
  have hx : α-E≤(gaussianScalarDecode b v).re := by linarith [(abs_le.mp he).1]
  have hd : 0<(2:ℝ)^b := by positivity
  have hx' : α-E≤(v.1:ℝ)/(2:ℝ)^b := hx
  have hvR : 0<(v.1:ℝ) :=
    lt_of_lt_of_le (mul_pos hgap hd) ((le_div_iff₀ hd).mp hx')
  have hv : 0<v.1 := by exact_mod_cast hvR
  have hvNat : 0<v.1.toNat := by omega
  have hcast : (v.1.toNat:ℝ)=(v.1:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hv.le
  have hlocal := gaussian_dyadic_log_error b v.1.toNat t hvNat
  rw [hcast] at hlocal
  have hlocal' : ‖gaussianScalarDecode t (gaussianDyadicLog b v.1.toNat t)-
      ((Real.log (gaussianScalarDecode b v).re:ℝ):ℂ)‖≤2/(2:ℝ)^t := hlocal
  have hlip := gaussian_log_lipschitz (gaussianScalarDecode b v).re y (α-E)
    hgap hx (by linarith)
  have hlog : ‖((Real.log (gaussianScalarDecode b v).re:ℝ):ℂ)-((Real.log y:ℝ):ℂ)‖≤E/(α-E) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hlip.trans (div_le_div_of_nonneg_right he hgap.le)
  refine ⟨hv, ?_⟩
  calc
    _ = ‖(gaussianScalarDecode t (gaussianDyadicLog b v.1.toNat t)-
        ((Real.log (gaussianScalarDecode b v).re:ℝ):ℂ))+
        (((Real.log (gaussianScalarDecode b v).re:ℝ):ℂ)-((Real.log y:ℝ):ℂ))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hlocal' hlog

private theorem log_half_mass (n : ℕ) (f : Fin (n+1) → GaussianRat) (i : Fin (n+1)) :
    ‖gaussianRatComplex (Vector.ofFn f)[i.val]‖≤∑ j, ‖gaussianRatComplex (f j)‖ := by
  have hi : ‖gaussianRatComplex (f i)‖≤∑ j, ‖gaussianRatComplex (f j)‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (gaussianRatComplex (f j))) (Finset.mem_univ i)
  simpa only [Vector.getElem_ofFn] using hi

/-- Native log success/accuracy follows from the literal input bounds and the
proved first FFT, not from a caller's positive-word or sample-error witness. -/
theorem hermitian_native_log_correct (n k b t : ℕ) (a : Vector GaussianRat (n+1))
    (M α : ℝ) (hb : 1≤b) (hM : 0≤M)
    (ha : ∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M)
    (hfit : 2*n<2^k)
    (hprofile : ∀ z : ℂ, ‖z‖=1 → α≤(complexLaurentEval
      (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re)
    (hguard : hermitianNativeSampleBudget k b M<α) :
    let run := hermitianNativeLog b k t a
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    let E := hermitianNativeSampleBudget k b M
    ∃ logs : Vector GaussianDyadicScalar (2^k), run.logs=some logs ∧
      ∀ j : Fin (2^k), 0<run.samples.values[j.val].1 ∧
        ‖gaussianScalarDecode t logs[j.val]-
          ((Real.log (complexLaurentEval c
            ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)‖ ≤
          2/(2:ℝ)^t+E/(α-E) := by
  dsimp only
  let first := hermitianNativeSamples b k a
  let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
  let E := hermitianNativeSampleBudget k b M
  have hE : 0≤E := by dsimp [E,hermitianNativeSampleBudget]; positivity
  have hword (j : Fin (2^k)) : 0<first.values[j.val].1 ∧
      ‖gaussianScalarDecode t (gaussianDyadicLog b first.values[j.val].1.toNat t)-
        ((Real.log (complexLaurentEval c
          ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)‖≤
        2/(2:ℝ)^t+E/(α-E) := by
    let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
    have hz : ‖z‖=1 := by dsimp [z]; rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
    have hs := hermitian_native_samples_error n k b a M hb hM ha hfit j
    have hre : |(gaussianScalarDecode b first.values[j.val]).re-(complexLaurentEval c z).re|≤E := by
      simpa only [E,hermitianNativeSampleBudget,Complex.sub_re] using
        (Complex.abs_re_le_norm (gaussianScalarDecode b first.values[j.val]-complexLaurentEval c z)).trans hs
    exact real_word_log b t first.values[j.val] (complexLaurentEval c z).re α E
      hE hguard (hprofile z hz) hre
  refine ⟨first.values.map (fun v => gaussianDyadicLog b v.1.toNat t), ?_, ?_⟩
  · change (if ∀ j : Fin (2^k), 0<first.values[j.val].1 then _ else none)=_
    rw [if_pos (fun j => (hword j).1)]
  · intro j
    refine ⟨(hword j).1, ?_⟩
    simpa only [Vector.getElem_map] using (hword j).2

/-- Complete original noisy-source premises derive positive native log inputs.
The independent Gamma budget and sufficient sample-precision guard remain
explicit; neither is replaced by a runtime profile/sample accuracy certificate. -/
theorem noisy_profile_native_log_correct
    (d m b k t : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hκ : 0<κ) (hκB : κ≤B) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hτ : ‖τ‖=1) (h0 : (h 0).im=0)
    (hdist : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ))
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+
      ‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧
      (complexLaurentEval h z).re≤(B:ℝ))
    (hbudget : (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4)
    (hb : 1≤b) (hfit : 2*(d-m)<2^k) :
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeLog xs d m κ B ρ b k t
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let E := hermitianNativeSampleBudget k b (∑ i, ‖c i‖)
    Γ≤κ/2 → E<(κ:ℝ)/2 →
    out.source=noisyContactProfile xs d m κ B ρ ∧
    out.source.half.length=d-m+1 ∧
    (∀ i : Fin (d-m+1), c i=(boundaryReinsertionPolynomial out.source.profile).coeff (d-m+i.val)) ∧
    (c 0).im=0 ∧
    ∃ logs : Vector GaussianDyadicScalar (2^k), out.transform.logs=some logs ∧
      ∀ j : Fin (2^k), 0<out.transform.samples.values[j.val].1 ∧
        ‖gaussianScalarDecode t logs[j.val]-
          ((Real.log (complexLaurentEval c
            ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)‖≤
          2/(2:ℝ)^t+E/((κ:ℝ)/2-E) := by
  dsimp only
  intro hΓ hguard
  let source := noisyContactProfile xs d m κ B ρ
  let f : Fin (d-m+1) → GaussianRat := fun i => source.half.getD i.val gzero
  have hsource := noisy_profile_gamma_correct d m xs κ B ρ δ P τ h
    hlen hm hmd hκ hκB hρ hρ1 hδ hdegree hτ h0 hdist hdef hH hbudget
  have hpositive := hsource.2.2.2.2.2 hΓ
  have hsampling := noisy_profile_native_sampling d m b k xs κ B ρ hlen hmd hb hfit
  refine ⟨rfl, hsampling.1, hsampling.2.1, hsampling.2.2.1, ?_⟩
  have hr := hermitian_native_log_correct (d-m) k b t (Vector.ofFn f)
    (∑ i, ‖gaussianRatComplex (f i)‖) ((κ:ℝ)/2) hb
    (Finset.sum_nonneg (fun i _ => norm_nonneg (gaussianRatComplex (f i)))) (log_half_mass (d-m) f) hfit
    (by simpa only [Vector.getElem_ofFn, f, source] using hpositive)
    (by simpa only [f,source,noisyProfileNativeLog] using hguard)
  simpa only [noisyProfileNativeLog, Vector.getElem_ofFn, f, source] using hr

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

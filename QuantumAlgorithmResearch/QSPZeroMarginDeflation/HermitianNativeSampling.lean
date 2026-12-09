import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralLaurentAlgebra
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyContactProfile
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-!
# A native first FFT for arbitrary complex Hermitian half-data

The executable path reads finite rational half-coefficients, rounds each positive
coefficient once, conjugates those integer words into the high bins, generates its
own direct twiddles and executes the existing integer positive FFT. It does not
run the input-polynomial squared-defect/floor stage. The exact Laurent benchmark
and norm budgets below are proof-only. This Hermitian-preserving rounding order
is not asserted equal to Python's independently rounded full-array balls.

Only first-stage sampling is proved: finite log/exp/tail success, the new Python
locator's execution identity, complete bit/space cost and phase remain separate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Executable odd-denominator input conversion; no real rounding oracle. -/
def hermitianNativeRound {n : ℕ} (b : ℕ) (a : Vector GaussianRat (n + 1)) :
    Vector GaussianDyadicScalar (n + 1) :=
  Vector.ofFn (fun i : Fin (n+1) =>
    (gaussianRationalRound b a[i.val].1, gaussianRationalRound b a[i.val].2))

/-- DC once, positive coefficients low, their integer conjugates high.
The strict fit condition belongs to correctness, not this total definition.
Packing, indexing and table generation are not hidden in FFT butterfly counts. -/
def hermitianNativePack {n : ℕ} (k : ℕ) (a : Vector GaussianDyadicScalar (n + 1)) :
    Vector GaussianDyadicScalar (2 ^ k) :=
  Vector.ofFn (fun j : Fin (2 ^ k) =>
    if j.val ≤ n then a[(Fin.ofNat (n + 1) j.val).val]
    else if 2 ^ k - n ≤ j.val then
      gaussianScalarConj a[(Fin.ofNat (n + 1) (2 ^ k - j.val)).val]
    else (0, 0))

/-- One materialized rounded half and packed vector feed one actual native FFT. -/
def hermitianNativeSamples {n : ℕ} (b k : ℕ) (a : Vector GaussianRat (n + 1)) :
    GaussianDyadicFFTRun k :=
  let rounded := hermitianNativeRound b a
  let packed := hermitianNativePack k rounded
  gaussianDyadicPositiveFFT b k (gaussianDirectTwiddles b k) (fun j => packed[j.val])

/-- A real source consumer: execute the existing native source/profile producer,
then feed precisely its returned half-data into the new first FFT. This uses
that native scan, not the newer Python centered locator. -/
def noisyProfileNativeSamples (xs : List GaussianRat) (d m : ℕ) (κ B ρ : ℚ) (b k : ℕ) :
    GaussianDyadicFFTRun k :=
  let out := noisyContactProfile xs d m κ B ρ
  let half := Vector.ofFn (fun i : Fin (d - m + 1) => out.half.getD i.val gzero)
  hermitianNativeSamples b k half

noncomputable section

/-- Literal complex reference, with the high band conjugated. -/
def hermitianComplexBins {n : ℕ} (k : ℕ) (a : Fin (n + 1) → ℂ) : Fin (2 ^ k) → ℂ :=
  fun j => if j.val ≤ n then a (Fin.ofNat (n + 1) j.val)
    else if 2 ^ k - n ≤ j.val then star (a (Fin.ofNat (n + 1) (2 ^ k - j.val)))
    else 0

private theorem low_sum (n N : ℕ) (q : ℕ → ℂ) (z : ℂ) (hfit : 2*n < N) :
    (∑ r ∈ Finset.range N, if r ≤ n then q r * z^r else 0) =
      ∑ r ∈ Finset.range (n+1), q r * z^r := by
  classical
  rw [← Finset.sum_filter]
  have hs : (Finset.range N).filter (fun r => r ≤ n) = Finset.range (n+1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hs]

private theorem high_sum (n N : ℕ) (q : ℕ → ℂ) (z : ℂ) (hfit : 2*n < N) :
    (∑ r ∈ Finset.range N, if N-n ≤ r then star (q (N-r)) * z^r else 0) =
      ∑ l ∈ Finset.range (n+1), if l = 0 then 0 else star (q l) * z^(N-l) := by
  classical
  calc
    _ = ∑ r ∈ (Finset.range N).filter (fun r => N-n ≤ r), star (q (N-r))*z^r := by
      rw [Finset.sum_filter]
    _ = ∑ l ∈ (Finset.range (n+1)).filter (fun l => l ≠ 0), star (q l)*z^(N-l) := by
      symm
      apply Finset.sum_bij (fun l _ => N-l)
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨N-r, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]; omega
        · omega
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_range] at hl
        rw [show N-(N-l)=l by omega]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _; by_cases hl : l=0 <;> simp [hl]

private theorem negative_power (N l : ℕ) (z : ℂ) (hN : 0<N) (hl : l≤N)
    (hz : z^N=1) : z^(N-l)=z^(-(l:ℤ)) := by
  have hz0 : z≠0 := by
    intro h; rw [h, zero_pow hN.ne'] at hz; exact zero_ne_one hz
  calc
    _ = z^((N:ℤ)-(l:ℤ)) := by rw [← zpow_natCast z (N-l), Nat.cast_sub hl]
    _ = z^(N:ℤ)*(z^(l:ℤ))⁻¹ := by rw [zpow_sub₀ hz0, div_eq_mul_inv]
    _ = _ := by rw [zpow_natCast z N, hz, one_mul, zpow_neg]

/-- The exact unnormalised positive DFT has the correct complex Laurent meaning.
No reality, positivity, factor, or sample-error certificate is assumed. -/
theorem hermitian_complex_bins_samples (n k : ℕ) (a : Fin (n+1) → ℂ)
    (hfit : 2*n < 2^k) (j : Fin (2^k)) :
    (radixTwoPositiveFourier k (hermitianComplexBins k a)).1 j =
      complexLaurentEval a ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val) := by
  let N := 2^k
  let ω : ℂ := Complex.exp ((2*Real.pi/(N:ℕ):ℝ)*Complex.I)
  let z := ω^j.val
  let q : ℕ → ℂ := fun l => a (Fin.ofNat (n+1) l)
  have hN : 0<N := by dsimp [N]; positivity
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp [ω]; congr 1; push_cast; ring
  have hz : z^N=1 := by
    dsimp [z]; rw [← pow_mul, mul_comm j.val N, pow_mul, hω.pow_eq_one, one_pow]
  have hfin (i : Fin (n+1)) : Fin.ofNat (n+1) i.val=i := by
    apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  rw [radixTwoPositiveFourier_root_semantics]
  change (∑ l : Fin N, hermitianComplexBins k a l * ω^(j.val*l.val)) = complexLaurentEval a z
  calc
    _ = ∑ r ∈ Finset.range N,
        (if r≤n then q r else if N-n≤r then star (q (N-r)) else 0)*z^r := by
      simp only [hermitianComplexBins, q, z, pow_mul]
      exact Fin.sum_univ_eq_sum_range
         (fun r : ℕ => (if r≤n then q r else if N-n≤r then star (q (N-r)) else 0)*z^r) N
    _ = (∑ r ∈ Finset.range N, if r≤n then q r*z^r else 0) +
        (∑ r ∈ Finset.range N, if N-n≤r then star (q (N-r))*z^r else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrN : r<N := Finset.mem_range.mp hr
      by_cases hlo : r≤n
      · have hhi : ¬N-n≤r := by dsimp [N] at *; omega
        simp [hlo,hhi]
      · simp [hlo]
    _ = (∑ l ∈ Finset.range (n+1), q l*z^l) +
        (∑ l ∈ Finset.range (n+1), if l=0 then 0 else star (q l)*z^(N-l)) := by
      rw [low_sum n N q z hfit, high_sum n N q z hfit]
    _ = ∑ l ∈ Finset.range (n+1),
        if l=0 then q l else q l*z^l+star (q l)*z^(-(l:ℤ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      have hlN : l≤N := by have := Finset.mem_range.mp hl; dsimp [N] at *; omega
      by_cases hl0 : l=0
      · simp [hl0]
      · simp only [hl0, if_false]; rw [negative_power N l z hN hlN hz]
    _ = complexLaurentEval a z := by
      rw [complex_laurent_pair_eval, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [q, hfin, zpow_natCast]

private theorem native_round_error (n b : ℕ) (a : Vector GaussianRat (n+1))
    (i : Fin (n+1)) :
    ‖gaussianScalarDecode b (hermitianNativeRound b a)[i.val] - gaussianRatComplex a[i.val]‖ ≤
      2/(2:ℝ)^b := by
  have hr := gaussian_scalar_round_error b (gaussianRatComplex a[i.val])
  rw [← gaussian_rational_pair_round b a[i.val]] at hr
  simpa only [hermitianNativeRound, Vector.getElem_ofFn] using hr

private theorem half_vector_mass (n : ℕ) (f : Fin (n+1) → GaussianRat) (i : Fin (n+1)) :
    ‖gaussianRatComplex (Vector.ofFn f)[i.val]‖ ≤ ∑ j, ‖gaussianRatComplex (f j)‖ := by
  have hi : ‖gaussianRatComplex (f i)‖ ≤ ∑ j, ‖gaussianRatComplex (f j)‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (gaussianRatComplex (f j))) (Finset.mem_univ i)
  simpa only [Vector.getElem_ofFn] using hi

private theorem packed_round_error (n k b : ℕ) (a : Vector GaussianRat (n+1))
    (j : Fin (2^k)) :
    ‖gaussianScalarDecode b (hermitianNativePack k (hermitianNativeRound b a))[j.val] -
      hermitianComplexBins k (fun i => gaussianRatComplex a[i.val]) j‖ ≤ 2/(2:ℝ)^b := by
  simp only [hermitianNativePack, Vector.getElem_ofFn, hermitianComplexBins]
  by_cases hlo : j.val≤n
  · simpa only [hlo, if_true] using native_round_error n b a (Fin.ofNat (n+1) j.val)
  · by_cases hhi : 2^k-n≤j.val
    · simp only [hlo, if_false, hhi, if_true, gaussian_scalar_decode_conj, ← star_sub, norm_star]
      exact native_round_error n b a (Fin.ofNat (n+1) (2^k-j.val))
    · simp only [hlo, hhi, if_false]
      simp only [gaussian_scalar_decode_real, Int.cast_zero, zero_div,
        Complex.ofReal_zero, sub_zero, norm_zero]
      positivity

/-- Actual generated-twiddle native samples approximate the original unrounded
rational profile. The only coefficient bound is on the literal supplied words. -/
theorem hermitian_native_samples_error (n k b : ℕ) (a : Vector GaussianRat (n+1))
    (B : ℝ) (hb : 1≤b) (hB : 0≤B)
    (ha : ∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖ ≤ B)
    (hfit : 2*n<2^k) (j : Fin (2^k)) :
    ‖gaussianScalarDecode b (hermitianNativeSamples b k a).values[j.val] -
      complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val])
        ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)‖ ≤
      (3:ℝ)^k * (2/(2:ℝ)^b+(k:ℝ)*(B+1)*(2/(2:ℝ)^b)) := by
  let f := hermitianComplexBins k (fun i : Fin (n+1) => gaussianRatComplex a[i.val])
  have hf (i : Fin (2^k)) : ‖f i‖≤B := by
    dsimp [f,hermitianComplexBins]
    split_ifs
    · exact ha (Fin.ofNat (n+1) i.val)
    · change ‖star (gaussianRatComplex a[(Fin.ofNat (n+1) (2^k-i.val)).val])‖≤B
      rw [norm_star]
      exact ha (Fin.ofNat (n+1) (2^k-i.val))
    · simpa only [norm_zero] using hB
  have he := gaussian_dyadic_positive_fft_error b k (gaussianDirectTwiddles b k)
    (fun i => (hermitianNativePack k (hermitianNativeRound b a))[i.val]) f B (2/(2:ℝ)^b)
    hb hB (by positivity) hf (packed_round_error n k b a)
    (fun l i => (gaussian_direct_twiddles_error b k l i).1) j
  rw [hermitian_complex_bins_samples n k _ hfit j] at he
  exact he

/-- A source consumer with no caller-supplied profile or sample-error witness.
It binds the new samples to THIS native noisy-profile half and actual polynomial. -/
theorem noisy_profile_native_sampling (d m b k : ℕ) (xs : List GaussianRat) (κ B ρ : ℚ)
    (hlen : xs.length=d+1) (hm : m≤d) (hb : 1≤b) (hfit : 2*(d-m)<2^k) :
    let out := noisyContactProfile xs d m κ B ρ
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.half.getD i.val gzero)
    out.half.length=d-m+1 ∧
    (∀ i : Fin (d-m+1), c i=(boundaryReinsertionPolynomial out.profile).coeff (d-m+i.val)) ∧
    (c 0).im=0 ∧
    (∀ j : Fin (2^k),
      ‖gaussianScalarDecode b (noisyProfileNativeSamples xs d m κ B ρ b k).values[j.val] -
        complexLaurentEval c ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)‖ ≤
        (3:ℝ)^k * (2/(2:ℝ)^b+(k:ℝ)*((∑ i, ‖c i‖)+1)*(2/(2:ℝ)^b))) := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlenhalf,hcoeff,hzero⟩ :=
    noisy_contact_profile_algebra d m xs κ B ρ hlen hm
  refine ⟨hlenhalf,hcoeff,hzero,?_⟩
  let f : Fin (d-m+1) → GaussianRat :=
    fun i => (noisyContactProfile xs d m κ B ρ).half.getD i.val gzero
  intro j
  have he := hermitian_native_samples_error (d-m) k b (Vector.ofFn f)
    (∑ i, ‖gaussianRatComplex (f i)‖) hb
    (Finset.sum_nonneg (fun i _ => norm_nonneg (gaussianRatComplex (f i))))
    (half_vector_mass (d-m) f) hfit j
  simpa only [noisyProfileNativeSamples, Vector.getElem_ofFn, f] using he

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

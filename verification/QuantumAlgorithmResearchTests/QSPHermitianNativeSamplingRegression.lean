import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSampling
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeSampling
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

/-- Literal complete generic sampling type; no supplied factor/sample certificate. -/
example : ∀ (n k b : ℕ) (a : Vector GaussianRat (n+1)) (B : ℝ),
    1≤b → 0≤B → (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤B) →
    2*n<2^k → ∀ j : Fin (2^k),
    ‖gaussianScalarDecode b (hermitianNativeSamples b k a).values[j.val] -
      complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val])
        ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)‖ ≤
      (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(B+1)*(2/(2:ℝ)^b)) :=
  hermitian_native_samples_error

example : ∀ (n k : ℕ) (a : Fin (n+1) → ℂ), 2*n<2^k → ∀ j : Fin (2^k),
    (radixTwoPositiveFourier k (hermitianComplexBins k a)).1 j =
      complexLaurentEval a ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val) :=
  hermitian_complex_bins_samples

private def imaginaryHalf : Vector GaussianDyadicScalar 2 :=
  Vector.ofFn (fun i => if i.val=0 then (12,0) else (0,1))

/-- Complex positive frequency and its conjugate occupy distinct bins. -/
example : (hermitianNativePack 2 imaginaryHalf).toList =
    [(12,0),(0,1),(0,0),(0,-1)] := by decide

private def exactFourTable : GaussianTwiddleTable 2 :=
  fun l j => if l.val=0 ∨ j.val=0 then (16,0) else (0,-16)

/-- Exact-table arithmetic fixture for the positive sign and no 1/N factor;
finite generated-table accuracy is consumed by the generic theorem above. -/
example : (gaussianDyadicPositiveFFT 4 2 exactFourTable
    (fun j => (hermitianNativePack 2 imaginaryHalf)[j.val])).values.toList =
    [(12,0),(10,0),(12,0),(14,0)] := by
  simp only [gaussianDyadicPositiveFFT, Vector.toList_map,
    hermitianNativePack, imaginaryHalf, Vector.getElem_ofFn]
  decide

/-- At Nyquist the low-first total definition aliases: the theorem excludes it. -/
example : (hermitianNativePack 1 imaginaryHalf).toList = [(12,0),(0,1)] ∧
    ¬(2*1<2^1) := by decide

/-- Odd denominators go through executable integer division even at bandwidth zero. -/
example : (hermitianNativeSamples 2 0 (Vector.ofFn (fun _ : Fin 1 => ((1/3:ℚ),0)))).values[0] =
    (1,0) := by
  simp only [hermitianNativeSamples, gaussianDyadicPositiveFFT, gaussianDyadicFFT,
    Vector.getElem_map, Vector.getElem_ofFn, gaussianScalarConj]
  norm_num [hermitianNativePack, hermitianNativeRound, Vector.getElem_ofFn,
    gaussian_rational_round_eq_floor]

/-- Rounding once then integer conjugation is intentionally not independent floor. -/
example : gaussianScalarConj (gaussianRationalRound 2 0, gaussianRationalRound 2 (1/3)) =
    (0,-1) ∧ (gaussianRationalRound 2 0, gaussianRationalRound 2 (-1/3)) = (0,-2) := by
  norm_num [gaussianScalarConj, gaussian_rational_round_eq_floor]

/-- Full native source-to-returned-half consumer, independently spelling its type. -/
example : ∀ (d m b k : ℕ) (xs : List GaussianRat) (κ B ρ : ℚ),
    xs.length=d+1 → m≤d → 1≤b → 2*(d-m)<2^k →
    let out := noisyContactProfile xs d m κ B ρ
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.half.getD i.val gzero)
    out.half.length=d-m+1 ∧
    (∀ i : Fin (d-m+1), c i=(boundaryReinsertionPolynomial out.profile).coeff (d-m+i.val)) ∧
    (c 0).im=0 ∧
    (∀ j : Fin (2^k),
      ‖gaussianScalarDecode b (noisyProfileNativeSamples xs d m κ B ρ b k).values[j.val] -
        complexLaurentEval c ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)‖ ≤
        (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*((∑ i, ‖c i‖)+1)*(2/(2:ℝ)^b))) :=
  noisy_profile_native_sampling

end QuantumAlgorithmResearchTests.QSPHermitianNativeSampling

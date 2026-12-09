import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeHalf
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeHalf
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

/-- Complete literal expected type, with each error recurrence expanded. -/
example : ∀ (n k b t : ℕ) (a : Vector GaussianRat (n+1)) (M α β : ℝ),
    1≤b → 1≤t → 0≤M → (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M) →
    2*n<2^k →
    (∀ z : ℂ, ‖z‖=1 →
      α≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤β) →
    (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))<α →
    let run := hermitianNativeHalf b k t a
    let f := fun j : Fin (2^k) => ((Real.log (complexLaurentEval
      (fun i : Fin (n+1) => gaussianRatComplex a[i.val])
      ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    let L := max |Real.log α| |Real.log β|
    let η := 2/(2:ℝ)^t+E/(α-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    ∃ logs : Vector GaussianDyadicScalar (2^k), ∃ data : HermitianNativeHalfData k,
      run.logRun.logs=some logs ∧ run.projection=some data ∧
      data=hermitianNativeHalfTransforms t k logs ∧
      ∀ j : Fin (2^k),
        ‖gaussianScalarDecode (t+k) data.coefficients.values[j.val]-
          (radixTwoNormalisedFourier k f).1 j‖≤D ∧
        ‖gaussianScalarDecode (t+k+1) data.samples.values[j.val]-
          (sampleHalfProjectionRun k f).1 j‖≤H := hermitian_native_half_correct

/-- DC numerator unchanged, retained positive bins doubled including Nyquist;
decode at one additional fractional bit, rather than round-dividing words. -/
example : (gaussianHalfBins 2 (Vector.ofFn (fun i : Fin 4 =>
    if i.val=0 then (11,1) else if i.val=1 then (3,4)
    else if i.val=2 then (5,7) else (9,10)))).toList =
    [(11,1),(6,8),(10,14),(0,0)] := by decide

private def syntheticLoggedZero : HermitianNativeLogRun 0 :=
  ⟨gaussianDyadicFFT 0 0 (fun l => Fin.elim0 l) (fun _ => (0,0)),none⟩

/-- Synthetic boundary check only: None preserves the same prefix and does not
supply a fake second/third-transform result. Producer success is proved above. -/
example : (hermitianNativeHalfContinue 0 0 syntheticLoggedZero).logRun=syntheticLoggedZero ∧
    (hermitianNativeHalfContinue 0 0 syntheticLoggedZero).projection=none := by
  exact ⟨rfl,rfl⟩

private def singletonTransform : HermitianNativeHalfData 0 :=
  hermitianNativeHalfTransforms 0 0 (Vector.ofFn (fun _ : Fin 1 => (7,-3)))

/-- Zero-exponent single-bin actual transform retains integer numerators;
its semantic half factor is in t+k+1, not an extra rounded integer division. -/
example : singletonTransform.coefficients.values[0]=(7,-3) ∧
    singletonTransform.bins[0]=(7,-3) ∧ singletonTransform.samples.values[0]=(7,-3) := by
  simp only [singletonTransform,hermitianNativeHalfTransforms,gaussianDyadicFFT,gaussianDyadicPositiveFFT,
    gaussianHalfBins,Vector.getElem_ofFn,Vector.getElem_map,gaussianScalarConj]
  decide

/-- Actual positive rational source constant, not just the synthetic None input. -/
example : (hermitianNativeHalf 2 0 0
    (Vector.ofFn (fun _ : Fin 1 => ((1/8:ℚ),0)))).projection=none := by
  norm_num [hermitianNativeHalf,hermitianNativeHalfContinue,hermitianNativeLog,
    hermitianNativeSamples,hermitianNativePack,hermitianNativeRound,
    gaussianDyadicPositiveFFT,gaussianDyadicFFT,Vector.getElem_map,
    Vector.getElem_ofFn,gaussianScalarConj,gaussian_rational_round_eq_floor]

/-- Full original source quantifiers, real log window and all three recurrences
are stated independently of the implementation's helper definitions. -/
example : ∀ (d m b k t : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ),
    xs.length = d + 1 → 1 ≤ m → m ≤ d → 0<κ → κ≤B → 0<ρ → ρ≤1 →
    0≤δ → P.natDegree≤d → ‖τ‖=1 → (h 0).im=0 →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ) →
    (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1) →
    (∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ)) →
    (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4 →
    1≤b → 1≤t → 2*(d-m)<2^k →
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeHalf xs d m κ B ρ b k t
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    let L := max |Real.log ((κ:ℝ)/2)| |Real.log ((B:ℝ)+(Γ:ℝ))|
    let η := 2/(2:ℝ)^t+E/((κ:ℝ)/2-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    let f := fun j : Fin (2^k) => ((Real.log (complexLaurentEval c
      ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)
    Γ≤κ/2 → E<(κ:ℝ)/2 →
    out.source=noisyContactProfile xs d m κ B ρ ∧
    ∃ logs : Vector GaussianDyadicScalar (2^k), ∃ data : HermitianNativeHalfData k,
      out.transform.logRun.logs=some logs ∧ out.transform.projection=some data ∧
      data=hermitianNativeHalfTransforms t k logs ∧
      ∀ j : Fin (2^k),
        ‖gaussianScalarDecode (t+k) data.coefficients.values[j.val]-
          (radixTwoNormalisedFourier k f).1 j‖≤D ∧
        ‖gaussianScalarDecode (t+k+1) data.samples.values[j.val]-
          (sampleHalfProjectionRun k f).1 j‖≤H := noisy_profile_native_half_correct

end QuantumAlgorithmResearchTests.QSPHermitianNativeHalf

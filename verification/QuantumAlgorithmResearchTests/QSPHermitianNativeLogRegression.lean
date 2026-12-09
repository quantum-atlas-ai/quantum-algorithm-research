import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeLog
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeLog
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

/-- Full independent expected type: the error is derived, not a sample witness. -/
example : ∀ (n k b t : ℕ) (a : Vector GaussianRat (n+1)) (M α : ℝ),
    1≤b → 0≤M → (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M) →
    2*n<2^k →
    (∀ z : ℂ, ‖z‖=1 → α≤(complexLaurentEval
      (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re) →
    (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))<α →
    let run := hermitianNativeLog b k t a
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    ∃ logs : Vector GaussianDyadicScalar (2^k), run.logs=some logs ∧
      ∀ j : Fin (2^k), 0<run.samples.values[j.val].1 ∧
        ‖gaussianScalarDecode t logs[j.val]-
          ((Real.log (complexLaurentEval c
            ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)‖≤
          2/(2:ℝ)^t+E/(α-E) := hermitian_native_log_correct

/-- A rejected zero word retains the actual first-transform return. -/
example : (hermitianNativeLog 2 0 0 (Vector.ofFn (fun _ : Fin 1 => (0,0)))).logs=none ∧
    (hermitianNativeLog 2 0 0 (Vector.ofFn (fun _ : Fin 1 => (0,0)))).samples.values[0]=(0,0) := by
  simp [hermitianNativeLog, hermitianNativeSamples, hermitianNativePack,
    hermitianNativeRound, gaussianDyadicPositiveFFT, gaussianDyadicFFT,
    Vector.getElem_ofFn, gaussianScalarConj, gaussian_rational_round_eq_floor]

/-- Negative rational input is rejected, not clipped to an accepted log(0). -/
example : (hermitianNativeLog 2 0 3 (Vector.ofFn (fun _ : Fin 1 => ((-1/3:ℚ),0)))).logs=none ∧
    (hermitianNativeLog 2 0 3 (Vector.ofFn (fun _ : Fin 1 => ((-1/3:ℚ),0)))).samples.values[0]=(-2,0) := by
  norm_num [hermitianNativeLog, hermitianNativeSamples, hermitianNativePack,
    hermitianNativeRound, gaussianDyadicPositiveFFT, gaussianDyadicFFT,
    Vector.getElem_map, Vector.getElem_ofFn, gaussianScalarConj, gaussian_rational_round_eq_floor]

/-- A positive profile need not survive insufficient rounding precision. -/
example : (hermitianNativeLog 2 0 0 (Vector.ofFn (fun _ : Fin 1 => ((1/8:ℚ),0)))).logs=none := by
  norm_num [hermitianNativeLog, hermitianNativeSamples, hermitianNativePack,
    hermitianNativeRound, gaussianDyadicPositiveFFT, gaussianDyadicFFT,
    Vector.getElem_map, Vector.getElem_ofFn, gaussianScalarConj, gaussian_rational_round_eq_floor]

/-- Odd-denominator positive input feeds precisely the actual returned word. -/
example : (hermitianNativeLog 2 0 0 (Vector.ofFn (fun _ : Fin 1 => ((1/3:ℚ),0)))).logs=
    some (Vector.ofFn (fun _ : Fin 1 => gaussianDyadicLog 2 1 0)) := by
  norm_num [hermitianNativeLog, hermitianNativeSamples, hermitianNativePack,
    hermitianNativeRound, gaussianDyadicPositiveFFT, gaussianDyadicFFT,
    Vector.getElem_map, Vector.getElem_ofFn, gaussianScalarConj, gaussian_rational_round_eq_floor]
  rfl

/-- All original noisy-source and finite-Hermitian-family premises are retained. -/
example : ∀ (d m b k t : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ),
    xs.length = d + 1 → 1 ≤ m → m ≤ d → 0<κ → κ≤B → 0<ρ → ρ≤1 →
    0≤δ → P.natDegree≤d → ‖τ‖=1 → (h 0).im=0 →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ) →
    (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1) →
    (∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ)) →
    (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4 → 1≤b → 2*(d-m)<2^k →
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeLog xs d m κ B ρ b k t
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*((∑ i, ‖c i‖)+1)*(2/(2:ℝ)^b))
    Γ≤κ/2 → E<(κ:ℝ)/2 →
    out.source=noisyContactProfile xs d m κ B ρ ∧ out.source.half.length=d-m+1 ∧
    (∀ i : Fin (d-m+1), c i=(boundaryReinsertionPolynomial out.source.profile).coeff (d-m+i.val)) ∧
    (c 0).im=0 ∧
    ∃ logs : Vector GaussianDyadicScalar (2^k), out.transform.logs=some logs ∧
      ∀ j : Fin (2^k), 0<out.transform.samples.values[j.val].1 ∧
        ‖gaussianScalarDecode t logs[j.val]-
          ((Real.log (complexLaurentEval c
            ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)‖≤
          2/(2:ℝ)^t+E/((κ:ℝ)/2-E) := noisy_profile_native_log_correct

end QuantumAlgorithmResearchTests.QSPHermitianNativeLog

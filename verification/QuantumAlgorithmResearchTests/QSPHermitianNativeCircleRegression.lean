import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeCircle
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeCircle
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

/-- Exact reference scaling, not a finite-output scaling or runtime sqrt claim. -/
example : ∀ (n k : ℕ) (c : Fin (n+1) → ℂ) (K : ℝ), 0<K →
    (∀ z : ℂ, ‖z‖=1 → 0<(complexLaurentEval c z).re) → ∀ j : Fin (2^k),
    hermitianProfileFFT c k j=(Real.sqrt K:ℂ)*
      hermitianProfileFFT (fun i => c i/(K:ℂ)) k j := hermitian_profile_fft_real_scale

/-- Every original numerical guard and normalized analytic condition remains
visible. The proof-only scale is WEIGHTED coefficient mass, not circle sup. -/
example : ∀ (n k b t R u : ℕ) (a : Vector GaussianRat (n+1)) (M α β r εa : ℝ),
    1≤b → 1≤t → 1≤u → 1≤k → 0≤M →
    (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M) →
    (gaussianRatComplex a[0]).im=0 → 2*n<2^k →
    (∀ z : ℂ, ‖z‖=1 → α≤(complexLaurentEval
      (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤β) →
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    let L := max |Real.log α| |Real.log β|
    let η := 2/(2:ℝ)^t+E/(α-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    E<α → (2:ℝ)^k*L≤(R:ℝ) → H≤1/(2:ℝ)^(u+2*R+4) →
    1<r → r≤2 → 0≤εa → εa≤1/2 →
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    let K := max 1 (∑ i : Fin (n+1), if i.val=0 then ‖c i‖ else 2*‖c i‖)
    Real.cosh ((n:ℝ)*Real.log r)-1≤(α/K)/2 →
    4*(Real.log (2/(α/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    let run := hermitianNativeExp b k t R u a
    let F := ((3:ℝ)^k*(2/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*R)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k
    let Δ := ((n+1:ℕ):ℝ)*(F+2*Real.sqrt K*εa)
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData n k,
      run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeExpTransforms n t k R u half ∧ data.output.precision=u+k ∧
      (hermitianNativeArrayPolynomial data.output).natDegree≤n ∧
      ∀ z : ℂ, ‖z‖=1 →
        |‖(hermitianNativeArrayPolynomial data.output).eval z‖^2-(complexLaurentEval c z).re|≤
          Δ*(2*Real.sqrt K+Δ) := hermitian_native_circle_correct

private noncomputable def weightedExample : Fin 3 → ℂ := fun i =>
  if i.val=0 then (3/4:ℂ) else if i.val=1 then (-1/6:ℂ) else (-1/12:ℂ)

/-- Exact mass arithmetic prevents replacing weighted Hermitian mass by a
coefficient maximum or forgetting the two non-DC halves. -/
example : hermitianProfileMass weightedExample=(5/4:ℝ) ∧
    hermitianNativeProofScale weightedExample=(5/4:ℝ) := by
  norm_num [hermitianNativeProofScale,hermitianProfileMass,weightedExample,
    Fin.sum_univ_succ,Complex.norm_real,Real.norm_eq_abs]

/-- The older native k=0 program is not silently covered by the analytic gate. -/
example : ¬(1≤(0:ℕ)) := by decide

private def wordArrayFixture : GaussianDyadicArray 0 := ⟨2,Vector.ofFn (fun _ => (3,-1))⟩

/-- Interpretation uses the array's own precision without another sqrt/round. -/
example : (hermitianNativeArrayPolynomial wordArrayFixture).coeff 0=
    (3/4:ℂ)-(1/4:ℂ)*Complex.I := by
  norm_num [wordArrayFixture,hermitianNativeArrayPolynomial,generalFloorInput,
    laurentCoefficientPolynomial_coeff,Vector.getElem_ofFn,gaussianScalarDecode]
  apply Complex.ext <;> norm_num

/-- Complete source/annulus contract, with Gamma paid a second time only when
comparing the actual finite tail to the ghost true H rather than its returned S. -/
example : ∀ (d m b k t R u : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ) (r εa : ℝ),
    xs.length = d + 1 → 1 ≤ m → m ≤ d → 0<κ → κ≤B → 0<ρ → ρ≤1 →
    0≤δ → P.natDegree≤d → ‖τ‖=1 → (h 0).im=0 →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ) →
    (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1) →
    (∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ)) →
    (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4 →
    1≤b → 1≤t → 1≤u → 1≤k → 2*(d-m)<2^k →
    1<r → r≤2 → 0≤εa → εa≤1/2 →
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeExp xs d m κ B ρ b k t R u
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let K := max 1 (∑ i : Fin (d-m+1), if i.val=0 then ‖c i‖ else 2*‖c i‖)
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    let L := max |Real.log ((κ:ℝ)/2)| |Real.log ((B:ℝ)+(Γ:ℝ))|
    let η := 2/(2:ℝ)^t+E/((κ:ℝ)/2-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    let F := ((3:ℝ)^k*(2/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*R)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k
    let Δ := ((d-m+1:ℕ):ℝ)*(F+2*Real.sqrt K*εa)
    Γ≤κ/2 → E<(κ:ℝ)/2 → (2:ℝ)^k*L≤(R:ℝ) → H≤1/(2:ℝ)^(u+2*R+4) →
    Real.cosh (((d-m:ℕ):ℝ)*Real.log r)-1≤(((κ:ℝ)/2)/K)/2 →
    4*(Real.log (2/(((κ:ℝ)/2)/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    out.source=noisyContactProfile xs d m κ B ρ ∧
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData (d-m) k,
      out.transform.halfRun.projection=some half ∧ out.transform.tail=some data ∧
      data=hermitianNativeExpTransforms (d-m) t k R u half ∧ data.output.precision=u+k ∧
      (hermitianNativeArrayPolynomial data.output).natDegree≤d-m ∧
      ∀ z : ℂ, ‖z‖=1 →
        |‖(hermitianNativeArrayPolynomial data.output).eval z‖^2-(complexLaurentEval c z).re|≤
          Δ*(2*Real.sqrt K+Δ) ∧
        |‖(hermitianNativeArrayPolynomial data.output).eval z‖^2-(complexLaurentEval h z).re|≤
          Δ*(2*Real.sqrt K+Δ)+(Γ:ℝ) := noisy_profile_native_circle_correct

end QuantumAlgorithmResearchTests.QSPHermitianNativeCircle

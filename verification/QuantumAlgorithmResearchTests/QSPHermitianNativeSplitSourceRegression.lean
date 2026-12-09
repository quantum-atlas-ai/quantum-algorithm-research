import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSplitSource
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeSplitSource
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- The generic array bridge retains exact word precision, real DC, weighted
mass, the normalized annulus and the FULL alias condition. It is a mathematical
transport; the complete source consumer below derives its error premise. -/
example : ∀ (n k u : ℕ) (a : GaussianDyadicArray n) (c : Fin (n+1) → ℂ) (α r εa F : ℝ),
    (c 0).im=0 → 0<α → (∀ z : ℂ, ‖z‖=1 → α≤(complexLaurentEval c z).re) →
    1≤k → 2*n<2^k → 1<r → r≤2 → 0≤εa → εa≤1/2 → 0≤F → a.precision=u+k →
    (∀ i : Fin (n+1), ‖gaussianScalarDecode (u+k) a.coefficients[i.val]-
      hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤F) →
    let K := max 1 (∑ i : Fin (n+1), if i.val=0 then ‖c i‖ else 2*‖c i‖)
    let Δ := ((n+1:ℕ):ℝ)*(F+2*Real.sqrt K*εa)
    Real.cosh ((n:ℝ)*Real.log r)-1≤(α/K)/2 →
    4*(Real.log (2/(α/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    (hermitianNativeArrayPolynomial a).natDegree≤n ∧
    ∀ z : ℂ, ‖z‖=1 → |‖(hermitianNativeArrayPolynomial a).eval z‖^2-
      (complexLaurentEval c z).re|≤Δ*(2*Real.sqrt K+Δ) := hermitian_native_array_circle_of_fft_error

/-- The packet/final transport keeps every premise and the complete final
rounding expression, allowing v=0 and arbitrary nonnegative reinsertion error. -/
example : ∀ (d m v : ℕ) (a : GaussianDyadicArray (d-m)) (point : GaussianIntegerFraction)
    (P : Polynomial ℂ) (τ : ℂ) (H : ℂ → ℝ) (B ρ ε : ℝ),
    m≤d → (0<point.denominator ∧ ‖gaussianPointValue point‖=1) →
    ‖τ‖=1 → ‖gaussianPointValue point-τ‖≤ρ → 0≤B → 0≤ρ → 0≤ε →
    (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*H z=1) →
    (∀ z : ℂ, ‖z‖=1 → 0≤H z ∧ H z≤B) →
    (∀ z : ℂ, ‖z‖=1 → |‖(hermitianNativeArrayPolynomial a).eval z‖^2-H z|≤ε) →
    let data := hermitianNativeCompletionTransforms d m v point a
    let J := (4:ℝ)^m*(ε+B*(m:ℝ)*ρ)
    let D := ((d+1:ℕ):ℝ)*(2/(2:ℝ)^v)
    0<data.inserted.output.denominator ∧ data.inserted.output.coefficients.length=d+1 ∧
    boundaryReinsertionPolynomial data.inserted.output=(X-C (gaussianPointValue point))^m*
      hermitianNativeArrayPolynomial a ∧ data.output.precision=v ∧
    (hermitianNativeArrayPolynomial data.output).natDegree≤d ∧
    ∀ z : ℂ, ‖z‖=1 →
      circleResidual P (hermitianNativeArrayPolynomial data.output) z≤J+2*(1+J)*D+D^2 ∧
      ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
        circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤J+2*(1+J)*D+D^2 :=
  hermitian_native_completion_transport

/-- Complete original-source statement: no intermediate success/error/point
certificate is an input; both values and series belong to the SAME split tail. -/
example : ∀ (d m k s v : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ) (r εa : ℝ),
    xs.length=d+1 → 1 ≤ m → m≤d → 0<κ → κ≤B → 0<ρ → ρ≤1 →
    0≤δ → P.natDegree≤d → ‖τ‖=1 → (h 0).im=0 →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ) →
    (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1) →
    (∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ)) →
    (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4 →
    1≤k → 2*(d-m)<2^k → 1<r → r≤2 → 0≤εa → εa≤1/2 →
    let U := noisyPacketMass d xs+δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*((2*U+δ)*δ+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeSplitCompletion xs d m κ B ρ δ k s v
    let q := Vector.ofFn (fun i : Fin (d-m+1) => out.run.previous.source.half.getD i.val gzero)
    let M := ∑ i : Fin (d-m+1), (q[i.val].1.num.natAbs+q[i.val].2.num.natAbs)
    let α : ℚ := κ/2
    let β : ℚ := B+Γ
    let l := α.num.natAbs.size+α.den.size+(β.num.natAbs.size+β.den.size)
    let u := 2*k+(s+1)+(k+1).size+(2^(2*l)+1).size+2
    let t := 2*k+(u+2*l+3+2*k+2)+(k+1).size+(l+1).size+2
    let b := 2*k+(t+α.den.size+2)+(k+1).size+(M+1).size+2
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.run.previous.source.half.getD i.val gzero)
    let K := max 1 (∑ i : Fin (d-m+1), if i.val=0 then ‖c i‖ else 2*‖c i‖)
    let Δ := ((d-m+1:ℕ):ℝ)*(1/(2:ℝ)^(s+k)+2*Real.sqrt K*εa)
    let ε := Δ*(2*Real.sqrt K+Δ)+(Γ:ℝ)
    let J := (4:ℝ)^m*(ε+(B:ℝ)*(m:ℝ)*(ρ:ℝ))
    let D := ((d+1:ℕ):ℝ)*(2/(2:ℝ)^v)
    Γ≤κ/2 →
    Real.cosh (((d-m:ℕ):ℝ)*Real.log r)-1≤(((κ:ℝ)/2)/K)/2 →
    4*(Real.log (2/(((κ:ℝ)/2)/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    out.run.previous.source=noisyContactProfile xs d m κ B ρ ∧
    out.split.parameters=⟨M,l,l,u,t,b⟩ ∧
    out.run.previous.transform.halfRun=out.split.halfRun ∧
    out.run.previous.transform.tail=out.split.tail.map (fun data => data.value) ∧
    ∃ half : HermitianNativeHalfData k, ∃ tail : HermitianNativeSplitExpData (d-m) k,
    ∃ data : HermitianNativeCompletionData d,
      out.split.halfRun.projection=some half ∧ out.split.tail=some tail ∧
      tail=hermitianNativeSplitExpTransforms (d-m) t k l u half ∧
      out.run.previous.transform.tail=some tail.value ∧ out.run.completion=some data ∧
      data=hermitianNativeCompletionTransforms d m v out.run.previous.source.encodedSelected tail.value.output ∧
      tail.value.output.precision=u+k ∧
      (∀ j : Fin (2^k), tail.value.exponentials[j.val]=tail.scalarRuns[j.val].value ∧
        tail.scalarRuns[j.val].value=gaussianSplitExp (t+k+1) half.samples.values[j.val] (l+1) u) ∧
      (∑ j : Fin (2^k), (tail.scalarRuns[j.val].realTerms+tail.scalarRuns[j.val].phaseTerms+tail.scalarRuns[j.val].piTerms))≤
        2^k*(6*s+24*k+36*l+8*(k+1).size+2*(l+1).size+2*l.size+196) ∧
      0<data.inserted.output.denominator ∧ data.inserted.output.coefficients.length=d+1 ∧
      boundaryReinsertionPolynomial data.inserted.output=
        (X-C (gaussianPointValue out.run.previous.source.encodedSelected))^m*hermitianNativeArrayPolynomial tail.value.output ∧
      data.output.precision=v ∧ (hermitianNativeArrayPolynomial data.output).natDegree≤d ∧
      ∀ z : ℂ, ‖z‖=1 →
        circleResidual P (hermitianNativeArrayPolynomial data.output) z≤J+2*(1+J)*D+D^2 ∧
        ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
          circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤J+2*(1+J)*D+D^2 :=
  noisy_profile_native_split_completion_correct

/-- Exact structural view for all inputs; no injectivity of .value is assumed. -/
example (xs : List GaussianRat) (d m : ℕ) (κ B ρ δ : ℚ) (k s v : ℕ) :
    let out := noisyProfileNativeSplitCompletion xs d m κ B ρ δ k s v
    out.run.previous.transform.tail=out.split.tail.map (fun data => data.value) := rfl

/-- A failed split tail is exactly a failed final continuation. This is an
all-input map-boundary theorem, not an executed noisy-source failure fixture. -/
example (xs : List GaussianRat) (d m : ℕ) (κ B ρ δ : ℚ) (k s v : ℕ) :
    let out := noisyProfileNativeSplitCompletion xs d m κ B ρ δ k s v
    out.split.tail=none ↔ out.run.completion=none := by
  dsimp only [noisyProfileNativeSplitCompletion,hermitianNativeCompletionContinue]
  simp only [Option.map_eq_none_iff]

end QuantumAlgorithmResearchTests.QSPHermitianNativeSplitSource

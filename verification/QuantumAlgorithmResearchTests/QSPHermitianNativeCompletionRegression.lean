import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeCompletion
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
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeCompletion
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

private def syntheticTail : GaussianDyadicArray 0 := ⟨0,Vector.ofFn (fun _ => (1,0))⟩
private def syntheticPoint : GaussianIntegerFraction := ⟨(3,4),5⟩
private def syntheticCompletion : HermitianNativeCompletionData 2 :=
  hermitianNativeCompletionTransforms 2 2 3 syntheticPoint syntheticTail

/-- Synthetic tail/point input, ACTUAL integer carrier and signed binary round.
The odd common denominator remains 25 until the final 2^3 round. -/
example : syntheticCompletion.inserted.output.denominator=25 ∧
    syntheticCompletion.inserted.output.coefficients=[(-7,24),(-30,-40),(25,0)] ∧
    syntheticCompletion.output.precision=3 ∧
    syntheticCompletion.output.coefficients=Vector.ofFn (fun i : Fin 3 =>
      if i.val=0 then (-3,7) else if i.val=1 then (-10,-13) else (8,0)) := by decide

/-- Negative signed floor is not truncation toward zero; same non-dyadic D. -/
example : (hermitianNativePacketRound 0 1 ⟨3,[(-1,1)]⟩).coefficients[0]=(-1,0) := by decide

/-- Exception-boundary check only: a missing actual upstream tail is retained
as a missing completion, and the entire returned earlier object is preserved. -/
example (d m k v : ℕ) (earlier : NoisyProfileNativeExpRun (d-m) k)
    (h : earlier.transform.tail=none) :
    (hermitianNativeCompletionContinue d m k v earlier).previous=earlier ∧
    (hermitianNativeCompletionContinue d m k v earlier).completion=none := by
  refine ⟨rfl,?_⟩
  change Option.map _ earlier.transform.tail=none
  rw [h];rfl

/-- Full original-source statement: all numerical/annulus budgets, original B
position term and final rounding are expanded independently. No intermediate
accuracy/position/factor certificate is supplied to this actual producer. -/
example : ∀ (d m b k t R u v : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ) (r εa : ℝ),
    xs.length=d+1 → 1 ≤ m → m≤d → 0<κ → κ≤B → 0<ρ → ρ≤1 →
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
    let run := noisyProfileNativeCompletion xs d m κ B ρ b k t R u v
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (run.previous.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let K := max 1 (∑ i : Fin (d-m+1), if i.val=0 then ‖c i‖ else 2*‖c i‖)
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    let L := max |Real.log ((κ:ℝ)/2)| |Real.log ((B:ℝ)+(Γ:ℝ))|
    let η := 2/(2:ℝ)^t+E/((κ:ℝ)/2-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    let F := ((3:ℝ)^k*(2/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*R)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k
    let Δ := ((d-m+1:ℕ):ℝ)*(F+2*Real.sqrt K*εa)
    let ε := Δ*(2*Real.sqrt K+Δ)+(Γ:ℝ)
    let J := (4:ℝ)^m*(ε+(B:ℝ)*(m:ℝ)*(ρ:ℝ))
    let Dout := ((d+1:ℕ):ℝ)*(2/(2:ℝ)^v)
    Γ≤κ/2 → E<(κ:ℝ)/2 → (2:ℝ)^k*L≤(R:ℝ) → H≤1/(2:ℝ)^(u+2*R+4) →
    Real.cosh (((d-m:ℕ):ℝ)*Real.log r)-1≤(((κ:ℝ)/2)/K)/2 →
    4*(Real.log (2/(((κ:ℝ)/2)/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    run.previous.source=noisyContactProfile xs d m κ B ρ ∧
    ∃ half : HermitianNativeHalfData k, ∃ tail : HermitianNativeExpData (d-m) k,
    ∃ data : HermitianNativeCompletionData d,
      run.previous.transform.halfRun.projection=some half ∧ run.previous.transform.tail=some tail ∧
      run.completion=some data ∧
      data=hermitianNativeCompletionTransforms d m v run.previous.source.encodedSelected tail.output ∧
      0<data.inserted.output.denominator ∧ data.inserted.output.coefficients.length=d+1 ∧
      boundaryReinsertionPolynomial data.inserted.output=
        (X-C (gaussianPointValue run.previous.source.encodedSelected))^m*hermitianNativeArrayPolynomial tail.output ∧
      data.output.precision=v ∧ (hermitianNativeArrayPolynomial data.output).natDegree≤d ∧
      ∀ z : ℂ, ‖z‖=1 →
        circleResidual P (hermitianNativeArrayPolynomial data.output) z≤J+2*(1+J)*Dout+Dout^2 ∧
        ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
          circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤
          J+2*(1+J)*Dout+Dout^2 := noisy_profile_native_completion_correct

end QuantumAlgorithmResearchTests.QSPHermitianNativeCompletion

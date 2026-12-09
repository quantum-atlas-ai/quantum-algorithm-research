import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSelectedSource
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
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeSelectedSource
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- A SUM bound, not merely each coefficient <= the full cap. -/
example : ∀ (n : ℕ) (a : Vector GaussianRat (n+1)),
    (∑ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖)≤
      ((∑ i : Fin (n+1), (a[i.val].1.num.natAbs+a[i.val].2.num.natAbs):ℕ):ℝ) :=
  hermitian_native_sum_norm_cap

/-- The selected SUCCESSFUL exp-stage cutoff product, not a wall-time/bit
or failed-guard cost theorem. Expand B=R+1 and exp accuracy u+2 literally. -/
example : ∀ (n k s : ℕ) (_a : Vector GaussianRat (n+1)) (α β : ℚ),
    let l := α.num.natAbs.size+α.den.size+(β.num.natAbs.size+β.den.size)
    let R := 2^k*l
    let u := 2*k+s+(k+1).size+(2^(2*R)+1).size+2
    4*(2^k)^2*l≤2^k*((u+2)+2*2^((R+2).size+1)+((R+2).size+1)+3) :=
  hermitian_native_selected_exp_terms_lower

/-- Only the finite Gamma control calculation is evaluated here; this is NOT
an execution or success fixture for a promised noisy source/locator/FFT run. -/
example : noisyProfileNativeGamma [(0,0),(0,0)] 1 1 (1/8) 0=(1/8:ℚ) := by
  norm_num [noisyProfileNativeGamma,noisyPacketMass,Fin.sum_univ_succ]

/-- Actual missing-tail continuation boundary. No successful source or
cost-trace equivalence with the older free-control producer is asserted. -/
example (xs : List GaussianRat) (d m : ℕ) (κ B ρ δ : ℚ) (k s v : ℕ)
    (h : (noisyProfileNativeSelectedCompletion xs d m κ B ρ δ k s v).run.previous.transform.tail=none) :
    (noisyProfileNativeSelectedCompletion xs d m κ B ρ δ k s v).run.completion=none := by
  change Option.map _ (noisyProfileNativeSelectedCompletion xs d m κ B ρ δ k s v).run.previous.transform.tail=none
  rw [h];rfl

/-- Every original source/locator/annulus condition remains. Numerical
parameters are computed from THIS returned half, not extra caller inputs.
The selected residual formula and exact parameter constructor are expanded. -/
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
    let out := noisyProfileNativeSelectedCompletion xs d m κ B ρ δ k s v
    let a := Vector.ofFn (fun i : Fin (d-m+1) => out.run.previous.source.half.getD i.val gzero)
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.run.previous.source.half.getD i.val gzero)
    let K := max 1 (∑ i : Fin (d-m+1), if i.val=0 then ‖c i‖ else 2*‖c i‖)
    let Mcap := ∑ i : Fin (d-m+1), (a[i.val].1.num.natAbs+a[i.val].2.num.natAbs)
    let l := (κ/2).num.natAbs.size+(κ/2).den.size+((B+Γ).num.natAbs.size+(B+Γ).den.size)
    let R := 2^k*l
    let u := 2*k+s+(k+1).size+(2^(2*R)+1).size+2
    let q := u+2*R+4
    let t := 2*k+(q+2*k+2)+(k+1).size+(l+1).size+2
    let b := 2*k+(t+(κ/2).den.size+2)+(k+1).size+(Mcap+1).size+2
    let Δ := ((d-m+1:ℕ):ℝ)*(1/(2:ℝ)^(s+k)+2*Real.sqrt K*εa)
    let ε := Δ*(2*Real.sqrt K+Δ)+(Γ:ℝ)
    let J := (4:ℝ)^m*(ε+(B:ℝ)*(m:ℝ)*(ρ:ℝ))
    let Dout := ((d+1:ℕ):ℝ)*(2/(2:ℝ)^v)
    Γ≤κ/2 →
    Real.cosh (((d-m:ℕ):ℝ)*Real.log r)-1≤(((κ:ℝ)/2)/K)/2 →
    4*(Real.log (2/(((κ:ℝ)/2)/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    out.run.previous.source=noisyContactProfile xs d m κ B ρ ∧
    out.parameters=⟨Mcap,l,R,u,t,b⟩ ∧
    ∃ half : HermitianNativeHalfData k, ∃ tail : HermitianNativeExpData (d-m) k,
    ∃ data : HermitianNativeCompletionData d,
      out.run.previous.transform.halfRun.projection=some half ∧ out.run.previous.transform.tail=some tail ∧
      out.run.completion=some data ∧
      data=hermitianNativeCompletionTransforms d m v out.run.previous.source.encodedSelected tail.output ∧
      0<data.inserted.output.denominator ∧ data.inserted.output.coefficients.length=d+1 ∧
      boundaryReinsertionPolynomial data.inserted.output=
        (X-C (gaussianPointValue out.run.previous.source.encodedSelected))^m*hermitianNativeArrayPolynomial tail.output ∧
      data.output.precision=v ∧ (hermitianNativeArrayPolynomial data.output).natDegree≤d ∧
      ∀ z : ℂ, ‖z‖=1 →
        circleResidual P (hermitianNativeArrayPolynomial data.output) z≤J+2*(1+J)*Dout+Dout^2 ∧
        ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
          circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤
          J+2*(1+J)*Dout+Dout^2 := noisy_profile_native_selected_completion_correct

end QuantumAlgorithmResearchTests.QSPHermitianNativeSelectedSource

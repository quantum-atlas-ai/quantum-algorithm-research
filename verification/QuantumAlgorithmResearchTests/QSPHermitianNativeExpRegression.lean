import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeExp
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeExp
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

/-- Every scalar error/magnitude condition is expanded independently; there is
no supplied accuracy witness for the actual half, exp or final FFT array. -/
example : ∀ (n k b t R u : ℕ) (a : Vector GaussianRat (n+1)) (M α β : ℝ),
    1≤b → 1≤t → 1≤u → 0≤M →
    (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤M) → 2*n<2^k →
    (∀ z : ℂ, ‖z‖=1 →
      α≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤β) →
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    let L := max |Real.log α| |Real.log β|
    let η := 2/(2:ℝ)^t+E/(α-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    E<α → (2:ℝ)^k*L≤(R:ℝ) → H≤1/(2:ℝ)^(u+2*R+4) →
    let run := hermitianNativeExp b k t R u a
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    let F := ((3:ℝ)^k*(2/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*R)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData n k,
      run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeExpTransforms n t k R u half ∧ data.output.precision=u+k ∧
      ∀ i : Fin (n+1), i.val<2^k ∧
        ‖gaussianScalarDecode (u+k) data.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤F := hermitian_native_exp_correct

private def syntheticZeroHalf : HermitianNativeHalfData 0 :=
  let zero := gaussianDyadicFFT 0 0 (fun l => Fin.elim0 l) (fun _ => (0,0))
  ⟨zero,Vector.ofFn (fun _ => (0,0)),zero⟩

private theorem zero_series (s : ℕ) :
    gaussianExpSeriesRun (0,0) (s+1)=((0,0),(1,0)) := by
  induction s with
  | zero => norm_num [gaussianExpSeriesRun,gmul,gadd,gone,gzero]
  | succ s ih =>
    rw [gaussianExpSeriesRun,ih]
    norm_num [gmul,gadd,gone,gzero]

private theorem exp_zero_fixture : gaussianDyadicExp 1 (0,0) 1 1=(2,0) := by
  have hs := zero_series 24
  norm_num [gaussianDyadicExp,gaussianExpApprox,gaussianExpScale,gaussianExpTerms,
    show (2:ℕ).size=2 by decide,hs,squareLoop,squareGaussianRat,
    gaussian_rational_round_eq_floor]

private def syntheticZeroExp : HermitianNativeExpData 0 0 :=
  hermitianNativeExpTransforms 0 0 0 0 1 syntheticZeroHalf

/-- This is a synthetic downstream-stage fixture, not a full source run.
The actual exp of zero gives one, then the N=1 FFT/materializer retain its word. -/
example : syntheticZeroExp.exponentials[0]=(2,0) ∧ syntheticZeroExp.coefficients.values[0]=(2,0) ∧
    syntheticZeroExp.output.precision=1 ∧ syntheticZeroExp.output.coefficients[0]=(2,0) := by
  norm_num [syntheticZeroExp,hermitianNativeExpTransforms,syntheticZeroHalf,exp_zero_fixture,
    gaussianDyadicFFT,Vector.getElem_map,Vector.getElem_ofFn,gaussianScalarConj]

private def syntheticNoHalf : HermitianNativeHalfRun 0 :=
  ⟨⟨gaussianDyadicFFT 0 0 (fun l => Fin.elim0 l) (fun _ => (0,0)),none⟩,none⟩

/-- Synthetic None continuation performs no finite exp/final transform. -/
example : (hermitianNativeExpContinue 0 0 0 0 0 syntheticNoHalf).halfRun=syntheticNoHalf ∧
    (hermitianNativeExpContinue 0 0 0 0 0 syntheticNoHalf).tail=none := by
  exact ⟨rfl,rfl⟩

/-- Actual original rational data's early rejection, not the synthetic boundary. -/
example : (hermitianNativeExp 2 0 0 0 0
    (Vector.ofFn (fun _ : Fin 1 => ((1/8:ℚ),0)))).tail=none := by
  norm_num [hermitianNativeExp,hermitianNativeExpContinue,hermitianNativeHalf,
    hermitianNativeHalfContinue,hermitianNativeLog,hermitianNativeSamples,
    hermitianNativePack,hermitianNativeRound,gaussianDyadicPositiveFFT,
    gaussianDyadicFFT,Vector.getElem_map,Vector.getElem_ofFn,gaussianScalarConj,
    gaussian_rational_round_eq_floor]

/-- Complete original source theorem with all Gamma and new scalar precision
conditions. Its conclusion concerns only the actual returned-profile discrete benchmark. -/
example : ∀ (d m b k t R u : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ),
    xs.length = d + 1 → 1 ≤ m → m ≤ d → 0<κ → κ≤B → 0<ρ → ρ≤1 →
    0≤δ → P.natDegree≤d → ‖τ‖=1 → (h 0).im=0 →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ) →
    (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1) →
    (∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ)) →
    (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4 →
    1≤b → 1≤t → 1≤u → 2*(d-m)<2^k →
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let out := noisyProfileNativeExp xs d m κ B ρ b k t R u
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*(M+1)*(2/(2:ℝ)^b))
    let L := max |Real.log ((κ:ℝ)/2)| |Real.log ((B:ℝ)+(Γ:ℝ))|
    let η := 2/(2:ℝ)^t+E/((κ:ℝ)/2-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    let F := ((3:ℝ)^k*(2/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*R)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k
    Γ≤κ/2 → E<(κ:ℝ)/2 → (2:ℝ)^k*L≤(R:ℝ) → H≤1/(2:ℝ)^(u+2*R+4) →
    out.source=noisyContactProfile xs d m κ B ρ ∧
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData (d-m) k,
      out.transform.halfRun.projection=some half ∧ out.transform.tail=some data ∧
      data=hermitianNativeExpTransforms (d-m) t k R u half ∧ data.output.precision=u+k ∧
      ∀ i : Fin (d-m+1), i.val<2^k ∧
        ‖gaussianScalarDecode (u+k) data.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤F := noisy_profile_native_exp_correct

end QuantumAlgorithmResearchTests.QSPHermitianNativeExp

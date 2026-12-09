import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativePrecision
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

/-! # Once-computed original source with selected numerical precisions

The finite noise cap delta is a rational control, not the true source/error.
The native source/profile is computed once. Its literal half supplies the
integer metadata selector, and the same selected tail feeds actual carrier and
binary final rounding. The equality with the old free-control producer below
is a returned-VALUE proof, not a time/heap/trace equivalence theorem.
Grid/locator/annulus/alias and final precision controls remain explicit; no
original-target or complete resource/rate claim is made here.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The same original Gamma formula, now a finite rational control calculation. -/
def noisyProfileNativeGamma (xs : List GaussianRat) (d m : ℕ) (ρ δ : ℚ) : ℚ :=
  let U := noisyPacketMass d xs+δ
  ((2*d).choose (2*m):ℚ)*((2*U+δ)*δ+(2*d-m:ℕ)*(1+U^2)*ρ)

structure NoisyProfileNativeSelectedCompletionRun (d m k : ℕ) where
  parameters : HermitianNativePrecisions
  run : HermitianNativeCompletionRun d m k

/-- Explicit source and metadata sharing: neither source nor selector is run
again to obtain the tail, carrier point or final integer output. -/
def noisyProfileNativeSelectedCompletion (xs : List GaussianRat) (d m : ℕ) (κ B ρ δ : ℚ)
    (k s v : ℕ) : NoisyProfileNativeSelectedCompletionRun d m k :=
  let source := noisyContactProfile xs d m κ B ρ
  let Γ := noisyProfileNativeGamma xs d m ρ δ
  let a := Vector.ofFn (fun i : Fin (d-m+1) => source.half.getD i.val gzero)
  let p := hermitianNativePrecisions k s a (κ/2) (B+Γ)
  let previous : NoisyProfileNativeExpRun (d-m) k :=
    ⟨source,hermitianNativeExp p.sampling k p.logarithm p.expCap p.finalFFT a⟩
  ⟨p,hermitianNativeCompletionContinue d m k v previous⟩

noncomputable section

private theorem selected_source_value_eq (xs : List GaussianRat) (d m : ℕ) (κ B ρ δ : ℚ)
    (k s v : ℕ) :
    let out := noisyProfileNativeSelectedCompletion xs d m κ B ρ δ k s v
    out.run=noisyProfileNativeCompletion xs d m κ B ρ out.parameters.sampling k
      out.parameters.logarithm out.parameters.expCap out.parameters.finalFFT v := by
  rfl

private theorem numerical_mass_transport (k b t : ℕ) (M C α L : ℝ)
    (hM : 0≤M) (hMC : M≤C)
    (hguard : hermitianNativeSampleBudget k b C<α) :
    hermitianNativeSampleBudget k b M<α ∧
    hermitianNativeHalfBudget k t L (hermitianNativeLogBudget k b t M α)≤
      hermitianNativeHalfBudget k t L (hermitianNativeLogBudget k b t C α) := by
  let E := hermitianNativeSampleBudget k b M
  let F := hermitianNativeSampleBudget k b C
  have hEF : E≤F := by
    apply mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ)≤3^k)
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hMC (le_refl 1)) (Nat.cast_nonneg k)) (by positivity))
  have hE0 : 0≤E := by dsimp [E,hermitianNativeSampleBudget];positivity
  have hF0 : 0≤F := hE0.trans hEF
  have hgapF : 0<α-F := sub_pos.mpr hguard
  have hgapE : 0<α-E := by linarith
  have hratio : E/(α-E)≤F/(α-F) := by
    calc
      _ ≤ F/(α-E) := div_le_div_of_nonneg_right hEF hgapE.le
      _ ≤ _ := div_le_div_of_nonneg_left hF0 hgapF (by linarith)
  have hlog : hermitianNativeLogBudget k b t M α≤hermitianNativeLogBudget k b t C α :=
    add_le_add (le_refl _) hratio
  have hcoeff : hermitianNativeCoefficientBudget k t L (hermitianNativeLogBudget k b t M α)≤
      hermitianNativeCoefficientBudget k t L (hermitianNativeLogBudget k b t C α) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hlog (le_refl _)) (by positivity)) (by positivity)
  exact ⟨hEF.trans_lt hguard,mul_le_mul_of_nonneg_left (add_le_add hcoeff (le_refl _)) (by positivity)⟩

def hermitianNativeSelectedCircleBudget (n k s : ℕ) (K εa : ℝ) : ℝ :=
  let Δ := ((n+1:ℕ):ℝ)*(1/(2:ℝ)^(s+k)+2*Real.sqrt K*εa)
  Δ*(2*Real.sqrt K+Δ)

private theorem selected_final_budget (d m k s R u v : ℕ) (K εa Γ B ρ : ℝ)
    (hε : 0≤εa) (hF : hermitianNativeFinalBudget k R u≤1/(2:ℝ)^(s+k)) :
    hermitianNativeFinalResidualBudget d m v
        (hermitianNativeCircleBudget (d-m) k R u K εa+Γ) B ρ≤
      hermitianNativeFinalResidualBudget d m v
        (hermitianNativeSelectedCircleBudget (d-m) k s K εa+Γ) B ρ := by
  let x := ((d-m+1:ℕ):ℝ)*(hermitianNativeFinalBudget k R u+2*Real.sqrt K*εa)
  let y := ((d-m+1:ℕ):ℝ)*(1/(2:ℝ)^(s+k)+2*Real.sqrt K*εa)
  have hx : 0≤x := by dsimp [x,hermitianNativeFinalBudget];positivity
  have hy : 0≤y := by dsimp [y];positivity
  have hxy : x≤y := mul_le_mul_of_nonneg_left (add_le_add hF (le_refl _)) (by positivity)
  have he : x*(2*Real.sqrt K+x)≤y*(2*Real.sqrt K+y) :=
    mul_le_mul hxy (add_le_add (le_refl (2*Real.sqrt K)) hxy) (by positivity) hy
  have hJ : hermitianNativeReinsertionBudget m
      (hermitianNativeCircleBudget (d-m) k R u K εa+Γ) B ρ≤
      hermitianNativeReinsertionBudget m
      (hermitianNativeSelectedCircleBudget (d-m) k s K εa+Γ) B ρ :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add he (le_refl Γ)) (le_refl _)) (by positivity)
  let D := ((d+1:ℕ):ℝ)*(2/(2:ℝ)^v)
  exact add_le_add (add_le_add hJ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hJ) (by norm_num : (0:ℝ)≤2))
    (by positivity))) (le_refl (D^2))

/-- Full original-source consumer with numerics GENERATED from THIS half.
No free b/t/R/u, first-sample guard or half-error precision premise remains.
The original locator/Gamma and normalized-annulus/alias conditions are kept. -/
theorem noisy_profile_native_selected_completion_correct
    (d m k s v : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ) (r εa : ℝ)
    (hlen : xs.length=d+1) (hm : 1 ≤ m) (hmd : m≤d)
    (hκ : 0<κ) (hκB : κ≤B) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hτ : ‖τ‖=1) (h0 : (h 0).im=0)
    (hdist : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ))
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ))
    (hbudget : (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4)
    (hk : 1≤k) (hfit : 2*(d-m)<2^k) (hr : 1<r) (hr2 : r≤2) (hε : 0≤εa) (hεhalf : εa≤1/2) :
    let Γ := noisyProfileNativeGamma xs d m ρ δ
    let out := noisyProfileNativeSelectedCompletion xs d m κ B ρ δ k s v
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (out.run.previous.source.half.getD i.val gzero)
    let K := hermitianNativeProofScale c
    let ε := hermitianNativeSelectedCircleBudget (d-m) k s K εa+(Γ:ℝ)
    Γ≤κ/2 →
    Real.cosh (((d-m:ℕ):ℝ)*Real.log r)-1≤(((κ:ℝ)/2)/K)/2 →
    4*(Real.log (2/(((κ:ℝ)/2)/K))+Real.pi/2)/((r-1)*r^(2^k/2))≤εa →
    out.run.previous.source=noisyContactProfile xs d m κ B ρ ∧
    out.parameters=hermitianNativePrecisions k s
      (Vector.ofFn (fun i : Fin (d-m+1) => out.run.previous.source.half.getD i.val gzero)) (κ/2) (B+Γ) ∧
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
        circleResidual P (hermitianNativeArrayPolynomial data.output) z≤
          hermitianNativeFinalResidualBudget d m v ε (B:ℝ) (ρ:ℝ) ∧
        ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
          circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤
          hermitianNativeFinalResidualBudget d m v ε (B:ℝ) (ρ:ℝ) := by
  dsimp only
  intro hΓ hannulus halias
  let source := noisyContactProfile xs d m κ B ρ
  let a := Vector.ofFn (fun i : Fin (d-m+1) => source.half.getD i.val gzero)
  let Γ := noisyProfileNativeGamma xs d m ρ δ
  let p := hermitianNativePrecisions k s a (κ/2) (B+Γ)
  let c := fun i : Fin (d-m+1) => gaussianRatComplex (source.half.getD i.val gzero)
  let M := ∑ i, ‖c i‖
  have hΓ0 : (0:ℚ)≤Γ := by dsimp [Γ,noisyProfileNativeGamma,noisyPacketMass];positivity
  have hα : (0:ℚ)<κ/2 := by positivity
  have hβ : (0:ℚ)<B+Γ := by linarith
  obtain ⟨hb,ht,hu,ha,hguard,hR,hprec,hF⟩ :=
    hermitian_native_selected_budgets (d-m) k s a (κ/2) (B+Γ) hα hβ
  simp only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_add] at hguard hR hprec
  have hM0 : 0≤M := Finset.sum_nonneg (fun i _ => norm_nonneg (c i))
  have hcap : p.coefficientCap = hermitianNativeCoefficientCap a := rfl
  have hMC : M≤(p.coefficientCap:ℝ) := by
    simpa only [hcap,a,Vector.getElem_ofFn,c,M] using hermitian_native_sum_norm_cap (d-m) a
  have htransfer := numerical_mass_transport k p.sampling p.logarithm M (p.coefficientCap:ℝ)
    ((κ:ℝ)/2) (hermitianNativeLogWindow ((κ:ℝ)/2) ((B:ℝ)+(Γ:ℝ))) hM0 hMC hguard
  have old := noisy_profile_native_completion_correct d m p.sampling k p.logarithm p.expCap p.finalFFT v
    xs κ B ρ δ P τ h r εa hlen hm hmd hκ hκB hρ hρ1 hδ hdegree hτ h0 hdist hdef hH hbudget
    hb ht hu hk hfit hr hr2 hε hεhalf hΓ htransfer.1 hR (htransfer.2.trans hprec) hannulus halias
  obtain ⟨hs,half,tail,data,hhalf,htail,hcompletion,hdata,hden,hlenOut,hpoly,hprecision,hdeg,hcircle⟩ := old
  refine ⟨hs,rfl,half,tail,data,hhalf,htail,hcompletion,hdata,hden,hlenOut,hpoly,hprecision,hdeg,?_⟩
  intro z hz
  have hbound := selected_final_budget d m k s p.expCap p.finalFFT v
    (hermitianNativeProofScale c) εa (Γ:ℝ) (B:ℝ) (ρ:ℝ) hε hF
  exact ⟨((hcircle z hz).1).trans hbound,((hcircle z hz).2).trans hbound⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

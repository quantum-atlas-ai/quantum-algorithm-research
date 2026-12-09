import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeCircle
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivision
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatSetInsert
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Actual native carrier reinsertion and final dyadic output

The same once-computed source supplies its encoded approximate contact. A
successful actual tail is multiplied by that repeated rational carrier using
integer coefficient updates. Final rounding uses the resulting common integer
denominator and the existing binary signed downward division. True P/tau/H and
accuracy witnesses are not execution inputs. Failure retains the full previous.
No canonical-root/phase/one-sided or whole-program resource claim follows.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Round THIS packet's signed integer words, with zero padding only outside
its actual nominal list. Odd common denominators are not replaced by powers. -/
def hermitianNativePacketRound (d v : ℕ) (a : BoundaryReinsertionPacket) : GaussianDyadicArray d :=
  ⟨v,Vector.ofFn (fun i : Fin (d+1) =>
    let x := a.coefficients.getD i.val (0,0)
    (gaussianBinaryRound v x.1 a.denominator,gaussianBinaryRound v x.2 a.denominator))⟩

structure HermitianNativeCompletionData (d : ℕ) where
  inserted : BoundaryReinsertionRun
  output : GaussianDyadicArray d

/-- The carrier uses the source's actual encoded selected point. -/
def hermitianNativeCompletionTransforms (d m v : ℕ) (point : GaussianIntegerFraction)
    (tail : GaussianDyadicArray (d-m)) : HermitianNativeCompletionData d :=
  let inserted := boundaryReinsertionOutput tail (List.replicate m point)
  ⟨inserted,hermitianNativePacketRound d v inserted.output⟩

structure HermitianNativeCompletionRun (d m k : ℕ) where
  previous : NoisyProfileNativeExpRun (d-m) k
  completion : Option (HermitianNativeCompletionData d)

def hermitianNativeCompletionContinue (d m k v : ℕ) (previous : NoisyProfileNativeExpRun (d-m) k) :
    HermitianNativeCompletionRun d m k :=
  ⟨previous,previous.transform.tail.map (fun tail =>
    hermitianNativeCompletionTransforms d m v previous.source.encodedSelected tail.output)⟩

/-- Original finite rational source is run once; no roots/profile/tail callback. -/
def noisyProfileNativeCompletion (xs : List GaussianRat) (d m : ℕ) (κ B ρ : ℚ)
    (b k t R u v : ℕ) : HermitianNativeCompletionRun d m k :=
  hermitianNativeCompletionContinue d m k v (noisyProfileNativeExp xs d m κ B ρ b k t R u)

noncomputable section

private theorem packet_list_coeff (cs : List GaussianDyadicScalar) (j : ℕ) :
    (boundaryReinsertionCoefficients cs).coeff j=gaussianScalarDecode 0 (cs.getD j (0,0)) := by
  induction cs generalizing j with
  | nil => apply Complex.ext <;> simp [boundaryReinsertionCoefficients,gaussianScalarDecode]
  | cons x xs ih =>
    cases j with
    | zero => simp [boundaryReinsertionCoefficients]
    | succ j => simp [boundaryReinsertionCoefficients,ih]

private theorem packet_fraction_coeff (a : BoundaryReinsertionPacket) (j : ℕ) :
    (boundaryReinsertionPolynomial a).coeff j=
      gaussianRatComplex (((a.coefficients.getD j (0,0)).1:ℚ)/a.denominator,
        ((a.coefficients.getD j (0,0)).2:ℚ)/a.denominator) := by
  rw [boundaryReinsertionPolynomial,Polynomial.coeff_C_mul,packet_list_coeff]
  apply Complex.ext <;>
    simp [gaussianRatComplex,gaussianScalarDecode,Complex.mul_re,Complex.mul_im,div_eq_mul_inv] <;> ring

/-- Per-coordinate error is proved for actual binary output words, not supplied. -/
private theorem packet_round_error (d v : ℕ) (a : BoundaryReinsertionPacket) (i : Fin (d+1)) :
    ‖gaussianScalarDecode v (hermitianNativePacketRound d v a).coefficients[i.val]-
      (boundaryReinsertionPolynomial a).coeff i.val‖≤2/(2:ℝ)^v := by
  simp only [hermitianNativePacketRound,Vector.getElem_ofFn]
  let x := a.coefficients.getD i.val (0,0)
  let q : GaussianRat := ((x.1:ℚ)/a.denominator,(x.2:ℚ)/a.denominator)
  change ‖gaussianScalarDecode v (gaussianBinaryRound v x.1 a.denominator,
    gaussianBinaryRound v x.2 a.denominator)-(boundaryReinsertionPolynomial a).coeff i.val‖≤_
  rw [(gaussian_binary_round_correct v x.1 a.denominator).1,
    (gaussian_binary_round_correct v x.2 a.denominator).1,packet_fraction_coeff]
  change ‖gaussianScalarDecode v (gaussianRationalRound v q.1,gaussianRationalRound v q.2)-gaussianRatComplex q‖≤_
  rw [gaussian_rational_pair_round v q]
  exact gaussian_scalar_round_error v _

private theorem packet_round_degree (d v : ℕ) (a : BoundaryReinsertionPacket) :
    (hermitianNativeArrayPolynomial (hermitianNativePacketRound d v a)).natDegree≤d := by
  have hprecision : (hermitianNativePacketRound d v a).precision = v := rfl
  simpa only [hermitianNativeArrayPolynomial,hprecision,generalFloorInput,Nat.add_sub_cancel] using
    laurentCoefficientPolynomial_degree (fun i : Fin (d+1) =>
      gaussianScalarDecode v (hermitianNativePacketRound d v a).coefficients[i.val])

private theorem packet_round_circle (d v : ℕ) (a : BoundaryReinsertionPacket)
    (hdegree : (boundaryReinsertionPolynomial a).natDegree≤d) (z : ℂ) (hz : ‖z‖=1) :
    ‖(hermitianNativeArrayPolynomial (hermitianNativePacketRound d v a)).eval z-
      (boundaryReinsertionPolynomial a).eval z‖≤((d+1:ℕ):ℝ)*(2/(2:ℝ)^v) := by
  have he := general_input_circle_error d
    (fun i : Fin (d+1) => gaussianScalarDecode v (hermitianNativePacketRound d v a).coefficients[i.val])
    (fun i : Fin (d+1) => (boundaryReinsertionPolynomial a).coeff i.val) z hz
  rw [general_floor_input_of_coefficients d _ hdegree] at he
  apply he.trans
  calc
    _ ≤ ∑ _i : Fin (d+1), (2/(2:ℝ)^v) := Finset.sum_le_sum (fun i _ => packet_round_error d v a i)
    _ = _ := by simp

private theorem root_product_replicate (m : ℕ) (τ : ℂ) :
    boundaryRootProduct (List.replicate m τ)=(X-C τ)^m := by
  induction m with
  | zero => simp [boundaryRootProduct]
  | succ m ih => simp [List.replicate_succ,boundaryRootProduct,ih,pow_succ,mul_comm]

private theorem root_distance_replicate (m : ℕ) (τ σ : ℂ) :
    boundaryRootDistance (List.replicate m τ) (List.replicate m σ)=(m:ℝ)*‖σ-τ‖ := by
  induction m with
  | zero => simp [boundaryRootDistance]
  | succ m ih =>
    change ‖σ-τ‖+boundaryRootDistance (List.replicate m τ) (List.replicate m σ)=_
    rw [ih,Nat.cast_add,Nat.cast_one];ring

def hermitianNativeReinsertionBudget (m : ℕ) (ε B ρ : ℝ) : ℝ :=
  (4:ℝ)^m*(ε+B*(m:ℝ)*ρ)

def hermitianNativeFinalResidualBudget (d m v : ℕ) (ε B ρ : ℝ) : ℝ :=
  let J := hermitianNativeReinsertionBudget m ε B ρ
  let D := ((d+1:ℕ):ℝ)*(2/(2:ℝ)^v)
  J+2*(1+J)*D+D^2

private theorem completion_transport (d m v : ℕ) (a : GaussianDyadicArray (d-m))
    (point : GaussianIntegerFraction) (P : Polynomial ℂ) (τ : ℂ) (H : ℂ → ℝ) (B ρ ε : ℝ)
    (hmd : m≤d) (hpoint : 0<point.denominator ∧ ‖gaussianPointValue point‖=1)
    (hτ : ‖τ‖=1) (hnear : ‖gaussianPointValue point-τ‖≤ρ)
    (hB : 0≤B) (hρ : 0≤ρ) (hε : 0≤ε)
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*H z=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → 0≤H z ∧ H z≤B)
    (htail : ∀ z : ℂ, ‖z‖=1 → |‖(hermitianNativeArrayPolynomial a).eval z‖^2-H z|≤ε) :
    let data := hermitianNativeCompletionTransforms d m v point a
    0<data.inserted.output.denominator ∧ data.inserted.output.coefficients.length=d+1 ∧
    boundaryReinsertionPolynomial data.inserted.output=(X-C (gaussianPointValue point))^m*
      hermitianNativeArrayPolynomial a ∧ data.output.precision=v ∧
    (hermitianNativeArrayPolynomial data.output).natDegree≤d ∧
    ∀ z : ℂ, ‖z‖=1 →
      circleResidual P (hermitianNativeArrayPolynomial data.output) z≤
        hermitianNativeFinalResidualBudget d m v ε B ρ ∧
      ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
        circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤
        hermitianNativeFinalResidualBudget d m v ε B ρ := by
  dsimp only
  let rs := List.replicate m point
  let ts := List.replicate m τ
  have hroots (r : GaussianIntegerFraction) (hr : r∈rs) : 0<r.denominator ∧ ‖gaussianPointValue r‖=1 := by
    have hsame : r=point := List.eq_of_mem_replicate hr
    simpa only [hsame] using hpoint
  have hc := boundary_reinsertion_output_certificate (d-m) a rs (fun r hr => (hroots r hr).1)
  have hdeg : (boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output).natDegree≤d := by
    simpa only [rs,List.length_replicate,Nat.sub_add_cancel hmd] using hc.2.2.2
  have hp : boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output=
      (X-C (gaussianPointValue point))^m*hermitianNativeArrayPolynomial a := by
    have hinput : generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a)) =
        hermitianNativeArrayPolynomial a := rfl
    simpa only [rs,List.map_replicate,root_product_replicate,hinput] using hc.2.2.1
  have hres := boundary_reinsertion_residual_certificate (d-m) P a ts rs H B ε
    (by simp [ts,rs])
    (by intro t ht;have ht' : t=τ := List.eq_of_mem_replicate ht;simpa only [ht'] using hτ)
    hroots hB hε
    (by intro z hz;simpa only [ts,root_product_replicate,eval_pow,eval_sub,eval_X,eval_C,norm_pow,pow_mul,mul_comm] using hdef z hz)
    hH htail
  let J := hermitianNativeReinsertionBudget m ε B ρ
  let D := ((d+1:ℕ):ℝ)*(2/(2:ℝ)^v)
  have hJ : 0≤J := by dsimp [J,hermitianNativeReinsertionBudget];positivity
  have hresJ (z : ℂ) (hz : ‖z‖=1) :
      circleResidual P (boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output) z≤J := by
    have he := (hres z hz).1
    simp only [rs,List.length_replicate,List.map_replicate,ts,root_distance_replicate] at he
    have hmul := mul_le_mul_of_nonneg_left hnear (mul_nonneg hB (Nat.cast_nonneg m))
    exact he.trans (mul_le_mul_of_nonneg_left (by nlinarith [hmul]) (by positivity))
  refine ⟨hc.1,?_,hp,rfl,packet_round_degree d v _,?_⟩
  · have hlen : d-m+1+m=d+1 := by omega
    change (boundaryReinsertionOutput a rs).output.coefficients.length=d+1
    simpa only [rs,List.length_replicate,hlen] using hc.2.1
  · intro z hz
    let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
    let W := hermitianNativeArrayPolynomial (hermitianNativePacketRound d v (boundaryReinsertionOutput a rs).output)
    have hn : ‖Q.eval z‖≤1+J := by
      have hh := (abs_le.mp (hresJ z hz)).2
      change ‖P.eval z‖^2+‖Q.eval z‖^2-1≤J at hh
      nlinarith [sq_nonneg ‖P.eval z‖,norm_nonneg (Q.eval z),sq_nonneg (‖Q.eval z‖-1)]
    have he : ‖Q.eval z-W.eval z‖≤D := by
      rw [norm_sub_rev];exact packet_round_circle d v _ hdeg z hz
    have hs := squared_norm_error_of_norm_error (Q.eval z) (W.eval z) (1+J) D (by dsimp [D];positivity) hn he
    have hf : circleResidual P W z≤hermitianNativeFinalResidualBudget d m v ε B ρ := by
      have ht := circle_residual_output_transport P Q W z
      rw [abs_sub_comm] at hs
      exact ht.trans ((add_le_add (hresJ z hz) hs).trans_eq (by
        change J+(2*(1+J)*D+D^2)=J+2*(1+J)*D+D^2
        ring))
    exact ⟨hf,(circleCompletion_unitarity_defect_eq_residual P W z).trans_le hf⟩

/-- Generic backend for the same actual tail/point and final binary array.
Its tail-error premise is derived inside each complete source consumer, not an
accurate-factor callback or a substitute for that consumer's finite program. -/
theorem hermitian_native_completion_transport (d m v : ℕ) (a : GaussianDyadicArray (d-m))
    (point : GaussianIntegerFraction) (P : Polynomial ℂ) (τ : ℂ) (H : ℂ → ℝ) (B ρ ε : ℝ)
    (hmd : m≤d) (hpoint : 0<point.denominator ∧ ‖gaussianPointValue point‖=1)
    (hτ : ‖τ‖=1) (hnear : ‖gaussianPointValue point-τ‖≤ρ)
    (hB : 0≤B) (hρ : 0≤ρ) (hε : 0≤ε)
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*H z=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → 0≤H z ∧ H z≤B)
    (htail : ∀ z : ℂ, ‖z‖=1 → |‖(hermitianNativeArrayPolynomial a).eval z‖^2-H z|≤ε) :
    let data := hermitianNativeCompletionTransforms d m v point a
    0<data.inserted.output.denominator ∧ data.inserted.output.coefficients.length=d+1 ∧
    boundaryReinsertionPolynomial data.inserted.output=(X-C (gaussianPointValue point))^m*
      hermitianNativeArrayPolynomial a ∧ data.output.precision=v ∧
    (hermitianNativeArrayPolynomial data.output).natDegree≤d ∧
    ∀ z : ℂ, ‖z‖=1 →
      circleResidual P (hermitianNativeArrayPolynomial data.output) z≤
        hermitianNativeFinalResidualBudget d m v ε B ρ ∧
      ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
        circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤
        hermitianNativeFinalResidualBudget d m v ε B ρ :=
  completion_transport d m v a point P τ H B ρ ε hmd hpoint hτ hnear hB hρ hε hdef hH htail

/-- Full original-source residual for the actual final dyadic output. Every
profile/locator/precision/annulus obligation survives; no accurate tail or
position certificate is substituted for the finite upstream producer. -/
theorem noisy_profile_native_completion_correct
    (d m b k t R u v : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d-m+1) → ℂ) (r εa : ℝ)
    (hlen : xs.length=d+1) (hm : 1 ≤ m) (hmd : m≤d)
    (hκ : 0<κ) (hκB : κ≤B) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hτ : ‖τ‖=1) (h0 : (h 0).im=0)
    (hdist : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)≤(δ:ℝ))
    (hdef : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖z-τ‖^(2*m)*(complexLaurentEval h z).re=1)
    (hH : ∀ z : ℂ, ‖z‖=1 → (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤(B:ℝ))
    (hbudget : (2*(noisyPacketMass d xs+δ)+δ)*δ≤κ*ρ^(2*m)/4)
    (hb : 1≤b) (ht : 1≤t) (hu : 1≤u) (hk : 1≤k) (hfit : 2*(d-m)<2^k)
    (hr : 1<r) (hr2 : r≤2) (hε : 0≤εa) (hεhalf : εa≤1/2) :
    let U := noisyPacketMass d xs+δ
    let ν := (2*U+δ)*δ
    let Γ : ℚ := ((2*d).choose (2*m):ℚ)*(ν+(2*d-m:ℕ)*(1+U^2)*ρ)
    let run := noisyProfileNativeCompletion xs d m κ B ρ b k t R u v
    let c := fun i : Fin (d-m+1) => gaussianRatComplex (run.previous.source.half.getD i.val gzero)
    let M := ∑ i, ‖c i‖
    let K := hermitianNativeProofScale c
    let L := hermitianNativeLogWindow ((κ:ℝ)/2) ((B:ℝ)+(Γ:ℝ))
    let η := hermitianNativeLogBudget k b t M ((κ:ℝ)/2)
    let ε := hermitianNativeCircleBudget (d-m) k R u K εa+(Γ:ℝ)
    Γ≤κ/2 → hermitianNativeSampleBudget k b M<(κ:ℝ)/2 →
    (2:ℝ)^k*L≤(R:ℝ) → hermitianNativeHalfBudget k t L η≤1/(2:ℝ)^(u+2*R+4) →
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
        circleResidual P (hermitianNativeArrayPolynomial data.output) z≤
          hermitianNativeFinalResidualBudget d m v ε (B:ℝ) (ρ:ℝ) ∧
        ‖(circleCompletion P (hermitianNativeArrayPolynomial data.output) z)ᴴ*
          circleCompletion P (hermitianNativeArrayPolynomial data.output) z-1‖≤
          hermitianNativeFinalResidualBudget d m v ε (B:ℝ) (ρ:ℝ) := by
  dsimp only
  intro hΓ hguard hR hprec hannulus halias
  let previous := noisyProfileNativeExp xs d m κ B ρ b k t R u
  let source := noisyContactProfile xs d m κ B ρ
  let c := fun i : Fin (d-m+1) => gaussianRatComplex (previous.source.half.getD i.val gzero)
  let Γ : ℚ := ((2*d).choose (2*m):ℚ)*
    ((2*(noisyPacketMass d xs+δ)+δ)*δ+(2*d-m:ℕ)*(1+(noisyPacketMass d xs+δ)^2)*ρ)
  let K := hermitianNativeProofScale c
  let ε := hermitianNativeCircleBudget (d-m) k R u K εa+(Γ:ℝ)
  have hg := noisy_profile_gamma_correct d m xs κ B ρ δ P τ h hlen hm hmd hκ hκB hρ hρ1
    hδ hdegree hτ h0 hdist hdef hH hbudget
  have ha := noisy_contact_profile_algebra d m xs κ B ρ hlen hmd
  have hs : previous.source=source := rfl
  have hpoint : 0<previous.source.encodedSelected.denominator ∧
      ‖gaussianPointValue previous.source.encodedSelected‖=1 := by
    rw [hs]
    exact ⟨ha.2.1,by rw [ha.2.2.1];exact hg.1⟩
  have hnear : ‖gaussianPointValue previous.source.encodedSelected-τ‖≤(ρ:ℝ) := by
    rw [hs,ha.2.2.1];exact hg.2.1.le
  obtain ⟨hsource,half,tail,hhalf,htail,htailid,htailprecision,hdegreeTail,hcircle⟩ :=
    noisy_profile_native_circle_correct d m b k t R u xs κ B ρ δ P τ h r εa hlen hm hmd
      hκ hκB hρ hρ1 hδ hdegree hτ h0 hdist hdef hH hbudget hb ht hu hk hfit hr hr2 hε hεhalf
      hΓ hguard hR hprec hannulus halias
  have hΓ0 : (0:ℝ)≤Γ := by
    have hq : (0:ℚ)≤Γ := by dsimp [Γ,noisyPacketMass];positivity
    exact_mod_cast hq
  have hε0 : 0≤ε := by
    dsimp [ε,hermitianNativeCircleBudget,hermitianNativeFinalBudget]
    positivity
  have hκ0 : (0:ℝ)≤κ := by exact_mod_cast hκ.le
  have hpost := completion_transport d m v tail.output previous.source.encodedSelected P τ
    (fun z => (complexLaurentEval h z).re) (B:ℝ) (ρ:ℝ) ε hmd hpoint hτ hnear
    (by exact_mod_cast (hκ.trans_le hκB).le) (by exact_mod_cast hρ.le) hε0 hdef
    (by intro z hz;exact ⟨hκ0.trans (hH z hz).1,(hH z hz).2⟩)
    (fun z hz => (hcircle z hz).2)
  refine ⟨hsource,half,tail,hermitianNativeCompletionTransforms d m v previous.source.encodedSelected tail.output,
    hhalf,htail,?_,rfl,hpost.1,hpost.2.1,hpost.2.2.1,hpost.2.2.2.1,hpost.2.2.2.2.1,hpost.2.2.2.2.2⟩
  change Option.map _ previous.transform.tail=_
  rw [htail];rfl

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

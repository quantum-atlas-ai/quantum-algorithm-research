import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWFiniteSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial
open scoped ComplexConjugate BigOperators

/-- Complete original literal G589 atd263, no hidden coefficient/phase certificate. -/
theorem full589 : ∀ gs : List ℂ,
  nlftSU2 gs.reverse=((nlftSU2 gs).1.map (starRingEnd ℂ),
    ((nlftSU2 gs).2).reflect (gs.length-1)) :=
  rhw_finite_nlft_reverse_certificate
#print axioms rhw_finite_nlft_reverse_certificate

/-- Complete original literal G590 atd263, no hidden coefficient/phase certificate. -/
theorem full590 : ∀ (d : ℕ) (a : Fin (d+1) → ℝ),
  let P := rhwEvenChebyshevPolynomial d a
  let β := rhwEvenChebyshevBeta d a
  P.natDegree≤2*d ∧ generalFloorInput β=P ∧
  (∀ i : Fin (2*d+1), (β i).re=0 ∧ β ⟨2*d-i.val,by omega⟩=β i) ∧
  (∀ θ : ℝ, strictRatioLaurentInput d β (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))=
    Complex.I*(rhwEvenChebyshevFunction d a (Real.cos θ):ℂ)) ∧
  (∀ z : ℂ, ‖z‖=1 →
    ‖strictRatioLaurentInput d β z‖=|rhwEvenChebyshevFunction d a (Real.cos (z.arg/2))| ∧
    0≤Real.cos (z.arg/2) ∧ Real.cos (z.arg/2)≤1) ∧
  (∀ B : ℝ, (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|≤B) →
    ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖≤B) :=
  rhw_finite_chebyshev_input_certificate
#print axioms rhw_finite_chebyshev_input_certificate

/-- Complete original literal G591 atd263, no hidden coefficient/phase certificate. -/
theorem full591 : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),
  let input := rhwFiniteChebyshevInput d b w
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  input.precision=b+1 ∧ input.coefficients[d]=((0:ℤ),2*w[0]) ∧
  (∀ k : Fin d,
    input.coefficients[d+(k.val+1)]'((by have := k.isLt; omega))=((0:ℤ),w[k.val+1]) ∧
    input.coefficients[d-(k.val+1)]'((by omega))=((0:ℤ),w[k.val+1])) ∧
  (∀ i : Fin (2*d+1), gaussianScalarDecode input.precision input.coefficients[i.val]=β i) ∧
  gaussianDyadicDecode (gaussianArrayInput input)=β ∧
  (∀ u : ℕ, (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|≤1-1/(2:ℝ)^u) →
    ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :=
  rhw_finite_chebyshev_word_certificate
#print axioms rhw_finite_chebyshev_word_certificate

/-- Complete original literal G592 atd263, no hidden coefficient/phase certificate. -/
theorem full592 : ∀ (d u : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖≤1-1/(2:ℝ)^u) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentFunction d β R z‖≤(2:ℝ)^u) ∧
  (∀ n : ℤ, ‖strictRatioLaurentFourier d β R n‖≤(2:ℝ)^u) ∧
  (∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u) :=
  rhw_original_margin_coefficient_certificate
#print axioms rhw_original_margin_coefficient_certificate

/-- Complete original literal G593 atd263, no hidden coefficient/phase certificate. -/
theorem full593 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  (∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) →
  (rhwSuffixReferenceGammas d β R).reverse=rhwSuffixReferenceGammas d β R ∧
  (∀ k : ℕ, k≤d →
    (rhwSuffixReferenceGammas d β R).getD (d-k) 0=rhwSuffixReferenceGamma d k β R ∧
    rhwSuffixReferenceGamma d k β R=Complex.I*
      (Real.tan (rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)):ℂ)) :=
  rhw_actual_palindromic_reference_certificate
#print axioms rhw_actual_palindromic_reference_certificate

/-- Complete original literal G594 atd263, no hidden coefficient/phase certificate. -/
theorem full594 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  let gs := rhwSuffixReferenceGammas d β R
  let ps := rhwActualNLFTAngles d β R
  ps.length=2*d+1 ∧
  (∀ ψ∈ps, -(Real.pi/2)<ψ ∧ ψ<Real.pi/2) ∧
  ps.map (fun ψ => Complex.I*(Real.tan ψ:ℂ))=gs ∧
  nlftSU2 (ps.map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
    (rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
  (∀ k : ℕ, k≤d → ps.getD (d+k) 0=rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)) ∧
  ((∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) → ps.reverse=ps) :=
  rhw_actual_nlft_atan_parameter_certificate
#print axioms rhw_actual_nlft_atan_parameter_certificate

/-- Complete original literal G595 atd263, no hidden coefficient/phase certificate. -/
theorem full595 : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let input := rhwFiniteChebyshevInput d b w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u) ∧
    (rhwSuffixReferenceGammas d β R).reverse=rhwSuffixReferenceGammas d β R ∧
    nlftSU2 ((rhwActualNLFTAngles d β R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
      (rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
    (∀ t : ℕ, let r := paidFiniteRatioRun (2*d) u t input
      r.entries.length=19 ∧
      r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload input)^2+
        2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
      (∀ j : Fin (2*d+1), ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
        strictRatioFFTFourier β R (j.val:ℤ)‖≤1/(2:ℝ)^t)) ∧
    (∀ k : ℕ, k≤d →
      rhwHankelSystem d k (rhwCanonicalGaugeCoefficients d β R) (rhwActualReferenceVector d k β R)=rhwHankelUnit d k ∧
      rhwActualReferenceVector d k β R=rhwHankelSolution d k (rhwCanonicalGaugeCoefficients d β R) ∧
      rhwHankelA d k (rhwCanonicalGaugeCoefficients d β R)=(rhwSuffixReferenceScale d k β R)^2 ∧
      0<rhwHankelA d k (rhwCanonicalGaugeCoefficients d β R) ∧
      rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)=(rhwActualNLFTAngles d β R).getD (d+k) 0 ∧
      (rhwSuffixReferenceGammas d β R).getD (d-k) 0=Complex.I*
        (Real.tan (rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)):ℂ)) :=
  rhw_original_chebyshev_reference_certificate
#print axioms rhw_original_chebyshev_reference_certificate

/-- Complete original literal G596 atd263, no hidden coefficient/phase certificate. -/
theorem full596 : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let original := rhwFiniteChebyshevInput d b w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u) ∧
    (rhwSuffixReferenceGammas d β R).reverse=rhwSuffixReferenceGammas d β R ∧
    nlftSU2 ((rhwActualNLFTAngles d β R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
      (rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
    (∀ s : ℕ,
      let t := rhwHankelTarget d u s
      let r := paidFiniteRatioRun (2*d) u t original
      let input := rhwFiniteChebyshevHankelData d b u t w
      let p := rhwHankelProjection d input
      let c' := rhwHankelDecoded p.output
      r.entries.length=19 ∧
      r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
        2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
      input.precision=r.output.precision ∧
      (∀ j : Fin (d+1), input.coefficients[j.val]=r.output.coefficients[d+j.val]'(by have := j.isLt; omega)) ∧
      p.output.precision=input.precision ∧
      (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
        (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
      p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
      (∀ k : ℕ, k≤d →
        rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
        0<rhwHankelA d k c' ∧
        |rhwHankelAngle d k c'-(rhwActualNLFTAngles d β R).getD (d+k) 0|≤1/(2:ℝ)^s)) :=
  rhw_original_chebyshev_finite_data_certificate
#print axioms rhw_original_chebyshev_finite_data_certificate

def signedWords : Vector ℤ 2 := #v[1,-1]

private theorem signed_source_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords) x=(1-x^2)/2 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,signedWords,Fin.sum_univ_succ,Polynomial.Chebyshev.T_two]
  ring

private theorem signed_source_bound : ∀ x : ℝ, 0≤x → x≤1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords) x|≤1-1/(2:ℝ)^1 := by
  intro x h0 h1
  rw [signed_source_function,abs_of_nonneg (by nlinarith)]
  norm_num
  nlinarith

/-- Real original f=(1-x^2)/2, actual original words, ORIGINAL known u=1;
all same-return output/system/positive A/angle targets remain joint for every s/k. -/
theorem signed_original_source_known_budget_end_to_end :
  let d : ℕ := 1
  let b : ℕ := 2
  let u : ℕ := 1
  let w := signedWords
  rhwFiniteChebyshevInput d b w=(⟨3,#v[((0:ℤ),-1),(0,2),(0,-1)]⟩:GaussianDyadicArray 2) ∧
  (∀ x : ℝ, rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x=(1-x^2)/2) ∧
  let original := rhwFiniteChebyshevInput d b w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u) ∧
    (rhwSuffixReferenceGammas d β R).reverse=rhwSuffixReferenceGammas d β R ∧
    nlftSU2 ((rhwActualNLFTAngles d β R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
      (rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
    (∀ s : ℕ,
      let t := rhwHankelTarget d u s
      let r := paidFiniteRatioRun (2*d) u t original
      let input := rhwFiniteChebyshevHankelData d b u t w
      let p := rhwHankelProjection d input
      let c' := rhwHankelDecoded p.output
      r.entries.length=19 ∧
      r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
        2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
      input.precision=r.output.precision ∧
      (∀ j : Fin (d+1), input.coefficients[j.val]=r.output.coefficients[d+j.val]'(by have := j.isLt; omega)) ∧
      p.output.precision=input.precision ∧
      (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
        (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
      p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
      (∀ k : ℕ, k≤d →
        rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
        0<rhwHankelA d k c' ∧
        |rhwHankelAngle d k c'-(rhwActualNLFTAngles d β R).getD (d+k) 0|≤1/(2:ℝ)^s)) := by
  refine ⟨by decide,signed_source_function,?_⟩
  exact rhw_original_chebyshev_finite_data_certificate 1 2 1 signedWords (by decide) signed_source_bound

def loweredWords : Vector ℤ 2 := #v[1,0]
noncomputable def loweredBeta : Fin 3 → ℂ := rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 loweredWords)

private theorem lowered_source_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 loweredWords) x=1/4 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,loweredWords,Fin.sum_univ_succ]

private theorem lowered_source_bound : ∀ x : ℝ, 0≤x → x≤1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 loweredWords) x|≤1-1/(2:ℝ)^1 := by
  intro x _ _
  rw [lowered_source_function]
  norm_num

/-- Constant original f=1/4 keeps degree-2 padding: both endpoints and first
Gamma/atan-parameter vanish but the original length and every same-H target survive. -/
theorem lowered_zero_endpoints_fixed_actual_parameters_consumer : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec loweredBeta R ∧
    (generalFloorInput loweredBeta).natDegree≤1 ∧
    (generalFloorInput loweredBeta).coeff 0=0 ∧ (generalFloorInput loweredBeta).coeff 2=0 ∧
    (rhwSuffixReferenceGammas 1 loweredBeta R).length=3 ∧
    (rhwSuffixReferenceGammas 1 loweredBeta R).headD 0=0 ∧
    (rhwActualNLFTAngles 1 loweredBeta R).length=3 ∧
    (rhwActualNLFTAngles 1 loweredBeta R).headD 0=0 ∧
    (∀ j : Fin 2, |rhwCanonicalGaugeCoefficients 1 loweredBeta R j|≤(2:ℝ)^1) ∧
    nlftSU2 ((rhwActualNLFTAngles 1 loweredBeta R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
      (rhwSuffixReferenceFactor loweredBeta R,generalFloorInput loweredBeta) ∧
    (∀ k : ℕ, k≤1 →
      rhwActualReferenceVector 1 k loweredBeta R=rhwHankelSolution 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R) ∧
      rhwHankelA 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R)=(rhwSuffixReferenceScale 1 k loweredBeta R)^2 ∧
      0<rhwHankelA 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R) ∧
      (rhwActualNLFTAngles 1 loweredBeta R).getD (1+k) 0=rhwHankelAngle 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R)) := by
  obtain ⟨R,hR,hc,_hgs,hpair,_hall,href⟩ := rhw_original_chebyshev_reference_certificate 1 2 1 loweredWords (by decide) lowered_source_bound
  have hP : generalFloorInput loweredBeta=C (Complex.I/4)*X := by
    rw [loweredBeta,rhw_finite_source_original_polynomial]
    norm_num [rhwEvenChebyshevPolynomial,rhwFiniteChebyshevCoefficients,loweredWords,Fin.sum_univ_succ]
    rw [←C_mul]
    congr 1
    ring
  have hd : (generalFloorInput loweredBeta).natDegree≤1 := by
    rw [hP]
    exact natDegree_mul_le.trans (by simp)
  have h0 : (generalFloorInput loweredBeta).coeff 0=0 := by simp [hP]
  have h2 : (generalFloorInput loweredBeta).coeff 2=0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by decide : 1<2))
  have hhead : (rhwSuffixReferenceGammas 1 loweredBeta R).headD 0=0 := by
    change (generalFloorInput loweredBeta).coeff 0/(rhwSuffixReferenceFactor loweredBeta R).coeff 0=0
    rw [h0]
    exact zero_div _
  have ha : (rhwActualNLFTAngles 1 loweredBeta R).length=3 := by
    simp only [rhwActualNLFTAngles,List.length_map,rhw_suffix_gamma_length]
  have hah : (rhwActualNLFTAngles 1 loweredBeta R).headD 0=0 := by
    have he : (rhwSuffixReferenceGammas 1 loweredBeta R).getD 0 0=0 := by exact hhead
    have hm := List.getD_map (rhwSuffixReferenceGammas 1 loweredBeta R) (0:ℂ) (n:=0) (fun g => Real.arctan g.im)
    change (rhwActualNLFTAngles 1 loweredBeta R).getD 0 0=0
    simpa only [rhwActualNLFTAngles,he,Complex.zero_im,Real.arctan_zero] using hm
  refine ⟨R,hR,hd,h0,h2,rhw_suffix_gamma_length _ _ _,hhead,ha,hah,hc,hpair,?_⟩
  intro k hk
  have hh := href k hk
  exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1.symm⟩

/-- The actual d0 conversion is total even though the old paid-producer
positive-degree guard is not silently removed in G595/G596. -/
theorem zero_bandwidth_actual_original_words_and_parameters :
    rhwFiniteChebyshevInput 0 0 #v[(0:ℤ)]=(⟨1,#v[((0:ℤ),0)]⟩:GaussianDyadicArray 0) ∧
    rhwEvenChebyshevBeta 0 (rhwFiniteChebyshevCoefficients 0 0 #v[(0:ℤ)])=(fun _ : Fin 1 => (0:ℂ)) ∧
    ∃ R : Polynomial ℂ,
    strictRatioOuterSpec (fun _ : Fin 1 => (0:ℂ)) R ∧
    rhwSuffixReferenceGammas 0 (fun _ => 0) R=[0] ∧
    rhwActualNLFTAngles 0 (fun _ => 0) R=[0] ∧
    (rhwActualNLFTAngles 0 (fun _ => 0) R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ))=
      rhwSuffixReferenceGammas 0 (fun _ => 0) R ∧
    nlftSU2 ((rhwActualNLFTAngles 0 (fun _ => 0) R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
      (rhwSuffixReferenceFactor (fun _ : Fin 1 => 0) R,0) ∧
    (∀ j : Fin 1, |rhwCanonicalGaugeCoefficients 0 (fun _ => 0) R j|≤(2:ℝ)^0) ∧
    rhwHankelAngle 0 0 (rhwCanonicalGaugeCoefficients 0 (fun _ => 0) R)=0 := by
  refine ⟨by decide,?_,?_⟩
  · funext i
    fin_cases i
    have he := rhw_finite_source_original_center_coefficient 0 (rhwFiniteChebyshevCoefficients 0 0 #v[(0:ℤ)])
    simpa [rhwFiniteChebyshevCoefficients] using he
  · let p : Fin 1 → ℂ := fun _ => 0
    have hc : generalFloorProfile p 0=fun _ => (1/2:ℂ) := by
      funext i
      fin_cases i
      simp [generalFloorProfile,Qatlib.Concepts.OrderedOracle.TiSdpBridge.genTrace_zero,
        Qatlib.Concepts.OrderedOracle.TiSdpBridge.gramOuter_trace,generalFloorScale,p]
    have hmass : hermitianProfileMass (generalFloorProfile p 0)≤1 := by
      rw [hc]
      norm_num [hermitianProfileMass,Fin.sum_univ_succ]
    have hcircle : ∀ z : ℂ, ‖z‖=1 → (1/4:ℝ)≤(complexLaurentEval (generalFloorProfile p 0) z).re := by
      intro z hz
      rw [general_floor_profile_circle p 0 z hz]
      norm_num [p,generalFloorInput,laurentCoefficientPolynomial_eval,generalFloorScale]
    obtain ⟨R,hdegree,hre,him,hzero,hfactor,hexp⟩ := hermitian_profile_log_series_exp
      0 (generalFloorProfile p 0) (1/4) 2 (general_floor_profile_dc_real p 0)
      (by norm_num) (by norm_num) (by norm_num) hmass hcircle (by norm_num)
    have hR : strictRatioOuterSpec p R := ⟨hdegree,hre,him,hzero,hfactor,hexp⟩
    have hp : ∀ i : Fin 1, (p i).re=0 := by intro i; rfl
    have hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput 0 p z‖<1 := by
      intro z _hz
      simp [strictRatioLaurentInput,p,generalFloorInput,laurentCoefficientPolynomial]
    have hP : generalFloorInput p=0 := by simp [generalFloorInput,laurentCoefficientPolynomial,p]
    have hg : rhwSuffixReferenceGammas 0 p R=[0] := by
      change [(generalFloorInput p).coeff 0/(rhwSuffixReferenceFactor p R).coeff 0]=[0]
      rw [hP]
      simp
    have hpa : rhwActualNLFTAngles 0 p R=[0] := by simp [rhwActualNLFTAngles,hg]
    have hh := rhw_actual_nlft_atan_parameter_certificate 0 p R hp hs hR
    have hb : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖≤1-1/(2:ℝ)^0 := by
      intro z _
      simp [hP]
    have hcoeff := (rhw_original_margin_coefficient_certificate 0 0 p R hR hb).2.2
    have hpair : nlftSU2 ((rhwActualNLFTAngles 0 p R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=(rhwSuffixReferenceFactor p R,0) := by
      simpa only [hP] using hh.2.2.2.1
    have hangle : rhwHankelAngle 0 0 (rhwCanonicalGaugeCoefficients 0 p R)=0 := by
      simpa [hpa] using (hh.2.2.2.2.1 0 (by decide)).symm
    exact ⟨R,hR,hg,hpa,hh.2.2.1,hpair,hcoeff,hangle⟩

end Qatlib.Tests.QSPRHWFiniteSourceRegression

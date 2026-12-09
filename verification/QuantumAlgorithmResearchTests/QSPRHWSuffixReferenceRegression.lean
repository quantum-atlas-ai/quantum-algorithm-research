import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferenceDecomposition
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWSuffixReferenceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial
open scoped ComplexConjugate BigOperators

/-- Complete literal original G575 atd82061d4. -/
theorem full575 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  let A := rhwSuffixReferenceFactor β R
  let B := generalFloorInput β
  A.natDegree≤2*d ∧ B.natDegree≤2*d ∧ (A.coeff 0).im=0 ∧ 0<(A.coeff 0).re ∧
  A*conjRevN (2*d) A+B*conjRevN (2*d) B=X^(2*d) ∧
  (∀ z : ℂ, ‖z‖=1 → ‖A.eval z‖^2+‖B.eval z‖^2=1) :=
  rhw_original_reference_pair_certificate
#print axioms rhw_original_reference_pair_certificate

/-- Complete literal original G576 atd82061d4. -/
theorem full576 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  let A := rhwSuffixReferenceFactor β R
  let B := generalFloorInput β
  let r := rhwSuffixReferenceRun d β R
  r.gammas.length=2*d+1 ∧ nlftSU2 r.gammas=(A,B) ∧ r.finalA=1 ∧ r.finalB=0 ∧
  LayerStripExact A B (2*d+1) ∧ r.operations=3*(2*d+1)^2+8*(2*d+1) :=
  rhw_original_reference_run_certificate
#print axioms rhw_original_reference_run_certificate

/-- Complete literal original G577 atd82061d4. -/
theorem full577 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  (∀ γ∈rhwSuffixReferenceGammas d β R, γ.re=0) ∧
  (∀ m : ℕ, let r := layerStripSU2 (rhwSuffixReferenceFactor β R) (generalFloorInput β) m
    (∀ i : ℕ, (r.finalA.coeff i).im=0) ∧ (∀ i : ℕ, (r.finalB.coeff i).re=0)) :=
  rhw_original_reference_purity_certificate
#print axioms rhw_original_reference_purity_certificate

/-- Complete literal original G578 atd82061d4. -/
theorem full578 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let gs := (rhwSuffixReferenceGammas d β R).drop (d+k)
  let S := rhwSuffixReferenceTail d k β R
  gs.length=d-k+1 ∧ S.1.natDegree≤d-k ∧ S.2.natDegree≤d-k ∧
  (S.1.coeff 0).im=0 ∧ 0<(S.1.coeff 0).re ∧
  (∀ i : ℕ, (S.1.coeff i).im=0 ∧ (S.2.coeff i).re=0) ∧
  S.1*conjRevN (d-k) S.1+S.2*conjRevN (d-k) S.2=X^(d-k) ∧
  (∀ z : ℂ, ‖z‖=1 → ‖S.1.eval z‖^2+‖S.2.eval z‖^2=1) :=
  rhw_actual_suffix_support_certificate
#print axioms rhw_actual_suffix_support_certificate

/-- Complete literal original G579 atd82061d4. -/
theorem full579 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let gs := rhwSuffixReferenceGammas d β R
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let a := rhwSuffixReferenceA d k β R
  let b := rhwSuffixReferenceB d k β R
  let γ := rhwSuffixReferenceGamma d k β R
  d+k<gs.length ∧ (gs.drop (d+k)).headD 0=γ ∧
  S.2.coeff 0/S.1.coeff 0=γ ∧ 0<α ∧ a 0=α^2 ∧ 0<a 0 ∧ b 0/a 0=γ.im ∧
  (∀ i : Fin (d-k+1),
    (α:ℂ)*conj (S.1.coeff i.val)=(a i:ℂ) ∧
    (α:ℂ)*S.2.coeff i.val=Complex.I*(b i:ℂ)) :=
  rhw_actual_suffix_normalization_certificate
#print axioms rhw_actual_suffix_normalization_certificate

/-- Complete literal original G580 atd82061d4. -/
theorem full580 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let j := d+k
  let Q := rhwSuffixReferenceFactor β R
  let P := generalFloorInput β
  let L := rhwSuffixReferencePrefix d k β R
  let S := rhwSuffixReferenceTail d k β R
  (j=0 → L=(1,0) ∧ S=(Q,P)) ∧
  (0<j → (Q,P)=(L.1*S.1-X*conjRevN (j-1) L.2*S.2,
    X*conjRevN (j-1) L.1*S.2+L.2*S.1)) ∧
  Q.coeff 0=L.1.coeff 0*S.1.coeff 0 :=
  rhw_actual_suffix_decomposition_certificate
#print axioms rhw_actual_suffix_decomposition_certificate

/-- Signed original words give P=-i(1-z)²/8 and b=-i(z⁻¹-2+z)/8. -/
def signedInput : GaussianDyadicArray 2 := ⟨3,#v[((0:ℤ),-1),(0,2),(0,-1)]⟩
noncomputable def signedBeta : Fin 3 → ℂ := gaussianDyadicDecode (gaussianArrayInput signedInput)

private theorem signed_beta_imaginary (i : Fin 3) : (signedBeta i).re=0 := by
  fin_cases i <;> norm_num [signedBeta,gaussianDyadicDecode,gaussianArrayInput,signedInput]

private theorem signed_eval (z : ℂ) : (generalFloorInput signedBeta).eval z= -Complex.I*(1-z)^2/8 := by
  apply Complex.ext <;> simp [generalFloorInput,laurentCoefficientPolynomial_eval,signedBeta,
    gaussianDyadicDecode,gaussianArrayInput,signedInput,Fin.sum_univ_succ,pow_two,
    Complex.mul_re,Complex.mul_im]
  all_goals ring

private theorem signed_promise (z : ℂ) (hz : ‖z‖=1) :
    ‖(generalFloorInput signedBeta).eval z‖≤1-1/(2:ℝ)^1 := by
  rw [signed_eval,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_pow]
  have hn := norm_sub_le (1:ℂ) z
  simp only [norm_one,hz] at hn
  have hn0 := norm_nonneg ((1:ℂ)-z)
  norm_num
  nlinarith

private theorem signed_strict (z : ℂ) (hz : ‖z‖=1) : ‖(generalFloorInput signedBeta).eval z‖<1 :=
  (signed_promise z hz).trans_lt (by norm_num)

private theorem signed_laurent_strict (z : ℂ) (hz : ‖z‖=1) : ‖strictRatioLaurentInput 1 signedBeta z‖<1 := by
  simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using signed_strict z hz


/-- The actual original producer fixes one R before every t and k; its same-array
error/fee is retained together with the true suffix normalization/read-off. -/
theorem signed_original_actual_suffix_consumer : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec signedBeta R ∧
    (rhwSuffixReferenceGammas 1 signedBeta R).length=3 ∧
    nlftSU2 (rhwSuffixReferenceGammas 1 signedBeta R)=
      (rhwSuffixReferenceFactor signedBeta R,generalFloorInput signedBeta) ∧
    (rhwSuffixReferenceRun 1 signedBeta R).operations=51 ∧
    ∀ t : ℕ,
    let r := paidFiniteRatioRun 2 1 t signedInput
    r.entries.length=19 ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload signedInput)^2+
      2^(strictFiniteRatioGrid 2 1 t)*(paidFiniteRatioA 2 1 t)^7) ∧
    (∀ j : Fin 2, ‖gaussianScalarDecode r.output.precision
      (r.output.coefficients[j.val+1]'(by omega))-strictRatioLaurentFourier 1 signedBeta R (j.val:ℤ)‖≤1/(2:ℝ)^t) ∧
    (∀ k : ℕ, k≤1 →
      (rhwSuffixReferenceTail 1 k signedBeta R).1.natDegree≤1-k ∧
      0<rhwSuffixReferenceScale 1 k signedBeta R ∧
      rhwSuffixReferenceA 1 k signedBeta R 0=(rhwSuffixReferenceScale 1 k signedBeta R)^2 ∧
      rhwSuffixReferenceB 1 k signedBeta R 0/rhwSuffixReferenceA 1 k signedBeta R 0=
        ((rhwSuffixReferenceGammas 1 signedBeta R).getD (1+k) 0).im ∧
      1+k<(rhwSuffixReferenceGammas 1 signedBeta R).length ∧
      (rhwSuffixReferenceFactor signedBeta R).coeff 0=
        (rhwSuffixReferencePrefix 1 k signedBeta R).1.coeff 0*
          (rhwSuffixReferenceTail 1 k signedBeta R).1.coeff 0) := by
  obtain ⟨R,hR,hall⟩ := paid_finite_ratio_common_factor 2 1 signedInput (by decide) signed_promise
  have hr := rhw_original_reference_run_certificate 1 signedBeta R hR
  have ho : (rhwSuffixReferenceRun 1 signedBeta R).operations=51 := by
    simpa using hr.2.2.2.2.2
  refine ⟨R,hR,hr.1,hr.2.1,ho,?_⟩
  intro t
  have hf := paid_finite_ratio_scan_bound 2 1 t signedInput (by decide) signed_promise
  refine ⟨hf.1,hf.2.2,?_,?_⟩
  · intro j
    let l : Fin 3 := ⟨j.val+1,by have := j.isLt; omega⟩
    have he := (hall t).2.2.2.2 l
    rw [rhw_gauge_laurent_fourier_shift]
    simpa only [signedBeta,l,Nat.cast_add,Nat.cast_one] using he
  · intro k hk
    have hs := rhw_actual_suffix_support_certificate 1 signedBeta R signed_beta_imaginary signed_laurent_strict hR k hk
    have hn := rhw_actual_suffix_normalization_certificate 1 signedBeta R signed_beta_imaginary signed_laurent_strict hR k hk
    have hd := rhw_actual_suffix_decomposition_certificate 1 signedBeta R hR k hk
    exact ⟨hs.2.1,hn.2.2.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2.2.1,hn.1,hd.2.2⟩

/-- A genuinely constructed d=0 reference exercises the real empty prefix. -/
theorem zero_bandwidth_empty_prefix_consumer : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec (fun _ : Fin 1 => (0:ℂ)) R ∧
    rhwSuffixReferenceGammas 0 (fun _ => 0) R=[0] ∧
    (rhwSuffixReferenceRun 0 (fun _ => 0) R).operations=11 ∧
    rhwSuffixReferencePrefix 0 0 (fun _ => 0) R=(1,0) ∧
    rhwSuffixReferenceTail 0 0 (fun _ => 0) R=(rhwSuffixReferenceFactor (fun _ : Fin 1 => 0) R,0) ∧
    0<rhwSuffixReferenceScale 0 0 (fun _ => 0) R ∧
    0<rhwSuffixReferenceA 0 0 (fun _ => 0) R 0 ∧
    rhwSuffixReferenceB 0 0 (fun _ => 0) R 0/rhwSuffixReferenceA 0 0 (fun _ => 0) R 0=0 := by
  let p : Fin 1 → ℂ := fun _ => 0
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
  have hn := rhw_actual_suffix_normalization_certificate 0 p R hp hs hR 0 (by decide)
  have hd := rhw_actual_suffix_decomposition_certificate 0 p R hR 0 (by decide)
  have hr := rhw_original_reference_run_certificate 0 p R hR
  have hzero : generalFloorInput p=0 := by simp [generalFloorInput,laurentCoefficientPolynomial,p]
  have hg : rhwSuffixReferenceGammas 0 p R=[0] := by
    change [(generalFloorInput p).coeff 0/(rhwSuffixReferenceFactor p R).coeff 0]=[0]
    rw [hzero]
    simp
  have ht : rhwSuffixReferenceTail 0 0 p R=(rhwSuffixReferenceFactor p R,0) := by
    simpa only [hzero] using (hd.1 rfl).2
  have hquot : rhwSuffixReferenceB 0 0 p R 0/rhwSuffixReferenceA 0 0 p R 0=0 := by
    simpa only [rhwSuffixReferenceGamma,hg,Nat.add_zero,List.getD_cons_zero,Complex.zero_im] using hn.2.2.2.2.2.2.1
  exact ⟨R,hR,hg,by simpa using hr.2.2.2.2.2,(hd.1 rfl).1,ht,hn.2.2.2.1,hn.2.2.2.2.2.1,hquot⟩

/-- The fixed length remains three when the original polynomial loses both
endpoint coefficients: P=i*z/4, b=i/4. This is not a nonzero-endpoint fixture. -/
def loweredInput : GaussianDyadicArray 2 := ⟨2,#v[((0:ℤ),0),(0,1),(0,0)]⟩
noncomputable def loweredBeta : Fin 3 → ℂ := gaussianDyadicDecode (gaussianArrayInput loweredInput)

private theorem lowered_imaginary (i : Fin 3) : (loweredBeta i).re=0 := by
  fin_cases i <;> norm_num [loweredBeta,gaussianDyadicDecode,gaussianArrayInput,loweredInput]

private theorem lowered_eval (z : ℂ) : (generalFloorInput loweredBeta).eval z=Complex.I*z/4 := by
  apply Complex.ext <;> simp [generalFloorInput,laurentCoefficientPolynomial_eval,loweredBeta,
    gaussianDyadicDecode,gaussianArrayInput,loweredInput,Fin.sum_univ_succ]
  all_goals ring

private theorem lowered_promise (z : ℂ) (hz : ‖z‖=1) :
    ‖(generalFloorInput loweredBeta).eval z‖≤1-1/(2:ℝ)^1 := by
  rw [lowered_eval,norm_div,norm_mul,Complex.norm_I,one_mul,hz]
  norm_num

private theorem lowered_laurent_strict (z : ℂ) (hz : ‖z‖=1) : ‖strictRatioLaurentInput 1 loweredBeta z‖<1 := by
  have hs := (lowered_promise z hz).trans_lt (by norm_num : (1:ℝ)-1/2^1<1)
  simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using hs

theorem lowered_degree_zero_endpoints_actual_consumer : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec loweredBeta R ∧
    (generalFloorInput loweredBeta).natDegree≤1 ∧
    (generalFloorInput loweredBeta).coeff 0=0 ∧ (generalFloorInput loweredBeta).coeff 2=0 ∧
    (rhwSuffixReferenceGammas 1 loweredBeta R).length=3 ∧
    (rhwSuffixReferenceGammas 1 loweredBeta R).headD 0=0 ∧
    (∀ k : ℕ, k≤1 →
      0<rhwSuffixReferenceScale 1 k loweredBeta R ∧
      0<rhwSuffixReferenceA 1 k loweredBeta R 0 ∧
      rhwSuffixReferenceB 1 k loweredBeta R 0/rhwSuffixReferenceA 1 k loweredBeta R 0=
        ((rhwSuffixReferenceGammas 1 loweredBeta R).getD (1+k) 0).im) := by
  obtain ⟨R,hR,_hall⟩ := paid_finite_ratio_common_factor 2 1 loweredInput (by decide) lowered_promise
  have hd : (generalFloorInput loweredBeta).natDegree≤1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [generalFloorInput,laurentCoefficientPolynomial_coeff]
    split_ifs with hi
    · have hn2 : n=2 := by omega
      subst n
      apply Complex.ext <;> norm_num [loweredBeta,gaussianDyadicDecode,gaussianArrayInput,loweredInput]
    · rfl
  have h0 : (generalFloorInput loweredBeta).coeff 0=0 := by
    apply Complex.ext <;> norm_num [generalFloorInput,laurentCoefficientPolynomial_coeff,loweredBeta,
      gaussianDyadicDecode,gaussianArrayInput,loweredInput]
  have h2 : (generalFloorInput loweredBeta).coeff 2=0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by decide : 1<2))
  have hhead : (rhwSuffixReferenceGammas 1 loweredBeta R).headD 0=0 := by
    change (generalFloorInput loweredBeta).coeff 0/(rhwSuffixReferenceFactor loweredBeta R).coeff 0=0
    rw [h0]
    exact zero_div _
  refine ⟨R,hR,hd,h0,h2,rhw_suffix_gamma_length _ _ _,hhead,?_⟩
  intro k hk
  have hn := rhw_actual_suffix_normalization_certificate 1 loweredBeta R lowered_imaginary lowered_laurent_strict hR k hk
  exact ⟨hn.2.2.2.1,hn.2.2.2.2.2.1,hn.2.2.2.2.2.2.1⟩

end Qatlib.Tests.QSPRHWSuffixReferenceRegression

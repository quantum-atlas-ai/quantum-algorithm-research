import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferenceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWCanonicalGaugeLaurent
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped ComplexConjugate
theorem rhw_suffix_pair_circle {d : ℕ} (p : Fin (d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec p R) (z : ℂ) (hz : ‖z‖=1) :
    ‖((C (Real.sqrt (generalFloorScale p):ℂ)*R).eval z)‖^2+
      ‖(generalFloorInput p).eval z‖^2=1 := by
  have hM : 0<generalFloorScale p := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le p)
  have he := congrArg Complex.re (hR.2.2.2.2.1 z hz)
  dsimp only [gramCauchyAnnulusProfile] at he
  rw [general_floor_profile_circle p 0 z hz,Complex.ofReal_re] at he
  have hf : 1-‖(generalFloorInput p).eval z‖^2=generalFloorScale p*‖R.eval z‖^2 := by
    have h := (div_eq_iff (ne_of_gt hM)).mp he
    simpa only [Complex.ofReal_re,add_zero,mul_comm] using h
  simp only [eval_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hM.le]
  linarith only [hf]

theorem rhw_suffix_infinite_unit_circle : Set.Infinite {z : ℂ | ‖z‖=1} := by
  intro hf
  apply (Set.Ioo_infinite (by norm_num : (-1:ℝ)<1)).not_finite
  apply (hf.image Complex.re).subset
  intro x hx
  have hxx : x^2≤1 := by
    have hp : 0≤(x+1)*(1-x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith only [hp]
  have hs := Real.sq_sqrt (sub_nonneg.mpr hxx)
  have he : x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2)=1 := by nlinarith only [hs]
  refine ⟨⟨x,Real.sqrt (1-x^2)⟩,?_,rfl⟩
  change Real.sqrt (x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2))=1
  rw [he]
  norm_num

theorem rhw_suffix_pair_identity_of_circle (d : ℕ) (A B : Polynomial ℂ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤d)
    (hc : ∀ z : ℂ, ‖z‖=1 → ‖A.eval z‖^2+‖B.eval z‖^2=1) :
    A*Qatlib.Concepts.NativeNumerics.NlfftPipeline.conjRevN d A+B*Qatlib.Concepts.NativeNumerics.NlfftPipeline.conjRevN d B=X^d := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply rhw_suffix_infinite_unit_circle.mono
  intro z hz
  change (A*Qatlib.Concepts.NativeNumerics.NlfftPipeline.conjRevN d A+B*Qatlib.Concepts.NativeNumerics.NlfftPipeline.conjRevN d B).eval z=(X^d).eval z
  simp only [eval_add,eval_mul,eval_pow,eval_X]
  rw [Qatlib.Concepts.NativeNumerics.NlfftPipeline.conjRevN_eval_circle d A hA z hz,Qatlib.Concepts.NativeNumerics.NlfftPipeline.conjRevN_eval_circle d B hB z hz]
  have he : A.eval z*conj (A.eval z)+B.eval z*conj (B.eval z)=1 := by
    rw [Complex.mul_conj',Complex.mul_conj']
    exact_mod_cast hc z hz
  calc
    _ = z^d*(A.eval z*conj (A.eval z)+B.eval z*conj (B.eval z)) := by ring
    _ = _ := by rw [he,mul_one]

/-- Complete original frozen G575. -/
theorem rhw_original_reference_pair_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  let A := rhwSuffixReferenceFactor β R
  let B := generalFloorInput β
  A.natDegree≤2*d ∧ B.natDegree≤2*d ∧ (A.coeff 0).im=0 ∧ 0<(A.coeff 0).re ∧
  A*conjRevN (2*d) A+B*conjRevN (2*d) B=X^(2*d) ∧
  (∀ z : ℂ, ‖z‖=1 → ‖A.eval z‖^2+‖B.eval z‖^2=1) := by
  intro d β R hR
  let A := rhwSuffixReferenceFactor β R
  have hM : 0<generalFloorScale β := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le β)
  have hA : A.natDegree≤2*d := by
    calc
      _ ≤ (C (Real.sqrt (generalFloorScale β):ℂ)).natDegree+R.natDegree := natDegree_mul_le
      _ = R.natDegree := by rw [natDegree_C,zero_add]
      _ ≤ 2*d := hR.1
  have hB : (generalFloorInput β).natDegree≤2*d := by
    simpa only [generalFloorInput,Nat.add_sub_cancel] using laurentCoefficientPolynomial_degree β
  have hr : 0<(R.coeff 0).re := by simpa only [←coeff_zero_eq_eval_zero] using hR.2.1
  have hi : (R.coeff 0).im=0 := by simpa only [←coeff_zero_eq_eval_zero] using hR.2.2.1
  have hAim : (A.coeff 0).im=0 := by simp [A,rhwSuffixReferenceFactor,Complex.mul_im,hi]
  have hAre : 0<(A.coeff 0).re := by
    simpa only [A,rhwSuffixReferenceFactor,coeff_C_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using mul_pos (Real.sqrt_pos.mpr hM) hr
  have hc := rhw_suffix_pair_circle β R hR
  exact ⟨hA,hB,hAim,hAre,rhw_suffix_pair_identity_of_circle (2*d) A (generalFloorInput β) hA hB hc,hc⟩

/-- Complete original frozen G576. -/
theorem rhw_original_reference_run_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  let A := rhwSuffixReferenceFactor β R
  let B := generalFloorInput β
  let r := rhwSuffixReferenceRun d β R
  r.gammas.length=2*d+1 ∧ nlftSU2 r.gammas=(A,B) ∧ r.finalA=1 ∧ r.finalB=0 ∧
  LayerStripExact A B (2*d+1) ∧ r.operations=3*(2*d+1)^2+8*(2*d+1) := by
  intro d β R hR
  have hp := rhw_original_reference_pair_certificate d β R hR
  have hc := layerStripSU2_correct (2*d) (rhwSuffixReferenceFactor β R) (generalFloorInput β)
    hp.1 hp.2.1 hp.2.2.2.2.1 hp.2.2.1 hp.2.2.2.1
  exact ⟨layerStripSU2_gammas_length _ _ (2*d+1),hc.1,hc.2.1,hc.2.2,
    layerStripExact_of_pos _ _ (2*d+1) hp.2.2.1 hp.2.2.2.1,
    layerStripSU2_operations _ _ (2*d+1)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

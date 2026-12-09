import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionCanonicalModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeCorrectness
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The existing finite factor producer supplies the reinsertion coefficients.
The prescribed boundary zeros are exact and exhaustive on the closed disk;
a root-count precision guard absorbs the finite product's norm growth. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_root_product_eval_zero_iff (ss : List ℂ) (z : ℂ) :
    (boundaryRootProduct ss).eval z=0 ↔ z∈ss := by
  induction ss with
  | nil => simp [boundaryRootProduct]
  | cons s ss ih =>
    simp only [boundaryRootProduct,eval_mul,mul_eq_zero,eval_sub,eval_X,eval_C,
      sub_eq_zero,ih,List.mem_cons]

private theorem boundary_reinsertion_error_budget (m g t : ℕ) :
    (2:ℝ)^m*(1/(2:ℝ)^(t+m+g+2))=1/(2:ℝ)^(t+g+2) := by
  rw [show t+m+g+2=(t+g+2)+m by omega,pow_add]
  field_simp

/-- Separate the small polynomial argument from the large finite FFT record. -/
theorem boundary_reinsertion_close_factor (d t g : ℕ) (a : GaussianDyadicArray d)
    (Q : Polynomial ℂ) (rs : List GaussianIntegerFraction)
    (hroots : ∀ r∈rs,0<r.denominator ∧ ‖gaussianPointValue r‖=1)
    (happrox : ∀ z : ℂ, ‖z‖≤1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).eval z-Q.eval z‖≤
        1/(2:ℝ)^(t+rs.length+g+2) ∧
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).eval z≠0) :
    let F := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
    let B := boundaryRootProduct (rs.map gaussianPointValue)
    0<(boundaryReinsertionOutput a rs).output.denominator ∧ F.natDegree≤d+rs.length ∧
    (∀ z : ℂ, ‖z‖≤1 →
      ‖F.eval z-(B*Q).eval z‖≤1/(2:ℝ)^(t+g+2) ∧
      F.rootMultiplicity z=boundaryRootCount rs z ∧
      (F.eval z=0 ↔ z∈rs.map gaussianPointValue)) := by
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  let F := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
  let B := boundaryRootProduct (rs.map gaussianPointValue)
  have hpositive : ∀ r∈rs,0<r.denominator := fun r hr => (hroots r hr).1
  have hunit : ∀ r∈rs.map gaussianPointValue,‖r‖=1 := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (hroots s hs).2
  have hc := boundary_reinsertion_output_certificate d a rs hpositive
  have hp : F=B*q := hc.2.2.1
  refine ⟨hc.1,hc.2.2.2,?_⟩
  intro z hz
  have hq := happrox z hz
  have hnz : q.eval z≠0 := hq.2
  have hB : ‖B.eval z‖≤(2:ℝ)^rs.length := by
    apply canonicalComplement_polynomial_disk_bound B _ ?_ z hz
    intro w hw
    simpa only [List.length_map] using boundary_root_product_norm (rs.map gaussianPointValue) hunit w hw
  have he : ‖F.eval z-(B*Q).eval z‖≤1/(2:ℝ)^(t+g+2) := by
    rw [hp,eval_mul,eval_mul,←mul_sub,norm_mul]
    exact (mul_le_mul hB hq.1 (norm_nonneg _) (by positivity)).trans_eq
      (boundary_reinsertion_error_budget rs.length g t)
  have hmult : F.rootMultiplicity z=boundaryRootCount rs z :=
    (boundary_reinsertion_root_certificate d a rs hpositive).2.2 z hnz
  have hzeros : F.eval z=0 ↔ z∈rs.map gaussianPointValue := by
    rw [hp,eval_mul,mul_eq_zero,or_iff_left hnz]
    exact boundary_root_product_eval_zero_iff _ z
  exact ⟨he,hmult,hzeros⟩

/-- G570: one original Q precedes every precision and root list. -/
theorem boundary_canonical_reinsertion_certificate : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec d (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))) Q ∧
    ∀ (t : ℕ) (rs : List GaussianIntegerFraction),
    (∀ r∈rs,0<r.denominator ∧ ‖gaussianPointValue r‖=1) →
    let out := boundaryCanonicalReinsertion d u t input rs
    let F := boundaryReinsertionPolynomial out.reinsertion.output
    let B := boundaryRootProduct (rs.map gaussianPointValue)
    out.target.value=t+rs.length ∧ out.factor=strictRootSafeRun d u (t+rs.length) input ∧
    out.reinsertion=boundaryReinsertionOutput out.factor.previous.output rs ∧
    0<out.reinsertion.output.denominator ∧ F.natDegree≤d+rs.length ∧
    (∀ z : ℂ, ‖z‖≤1 →
      ‖F.eval z-(B*Q).eval z‖≤1/(2:ℝ)^(t+strictRootSafeGuard u+2) ∧
      F.rootMultiplicity z=boundaryRootCount rs z ∧
      (F.eval z=0 ↔ z∈rs.map gaussianPointValue)) := by
  intro d u input hd hP
  obtain ⟨Q,hspec,hall⟩ := strict_root_safe_common_factor d u input hd hP
  refine ⟨Q,hspec,?_⟩
  intro t rs hroots
  dsimp only [boundaryCanonicalReinsertion,gaussianScanNatAdd]
  refine ⟨rfl,rfl,rfl,?_⟩
  apply boundary_reinsertion_close_factor d t (strictRootSafeGuard u) _ Q rs hroots
  intro z hz
  have h := (hall (t+rs.length)).2.2 z hz
  exact ⟨h.1,h.2.2.1⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

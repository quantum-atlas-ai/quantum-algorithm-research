import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionRoots
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionPerturbation
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Original full-circle residual for the actual returned finite polynomial.
The profile premise is explicit: constructing that profile and finding its
boundary roots are not silently assumed to have been implemented. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

/-- G569: repeated-root finite reinsertion and simultaneous position/profile
error control on the whole circle, including the roots themselves. -/
theorem boundary_reinsertion_residual_certificate : ∀ (d : ℕ) (P : Polynomial ℂ) (a : GaussianDyadicArray d)
  (ts : List ℂ) (rs : List GaussianIntegerFraction) (H : ℂ → ℝ) (B ε : ℝ),
  ts.length=rs.length → (∀ r∈ts,‖r‖=1) →
  (∀ r∈rs,0<r.denominator ∧ ‖gaussianPointValue r‖=1) → 0≤B → 0≤ε →
  (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖(boundaryRootProduct ts).eval z‖^2*H z=1) →
  (∀ z : ℂ, ‖z‖=1 → 0≤H z ∧ H z≤B) →
  (∀ z : ℂ, ‖z‖=1 → |‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).eval z‖^2-H z|≤ε) →
  let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
  ∀ z : ℂ, ‖z‖=1 →
  circleResidual P Q z≤(4:ℝ)^rs.length*(ε+B*boundaryRootDistance ts (rs.map gaussianPointValue)) ∧
  ‖(circleCompletion P Q z)ᴴ*circleCompletion P Q z-1‖≤
    (4:ℝ)^rs.length*(ε+B*boundaryRootDistance ts (rs.map gaussianPointValue)) := by
  intro d P a ts rs H B ε hlen ht hs _hB _hε hdef hH happ
  dsimp only
  let R := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
  let ss := rs.map gaussianPointValue
  have hss : ∀ s∈ss,‖s‖=1 := by
    intro s hh
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    exact (hs r hr).2
  have hlen' : ts.length=ss.length := by simpa only [ss,List.length_map] using hlen
  have hp : Q=boundaryRootProduct ss*R :=
    (boundary_reinsertion_output_certificate d a rs (fun r hr => (hs r hr).1)).2.2.1
  intro z hz
  have hn : ‖(boundaryRootProduct ss).eval z‖^2≤(4:ℝ)^rs.length := by
    simpa only [ss,List.length_map] using boundary_root_product_sq ss hss z hz
  have hroot : |‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2|≤
      (4:ℝ)^rs.length*boundaryRootDistance ts ss := by
    simpa only [hlen] using (boundary_reinsertion_perturbation_certificate ts ss hlen' ht hss z hz).2
  have he : |‖R.eval z‖^2-H z|≤ε := happ z hz
  have hH0 := (hH z hz).1
  have hHB := (hH z hz).2
  have hP : ‖P.eval z‖^2=1-‖(boundaryRootProduct ts).eval z‖^2*H z := by
    linarith only [hdef z hz]
  have hid : circleResidual P Q z=
      |‖(boundaryRootProduct ss).eval z‖^2*(‖R.eval z‖^2-H z)+
      (‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2)*H z| := by
    unfold circleResidual
    rw [hp,eval_mul,norm_mul,mul_pow,hP]
    congr 1
    ring
  have hfirst : ‖(boundaryRootProduct ss).eval z‖^2*|‖R.eval z‖^2-H z|≤
      (4:ℝ)^rs.length*ε := mul_le_mul hn he (abs_nonneg _) (by positivity)
  have hsecond : |‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2| * H z≤
      ((4:ℝ)^rs.length*boundaryRootDistance ts ss)*B :=
    mul_le_mul hroot hHB hH0 (mul_nonneg (by positivity) (boundary_root_distance_nonneg ts ss))
  have hres : circleResidual P Q z≤(4:ℝ)^rs.length*(ε+B*boundaryRootDistance ts ss) := by
    rw [hid]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg hH0]
    exact (add_le_add hfirst hsecond).trans_eq (by ring)
  exact ⟨hres,(circleCompletion_unitarity_defect_eq_residual P Q z).trans_le hres⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

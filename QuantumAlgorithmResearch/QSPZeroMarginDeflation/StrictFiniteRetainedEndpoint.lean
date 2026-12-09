import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedComponents
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The original strict zero-floor finite producer's declared seventeen scans.
No whole-machine/host/observer/allocator or global-heap bound is asserted. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G509: the same seventeen entries, with the original frozen aggregate budget. -/
theorem strict_finite_retained_scan_bound : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u (t+2)
  let A := strictFiniteRetainedA d u t
  let L := gaussianArrayPayload input
  let r := strictFiniteRetainedRun d u t input
  r.entries.length = 17 ∧ r.entries.sum = r.ledger.retainedCharge ∧
    r.ledger.retainedCharge ≤ (2:ℕ)^128*(L^2+2^k*A^7) := by
  intro d u t input hd hP
  let r := strictFiniteRetainedRun d u t input
  let B := (gaussianArrayPayload input)^2+2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^7
  have hg := strict_finite_retained_component_bounds d u t input hd hP
  change ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],c≤(2:ℕ)^120*B at hg
  have h1 := hg r.ledger.selectedCharge (by simp only [List.mem_cons,true_or])
  have h2 := hg r.ledger.pointControlCharge (by simp only [List.mem_cons,or_true,true_or])
  have h3 := hg r.ledger.logCharge (by simp only [List.mem_cons,or_true,true_or])
  have h4 := hg r.ledger.splitExpCharge (by simp only [List.mem_cons,or_true,true_or])
  have h5 := hg r.ledger.algebraCharge (by simp only [List.mem_cons,or_true,true_or])
  have h6 := hg r.ledger.tableCharge (by simp only [List.mem_cons,or_true,true_or])
  have hsum : r.ledger.retainedCharge = r.ledger.selectedCharge+r.ledger.pointControlCharge+
      r.ledger.logCharge+r.ledger.splitExpCharge+r.ledger.algebraCharge+r.ledger.tableCharge := rfl
  refine ⟨rfl,(strict_finite_retained_execution_certificate d u t input).2.2.2.2.2,?_⟩
  change r.ledger.retainedCharge≤(2:ℕ)^128*B
  rw [hsum]
  norm_num only [Nat.reducePow] at h1 h2 h3 h4 h5 h6 ⊢
  omega

/-- G510: actual finite array, original full-circle residual/Gram error and paid grid. -/
theorem strict_finite_retained_resource_endpoint : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u (t+2)
  let A := strictFiniteRetainedA d u t
  let L := gaussianArrayPayload input
  let r := strictFiniteRetainedRun d u t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
  2^k ≤ 1048576*(d+1)*(4*(d+1).size+u+t+9)*2^((u+2)/2) ∧
  r.output.coefficients.toArray.size = d+1 ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖=1 → circleResidual p q z ≤ 1/(2:ℝ)^t ∧
    ‖(circleCompletion p q z)ᴴ*circleCompletion p q z-1‖ ≤ 1/(2:ℝ)^t) ∧
  r.ledger.retainedCharge ≤ (2:ℕ)^148*(L^2+
    (d+1)*(4*(d+1).size+u+t+9)*2^((u+2)/2)*A^7) := by
  intro d u t input hd hP
  let r := strictFiniteRetainedRun d u t input
  let k := strictGramUniformGrid d u (t+2)
  let A := strictFiniteRetainedA d u t
  let L := gaussianArrayPayload input
  let C := (d+1)*(4*(d+1).size+u+t+9)*2^((u+2)/2)
  have hr := strict_finite_residual d u t (gaussianArrayInput input) hd hP
  rw [← strict_finite_retained_array_erasure d u t input] at hr
  refine ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,?_⟩
  have hfee : r.ledger.retainedCharge≤(2:ℕ)^128*(L^2+2^k*A^7) :=
    (strict_finite_retained_scan_bound d u t input hd hP).2.2
  have hN : (2:ℕ)^k≤1048576*C := by
    simpa only [C,Nat.mul_assoc] using hr.1
  apply hfee.trans
  change (2:ℕ)^128*(L^2+2^k*A^7)≤(2:ℕ)^148*(L^2+C*A^7)
  have hm := Nat.mul_le_mul_right (A^7) hN
  norm_num only [Nat.reducePow]
  nlinarith only [hm]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

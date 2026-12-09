import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeLog
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedEndpoint
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The original finite array, a proved disk-zero-free branch and every
retained scan fee are combined for the SAME guarded execution. The new target
word is charged too; no oracle supplies zeros, a factor, or intermediate work. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem root_safe_fee_join (g c B : ℕ) (hg : g≤64*B) (hc : c≤(2:ℕ)^128*B) :
    g+c≤(2:ℕ)^130*B := by
  norm_num only [Nat.reducePow] at hc ⊢
  omega

theorem strict_root_safe_scan_bound (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let T := t+strictRootSafeGuard u
    let k := strictGramUniformGrid d u (T+2)
    let A := strictFiniteRetainedA d u T
    let L := gaussianArrayPayload input
    (strictRootSafeRun d u t input).charge≤(2:ℕ)^130*(L^2+2^k*A^7) := by
  let T := t+strictRootSafeGuard u
  let k := strictGramUniformGrid d u (T+2)
  let A := strictFiniteRetainedA d u T
  let L := gaussianArrayPayload input
  let B := L^2+2^k*A^7
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hguard : u+t+4≤A := by dsimp [A,strictFiniteRetainedA,T]; omega
  have hcost : (strictFiniteRetainedRun d u (t+strictRootSafeGuard u) input).ledger.retainedCharge≤(2:ℕ)^128*B :=
    (strict_finite_retained_scan_bound d u (t+strictRootSafeGuard u) input hd hP).2.2
  have hg := strict_root_safe_target_charge u t
  have hpow : (u+t+4)^2≤A^2 := Nat.pow_le_pow_left hguard 2
  have h27 : A^2≤A^7 := pow_le_pow_right₀ (by omega) (by decide)
  have hN : 1≤(2:ℕ)^k := one_le_pow₀ (by decide)
  have hscale : A^7≤2^k*A^7 := Nat.le_mul_of_pos_left _ (by omega)
  have htop : (u+t+4)^2≤B := by dsimp only [B]; omega
  have hg' : (strictRootSafeTargetRun u t).charge≤64*B :=
    hg.trans (Nat.mul_le_mul_left 64 htop)
  exact (strict_root_safe_charge_eq d u t input).trans_le (root_safe_fee_join _ _ B hg' hcost)

/-- G541: the same guarded finite output is zero-free and retains the original residual and cost. -/
theorem strict_root_safe_resource_endpoint : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let T := t+strictRootSafeGuard u
  let k := strictGramUniformGrid d u (T+2)
  let A := strictFiniteRetainedA d u T
  let L := gaussianArrayPayload input
  let r := strictRootSafeRun d u t input
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := strictRootSafePolynomial d u t input
  2^k≤1048576*(d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2) ∧
  r.previous.output.coefficients.toArray.size=d+1 ∧ q.natDegree≤d ∧
  (∀ z : ℂ, ‖z‖≤1 → q.eval z≠0) ∧
  (∀ z : ℂ, ‖z‖=1 → circleResidual P q z≤1/(2:ℝ)^t ∧
    ‖(circleCompletion P q z)ᴴ*circleCompletion P q z-1‖≤1/(2:ℝ)^t) ∧
  r.charge≤(2:ℕ)^130*(L^2+2^k*A^7) ∧
  r.charge≤(2:ℕ)^150*(L^2+(d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2)*A^7) := by
  intro d u t input hd hP
  let T := t+strictRootSafeGuard u
  let k := strictGramUniformGrid d u (T+2)
  let A := strictFiniteRetainedA d u T
  let L := gaussianArrayPayload input
  let r := strictRootSafeRun d u t input
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := strictRootSafePolynomial d u t input
  let C := (d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2)
  have hr := strict_finite_retained_resource_endpoint d u T input hd hP
  obtain ⟨Q,_hspec,hall⟩ := strict_root_safe_common_factor d u input hd hP
  have hroot : ∀ z : ℂ, ‖z‖≤1 → q.eval z≠0 := fun z hz => ((hall t).2.2 z hz).2.2.1
  have hq : q=generalFloorInput (gaussianDyadicDecode
      (gaussianArrayInput (strictFiniteRetainedRun d u T input).output)) := by
    dsimp only [q,strictRootSafePolynomial,T]
    rw [strict_root_safe_output_eq]
  have hfee : r.charge≤(2:ℕ)^130*(L^2+2^k*A^7) := strict_root_safe_scan_bound d u t input hd hP
  refine ⟨hr.1,r.previous.output.coefficients.size_toArray,(hall t).1,hroot,?_,hfee,?_⟩
  · intro z hz
    change circleResidual P q z≤1/(2:ℝ)^t ∧
      ‖(circleCompletion P q z)ᴴ*circleCompletion P q z-1‖≤1/(2:ℝ)^t
    rw [hq]
    have h := hr.2.2.2.1 z hz
    have hm : 1/(2:ℝ)^T≤1/(2:ℝ)^t := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by dsimp [T]; omega))
    exact ⟨h.1.trans hm,h.2.trans hm⟩
  · have hN : 2^k≤1048576*C := by simpa only [C,Nat.mul_assoc] using hr.1
    have hm := Nat.mul_le_mul_right (A^7) hN
    apply hfee.trans
    change (2:ℕ)^130*(L^2+2^k*A^7)≤(2:ℕ)^150*(L^2+C*A^7)
    norm_num only [Nat.reducePow]
    nlinarith only [hm]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

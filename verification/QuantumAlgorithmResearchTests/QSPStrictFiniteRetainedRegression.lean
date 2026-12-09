import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedEndpoint
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictFiniteRetainedRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator
-- The complete original R88/G505–G510 contracts and actual same-run consumers.

-- Independent original full literal G505.
example : ∀ (d u t : ℕ),
  let A := strictFiniteRetainedA d u t
  let r := strictFiniteRetainedPlan d u t
  r.value = strictFiniteRetainedPlanReference d u t ∧
  (strictFiniteRetainedPlanTrace d u t).steps.length = 44 ∧
  1 ≤ r.value.k ∧ 2*d < 2^r.value.k ∧
  r.value.first ≤ 32*A ∧ r.value.log ≤ 32*A ∧ r.value.half ≤ 32*A ∧
  r.value.last ≤ 32*A ∧ r.value.exponent ≤ 32*A ∧
  r.charge ≤ 65536*A^2 :=
  strict_finite_retained_plan_certificate
#print axioms strict_finite_retained_plan_certificate

-- Independent original full literal G506.
example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d),
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  let r := strictFiniteRetainedRun d u t input
  r.plan = strictFiniteRetainedPlan d u t ∧
  HEq r.previous (strictFiniteFourierRun d k u v (gaussianArrayInput input)) ∧
  r.output = strictFiniteOutput d u t (gaussianArrayInput input) ∧
  r.ledger.previous = r.previous ∧ r.entries.length = 17 ∧
  r.entries.sum = r.ledger.retainedCharge :=
  strict_finite_retained_execution_certificate
#print axioms strict_finite_retained_execution_certificate

-- Independent original full literal G507.
example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤
    1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧ 0<(Q.eval 0).re ∧ (Q.eval 0).im=0 ∧
    (∀ z : ℂ, ‖z‖≤1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖^2+
      ‖Q.eval z‖^2=1) ∧
    (∀ t : ℕ,
      let a := (strictFiniteRetainedRun d u t input).output
      let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
      q.natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖=1 → ‖q.eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(t+2)) ∧
      (∀ i : Fin (d+1), a.coefficients[i.val].1.natAbs.size ≤ a.precision+2 ∧
        a.coefficients[i.val].2.natAbs.size ≤ a.precision+2)) :=
  strict_finite_retained_common_factor
#print axioms strict_finite_retained_common_factor

-- New zero-floor input/charged plan is not the old positive-floor selector.
example (d u t : ℕ) :
    (strictFiniteRetainedPlan d u t).value = strictFiniteRetainedPlanReference d u t :=
  strict_finite_retained_plan_value d u t
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictFiniteRetainedRun d u t input).output = strictFiniteOutput d u t (gaussianArrayInput input) :=
  strict_finite_retained_array_erasure d u t input
example : strictFiniteDefect 2 (1,1) = 14 := by decide
example : strictFiniteDefect 2 (1,1) ≠ gaussianIntegerDefect 2 0 (1,1) := by decide
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictFiniteRetainedRun d u t input).entries.length = 17 := rfl

private def quarterInput : GaussianDyadicArray 1 := ⟨2,Vector.ofFn (fun _ => (1,0))⟩
private theorem quarter_decode : gaussianDyadicDecode (gaussianArrayInput quarterInput) = fun _ => (1:ℂ)/4 := by
  funext i
  apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,quarterInput,Vector.getElem_ofFn]
private theorem quarter_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))).eval z‖ ≤ 1-1/(2:ℝ)^1 := by
  intro z hz
  rw [quarter_decode]
  have hv : (generalFloorInput (fun _ : Fin 2 => (1:ℂ)/4)).eval z = (1+z)/4 := by
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,Fin.sum_univ_succ]
    ring
  rw [hv,norm_div]
  have hn := norm_add_le (1:ℂ) z
  simp only [norm_one,hz] at hn
  norm_num
  linarith
-- Nonconstant original input, both arbitrary precision levels and word bounds.
example : ∃ Q : Polynomial ℂ, ∀ t : ℕ,
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode
      (gaussianArrayInput (strictFiniteRetainedRun 1 1 t quarterInput).output))).eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(t+2)) ∧
    (∀ i : Fin 2, (strictFiniteRetainedRun 1 1 t quarterInput).output.coefficients[i.val].1.natAbs.size ≤
      (strictFiniteRetainedRun 1 1 t quarterInput).output.precision+2) := by
  obtain ⟨Q,_,_,_,_,_,hall⟩ := strict_finite_retained_common_factor 1 1 quarterInput (by decide) quarter_promise
  exact ⟨Q,fun t => ⟨(hall t).2.1,fun i => ((hall t).2.2 i).1⟩⟩

private def zeroInput : GaussianDyadicArray 1 := ⟨0,Vector.ofFn (fun _ => (0,0))⟩
-- Closed u=t=0 is valid for the actual zero polynomial, not for saturation.
example : ∃ Q : Polynomial ℂ, ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
      (strictFiniteRetainedRun 1 0 0 zeroInput).output))).eval z-Q.eval z‖ ≤ 1/4 := by
  have hp : ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput zeroInput))).eval z‖ ≤ 1-1/(2:ℝ)^0 := by
    intro z _hz
    have hzero : gaussianDyadicDecode (gaussianArrayInput zeroInput) = fun _ => 0 := by
      funext i
      apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,zeroInput,Vector.getElem_ofFn]
    rw [hzero]
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
  obtain ⟨Q,_,_,_,_,_,hall⟩ := strict_finite_retained_common_factor 1 0 zeroInput (by decide) hp
  exact ⟨Q,by simpa only [Nat.zero_add,show (2:ℝ)^2=4 by norm_num] using (hall 0).2.1⟩

-- Independent component derivations accompany the complete original answers below.
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictFiniteRetainedRun d u t input).ledger.logCharge ≤
      (2:ℕ)^72*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^5 :=
  strict_retained_actual_log_fee d u t input
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictFiniteRetainedRun d u t input).ledger.tableCharge ≤
      (2:ℕ)^84*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^5 :=
  strict_retained_actual_table_fee d u t input
example (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let r := strictFiniteRetainedRun d u t input
    r.ledger.splitExpCharge+r.ledger.algebraCharge ≤
      (2:ℕ)^118*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^7 :=
  strict_retained_actual_split_algebra_fee d u t input hd hP

example (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (strictFiniteRetainedPlan d u t).value
    let f := strictRetainedFirst d p input
    let s := strictRetainedSecond d p input
    let q := strictRetainedThird d p input
    let l := strictRetainedFourth d p input
    f.previous.previous.binary.charge+s.previous.previous.binary.charge+q.previous.previous.binary.charge+l.previous.previous.binary.charge+
      (f.previous.previous.controlCharge+s.previous.previous.controlCharge+q.previous.previous.controlCharge+l.previous.previous.controlCharge) ≤
      (2:ℕ)^34*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^3 :=
  strict_retained_actual_fft_fee d u t input hd hP

open scoped BigOperators in
example (d u t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (strictFiniteRetainedPlan d u t).value
    (∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input ≤
      (2:ℕ)^37*2^(strictGramUniformGrid d u (t+2))*(strictFiniteRetainedA d u t)^2 :=
  strict_retained_actual_point_copy_fee d u t input hd hP

-- A real nonconstant original input consumes the same actual paid nonlinear data.
example (t : ℕ) :
    let r := strictFiniteRetainedRun 1 1 t quarterInput
    r.ledger.splitExpCharge+r.ledger.algebraCharge ≤
      (2:ℕ)^118*2^(strictGramUniformGrid 1 1 (t+2))*(strictFiniteRetainedA 1 1 t)^7 :=
  strict_retained_actual_split_algebra_fee 1 1 t quarterInput (by decide) quarter_promise
#print axioms strict_retained_actual_log_fee
#print axioms strict_retained_actual_table_fee
#print axioms strict_retained_actual_split_algebra_fee
#print axioms strict_retained_actual_fft_inputs
#print axioms strict_retained_actual_fft_fee
#print axioms strict_retained_actual_point_copy_fee

-- Complete original frozen literal types, not rewritten fee summaries.
example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤
    1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u (t+2)
  let A := strictFiniteRetainedA d u t
  let L := gaussianArrayPayload input
  let r := strictFiniteRetainedRun d u t input
  ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],
    c ≤ (2:ℕ)^120*(L^2+2^k*A^7) :=
  strict_finite_retained_component_bounds
#print axioms strict_finite_retained_component_bounds

example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤
    1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u (t+2)
  let A := strictFiniteRetainedA d u t
  let L := gaussianArrayPayload input
  let r := strictFiniteRetainedRun d u t input
  r.entries.length = 17 ∧ r.entries.sum = r.ledger.retainedCharge ∧
    r.ledger.retainedCharge ≤ (2:ℕ)^128*(L^2+2^k*A^7) :=
  strict_finite_retained_scan_bound
#print axioms strict_finite_retained_scan_bound

example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤
    1-1/(2:ℝ)^u) →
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
    (d+1)*(4*(d+1).size+u+t+9)*2^((u+2)/2)*A^7) :=
  strict_finite_retained_resource_endpoint
#print axioms strict_finite_retained_resource_endpoint

-- Nonconstant actual original input jointly consumes residual and paid output.
example (t : ℕ) :
    let r := strictFiniteRetainedRun 1 1 t quarterInput
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
    (∀ z : ℂ, ‖z‖=1 → circleResidual p q z≤1/(2:ℝ)^t ∧
      ‖(circleCompletion p q z)ᴴ*circleCompletion p q z-1‖≤1/(2:ℝ)^t) ∧
    r.ledger.retainedCharge≤(2:ℕ)^148*((gaussianArrayPayload quarterInput)^2+
      2*(4*(2:ℕ).size+1+t+9)*2^((1+2)/2)*(strictFiniteRetainedA 1 1 t)^7) := by
  have h := strict_finite_retained_resource_endpoint 1 1 t quarterInput (by decide) quarter_promise
  exact ⟨h.2.2.2.1,h.2.2.2.2⟩

-- u=t=0 actually consumes all seventeen paid entries on a valid zero input.
example :
    let r := strictFiniteRetainedRun 1 0 0 zeroInput
    r.entries.length=17 ∧ r.ledger.retainedCharge≤(2:ℕ)^128*((gaussianArrayPayload zeroInput)^2+
      2^(strictGramUniformGrid 1 0 (0+2))*(strictFiniteRetainedA 1 0 0)^7) := by
  have hp : ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput zeroInput))).eval z‖≤1-1/(2:ℝ)^0 := by
    intro z _hz
    have hzero : gaussianDyadicDecode (gaussianArrayInput zeroInput)=fun _ => 0 := by
      funext i
      apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,zeroInput,Vector.getElem_ofFn]
    rw [hzero]
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
  have h := strict_finite_retained_scan_bound 1 0 0 zeroInput (by decide) hp
  exact ⟨h.1,h.2.2⟩

end Qatlib.Tests.QSPStrictFiniteRetainedRegression

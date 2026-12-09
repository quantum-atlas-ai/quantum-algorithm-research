import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPPaidFiniteRatioRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
-- All original complete frozen G530–G535, with actual same-array consumers.
example : ∀ (d u t : ℕ),
  let p := (paidFiniteRatioPlan d u t).value
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  p = paidFiniteRatioPlanReference d u t ∧
  (paidFiniteRatioPlanTrace d u t).steps.length=47 ∧ 1≤k ∧ 2*d<2^k ∧
  p.k≤A ∧ p.s≤A ∧ p.v≤A ∧
  p.first≤32*A ∧ p.log≤32*A ∧ p.half≤32*A ∧ p.last≤32*A ∧
  p.first+p.last≤32*A ∧ p.exponent≤32*A ∧
  (paidFiniteRatioPlan d u t).charge≤(2:ℕ)^18*A^2 :=
  paid_finite_ratio_plan_certificate
#print axioms paid_finite_ratio_plan_certificate

example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d),
  let r := paidFiniteRatioRun d u t input
  r.plan.value=paidFiniteRatioPlanReference d u t ∧
  HEq r.previous (strictFiniteRatioRun d (strictFiniteRatioGrid d u t) u (t+2) (gaussianArrayInput input)) ∧
  r.output=strictFiniteRatioOutput d u t (gaussianArrayInput input) ∧
  r.ledger.previous=r.previous ∧ r.entries.length=19 ∧ r.entries.sum=r.ledger.retainedCharge :=
  paid_finite_ratio_execution_certificate
#print axioms paid_finite_ratio_execution_certificate

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode (gaussianArrayInput input)) R ∧
  ∀ t : ℕ,
    let r := paidFiniteRatioRun d u t input
    let A := paidFiniteRatioA d u t
    r.output.precision≤16*A ∧ r.output.coefficients.toArray.size=d+1 ∧
    gaussianArrayPayload r.output≤64*(d+1)*A ∧
    (∀ j : Fin (d+1), r.output.coefficients[j.val].1.natAbs.size≤r.output.precision+2*u+4 ∧
      r.output.coefficients[j.val].2.natAbs.size≤r.output.precision+2*u+4) ∧
    (∀ j : Fin (d+1), ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
      strictRatioFFTFourier (gaussianDyadicDecode (gaussianArrayInput input)) R (j.val:ℤ)‖≤1/(2:ℝ)^t) :=
  paid_finite_ratio_common_factor
#print axioms paid_finite_ratio_common_factor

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
-- The same original nonconstant input uses one derived R for all precisions.
example : ∃ R : Polynomial ℂ, ∀ t : ℕ,
    let r := paidFiniteRatioRun 1 1 t quarterInput
    r.entries.length=19 ∧ ∀ j : Fin 2,
      ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
        strictRatioFFTFourier (gaussianDyadicDecode (gaussianArrayInput quarterInput)) R (j.val:ℤ)‖≤1/(2:ℝ)^t ∧
      r.output.coefficients[j.val].1.natAbs.size≤r.output.precision+2*1+4 := by
  obtain ⟨R,_hR,hall⟩ := paid_finite_ratio_common_factor 1 1 quarterInput (by decide) quarter_promise
  refine ⟨R,fun t => ⟨rfl,?_⟩⟩
  intro j
  exact ⟨(hall t).2.2.2.2 j,((hall t).2.2.2.1 j).1⟩

private def zeroInput : GaussianDyadicArray 1 := ⟨0,Vector.ofFn (fun _ => (0,0))⟩
-- A valid closed zero input checks the degenerate u=t=0 caller, not a saturation.
example : ∃ R : Polynomial ℂ,
    (paidFiniteRatioRun 1 0 0 zeroInput).entries.length=19 ∧
    ∀ j : Fin 2, ‖gaussianScalarDecode (paidFiniteRatioRun 1 0 0 zeroInput).output.precision
      (paidFiniteRatioRun 1 0 0 zeroInput).output.coefficients[j.val]-
      strictRatioFFTFourier (gaussianDyadicDecode (gaussianArrayInput zeroInput)) R (j.val:ℤ)‖≤1/(2:ℝ)^0 := by
  have hp : ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput zeroInput))).eval z‖≤1-1/(2:ℝ)^0 := by
    intro z _hz
    have hz : gaussianDyadicDecode (gaussianArrayInput zeroInput)=fun _ => 0 := by
      funext i
      apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,zeroInput,Vector.getElem_ofFn]
    rw [hz]
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
  obtain ⟨R,_hR,hall⟩ := paid_finite_ratio_common_factor 1 0 zeroInput (by decide) hp
  exact ⟨R,rfl,(hall 0).2.2.2.2⟩

-- Complete original final fee/ledger/joint endpoint types.
example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  let L := gaussianArrayPayload input
  let r := paidFiniteRatioRun d u t input
  ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],
    c≤(2:ℕ)^144*(L^2+2^k*A^7) :=
  paid_finite_ratio_component_bounds
#print axioms paid_finite_ratio_component_bounds

example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  let L := gaussianArrayPayload input
  let r := paidFiniteRatioRun d u t input
  r.entries.length=19 ∧ r.entries.sum=r.ledger.retainedCharge ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*(L^2+2^k*A^7) :=
  paid_finite_ratio_scan_bound
#print axioms paid_finite_ratio_scan_bound

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode (gaussianArrayInput input)) R ∧
  ∀ t : ℕ,
    let k := strictFiniteRatioGrid d u t
    let A := paidFiniteRatioA d u t
    let L := gaussianArrayPayload input
    let r := paidFiniteRatioRun d u t input
    1≤k ∧ 2*d<2^k ∧
    2^k≤1048576*(d+1)*(3*(d+1).size+2*u+t+15)*2^((u+2)/2) ∧
    r.output.precision≤16*A ∧ r.output.coefficients.toArray.size=d+1 ∧
    gaussianArrayPayload r.output≤64*(d+1)*A ∧
    (∀ j : Fin (d+1), r.output.coefficients[j.val].1.natAbs.size≤r.output.precision+2*u+4 ∧
      r.output.coefficients[j.val].2.natAbs.size≤r.output.precision+2*u+4) ∧
    (∀ j : Fin (d+1), ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
      strictRatioFFTFourier (gaussianDyadicDecode (gaussianArrayInput input)) R (j.val:ℤ)‖≤1/(2:ℝ)^t) ∧
    r.entries.length=19 ∧ r.entries.sum=r.ledger.retainedCharge ∧
    r.ledger.retainedCharge≤(2:ℕ)^172*(L^2+
      (d+1)*(3*(d+1).size+2*u+t+15)*2^((u+2)/2)*A^7) :=
  paid_finite_ratio_resource_endpoint
#print axioms paid_finite_ratio_resource_endpoint

-- One R, original nonconstant input and the fee of that exact returned array.
example : ∃ R : Polynomial ℂ, ∀ t : ℕ,
    let r := paidFiniteRatioRun 1 1 t quarterInput
    (∀ j : Fin 2, ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
      strictRatioFFTFourier (gaussianDyadicDecode (gaussianArrayInput quarterInput)) R (j.val:ℤ)‖≤1/(2:ℝ)^t) ∧
    r.ledger.retainedCharge≤(2:ℕ)^172*((gaussianArrayPayload quarterInput)^2+
      2*(3*(2:ℕ).size+2*1+t+15)*2^((1+2)/2)*(paidFiniteRatioA 1 1 t)^7) := by
  obtain ⟨R,_hR,hall⟩ := paid_finite_ratio_resource_endpoint 1 1 quarterInput (by decide) quarter_promise
  exact ⟨R,fun t => ⟨(hall t).2.2.2.2.2.2.2.1,(hall t).2.2.2.2.2.2.2.2.2.2⟩⟩

-- The actual nineteen-entry sum in the valid closed u=t=0 case.
example :
    let r := paidFiniteRatioRun 1 0 0 zeroInput
    r.entries.length=19 ∧ r.entries.sum=r.ledger.retainedCharge ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload zeroInput)^2+
      2^(strictFiniteRatioGrid 1 0 0)*(paidFiniteRatioA 1 0 0)^7) := by
  have hp : ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput zeroInput))).eval z‖≤1-1/(2:ℝ)^0 := by
    intro z _hz
    have hz : gaussianDyadicDecode (gaussianArrayInput zeroInput)=fun _ => 0 := by
      funext i
      apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,zeroInput,Vector.getElem_ofFn]
    rw [hz]
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
  exact paid_finite_ratio_scan_bound 1 0 0 zeroInput (by decide) hp

end Qatlib.Tests.QSPPaidFiniteRatioRegression

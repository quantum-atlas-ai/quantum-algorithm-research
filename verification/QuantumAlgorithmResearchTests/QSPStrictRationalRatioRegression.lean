import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalRatioEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictRationalRatioRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G542: complete frozen type consumed independently.
example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
    ∀ t : ℕ, let q := strictRationalRatioPolynomial d u t input
      q.natDegree≤d ∧ 0<(q.eval 0).re ∧
      (∀ z : ℂ, ‖z‖≤1 → q.eval z≠0 ∧
        ‖(q.eval z)⁻¹-(Q.eval z)⁻¹‖≤1/(2:ℝ)^(t+1) ∧
        ‖P.eval z/q.eval z-P.eval z/Q.eval z‖≤1/(2:ℝ)^t) :=
  strict_rational_ratio_common_factor
#print axioms strict_rational_ratio_common_factor

-- G543: complete frozen type consumed independently.
example : ∀ (d u : ℕ) (input : GaussianDyadicArray (2*d)), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d (gaussianDyadicDecode (gaussianArrayInput input)) z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec (2*d) P Q ∧
    ∀ t : ℕ, let q := strictRationalRatioPolynomial (2*d) u t input
      (∀ z : ℂ, 1≤‖z‖ → strictRationalRatioReflected q z≠0) ∧
      (∀ z : ℂ, ‖z‖=1 →
        ‖strictRatioLaurentInput d (gaussianDyadicDecode (gaussianArrayInput input)) z/strictRationalRatioReflected q z-
          strictRatioLaurentInput d (gaussianDyadicDecode (gaussianArrayInput input)) z/strictRationalRatioReflected Q z‖≤1/(2:ℝ)^t) :=
  strict_rational_ratio_laurent_endpoint
#print axioms strict_rational_ratio_laurent_endpoint

-- G544: complete frozen type consumed independently.
example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let T := t+strictRootSafeGuard u+strictRootSafeGuard u
  let k := strictGramUniformGrid d u (T+2)
  let A := strictFiniteRetainedA d u T
  let L := gaussianArrayPayload input
  let r := strictRationalRatioRun d u t input
  r.denominator.previous.output=(strictFiniteRetainedRun d u T input).output ∧
  2^k≤1048576*(d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2) ∧
  r.denominator.previous.output.coefficients.toArray.size=d+1 ∧
  r.charge≤(2:ℕ)^132*(L^2+2^k*A^7) ∧
  r.charge≤(2:ℕ)^152*(L^2+(d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2)*A^7) :=
  strict_rational_ratio_resource_endpoint
#print axioms strict_rational_ratio_resource_endpoint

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


-- One actual denominator serves the entire disk, not just a list of coefficients.
example : ∃ Q : Polynomial ℂ, ∀ t : ℕ,
    (∀ z : ℂ, ‖z‖≤1 →
      ‖((strictRationalRatioPolynomial 1 1 t quarterInput).eval z)⁻¹-(Q.eval z)⁻¹‖≤1/(2:ℝ)^(t+1)) ∧
    (strictRationalRatioRun 1 1 t quarterInput).charge≤(2:ℕ)^132*
      ((gaussianArrayPayload quarterInput)^2+
        2^(strictGramUniformGrid 1 1 (t+strictRootSafeGuard 1+strictRootSafeGuard 1+2))*
        (strictFiniteRetainedA 1 1 (t+strictRootSafeGuard 1+strictRootSafeGuard 1))^7) := by
  obtain ⟨Q,_hQ,hall⟩ := strict_rational_ratio_common_factor 1 1 quarterInput (by decide) quarter_promise
  refine ⟨Q,fun t => ⟨?_,?_⟩⟩
  · intro z hz
    exact ((hall t).2.2 z hz).2.1
  · exact (strict_rational_ratio_resource_endpoint 1 1 t quarterInput (by decide) quarter_promise).2.2.2.1

private def imaginaryInput : GaussianDyadicInput 2 := ⟨2,fun _ => 0,fun i => if i.val=1 then 0 else 1⟩
private theorem imaginary_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode imaginaryInput)).eval z = Complex.I*(1+z^2)/4 := by
  have hc : gaussianDyadicDecode imaginaryInput = fun i : Fin 3 => if i.val=1 then 0 else Complex.I/4 := by
    funext i
    fin_cases i <;> apply Complex.ext <;> norm_num [gaussianDyadicDecode,imaginaryInput]
  rw [hc,generalFloorInput,laurentCoefficientPolynomial_eval]
  simp [Fin.sum_univ_succ]
  ring
private theorem imaginary_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖strictRatioLaurentInput 1 (gaussianDyadicDecode imaginaryInput) z‖ ≤ 1-1/(2:ℝ)^1 := by
  intro z hz
  simp only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul]
  rw [imaginary_eval,norm_div,norm_mul,Complex.norm_I,one_mul]
  have hh := norm_add_le (1:ℂ) (z^2)
  simp only [norm_one,norm_pow,hz,one_pow] at hh
  norm_num
  linarith

private def imaginaryArray : GaussianDyadicArray 2 := gaussianArrayMaterialize imaginaryInput
private theorem imaginary_array_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖strictRatioLaurentInput 1 (gaussianDyadicDecode (gaussianArrayInput imaginaryArray)) z‖≤1-1/(2:ℝ)^1 := by
  dsimp only [imaginaryArray]
  rw [gaussian_array_input_materialize]
  exact imaginary_promise

-- The nonzero pure-imaginary reciprocal Laurent fixture is b=i(z^-1+z)/4.
example : strictRatioLaurentInput 1 (gaussianDyadicDecode (gaussianArrayInput imaginaryArray)) 1=Complex.I/2 := by
  dsimp only [imaginaryArray]
  rw [gaussian_array_input_materialize]
  simp only [strictRatioLaurentInput,one_zpow,one_mul]
  rw [imaginary_eval]
  norm_num
  ring
example : ∃ Q : Polynomial ℂ, ∀ t : ℕ,
    (∀ z : ℂ, 1≤‖z‖ → strictRationalRatioReflected (strictRationalRatioPolynomial 2 1 t imaginaryArray) z≠0) ∧
    (∀ z : ℂ, ‖z‖=1 →
      ‖strictRatioLaurentInput 1 (gaussianDyadicDecode (gaussianArrayInput imaginaryArray)) z/
          strictRationalRatioReflected (strictRationalRatioPolynomial 2 1 t imaginaryArray) z-
        strictRatioLaurentInput 1 (gaussianDyadicDecode (gaussianArrayInput imaginaryArray)) z/
          strictRationalRatioReflected Q z‖≤1/(2:ℝ)^t) := by
  obtain ⟨Q,_hQ,hall⟩ := strict_rational_ratio_laurent_endpoint 1 1 imaginaryArray (by decide) imaginary_array_promise
  exact ⟨Q,hall⟩

-- Both paid guard values drive the same retained finite denominator.
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictRationalRatioRun d u t input).charge=(strictRootSafeTargetRun u t).charge+
      (strictRootSafeRun d u (t+strictRootSafeGuard u) input).charge :=
  strict_rational_ratio_charge_eq d u t input
example (Q : Polynomial ℂ) : strictRationalRatioReflected Q 1=star (Q.eval 1) :=
  strict_rational_ratio_reflected_circle Q 1 (by simp)

end Qatlib.Tests.QSPStrictRationalRatioRegression

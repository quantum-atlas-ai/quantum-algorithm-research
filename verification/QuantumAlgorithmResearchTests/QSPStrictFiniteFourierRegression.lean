import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierEndpoint
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictFiniteFourierRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G499: independent complete literal type.
example : ∀ (d k u w : ℕ) (input : GaussianDyadicInput d), d+1 ≤ 2^k →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let r := strictFiniteHalfRun d k u w input
  (∀ j : Fin (2^k),
    ‖gaussianScalarDecode r.precision r.third.values[j.val] -
      (sampleHalfProjectionRun k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 j‖ ≤ 1/(2:ℝ)^w) :=
  strict_finite_half_error
#print axioms strict_finite_half_error

-- G500: independent complete literal type.
example : ∀ (d k u v : ℕ) (input : GaussianDyadicInput d), d+1 ≤ 2^k →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let P := gaussianOptimizedPrecisions k u v
  let r := strictFiniteFourierRun d k u v input
  ∀ j : Fin (2^k), ‖gaussianScalarDecode P.last r.samples[j.val] -
    Complex.exp ((sampleHalfProjectionRun k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 j)‖ ≤ 3/(2:ℝ)^P.last :=
  strict_finite_exp_error
#print axioms strict_finite_exp_error

-- G501: independent complete literal type.
example : ∀ (d k u v : ℕ) (input : GaussianDyadicInput d), d+1 ≤ 2^k →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let P := gaussianOptimizedPrecisions k u v
  let r := strictFiniteFourierRun d k u v input
  ∀ j : Fin (2^k), ‖gaussianScalarDecode (P.last+k) r.fourth.values[j.val] -
    (radixTwoNormalisedFourier k (fun l => Complex.exp
      ((sampleHalfProjectionRun k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 l))).1 j‖ ≤ 1/(2:ℝ)^(v+k) :=
  strict_finite_fourier_error
#print axioms strict_finite_fourier_error

-- G502: independent complete literal type.
example : ∀ (d k u v : ℕ) (input : GaussianDyadicInput d), d+1 ≤ 2^k →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let a := (strictFiniteFourierRun d k u v input).output
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ i : Fin (d+1), ‖(generalFloorOutput (gaussianDyadicDecode input) 0 k).coeff i.val -
    gaussianDyadicDecode a i‖ ≤ 1/(2:ℝ)^(v+k)) ∧
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode a)).eval z -
    (generalFloorOutput (gaussianDyadicDecode input) 0 k).eval z‖ ≤ (d+1:ℕ)/(2:ℝ)^(v+k)) :=
  strict_finite_output_error
#print axioms strict_finite_output_error

-- G503: independent complete literal type.
example : ∀ (d u : ℕ) (input : GaussianDyadicInput d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧ 0<(Q.eval 0).re ∧ (Q.eval 0).im=0 ∧
    (∀ z : ℂ, ‖z‖≤1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖^2+‖Q.eval z‖^2=1) ∧
    (∀ t : ℕ, (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (strictFiniteOutput d u t input)))).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode
        (gaussianArrayInput (strictFiniteOutput d u t input)))).eval z - Q.eval z‖ ≤ 1/(2:ℝ)^(t+2))) :=
  strict_finite_common_factor
#print axioms strict_finite_common_factor

-- G504: independent complete literal type.
example : ∀ (d u t : ℕ) (input : GaussianDyadicInput d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) →
  let k := strictGramUniformGrid d u (t+2)
  let a := strictFiniteOutput d u t input
  let p := generalFloorInput (gaussianDyadicDecode input)
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  2^k ≤ 1048576*(d+1)*(4*(d+1).size+u+t+9)*2^((u+2)/2) ∧
  a.coefficients.toArray.size = d+1 ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖=1 → circleResidual p q z ≤ 1/(2:ℝ)^t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1/(2:ℝ)^t) :=
  strict_finite_residual
#print axioms strict_finite_residual

-- The output really reads this fourth transform, including its computed precision.
example (d k u v : ℕ) (input : GaussianDyadicInput d) (i : Fin (d+1)) :
    (strictFiniteFourierRun d k u v input).output.realNumerator i =
      (strictFiniteFourierRun d k u v input).fourth.values[(Fin.ofNat (2^k) i.val).val].1 := rfl
example (d k u v : ℕ) (input : GaussianDyadicInput d) (i : Fin (d+1)) :
    (strictFiniteFourierRun d k u v input).output.imagNumerator i =
      (strictFiniteFourierRun d k u v input).fourth.values[(Fin.ofNat (2^k) i.val).val].2 := rfl
example (d u t : ℕ) (input : GaussianDyadicInput d) :
    gaussianArrayInput (strictFiniteOutput d u t input) =
      (strictFiniteFourierRun d (strictGramUniformGrid d u (t+2)) u (t+(d+1).size+4) input).output :=
  strict_finite_output_input d u t input

private def quarterInput : GaussianDyadicInput 1 := ⟨2,fun _ => 1,fun _ => 0⟩
private theorem quarter_decode (i : Fin 2) : gaussianDyadicDecode quarterInput i = (1/4:ℂ) := by
  apply Complex.ext <;> norm_num [gaussianDyadicDecode,quarterInput]
private theorem quarter_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode quarterInput)).eval z = (1+z)/4 := by
  rw [generalFloorInput,laurentCoefficientPolynomial_eval]
  change (∑ i : Fin 2, gaussianDyadicDecode quarterInput i * z^i.val) = (1+z)/4
  simp [quarter_decode,Fin.sum_univ_succ]
  ring
private theorem quarter_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode quarterInput)).eval z‖ ≤ 1-1/(2:ℝ)^1 := by
  intro z hz
  rw [quarter_eval,norm_div]
  have h := norm_add_le (1:ℂ) z
  simp only [norm_one,hz] at h
  norm_num
  linarith
-- One fixed Q is shared by two independent finite arithmetic target levels.
example (t v : ℕ) : ∃ Q : Polynomial ℂ,
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode
      (gaussianArrayInput (strictFiniteOutput 1 1 t quarterInput)))).eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(t+2)) ∧
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode
      (gaussianArrayInput (strictFiniteOutput 1 1 v quarterInput)))).eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(v+2)) := by
  obtain ⟨Q,_,_,_,_,_,hall⟩ := strict_finite_common_factor 1 1 quarterInput (by decide) quarter_promise
  exact ⟨Q,(hall t).2,(hall v).2⟩
example (t : ℕ) : ∀ z : ℂ, ‖z‖=1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode quarterInput))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (strictFiniteOutput 1 1 t quarterInput)))) z ≤ 1/(2:ℝ)^t := by
  intro z hz
  exact ((strict_finite_residual 1 1 t quarterInput (by decide) quarter_promise).2.2.2 z hz).1

-- Closed maximum-margin/zero-target-bit endpoint, not an unguarded saturation case.
private def zeroInput : GaussianDyadicInput 1 := ⟨0,fun _ => 0,fun _ => 0⟩
example : ∃ Q : Polynomial ℂ, ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (strictFiniteOutput 1 0 0 zeroInput)))).eval z-Q.eval z‖ ≤ 1/4 := by
  have hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode zeroInput)).eval z‖ ≤ 1-1/(2:ℝ)^0 := by
    intro z _hz
    have hzero : gaussianDyadicDecode zeroInput = fun _ => 0 := by
      funext i
      apply Complex.ext <;> norm_num [gaussianDyadicDecode,zeroInput]
    rw [hzero]
    simp [generalFloorInput,laurentCoefficientPolynomial]
  obtain ⟨Q,_,_,_,_,_,hall⟩ := strict_finite_common_factor 1 0 zeroInput (by decide) hp
  exact ⟨Q,by simpa only [Nat.zero_add,show (2:ℝ)^2=4 by norm_num] using (hall 0).2⟩

end Qatlib.Tests.QSPStrictFiniteFourierRegression

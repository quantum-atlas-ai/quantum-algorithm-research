import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeEndpoint
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictRootSafeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped Matrix.Norms.L2Operator

-- G536: independent full literal, not a paraphrase.
example : ∀ (u : ℕ) (P Q : Polynomial ℂ),
  (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1-1/(2:ℝ)^u) →
  (∀ z : ℂ, ‖z‖≤1 → Q.eval z≠0) →
  (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖Q.eval z‖^2=1) →
  ∀ z : ℂ, ‖z‖≤1 → 1/(2:ℝ)^(strictRootSafeGuard u) ≤ ‖Q.eval z‖ :=
  strict_root_safe_disk_lower
#print axioms strict_root_safe_disk_lower

-- G537: independent full literal, not a paraphrase.
example : ∀ (Q q : Polynomial ℂ) (b e : ℝ),
  0<b → 0≤e → e≤b/4 →
  (∀ z : ℂ, ‖z‖≤1 → b≤‖Q.eval z‖) →
  (∀ z : ℂ, ‖z‖=1 → ‖q.eval z-Q.eval z‖≤e) →
  ∀ z : ℂ, ‖z‖≤1 →
    ‖q.eval z-Q.eval z‖≤e ∧ b/2≤‖q.eval z‖ ∧
    ‖q.eval z/Q.eval z-1‖≤e/b ∧ ‖Q.eval z/q.eval z-1‖≤2*e/b ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, (1-(s:ℂ))*Q.eval z+(s:ℂ)*q.eval z≠0) :=
  strict_root_safe_perturbation
#print axioms strict_root_safe_perturbation

-- G538: independent full literal, not a paraphrase.
example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d),
  let T := t+strictRootSafeGuard u
  let r := strictRootSafeRun d u t input
  r.target.value=T ∧ r.target.charge≤64*(u+t+4)^2 ∧
  HEq r.previous (strictFiniteRetainedRun d u T input) ∧
  r.previous.output=(strictFiniteRetainedRun d u T input).output ∧
  r.charge=r.target.charge+r.previous.ledger.retainedCharge :=
  strict_root_safe_plan_certificate
#print axioms strict_root_safe_plan_certificate

-- G539: independent full literal, not a paraphrase.
example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec d (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))) Q ∧
    ∀ t : ℕ, let q := strictRootSafePolynomial d u t input
      q.natDegree≤d ∧ 0<(q.eval 0).re ∧
      (∀ z : ℂ, ‖z‖≤1 →
        ‖q.eval z-Q.eval z‖≤1/(2:ℝ)^(t+strictRootSafeGuard u+2) ∧
        1/(2:ℝ)^(strictRootSafeGuard u+1)≤‖q.eval z‖ ∧ q.eval z≠0 ∧
        ‖q.eval z/Q.eval z-1‖≤1/(2:ℝ)^(t+2) ∧
        ‖Q.eval z/q.eval z-1‖≤1/(2:ℝ)^(t+1) ∧
        (∀ s ∈ Set.Icc (0:ℝ) 1, (1-(s:ℂ))*Q.eval z+(s:ℂ)*q.eval z≠0)) :=
  strict_root_safe_common_factor
#print axioms strict_root_safe_common_factor

-- G540: independent full literal, not a paraphrase.
example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec d (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))) Q ∧
    ∀ t : ℕ, let q := strictRootSafePolynomial d u t input
      AnalyticOnNhd ℂ (fun z => Complex.log (q.eval z/Q.eval z)) {z : ℂ | ‖z‖≤1} ∧
      (∀ z : ℂ, ‖z‖≤1 → ‖Complex.log (q.eval z/Q.eval z)‖≤1/(2:ℝ)^(t+1)) :=
  strict_root_safe_log_certificate
#print axioms strict_root_safe_log_certificate

-- G541: independent full literal, not a paraphrase.
example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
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
  r.charge≤(2:ℕ)^150*(L^2+(d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2)*A^7) :=
  strict_root_safe_resource_endpoint
#print axioms strict_root_safe_resource_endpoint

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

-- Same actual finite output: the two chosen precisions share one canonical Q.
example : ∃ Q : Polynomial ℂ, ∀ t₁ t₂ : ℕ,
    (∀ z : ℂ, ‖z‖≤1 → (strictRootSafePolynomial 1 1 t₁ quarterInput).eval z≠0 ∧
      ‖(strictRootSafePolynomial 1 1 t₁ quarterInput).eval z/Q.eval z-1‖≤1/(2:ℝ)^(t₁+2)) ∧
    (∀ z : ℂ, ‖z‖≤1 → (strictRootSafePolynomial 1 1 t₂ quarterInput).eval z≠0 ∧
      ‖(strictRootSafePolynomial 1 1 t₂ quarterInput).eval z/Q.eval z-1‖≤1/(2:ℝ)^(t₂+2)) := by
  obtain ⟨Q,_hQ,hall⟩ := strict_root_safe_common_factor 1 1 quarterInput (by decide) quarter_promise
  refine ⟨Q,fun t₁ t₂ => ⟨?_,?_⟩⟩
  · intro z hz
    exact ⟨((hall t₁).2.2 z hz).2.2.1,((hall t₁).2.2 z hz).2.2.2.1⟩
  · intro z hz
    exact ⟨((hall t₂).2.2 z hz).2.2.1,((hall t₂).2.2 z hz).2.2.2.1⟩

-- A genuine closed-disk consumer at the boundary z=-1, with the actual charge.
example (t : ℕ) :
    (strictRootSafePolynomial 1 1 t quarterInput).eval (-1)≠0 ∧
    (strictRootSafeRun 1 1 t quarterInput).charge≤(2:ℕ)^130*
      ((gaussianArrayPayload quarterInput)^2+
       2^(strictGramUniformGrid 1 1 (t+strictRootSafeGuard 1+2))*
       (strictFiniteRetainedA 1 1 (t+strictRootSafeGuard 1))^7) := by
  have h := strict_root_safe_resource_endpoint 1 1 t quarterInput (by decide) quarter_promise
  exact ⟨h.2.2.2.1 (-1) (by norm_num),h.2.2.2.2.2.1⟩

-- Unit margin is legitimate for P=0, not for a saturated input.
private def zeroInput : GaussianDyadicArray 1 := ⟨0,Vector.ofFn (fun _ => (0,0))⟩
private theorem zero_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput zeroInput))).eval z‖≤1-1/(2:ℝ)^0 := by
  intro z _hz
  have hzero : gaussianDyadicDecode (gaussianArrayInput zeroInput) = fun _ => 0 := by
    funext i
    apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,zeroInput,Vector.getElem_ofFn]
  rw [hzero]
  simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
example : (strictRootSafePolynomial 1 0 0 zeroInput).eval 0≠0 :=
  (strict_root_safe_resource_endpoint 1 0 0 zeroInput (by decide) zero_promise).2.2.2.1 0 (by simp)

-- The target guard is the exact ceiling for odd and even margins.
example : (strictRootSafeTargetRun 3 7).value=9 := by decide
example : (strictRootSafeTargetRun 4 7).value=9 := by decide
example : 0<(strictRootSafeTargetRun 0 0).charge := by decide
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    HEq (strictRootSafeRun d u t input).previous
      (strictFiniteRetainedRun d u (t+strictRootSafeGuard u) input) :=
  (strict_root_safe_plan_certificate d u t input).2.2.1

-- A residual alone is not a root certificate: |z|^2+0=1 on the circle,
-- while z vanishes in the disk. The new theorem uses factor accuracy and margin.
example : (∀ z : ℂ, ‖z‖=1 → ‖z‖^2=1) ∧ (Polynomial.X : Polynomial ℂ).eval 0=0 := by
  constructor
  · intro z hz; rw [hz]; norm_num
  · simp

end Qatlib.Tests.QSPStrictRootSafeRegression

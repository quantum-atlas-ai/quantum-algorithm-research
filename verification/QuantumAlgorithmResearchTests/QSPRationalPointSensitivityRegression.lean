import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RationalPointSensitivityEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPRationalPointSensitivityRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

example : ∀ (d u : ℕ) (P Q : Polynomial ℂ), P.natDegree≤d →
  strictRootSafeFactorSpec d P Q →
  (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1-1/(2:ℝ)^u) →
  ∀ z w : ℂ, ‖z‖≤1 → ‖w‖≤1 →
    ‖P.eval z/Q.eval z-P.eval w/Q.eval w‖≤
      4*((d+1:ℕ):ℝ)^2*(2:ℝ)^u*‖z-w‖ := rational_point_ratio_lipschitz
#print axioms rational_point_ratio_lipschitz

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
  ∀ (t : ℕ) (v : GaussianIntegerFraction) (z : ℂ),
    0<v.denominator → ‖gaussianPointValue v‖≤1 → ‖z‖≤1 →
    ‖gaussianPointValue v-z‖≤1/(2:ℝ)^(t+u+2*(d+1).size+6) →
    let p := rationalPointSensitivePrepare d u t input
    let r := compactRationalPointQuery p.prepared v
    let A := compactRationalPointA d u (t+2)
    let k := strictGramUniformGrid d u (t+4+strictRootSafeGuard u+strictRootSafeGuard u+2)
    p.target.value=t+2 ∧ p.prepared=compactRationalPointPrepare d u (t+2) input ∧
    0<r.quotient.divisor ∧
    ‖gaussianScalarDecode p.prepared.original.precision r.quotient.value-P.eval z/Q.eval z‖≤1/(2:ℝ)^t ∧
    GaussianScalarBits r.quotient.value (t+strictRootSafeGuard u+10) ∧
    p.charge+r.charge≤(2:ℕ)^138*((gaussianArrayPayload input)^2+2^k*A^7)+
      (2:ℕ)^60*(d+2)^3*(A+gaussianPointWords v+16)^2 := rational_point_sensitive_endpoint
#print axioms rational_point_sensitive_endpoint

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

private def circlePoint : GaussianIntegerFraction := ⟨(3,4),5⟩
private theorem circle_point_norm : ‖gaussianPointValue circlePoint‖=1 := by
  have h : Complex.normSq (gaussianPointValue circlePoint)=1 := by
    norm_num [gaussianPointValue,circlePoint,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (gaussianPointValue circlePoint)]


-- An actual nonzero enclosure radius: the true point lies radially inside the
-- circle. The program is supplied only the rational circle point, not this z.
private noncomputable def pointRadius (t : ℕ) : ℝ := 1/(2:ℝ)^(t+11)
private noncomputable def truePoint (t : ℕ) : ℂ :=
  ((1-pointRadius t:ℝ):ℂ)*gaussianPointValue circlePoint

private theorem true_point_enclosure (t : ℕ) :
    0<pointRadius t ∧ ‖truePoint t‖≤1 ∧
    ‖gaussianPointValue circlePoint-truePoint t‖=pointRadius t := by
  have hp : 0<pointRadius t := by dsimp [pointRadius]; positivity
  have h1 : pointRadius t≤1 := by
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  have hnorm : ‖truePoint t‖=1-pointRadius t := by
    rw [truePoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0≤1-pointRadius t),circle_point_norm,mul_one]
  have heq : gaussianPointValue circlePoint-truePoint t=
      (pointRadius t:ℂ)*gaussianPointValue circlePoint := by
    dsimp only [truePoint]
    push_cast
    ring
  refine ⟨hp,by linarith,?_⟩
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,circle_point_norm,mul_one]

private theorem true_point_budget (t : ℕ) :
    ‖gaussianPointValue circlePoint-truePoint t‖≤1/(2:ℝ)^(t+1+2*(1+1).size+6) := by
  rw [(true_point_enclosure t).2.2]
  unfold pointRadius
  norm_num only [show (1+1:ℕ).size=2 by decide]
  rw [show t+1+2*2+6=t+11 by omega]

-- One Q before all tolerances, genuine coordinate perturbation, actual finite
-- query error and the complete construction/query bound on the same record.
example : ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec 1 (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))) Q ∧
    ∀ t : ℕ,
      let p := rationalPointSensitivePrepare 1 1 t quarterInput
      let r := compactRationalPointQuery p.prepared circlePoint
      let A := compactRationalPointA 1 1 (t+2)
      let k := strictGramUniformGrid 1 1 (t+4+strictRootSafeGuard 1+strictRootSafeGuard 1+2)
      0<r.quotient.divisor ∧
      ‖gaussianScalarDecode p.prepared.original.precision r.quotient.value-
        (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))).eval (truePoint t)/Q.eval (truePoint t)‖≤1/(2:ℝ)^t ∧
      p.charge+r.charge≤(2:ℕ)^138*((gaussianArrayPayload quarterInput)^2+2^k*A^7)+
        (2:ℕ)^60*3^3*(A+gaussianPointWords circlePoint+16)^2 := by
  obtain ⟨Q,hs,hall⟩ := rational_point_sensitive_endpoint 1 1 quarterInput (by decide) quarter_promise
  refine ⟨Q,hs,fun t => ?_⟩
  have hv := true_point_enclosure t
  have h := hall t circlePoint (truePoint t) (by decide) circle_point_norm.le hv.2.1 (true_point_budget t)
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩

example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (rationalPointSensitivePrepare d u t input).target.value=t+2 ∧
    (rationalPointSensitivePrepare d u t input).prepared=compactRationalPointPrepare d u (t+2) input := ⟨rfl,rfl⟩
example (z w : ℂ) (hz : ‖z‖≤1) (hw : ‖w‖≤1) :
    ‖(0:Polynomial ℂ).eval z-(0:Polynomial ℂ).eval w‖≤((0+1:ℕ):ℝ)^2*‖z-w‖ :=
  rational_point_polynomial_disk_lipschitz 0 0 (by simp) (by simp) z w hz hw
end Qatlib.Tests.QSPRationalPointSensitivityRegression

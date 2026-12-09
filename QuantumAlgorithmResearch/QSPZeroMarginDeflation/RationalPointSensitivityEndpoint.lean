import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RationalPointSensitivityBound
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false

/-! A supplied finite coordinate with a certified enclosure is evaluated by
the real integer query program. Neither the true complex point nor Q executes. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem sensitive_point_budget (d u t : ℕ) (E : ℝ)
    (he : E≤1/(2:ℝ)^(t+u+2*(d+1).size+6)) (hE : 0≤E) :
    4*((d+1:ℕ):ℝ)^2*(2:ℝ)^u*E≤1/(2:ℝ)^(t+4) := by
  let m := (d+1).size
  have hn : ((d+1:ℕ):ℝ)≤(2:ℝ)^m := by exact_mod_cast (Nat.lt_size_self (d+1)).le
  have hn2 : ((d+1:ℕ):ℝ)^2≤((2:ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) hn 2
  have hcoeff : 4*((d+1:ℕ):ℝ)^2*(2:ℝ)^u≤4*((2:ℝ)^m)^2*(2:ℝ)^u := by gcongr
  have hmul := mul_le_mul hcoeff he hE (by positivity : 0≤4*((2:ℝ)^m)^2*(2:ℝ)^u)
  apply hmul.trans_eq
  have hpow : (2:ℝ)^(t+u+2*m+6)=(2:ℝ)^t*(2:ℝ)^u*((2:ℝ)^m)^2*64 := by
    rw [show t+u+2*m+6=t+u+m*2+6 by omega,pow_add,pow_add,pow_add,pow_mul]
    norm_num
  change 4*((2:ℝ)^m)^2*(2:ℝ)^u*(1/(2:ℝ)^(t+u+2*m+6))=1/(2:ℝ)^(t+4)
  rw [hpow,pow_add]
  norm_num
  field_simp
  ring

private theorem sensitive_error_budget (t : ℕ) :
    1/(2:ℝ)^(t+2)+1/(2:ℝ)^(t+4)≤1/(2:ℝ)^t := by
  have hp : (0:ℝ)<2^t := by positivity
  rw [pow_add,pow_add]
  norm_num
  field_simp
  norm_num

private theorem sensitive_fee_join (g c B : ℕ) (hg : g≤16*B) (hc : c≤(2:ℕ)^136*B) :
    g+c≤(2:ℕ)^138*B := by norm_num only [Nat.reducePow] at hc ⊢; omega

theorem rational_point_sensitive_prepare_charge (d u t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0<d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let A := compactRationalPointA d u (t+2)
    let k := strictGramUniformGrid d u (t+4+strictRootSafeGuard u+strictRootSafeGuard u+2)
    (rationalPointSensitivePrepare d u t input).charge≤
      (2:ℕ)^138*((gaussianArrayPayload input)^2+2^k*A^7) := by
  let A := compactRationalPointA d u (t+2)
  let k := strictGramUniformGrid d u (t+4+strictRootSafeGuard u+strictRootSafeGuard u+2)
  let B := (gaussianArrayPayload input)^2+2^k*A^7
  have hh := compact_rational_point_parameter_bounds d u (t+2)
  have hA : 16≤A := hh.1
  have ht : t+5≤A := hh.2.2.1
  have hAB : A≤B := by
    have hpow : A≤A^7 := by simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1≤A) (by decide : 1≤7)
    have hscale : A^7≤2^k*A^7 := Nat.le_mul_of_pos_left _ (by positivity)
    dsimp [B]
    omega
  have hts : t.size≤t := Nat.size_le.mpr Nat.lt_two_pow_self
  have htarget : (gaussianScanNatAdd t 2).charge≤16*B := by
    dsimp [gaussianScanNatAdd]
    norm_num only [show (2:ℕ).size=2 by decide]
    omega
  have hprev : (compactRationalPointPrepare d u (t+2) input).charge≤(2:ℕ)^136*B :=
    (compact_rational_point_prepare_charge d u (t+2) input hd hP).trans_eq (by
      dsimp only [B,k,A])
  have hid : (rationalPointSensitivePrepare d u t input).charge=
      (gaussianScanNatAdd t 2).charge+(compactRationalPointPrepare d u (t+2) input).charge := rfl
  exact hid.trans_le (sensitive_fee_join _ _ B htarget hprev)

private theorem sensitive_bits_reindex (t g : ℕ) (x : GaussianDyadicScalar)
    (h : GaussianScalarBits x (t+2+g+8)) : GaussianScalarBits x (t+g+10) := by
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

/-- G559: actual finite values approximate the true target inside its enclosure. -/
theorem rational_point_sensitive_endpoint : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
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
      (2:ℕ)^60*(d+2)^3*(A+gaussianPointWords v+16)^2 := by
  intro d u input hd hP
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  obtain ⟨Q,hs,hall⟩ := compact_rational_point_common_factor d u input hd hP
  have hdeg : P.natDegree≤d := by
    simpa only [P,generalFloorInput,Nat.add_sub_cancel] using
      laurentCoefficientPolynomial_degree (gaussianDyadicDecode (gaussianArrayInput input))
  refine ⟨Q,hs,?_⟩
  intro t v z hD hv hz he
  let p := rationalPointSensitivePrepare d u t input
  let r := compactRationalPointQuery p.prepared v
  have h := hall (t+2) v hD hv
  have hmodel := rational_point_ratio_lipschitz d u P Q hdeg hs hP (gaussianPointValue v) z hv hz
  have herr := hmodel.trans (sensitive_point_budget d u t _ he (norm_nonneg _))
  have ht : ‖gaussianScalarDecode p.prepared.original.precision r.quotient.value-P.eval z/Q.eval z‖≤1/(2:ℝ)^t := by
    have htri : ‖gaussianScalarDecode p.prepared.original.precision r.quotient.value-P.eval z/Q.eval z‖≤
        ‖gaussianScalarDecode p.prepared.original.precision r.quotient.value-P.eval (gaussianPointValue v)/Q.eval (gaussianPointValue v)‖+
        ‖P.eval (gaussianPointValue v)/Q.eval (gaussianPointValue v)-P.eval z/Q.eval z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (gaussianScalarDecode p.prepared.original.precision r.quotient.value)
        (P.eval (gaussianPointValue v)/Q.eval (gaussianPointValue v)) (P.eval z/Q.eval z)
    exact (htri.trans (add_le_add h.2.1 herr)).trans (sensitive_error_budget t)
  refine ⟨rfl,rfl,h.1,ht,?_,?_⟩
  · exact sensitive_bits_reindex t (strictRootSafeGuard u) _ h.2.2
  · exact Nat.add_le_add (rational_point_sensitive_prepare_charge d u t input hd hP)
      (compact_rational_point_query_resources d u (t+2) input hd hP v)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

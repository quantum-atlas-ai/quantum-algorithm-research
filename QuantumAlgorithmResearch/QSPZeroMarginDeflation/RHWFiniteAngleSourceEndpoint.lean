import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAngleSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

private theorem atan_source_budget (d s : ℕ) :
    1/(2:ℝ)^(rhwQSPBridgeTarget d (s+1))+1/(2:ℝ)^(rhwQSPBridgeTarget d (s+1))≤
      1/(2:ℝ)^(rhwQSPBridgeTarget d s) := by
  have he : rhwQSPBridgeTarget d (s+1)=rhwQSPBridgeTarget d s+1 := by unfold rhwQSPBridgeTarget; omega
  rw [he,pow_succ]
  have hp : 0<(2:ℝ)^(rhwQSPBridgeTarget d s) := by positivity
  field_simp
  norm_num

/-- G628: actual finite angle words, one reference, and the original QSP response. -/
theorem rhw_finite_angle_source_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let r := rhwFiniteAngleSourceRun d b u s w
    let q := rhwQSPBridgeTarget d (s+1)
    let t := rhwHankelTarget d u (rhwQSPBridgeTarget d ((s+1)+1))
    r.previous=rhwDyadicSourceRun d b u (s+1) w ∧
    r.angles=rhwFiniteAtanArray q r.previous.words ∧
    r.previous.previous.entries.length=19 ∧
    r.previous.previous.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    r.previous.projection.charge≤512*(gaussianArrayPayload r.previous.data+
      (d+1)*(d+2).size+r.previous.data.precision.size+32) ∧
    (∀ j : Fin (d+1),0<(r.previous.words[j.val]'(j.isLt)).first ∧
      (r.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5 ∧
      |rhwFiniteAngleValue (r.angles[j.val]'(j.isLt))-rhwQSPBridgeActualPhases d β R j.val|≤
        1/(2:ℝ)^(rhwQSPBridgeTarget d s)) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x d false false).im-
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := by
  intro d b u w hd hgap
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  obtain ⟨R,hR,hall⟩ := rhw_dyadic_source_operator_certificate d b u w hd hgap
  have hs : ∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|<1 := by
    intro x hx hx1
    exact (hgap x hx hx1).trans_lt (sub_lt_self _ (by positivity))
  have hf := rhw_qsp_bridge_original_response d a R hs hR
  refine ⟨R,hR,?_⟩
  intro s
  let r := rhwFiniteAngleSourceRun d b u s w
  let q := rhwQSPBridgeTarget d (s+1)
  have ho := hall (s+1)
  obtain ⟨h1,h2,_h3,_h4,h5,h6,_h7⟩ := ho
  have hp (j : Fin (d+1)) : 0<(r.previous.words[j.val]'(j.isLt)).first := (h6 j).1
  have ha := rhw_finite_atan_array_certificate (d+1) q r.previous.words hp
  have hphase (j : Fin (d+1)) :
      0<(r.previous.words[j.val]'(j.isLt)).first ∧
      (r.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5 ∧
      |rhwFiniteAngleValue (r.angles[j.val]'(j.isLt))-rhwQSPBridgeActualPhases d β R j.val|≤
        1/(2:ℝ)^(rhwQSPBridgeTarget d s) := by
    have hj := ha j
    refine ⟨hp j,hj.2.1,hj.2.2.2,?_⟩
    have ht := abs_sub_le (rhwFiniteAngleValue (r.angles[j.val]'(j.isLt)))
      (rhwDyadicWordAngle (r.previous.words[j.val]'(j.isLt)))
      (rhwQSPBridgeActualPhases d β R j.val)
    exact (ht.trans (add_le_add hj.2.2.1 (h6 j).2)).trans (atan_source_budget d s)
  refine ⟨rfl,rfl,h1,h2,h5,hphase,?_⟩
  apply rhw_qsp_bridge_approximate_response (rhwQSPBridgeActualPhases d β R)
    (rhwFiniteAngleSourcePhases r) d s _ hf
  intro k hk
  have hi : k<d+1 := by omega
  simpa only [rhwFiniteAngleSourcePhases,dif_pos hi] using (hphase ⟨k,hi⟩).2.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

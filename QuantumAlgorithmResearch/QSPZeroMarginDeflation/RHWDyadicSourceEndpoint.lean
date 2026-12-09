import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWQSPBridgeFiniteData
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

theorem rhw_dyadic_word_angle {d k : ℕ} (r : RHWDyadicResult d k) :
    rhwDyadicWordAngle (rhwDyadicPhaseWords r)=rhwDyadicResultAngle r := by
  unfold rhwDyadicWordAngle rhwDyadicPhaseWords rhwDyadicResultAngle rhwDyadicValue
  simp only [rhw_dyadic_decode_apply]
  congr 1
  rw [div_div_div_comm,div_self (by positivity : ((2^r.precision:ℕ):ℝ)≠0),div_one]

private theorem double_phase_budget (d s : ℕ) :
    1/(2:ℝ)^(rhwQSPBridgeTarget d (s+1))+1/(2:ℝ)^(rhwQSPBridgeTarget d (s+1))≤
      1/(2:ℝ)^(rhwQSPBridgeTarget d s) := by
  have he : rhwQSPBridgeTarget d (s+1)=rhwQSPBridgeTarget d s+1 := by unfold rhwQSPBridgeTarget; omega
  rw [he,pow_succ]
  have hp : 0<(2:ℝ)^(rhwQSPBridgeTarget d s) := by positivity
  field_simp
  norm_num

/-- G622: actual finite numerical coordinates supply the original QSP response. -/
theorem rhw_dyadic_source_operator_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let t := rhwHankelTarget d u (rhwQSPBridgeTarget d (s+1))
    let r := rhwDyadicSourceRun d b u s w
    r.previous.entries.length=19 ∧
    r.previous.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    r.data=rhwFiniteChebyshevHankelData d b u t w ∧
    r.projection=rhwHankelProjection d r.data ∧
    r.projection.charge≤512*(gaussianArrayPayload r.data+(d+1)*(d+2).size+r.data.precision.size+32) ∧
    (∀ k : Fin (d+1),0<(r.words[k.val]'(k.isLt)).first ∧
      |rhwDyadicWordAngle (r.words[k.val]'(k.isLt))-rhwQSPBridgeActualPhases d β R k.val|≤1/(2:ℝ)^(rhwQSPBridgeTarget d s)) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x d false false).im-
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := by
  intro d b u w hd hgap
  obtain ⟨R,hR,hf,hall⟩ := rhw_qsp_bridge_finite_data_certificate d b u w hd hgap
  refine ⟨R,hR,?_⟩
  intro s
  let r := rhwDyadicSourceRun d b u s w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  let q := rhwQSPBridgeTarget d (s+1)
  let c := rhwDyadicCoefficients r.projection.output
  have he := hall (s+1)
  obtain ⟨h1,h2,_h3,_h4,_h5,_h6,h7,h8,_h9⟩ := he
  have hphase (k : Fin (d+1)) : 0<(r.words[k.val]'(k.isLt)).first ∧
      |rhwDyadicWordAngle (r.words[k.val]'(k.isLt))-rhwQSPBridgeActualPhases d β R k.val|≤1/(2:ℝ)^(rhwQSPBridgeTarget d s) := by
    have hword : (r.words[k.val]'(k.isLt))=rhwDyadicPhaseWords (rhwDyadicGuardedRun d k.val q r.projection.output) := by
      simp only [r,rhwDyadicSourceRun,Vector.getElem_ofFn]
      rfl
    rw [hword]
    refine ⟨(rhw_dyadic_positive_certificate d k.val q r.projection.output).2.2,?_⟩
    rw [rhw_dyadic_word_angle]
    have hnum := rhw_dyadic_angle_certificate d k.val q r.projection.output
    have href : |rhwHankelAngle d k.val c-rhwQSPBridgeActualPhases d β R k.val|≤1/(2:ℝ)^q :=
      (h8 k.val (by have := k.isLt; omega)).2.2
    have htri := abs_sub_le
      (rhwDyadicResultAngle (rhwDyadicGuardedRun d k.val q r.projection.output))
      (rhwHankelAngle d k.val c) (rhwQSPBridgeActualPhases d β R k.val)
    exact (htri.trans (add_le_add hnum href)).trans (double_phase_budget d s)
  refine ⟨h1,h2,rfl,rfl,h7,hphase,?_⟩
  apply rhw_qsp_bridge_approximate_response (rhwQSPBridgeActualPhases d β R)
    (rhwDyadicSourcePhases r) d s _ hf
  intro k hk
  have hi : k<d+1 := by omega
  simpa only [rhwDyadicSourcePhases,dif_pos hi] using (hphase ⟨k,hi⟩).2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSolveEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWQSPBridgeFiniteData
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

private theorem fixed_source_budget (d s : ℕ) :
    1/(2:ℝ)^(rhwQSPBridgeTarget d (s+2))+
      (1/(2:ℝ)^(rhwQSPBridgeTarget d (s+2))+1/(2:ℝ)^(rhwQSPBridgeTarget d (s+2)))≤
    1/(2:ℝ)^(rhwQSPBridgeTarget d s) := by
  have he : rhwQSPBridgeTarget d (s+2)=rhwQSPBridgeTarget d s+2 := by unfold rhwQSPBridgeTarget; omega
  rw [he,pow_add]
  have hp : 0<(2:ℝ)^(rhwQSPBridgeTarget d s) := by positivity
  field_simp
  norm_num

/-- G634: one original producer, newly rounded solves, and actual finite angle words. -/
theorem rhw_fixed_source_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let q := rhwQSPBridgeTarget d (s+2)
    let t := rhwHankelTarget d u q
    let r := rhwFixedSourceRun d b u s w
    r.previous=paidFiniteRatioRun (2*d) u t original ∧
    r.data=rhwFiniteChebyshevHankelData d b u t w ∧
    r.projection=rhwHankelProjection d r.data ∧
    r.angles=rhwFiniteAtanArray q r.words ∧
    r.previous.entries.length=19 ∧
    r.previous.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    r.projection.charge≤512*(gaussianArrayPayload r.data+(d+1)*(d+2).size+r.data.precision.size+32) ∧
    (∀ j : Fin (d+1),
      r.words[j.val]'(j.isLt)=rhwFixedPhaseWords (rhwFixedGuardedRun d j.val q r.projection.output) ∧
      0<(r.words[j.val]'(j.isLt)).first ∧
      (r.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5 ∧
      |rhwFiniteAngleValue (r.angles[j.val]'(j.isLt))-rhwQSPBridgeActualPhases d β R j.val|≤
        1/(2:ℝ)^(rhwQSPBridgeTarget d s)) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwFixedSourcePhases r) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwFixedSourcePhases r) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFixedSourcePhases r) x d false false).im-
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := by
  intro d b u w hd hgap
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  obtain ⟨R,hR,hf,hall⟩ := rhw_qsp_bridge_finite_data_certificate d b u w hd hgap
  refine ⟨R,hR,?_⟩
  intro s
  let q := rhwQSPBridgeTarget d (s+2)
  let r := rhwFixedSourceRun d b u s w
  have he := hall (s+2)
  obtain ⟨h1,h2,_h3,_h4,_h5,_h6,h7,h8,_h9⟩ := he
  have hword (j : Fin (d+1)) : r.words[j.val]'(j.isLt)=
      rhwFixedPhaseWords (rhwFixedGuardedRun d j.val q r.projection.output) := by
    simp only [r,rhwFixedSourceRun,Vector.getElem_ofFn]
    rfl
  have hp (j : Fin (d+1)) : 0<(r.words[j.val]'(j.isLt)).first := by
    rw [hword]
    exact (rhw_fixed_guarded_certificate d j.val q r.projection.output).2.1
  have ha := rhw_finite_atan_array_certificate (d+1) q r.words hp
  have hphase (j : Fin (d+1)) :
      r.words[j.val]'(j.isLt)=rhwFixedPhaseWords (rhwFixedGuardedRun d j.val q r.projection.output) ∧
      0<(r.words[j.val]'(j.isLt)).first ∧
      (r.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5 ∧
      |rhwFiniteAngleValue (r.angles[j.val]'(j.isLt))-rhwQSPBridgeActualPhases d β R j.val|≤
        1/(2:ℝ)^(rhwQSPBridgeTarget d s) := by
    have hj := ha j
    refine ⟨hword j,hp j,hj.2.1,hj.2.2.2,?_⟩
    have hnum : |rhwDyadicWordAngle (r.words[j.val]'(j.isLt))-
        rhwHankelAngle d j.val (rhwDyadicCoefficients r.projection.output)|≤1/(2:ℝ)^q := by
      rw [hword]
      exact (rhw_fixed_guarded_certificate d j.val q r.projection.output).2.2
    have href : |rhwHankelAngle d j.val (rhwDyadicCoefficients r.projection.output)-
        rhwQSPBridgeActualPhases d β R j.val|≤1/(2:ℝ)^q :=
      (h8 j.val (by have := j.isLt; omega)).2.2
    have hmiddle := (abs_sub_le (rhwDyadicWordAngle (r.words[j.val]'(j.isLt)))
      (rhwHankelAngle d j.val (rhwDyadicCoefficients r.projection.output))
      (rhwQSPBridgeActualPhases d β R j.val)).trans (add_le_add hnum href)
    have hfinal := abs_sub_le (rhwFiniteAngleValue (r.angles[j.val]'(j.isLt)))
      (rhwDyadicWordAngle (r.words[j.val]'(j.isLt))) (rhwQSPBridgeActualPhases d β R j.val)
    exact (hfinal.trans (add_le_add hj.2.2.1 hmiddle)).trans (fixed_source_budget d s)
  refine ⟨rfl,rfl,rfl,rfl,h1,h2,h7,hphase,?_⟩
  apply rhw_qsp_bridge_approximate_response (rhwQSPBridgeActualPhases d β R)
    (rhwFixedSourcePhases r) d s _ hf
  intro k hk
  have hi : k<d+1 := by omega
  simpa only [rhwFixedSourcePhases,dif_pos hi] using (hphase ⟨k,hi⟩).2.2.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

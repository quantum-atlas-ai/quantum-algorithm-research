import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedInputGap
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

/-- G644: the new wrapper returns the actual one scaled-input execution. -/
theorem rhw_closed_source_run_certificate : ∀ (d b s : ℕ) (w : Vector ℤ (d+1)),
  let v := s+1
  let q := rhwQSPBridgeTarget d (v+2)
  let r := rhwClosedSourceRun d b s w
  r.scaled=rhwClosedScaleWords v w ∧
  r.previous=rhwFixedSourceRun d (b+v) v (s+1) r.scaled ∧
  r.previous.projection=rhwHankelProjection d r.previous.data ∧
  r.previous.angles=rhwFiniteAtanArray q r.previous.words ∧
  (∀ j : Fin (d+1),r.previous.words[j.val]'(j.isLt)=
    rhwFixedPhaseWords (rhwFixedGuardedRun d j.val q r.previous.projection.output)) := by
  intro d b s w
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro j
  simp only [rhwClosedSourceRun,rhwFixedSourceRun,Vector.getElem_ofFn]

private theorem half_budget (s : ℕ) :
    1/(2:ℝ)^(s+1)+1/(2:ℝ)^(s+1)=1/(2:ℝ)^s := by
  rw [pow_succ]
  field_simp
  ring

/-- G645: finite actual angle words approximate the ORIGINAL closed-bound
function, not just its strict regularization. -/
theorem rhw_closed_source_response_certificate : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),0 < d →
  (∀ x : ℝ,0 ≤ x → x ≤ 1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1) →
  ∀ s : ℕ,
    let q := rhwQSPBridgeTarget d ((s+1)+2)
    let r := rhwClosedSourceRun d b s w
    (∀ j : Fin (d+1),0 < (r.previous.words[j.val]'(j.isLt)).first ∧
      (r.previous.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.previous.angles[j.val]'(j.isLt)).numerator.natAbs.size ≤ q+5) ∧
    (∀ x : ℝ,0 ≤ x → x ≤ 1 →
      rhwQSPBridgeOperator (rhwClosedSourcePhases r) x d∈Matrix.unitaryGroup Bool ℂ ∧
      |(rhwQSPBridgeOperator (rhwClosedSourcePhases r) x d false false).im-
        rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1/(2:ℝ)^s) := by
  intro d b w hd h s
  dsimp only [rhwClosedSourceRun,rhwClosedSourcePhases]
  let v := s+1
  have hg := rhw_closed_input_gap_certificate d b v w h
  obtain ⟨_R,_hR,hall⟩ := rhw_fixed_source_certificate d (b+v) v (rhwClosedScaleWords v w) hd
    (fun x hx hx1 => (hg x hx hx1).1)
  obtain ⟨_h1,_h2,_h3,_h4,_h5,_h6,_h7,hwords,hresponse⟩ := hall (s+1)
  constructor
  · intro j
    exact ⟨(hwords j).2.1,(hwords j).2.2.1,(hwords j).2.2.2.1⟩
  · intro x hx hx1
    have hu := hresponse x hx hx1
    refine ⟨hu.1,?_⟩
    have hb := (hg x hx hx1).2
    have ht := abs_sub_le
      ((rhwQSPBridgeOperator (rhwFixedSourcePhases (rhwFixedSourceRun d (b+v) v (s+1) (rhwClosedScaleWords v w))) x d false false).im)
      (rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)) x)
      (rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x)
    exact (ht.trans (add_le_add hu.2.2 hb)).trans_eq (half_budget s)

/-- G646: only a target-dependent SCALED reference is used, and inherited fees
refer to that same actually scaled input. No original fixed phase is promised. -/
theorem rhw_closed_source_reference_certificate : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),0 < d →
  (∀ x : ℝ,0 ≤ x → x ≤ 1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1) →
  ∀ s : ℕ,
    let v := s+1
    let q := rhwQSPBridgeTarget d (v+2)
    let t := rhwHankelTarget d v q
    let a := rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)
    let originalScaled := rhwFiniteChebyshevInput d (b+v) (rhwClosedScaleWords v w)
    let r := rhwClosedSourceRun d b s w
    ∃ R : Polynomial ℂ,strictRatioOuterSpec (rhwEvenChebyshevBeta d a) R ∧
      r.previous.previous=paidFiniteRatioRun (2*d) v t originalScaled ∧
      r.previous.data=rhwFiniteChebyshevHankelData d (b+v) v t (rhwClosedScaleWords v w) ∧
      r.previous.previous.entries.length=19 ∧
      r.previous.previous.ledger.retainedCharge ≤ (2:ℕ)^152*((gaussianArrayPayload originalScaled)^2+
        2^(strictFiniteRatioGrid (2*d) v t)*(paidFiniteRatioA (2*d) v t)^7) ∧
      r.previous.projection.charge ≤ 512*(gaussianArrayPayload r.previous.data+
        (d+1)*(d+2).size+r.previous.data.precision.size+32) ∧
      (∀ x : ℝ,0 ≤ x → x ≤ 1 →
        ‖rhwQSPBridgeOperator (rhwClosedSourcePhases r) x d-
          rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d (rhwEvenChebyshevBeta d a) R) x d‖ ≤
            1/(2:ℝ)^(s+1)) := by
  intro d b w hd h s
  dsimp only [rhwClosedSourceRun,rhwClosedSourcePhases]
  generalize hv : s+1=v
  have hg := rhw_closed_input_gap_certificate d b v w h
  obtain ⟨R,hR,hall⟩ := rhw_fixed_source_certificate d (b+v) v (rhwClosedScaleWords v w) hd
    (fun x hx hx1 => (hg x hx hx1).1)
  obtain ⟨h1,h2,_h3,_h4,h5,h6,h7,_h8,h9⟩ := hall v
  refine ⟨R,hR,h1,h2,h5,h6,h7,?_⟩
  intro x hx hx1
  exact (h9 x hx hx1).2.1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

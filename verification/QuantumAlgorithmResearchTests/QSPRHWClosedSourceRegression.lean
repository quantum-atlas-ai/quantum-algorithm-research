import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWClosedSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Complete original G644 literal: no contract module import or weakened alias.
example : ∀ (d b s : ℕ) (w : Vector ℤ (d+1)),
  let v := s+1
  let q := rhwQSPBridgeTarget d (v+2)
  let r := rhwClosedSourceRun d b s w
  r.scaled=rhwClosedScaleWords v w ∧
  r.previous=rhwFixedSourceRun d (b+v) v (s+1) r.scaled ∧
  r.previous.projection=rhwHankelProjection d r.previous.data ∧
  r.previous.angles=rhwFiniteAtanArray q r.previous.words ∧
  (∀ j : Fin (d+1),r.previous.words[j.val]'(j.isLt)=
    rhwFixedPhaseWords (rhwFixedGuardedRun d j.val q r.previous.projection.output)) := rhw_closed_source_run_certificate
#print axioms rhw_closed_source_run_certificate

-- Complete original G645 literal: no contract module import or weakened alias.
example : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),0 < d →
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
        rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1/(2:ℝ)^s) := rhw_closed_source_response_certificate
#print axioms rhw_closed_source_response_certificate

-- Complete original G646 literal: no contract module import or weakened alias.
example : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),0 < d →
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
            1/(2:ℝ)^(s+1)) := rhw_closed_source_reference_certificate
#print axioms rhw_closed_source_reference_certificate

private def constantWords (a : ℤ) : Vector ℤ 2 := #v[a,0]
private theorem constant_function (a : ℤ) (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 (constantWords a)) x=(a:ℝ) := by
  simp [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,constantWords]
private theorem constant_bound (a : ℤ) (ha : |(a:ℝ)| ≤ 1) :
    ∀ x : ℝ,0 ≤ x → x ≤ 1 →
      |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 (constantWords a)) x| ≤ 1 := by
  intro x _hx _hx1
  simpa only [constant_function] using ha

-- All three constant encodings -1,0,+1 satisfy this original-response consumer.
example (a : ℤ) (ha : |(a:ℝ)| ≤ 1) (s : ℕ) :
    let out := rhwClosedSourceRun 1 0 s (constantWords a)
    ∀ x : ℝ,0 ≤ x → x ≤ 1 →
      rhwQSPBridgeOperator (rhwClosedSourcePhases out) x 1∈Matrix.unitaryGroup Bool ℂ ∧
      |(rhwQSPBridgeOperator (rhwClosedSourcePhases out) x 1 false false).im-(a:ℝ)| ≤ 1/(2:ℝ)^s := by
  have hr := rhw_closed_source_response_certificate 1 0 (constantWords a) (by decide) (constant_bound a ha) s
  dsimp only at hr ⊢
  intro x hx hx1
  have hu := hr.2 x hx hx1
  exact ⟨hu.1,by simpa only [constant_function] using hu.2⟩

private def tWords : Vector ℤ 2 := #v[0,1]
private theorem t_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) x=2*x^2-1 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,tWords,
    Fin.sum_univ_succ,Polynomial.Chebyshev.T_two]
private theorem t_bound : ∀ x : ℝ,0 ≤ x → x ≤ 1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) x| ≤ 1 := by
  intro x hx hx1
  rw [t_function]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg x]

-- Nonconstant input actually reaches both closed-bound endpoints.
example : rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) 0= -1 ∧
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) 1=1 := by
  constructor <;> rw [t_function] <;> norm_num
example (s : ℕ) :
    let out := rhwClosedSourceRun 1 0 s tWords
    (∀ j : Fin 2,0 < (out.previous.words[j.val]'(j.isLt)).first ∧
      (out.previous.angles[j.val]'(j.isLt)).precision=rhwQSPBridgeTarget 1 ((s+1)+2)+2 ∧
      (out.previous.angles[j.val]'(j.isLt)).numerator.natAbs.size ≤ rhwQSPBridgeTarget 1 ((s+1)+2)+5) ∧
    (∀ x : ℝ,0 ≤ x → x ≤ 1 →
      rhwQSPBridgeOperator (rhwClosedSourcePhases out) x 1∈Matrix.unitaryGroup Bool ℂ ∧
      |(rhwQSPBridgeOperator (rhwClosedSourcePhases out) x 1 false false).im-(2*x^2-1)| ≤ 1/(2:ℝ)^s) := by
  have hr := rhw_closed_source_response_certificate 1 0 tWords (by decide) t_bound s
  dsimp only at hr ⊢
  refine ⟨hr.1,?_⟩
  intro x hx hx1
  have hu := hr.2 x hx hx1
  exact ⟨hu.1,by simpa only [t_function] using hu.2⟩

-- The actual original-input wrapper, not a parallel run or unknown phase record.
example (s : ℕ) :
    (rhwClosedSourceRun 1 0 s tWords).previous=
      rhwFixedSourceRun 1 (0+(s+1)) (s+1) (s+1) (rhwClosedSourceRun 1 0 s tWords).scaled :=
  (rhw_closed_source_run_certificate 1 0 s tWords).2.1

-- Reference quantifier stays INSIDE the target; fees refer to actual scaled input.
example (s : ℕ) :
    let v := s+1
    let a := rhwFiniteChebyshevCoefficients 1 (0+v) (rhwClosedScaleWords v tWords)
    let out := rhwClosedSourceRun 1 0 s tWords
    ∃ R : Polynomial ℂ,strictRatioOuterSpec (rhwEvenChebyshevBeta 1 a) R ∧
      out.previous.previous.entries.length=19 ∧
      (∀ x : ℝ,0 ≤ x → x ≤ 1 →
        ‖rhwQSPBridgeOperator (rhwClosedSourcePhases out) x 1-
          rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1 (rhwEvenChebyshevBeta 1 a) R) x 1‖ ≤ 1/(2:ℝ)^(s+1)) := by
  obtain ⟨R,hR,_hp,_hd,h19,_hf,_hproj,hU⟩ := rhw_closed_source_reference_certificate 1 0 tWords (by decide) t_bound s
  exact ⟨R,hR,h19,hU⟩
end Qatlib.Tests.QSPRHWClosedSourceRegression

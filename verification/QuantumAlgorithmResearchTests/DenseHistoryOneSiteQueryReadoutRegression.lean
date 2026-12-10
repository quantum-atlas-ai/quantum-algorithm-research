import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosReadout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

/-! The same full controlled-query program and full output event are compared.
The conditional lower bound is not an explicit-input gate lower bound. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryOneSiteQueryReadoutRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosReadout
open scoped Classical Matrix.Norms.L2Operator

example (R : Type*) [Fintype R] [DecidableEq R] (a h : ℝ)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (E : Finset (Workspace R))
    (ha : 0<a) (hh : 0 ≤ h) (hha : h ≤ a/2)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a h) C ψ) E-
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ) E| ≤
        2*(QueryCount C:ℝ)*(2*h/a) :=
  actual_event_distance R a h C ψ E ha hh hha hC hψ

example (R : Type*) [Fintype R] [DecidableEq R] (a ε T : ℝ)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (E : Finset (Workspace R))
    (ha : 1 ≤ a) (hε : 0<ε) (hε1 : ε ≤ 1/16) (hT : 1 ≤ T)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hsep : (1:ℝ)/3 ≤
      |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (hardFrequency ε T)) C ψ) E-
        Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ) E|) :
    a*T^2/(96*ε) ≤ (QueryCount C:ℝ) :=
  scaled_decision_queries R a ε T C ψ E ha hε hε1 hT hC hψ hsep

end QuantumAlgorithmResearchTests.DenseHistoryOneSiteQueryReadoutRegression

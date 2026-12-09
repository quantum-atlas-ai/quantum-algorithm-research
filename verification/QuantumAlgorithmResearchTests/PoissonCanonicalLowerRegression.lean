import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonCanonicalLower
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonCanonicalLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

-- The original target remains the square root of the actual projected Born mass.
example {n : ℕ} (m : ℝ) (v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (U : Operator (n+1)) :
    poissonCanonicalAmplitude m v U =
      Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector n m) (ApplyGate U v))) := rfl

example (n : ℕ) (hn : 0<n)
    (alpha beta epsilon rho : ℝ) (ha : 0<alpha) (hab : alpha<beta) (hb : beta<1)
    (he : 0<epsilon) (hr : 0<rho) (hr1 : rho≤1)
    (hsep : 2*epsilon≤(1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho)≤2*(beta-alpha))
    (hsize : 384≤(n:ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (P : ObservedCircuit (Fin (n+1))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator (n+1), U ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ →
      alpha≤poissonCanonicalAmplitude ((alpha+beta)/2) v U →
      poissonCanonicalAmplitude ((alpha+beta)/2) v U≤beta →
      (2/3:ℝ)≤observedEventMass U P psi (fun t => decide
        (|decode t.outcomes-poissonCanonicalAmplitude ((alpha+beta)/2) v U|≤epsilon))) :
    (25:ℝ)/(1296*rho^2)≤observedQueryBudget P :=
  poisson_canonical_query_lower n hn alpha beta epsilon rho ha hab hb he hr hr1
    hsep hwidth hsize v hv P hP psi hpsi decode hsuccess

-- The displayed parameter domain is nonempty, including the exact size boundary.
example : (384:ℝ)=24576*(1/8)^2 ∧
    2*(1/32:ℝ)=(1-((1/4:ℝ)+3/4)/2)*(1/8) ∧
    5*((1-((1/4:ℝ)+3/4)/2)*(1/8))≤2*((3/4:ℝ)-1/4) ∧
    (25:ℝ)/(1296*(1/8)^2)=100/81 := by norm_num

#print axioms poisson_canonical_query_lower
end Qatlib.Tests.PoissonCanonicalLowerRegression

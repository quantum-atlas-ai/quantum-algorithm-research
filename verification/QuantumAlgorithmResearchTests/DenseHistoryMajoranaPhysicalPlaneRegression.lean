import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPhysicalPlane
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGenerator
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Pulling Y back through the actual X word has negative Z coefficient.
This checks the physical measurement direction rather than active elimination. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaPhysicalPlaneRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical BigOperators Matrix.Norms.L2Operator

example {n : ℕ} (j : Fin n) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    matrix (wordAdjoint (BoundaryMajoranaGivensWord.rxWord j z))*gamma (j,true)*
      matrix (BoundaryMajoranaGivensWord.rxWord j z)=
        ((-2*(z.1:ℝ)*(z.2:ℝ):ℝ):ℂ) • gamma (j,false)+
          ((((z.1:ℝ)^2-(z.2:ℝ)^2):ℝ):ℂ) • gamma (j,true) := by
  rw [BoundaryMajoranaPhysicalPlane.rxWord_inverse_eq_rotation j z hz,
    BoundaryMajoranaPhysicalPlane.rxWord_eq_rotation]
  have he := BoundaryMajoranaPlaneAction.conjugate_b (j,false) (j,true)
    (z.1:ℝ) (-(z.2:ℝ)) (by simp)
  simpa only [BoundaryMajoranaPlaneAction.rotation_adjoint_eq
    (j,false) (j,true) (z.1:ℝ) (-(z.2:ℝ)) (by simp),
    neg_neg,neg_sq,mul_neg,neg_mul] using he

example {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (hz : z.1^2+z.2^2=1)
    (v : MajoranaIndex n → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((wordAdjoint (BoundaryMajoranaGivensWord.rzzWord j z)).map interpret))
      (observable v*ᵥRun 1
        (reflectionCompile ((BoundaryMajoranaGivensWord.rzzWord j z).map interpret)) ψ)=
      observable (BoundaryMajoranaPlaneAction.updateCoefficients
        (bondLeft j,true) (bondRight j,false) (z.1:ℝ) (-(z.2:ℝ)) v)*ᵥψ :=
  BoundaryMajoranaPhysicalPlane.rzz_run_pullback j z hz v ψ

example (n : ℕ) (h J : ℕ → ℝ) (u : MajoranaIndex n) :
    Complex.I • pfComm (FilteredEvolution.PauliChain.full n h J) (gamma u)=
      ∑ v : MajoranaIndex n,BoundaryMajoranaGenerator.K n h J u v • gamma v :=
  BoundaryMajoranaGenerator.full_commutator n h J u

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaPhysicalPlaneRegression

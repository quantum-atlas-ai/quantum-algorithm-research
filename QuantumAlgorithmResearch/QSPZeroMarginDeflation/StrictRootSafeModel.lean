import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedModel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
set_option backward.isDefEq.respectTransparency false
/-! A paid precision guard feeds the existing zero-floor finite producer.
No factor, roots, analytic comparison or logarithm of the output is executed.
The additional charge covers the three scalar calls, static control and the
returned target word; old records are retained by reference, not regenerated. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def strictRootSafeGuard (u : ℕ) : ℕ := (u+1)/2

def strictRootSafeTargetRun (u t : ℕ) : GaussianScanResult ℕ :=
  let a := gaussianScanNatAdd u 1
  let h := gaussianScanNatHalf a.value
  let r := gaussianScanNatAdd t h.value
  ⟨r.value,a.charge+h.charge+r.charge+16+4*(r.value.size+1)⟩

structure StrictRootSafeView (d u : ℕ) where
  target : GaussianScanResult ℕ
  previous : StrictFiniteRetainedView d (strictFiniteRetainedPlan d u target.value).value.k
  charge : ℕ

def strictRootSafeRun (d u t : ℕ) (input : GaussianDyadicArray d) : StrictRootSafeView d u :=
  let target := strictRootSafeTargetRun u t
  let previous := strictFiniteRetainedRun d u target.value input
  ⟨target,previous,target.charge+previous.ledger.retainedCharge⟩

noncomputable def strictRootSafePolynomial (d u t : ℕ) (input : GaussianDyadicArray d) : Polynomial ℂ :=
  generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (strictRootSafeRun d u t input).previous.output))

def strictRootSafeFactorSpec (d : ℕ) (P Q : Polynomial ℂ) : Prop :=
  Q.natDegree≤d ∧ 0<(Q.eval 0).re ∧ (Q.eval 0).im=0 ∧
  (∀ z : ℂ, ‖z‖≤1 → Q.eval z≠0) ∧
  (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖Q.eval z‖^2=1)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

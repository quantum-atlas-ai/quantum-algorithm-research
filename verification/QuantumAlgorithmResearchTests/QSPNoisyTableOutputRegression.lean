import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableOutput
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableOutput
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Unconditional structural stage and actual sealed-array encoding identities.
The older producer is a proof erasure, not a second runtime output oracle. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    tableExpRetainedStages d t input=gramCauchyDegreeExpStages d t input := table_exp_retained_exp_stages
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let w := tableExpRetainedRun d t input
    gaussianArrayInput w.previous.previous.2.2.value=(tableExpRetainedStages d t input).output := table_exp_retained_output_input

/-- Exact paid-exponent fourth-vector decoder. The fit theorem used by the
extraction consumer excludes the zero fallback and low-degree index wrap. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let a := w.previous.previous.2.2.value
    let stages := tableExpRetainedStages d t input
    ∀ i : Fin (d+1), gaussianDyadicDecode (gaussianArrayInput a) i=
      gaussianScalarDecode p.exponent stages.fourth.binary.run.values[(Fin.ofNat (2^p.k) i.val).val] := table_exp_retained_output_decode

/-- The analytic Q is TRUE-coefficient proof reference, not caller accurate
output. Keep the full degree/true norm/noise/fixed-plan source budget. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let a := w.previous.previous.2.2.value
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    let Q := generalFloorOutput (fun i : Fin (d+1) => P.coeff i.val) (1/(2:ℝ)^p.s) p.k
    q.natDegree≤d ∧
      (∑ i : Fin (d+1), ‖Q.coeff i.val-gaussianDyadicDecode (gaussianArrayInput a) i‖)≤
        (d+1:ℕ)/(2:ℝ)^(p.v+p.k) := table_exp_noisy_coefficients

/-- Full literal contract: ONE returned array before ALL compatible P/delta,
three record ties, all seventeen structural scopes, degree, original-unscaled-P
whole-circle residual and Bool Gram, plus the same stored output-word sizes.
No observed-word norm<=1, precise-output callback or automatic +2delta term. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0<d →
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let a := w.previous.previous.2.2.value
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    (w.previous=gramCauchyDegreeTableExpRun d t input ∧
      w.ledger=degreeRetainedScanRun d t input ∧ w.ledger.previous=w.previous.previous) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ (P : Polynomial ℂ) (δ : ℝ), 0≤δ → P.natDegree≤d →
      (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
      (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
      δ≤1/(2:ℝ)^(p.s+p.log+7) →
      q.natDegree≤d ∧
      (∀ z : ℂ, ‖z‖=1 → circleResidual P q z≤1/(2:ℝ)^t ∧
        ‖(circleCompletion P q z)ᴴ*circleCompletion P q z-1‖≤1/(2:ℝ)^t) ∧
      (∀ i : Fin (d+1), a.coefficients[i.val].1.natAbs.size≤a.precision+2 ∧
        a.coefficients[i.val].2.natAbs.size≤a.precision+2) := table_exp_noisy_output

/-- A strict tolerance consumer, NOT a new automatic epsilon-to-plan selector.
The same original input P is retained as the residual benchmark. -/
example (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (P : Polynomial ℂ) (δ ε : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7))
    (hε : 1/(2:ℝ)^t≤ε) :
    let w := tableExpRetainedRun d t input
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput w.previous.previous.2.2.value))
    ∀ z : ℂ, ‖z‖=1 → circleResidual P q z≤ε ∧
      ‖(circleCompletion P q z)ᴴ*circleCompletion P q z-1‖≤ε := by
  have h := (table_exp_noisy_output d t input hd).2.2 P δ hδ hdegree hP hnoise hbudget
  dsimp only
  intro z hz
  exact ⟨((h.2.1 z hz).1).trans hε,((h.2.1 z hz).2).trans hε⟩

/-- Internal slack handles t=0: epsilon0=1/2 is strictly below 1, while the
requested output bound is 1. These are scalar budgets, not producer runs. -/
example : (16:ℝ)/(2:ℝ)^(0+5)=1/2 ∧ (16:ℝ)/(2:ℝ)^(0+5)<1 := by norm_num
example (d k : ℕ) : (d+1:ℕ)/(2:ℝ)^(5+(d+1).size+2+k)≤((16:ℝ)/(2:ℝ)^5)/64 :=
  gaussian_integer_output_budget d k 5

end QuantumAlgorithmResearchTests.QSPNoisyTableOutput

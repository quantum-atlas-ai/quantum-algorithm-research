import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RetainedInputRobust
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPRetainedInputRobust
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

example : ∀ (u v : ℂ) (δ : ℝ), 0≤δ → ‖u‖≤1 → ‖v‖≤1 → ‖u-v‖≤δ →
    |‖u‖^2-‖v‖^2|≤2*δ := retained_input_norm_square_error

/-- Full original selected certificate and coverage survive. The SAME run and
returned array precede ALL original P/delta, not a run selected after seeing P. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0<d →
    (∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1) →
    let s := t+5
    let k := gramCauchyDegreeGrid d s
    let v := s+(d+1).size+2
    let A := k+s+v+16
    let L := gaussianArrayPayload input
    let w := tableExpRetainedRun d t input
    let run := w.previous
    let r := run.previous
    let a := r.2.2.value
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    (w.previous=gramCauchyDegreeTableExpRun d t input ∧ w.ledger=degreeRetainedScanRun d t input ∧
      w.ledger.previous=w.previous.previous) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    (w.ledger.retainedCharge≤(2:ℕ)^112*(L^2+2^k*A^7) ∧
      w.ledger.retainedCharge≤(2:ℕ)^132*(L^2+(d+1)*(3*(d+1).size+s+4)*2^((s+1)/2)*A^7) ∧
      run.expScalarPeak≤(2:ℕ)^72*A^4 ∧ r.1.2.2.expScalarPeak≤(2:ℕ)^100*A^6 ∧
      input.precision.size+gaussianVectorFootprint input.coefficients+
        r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak≤
          2*L+(2:ℕ)^20*2^k*A+(2:ℕ)^32*A^2+1024*A ∧
      q.natDegree≤d ∧
      (∀ z : ℂ, ‖z‖=1 → circleResidual p q z≤1/(2:ℝ)^t ∧
        ‖(circleCompletion p q z)ᴴ*circleCompletion p q z-1‖≤1/(2:ℝ)^t) ∧
      (∀ i : Fin (d+1), a.coefficients[i.val].1.natAbs.size≤a.precision+2 ∧
        a.coefficients[i.val].2.natAbs.size≤a.precision+2)) ∧
    ∀ (δ : ℝ), 0≤δ → ∀ (P : Polynomial ℂ), P.natDegree≤d →
      (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
      (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
      ∀ z : ℂ, ‖z‖=1 → circleResidual P q z≤1/(2:ℝ)^t+2*δ ∧
        ‖(circleCompletion P q z)ᴴ*circleCompletion P q z-1‖≤1/(2:ℝ)^t+2*δ := table_exp_retained_input_robust

example : ∀ (q : ℕ) (i : Fin 3),
    gaussianDyadicDecode (gaussianArrayInput (noisyLocatorGapArray q)) i=
      gaussianRatComplex (([((1-1/(2:ℚ)^q)/2,0),(1/(2:ℚ)^q,0),((1-1/(2:ℚ)^q)/2,0)] : List GaussianRat).getD i.val gzero) :=
  retained_gap_array_decode

/-- The q-input consumer DERIVES its word-norm promise from actual finite
coefficients. It does not deduce that promise from unknown true-P boundedness. -/
example : ∀ (q : ℕ), 1≤q → ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (noisyLocatorGapArray q)))).eval z‖≤1 :=
  retained_gap_word_norm

example : ∀ (q t : ℕ), 1≤q →
    let input := noisyLocatorGapArray q
    let w := tableExpRetainedRun 2 t input
    let a := w.previous.previous.2.2.value
    let Q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    let s := t+5
    let k := gramCauchyDegreeGrid 2 s
    let v := s+(3:ℕ).size+2
    let A := k+s+v+16
    w.ledger.previous=w.previous.previous ∧ w.entries.length=17 ∧
    w.entries.sum=w.ledger.retainedCharge ∧
    w.ledger.retainedCharge≤(2:ℕ)^112*((3*q+9+(q+1).size)^2+2^k*A^7) ∧
    Q.natDegree≤2 ∧
    (∀ i : Fin 3, a.coefficients[i.val].1.natAbs.size≤a.precision+2 ∧
      a.coefficients[i.val].2.natAbs.size≤a.precision+2) ∧
    ∀ (δ : ℝ), 0≤δ → ∀ (P : Polynomial ℂ), P.natDegree≤2 →
      (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
      (∑ i : Fin 3, ‖P.coeff i.val-gaussianRatComplex
        (([((1-1/(2:ℚ)^q)/2,0),(1/(2:ℚ)^q,0),((1-1/(2:ℚ)^q)/2,0)] : List GaussianRat).getD i.val gzero)‖)≤δ →
      ∀ z : ℂ, ‖z‖=1 → circleResidual P Q z≤1/(2:ℝ)^t+2*δ ∧
        ‖(circleCompletion P Q z)ᴴ*circleCompletion P Q z-1‖≤1/(2:ℝ)^t+2*δ := retained_gap_input_robust

/-- The same output meets a user tolerance after both numerical and INPUT
noise allocations. No norm promise is inferred for arbitrary observed words. -/
example (q t : ℕ) (hq : 1≤q) (ε δ : ℝ) (hδ : 0≤δ) (hnoiseBudget : δ≤ε/4)
    (hprecision : 1/(2:ℝ)^t≤ε/2) (P : Polynomial ℂ) (hdegree : P.natDegree≤2)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin 3, ‖P.coeff i.val-gaussianRatComplex
      ((noisyLocatorGapWords (1/(2:ℚ)^q)).getD i.val gzero)‖)≤δ) :
    let w := tableExpRetainedRun 2 t (noisyLocatorGapArray q)
    let Q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput w.previous.previous.2.2.value))
    ∀ z : ℂ, ‖z‖=1 → circleResidual P Q z≤ε ∧
      ‖(circleCompletion P Q z)ᴴ*circleCompletion P Q z-1‖≤ε := by
  have h := retained_gap_input_robust q t hq
  dsimp only
  intro z hz
  have hr := h.2.2.2.2.2.2 δ hδ P hdegree hP hnoise z hz
  exact ⟨hr.1.trans (by linarith),hr.2.trans (by linarith)⟩

/-- A finite dyadic counterexample to deriving observed-word norm<=1 from
true norm<=1 and coefficient noise. This arithmetic does not run any FFT. -/
private def overflowWord : GaussianDyadicArray 2 :=
  ⟨3,Vector.ofFn (![((3:ℤ),0),(4,0),(2,0)] : Fin 3 → GaussianDyadicScalar)⟩

example :
    (∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (noisyLocatorGapArray 1)))).eval z‖≤1) ∧
    (∑ i : Fin 3, ‖gaussianDyadicDecode (gaussianArrayInput (noisyLocatorGapArray 1)) i-
      gaussianDyadicDecode (gaussianArrayInput overflowWord) i‖)=(1/8:ℝ) ∧
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput overflowWord))).eval 1‖=(9/8:ℝ) := by
  have h64 : Real.sqrt (64 : ℝ) = 8 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h81 : Real.sqrt (81 : ℝ) = 9 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨retained_gap_word_norm 1 (by decide),?_,?_⟩
  · norm_num [gaussianDyadicDecode,gaussianArrayInput,noisyLocatorGapArray,overflowWord,
      Fin.sum_univ_succ,Complex.norm_def,Complex.normSq_apply,h64]
  · norm_num [gaussianDyadicDecode,gaussianArrayInput,overflowWord,generalFloorInput,
      laurentCoefficientPolynomial_eval,Fin.sum_univ_succ,Complex.norm_def,Complex.normSq_apply,h64,h81]

end QuantumAlgorithmResearchTests.QSPRetainedInputRobust

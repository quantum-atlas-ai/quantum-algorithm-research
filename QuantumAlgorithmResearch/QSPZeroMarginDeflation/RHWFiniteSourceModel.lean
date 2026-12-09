import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
set_option backward.isDefEq.respectTransparency false
/-! R106: finite original even-Chebyshev inputs and actual NLFT atan-parameters.
The finite word conversions execute; real functions/angles only observe actual
inputs/stripping data. No new Fourier/inverse/atan oracle or physical QSP claim. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

noncomputable def rhwEvenChebyshevFunction (d : ℕ) (a : Fin (d+1) → ℝ) (x : ℝ) : ℝ :=
  a 0+∑ j : Fin d, a ⟨j.val+1,by omega⟩*
    (Polynomial.Chebyshev.T ℝ ((2*(j.val+1):ℕ):ℤ)).eval x

noncomputable def rhwEvenChebyshevPolynomial (d : ℕ) (a : Fin (d+1) → ℝ) : Polynomial ℂ :=
  C (Complex.I*(a 0:ℂ))*X^d+
    ∑ j : Fin d, C (Complex.I*((a ⟨j.val+1,by omega⟩/2:ℝ):ℂ))*
      (X^(d+(j.val+1))+X^(d-(j.val+1)))

noncomputable def rhwEvenChebyshevBeta (d : ℕ) (a : Fin (d+1) → ℝ) (i : Fin (2*d+1)) : ℂ :=
  (rhwEvenChebyshevPolynomial d a).coeff i.val

noncomputable def rhwFiniteChebyshevCoefficients (d b : ℕ) (w : Vector ℤ (d+1)) (j : Fin (d+1)) : ℝ :=
  (w[j.val]:ℝ)/(2:ℝ)^b

def rhwFiniteChebyshevInput (d b : ℕ) (w : Vector ℤ (d+1)) : GaussianDyadicArray (2*d) :=
  ⟨b+1,Vector.ofFn (fun i : Fin (2*d+1) =>
    if h : i.val=d then (0,2*w[0])
    else if hl : i.val<d then (0,w[d-i.val]'(by omega))
    else (0,w[i.val-d]'(by omega)))⟩

/-- Actual returned Gamma parameters, not the unproved source QSP psi dictionary. -/
noncomputable def rhwActualNLFTAngles (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : List ℝ :=
  (rhwSuffixReferenceGammas d β R).map (fun g => Real.arctan g.im)

/-- Finite d+j word observation from the SAME paid output. Selection/copy cost
is not asserted to be included in either the original fee or projection fee. -/
def rhwFiniteChebyshevHankelData (d b u t : ℕ) (w : Vector ℤ (d+1)) : GaussianDyadicArray d :=
  let r := paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)
  ⟨r.output.precision,Vector.ofFn (fun j : Fin (d+1) =>
    r.output.coefficients[d+j.val]'(by have := j.isLt; omega))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

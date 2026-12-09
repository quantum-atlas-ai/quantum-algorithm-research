module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWCanonicalGaugeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferenceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! # Actual suffix functions and their original-reference Hankel vector

These are mathematical observers of the same original beta/R and the existing
actual stripping suffix. No solve, Fourier identity or phase certificate is a
caller field. The vector uses the original Sum index, not Bool. Nothing here
implements or charges a finite-bit Fourier/matrix/atan algorithm.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- True negative Laurent tail: on the circle this is alpha times conjugate A2. -/
def rhwActualSuffixAFunction (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) (z : ℂ) : ℂ :=
  (rhwSuffixReferenceScale d k β R:ℂ)*
    ((rhwSuffixReferenceTail d k β R).1.map (starRingEnd ℂ)).eval z⁻¹

/-- True positive Laurent tail, with the original signed index k. -/
def rhwActualSuffixBFunction (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) (z : ℂ) : ℂ :=
  (rhwSuffixReferenceScale d k β R:ℂ)*z^k*(rhwSuffixReferenceTail d k β R).2.eval z

/-- The actual normalized real coefficient vectors in the frozen real space. -/
def rhwActualReferenceVector (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : RHWHankelSpace d k :=
  WithLp.toLp 2 (Sum.elim (rhwSuffixReferenceA d k β R) (rhwSuffixReferenceB d k β R))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

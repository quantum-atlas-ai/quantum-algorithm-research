module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWCanonicalGaugeModel
public import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Actual finite reference and actual NLFT suffix data

All objects are mathematical observers of the same original p/R and of the
existing actual stripping record. They are not a finite-bit algorithm, a
caller-supplied suffix/phase certificate or a newly charged producer.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Undo the original profile normalization, without selecting another factor. -/
def rhwSuffixReferenceFactor {n : ℕ} (p : Fin (n+1) → ℂ) (R : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (Real.sqrt (generalFloorScale p):ℂ)*R

/-- Exactly the existing layer-stripping record for the same original pair. -/
def rhwSuffixReferenceRun (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : Qatlib.Concepts.NativeNumerics.NlfftPipeline.LayerStripRunSU2 :=
  Qatlib.Concepts.NativeNumerics.NlfftPipeline.layerStripSU2 (rhwSuffixReferenceFactor β R) (generalFloorInput β) (2*d+1)

def rhwSuffixReferenceGammas (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : List ℂ :=
  (rhwSuffixReferenceRun d β R).gammas

/-- The original signed index k is the ordinary list index d+k. -/
def rhwSuffixReferenceGamma (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : ℂ :=
  (rhwSuffixReferenceGammas d β R).getD (d+k) 0

def rhwSuffixReferencePrefix (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : Polynomial ℂ × Polynomial ℂ :=
  Qatlib.Concepts.NativeNumerics.NlfftPipeline.nlftSU2 ((rhwSuffixReferenceGammas d β R).take (d+k))

def rhwSuffixReferenceTail (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : Polynomial ℂ × Polynomial ℂ :=
  Qatlib.Concepts.NativeNumerics.NlfftPipeline.nlftSU2 ((rhwSuffixReferenceGammas d β R).drop (d+k))

/-- The actual positive tail-origin normalizer; positivity is a theorem. -/
def rhwSuffixReferenceScale (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : ℝ :=
  ((rhwSuffixReferenceTail d k β R).1.coeff 0).re

/-- Negative-frequency coordinates of alpha times the tail a function. -/
def rhwSuffixReferenceA (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : Fin (d-k+1) → ℝ :=
  fun i => rhwSuffixReferenceScale d k β R*((rhwSuffixReferenceTail d k β R).1.coeff i.val).re

/-- Positive coordinates at k+i of alpha times the true shifted tail b. -/
def rhwSuffixReferenceB (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) : Fin (d-k+1) → ℝ :=
  fun i => rhwSuffixReferenceScale d k β R*((rhwSuffixReferenceTail d k β R).2.coeff i.val).im

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

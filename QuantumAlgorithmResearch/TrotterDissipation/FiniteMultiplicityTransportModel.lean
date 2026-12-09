module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityBlockModel
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.TransportDefs

@[expose] public section

/-!
# Complex directional error matrices before choosing coordinates

`directionalBlock` keeps the actual low and high directions, including the
orthogonal high-space tail and all zero low-space directions. No unitary or
norm identity is supplied in these definitions. The transportation theorem
must construct its isometry from normalized complex vectors internally.
This is a mathematical coordinate change used to evaluate a norm, not a
free physical preparation or an input-dependent quantum implementation.

This is still a specified directional matrix family. The assertion that an
arbitrary CP/TNI success map reduces to this family remains a separate twirl
and complete-normal-form obligation. In particular, no claim is made that
all free scalar parameters give one input-independent physical map on every
low-space multiplicity; the rank-one low direction is explicitly retained.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity



/-- The complete directional matrix for the finite-multiplicity scalar model.
The normalization is applied once, to the whole error matrix. -/
def directionalErrorMatrix (l m : ℕ) (u : Fin l → ℂ) (v : Fin m → ℂ)
    (C e b nParam c w : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  (((Q C w)⁻¹ : ℝ) : ℂ) •
    Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.directionalBlock l m u v (L m C e b w) (R m e nParam w)
      (e * w + nParam * (1 - w))
      (((c - Q C w) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ)

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

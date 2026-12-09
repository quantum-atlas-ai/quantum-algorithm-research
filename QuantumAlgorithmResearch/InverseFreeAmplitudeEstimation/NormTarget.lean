import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.InvFreeAESemantics
import Mathlib.Data.Real.Sqrt
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling

/-!
# The Hilbert-space amplitude target

The existing Born probability is the square of the projected state's Hilbert
2-norm. The `stateVector` representation supplies that Euclidean norm rather
than the bare function space's Pi norm. These representation identities hold
for arbitrary matrices; physical sampling guarantees separately require an
orthogonal projector and a unitary oracle.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation



/-- The Born probability is exactly the square of the projected Hilbert 2-norm. -/
theorem probability_eq_l2_amplitude_sq
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (j₀ : I) (U : Matrix I I ℂ) :
    invFreeAmplitude P j₀ U =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))‖ ^ 2 := by
  change Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀))) Finset.univ =
    ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))‖ ^ 2
  exact (Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq
    (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))).symm

/-- The nonnegative square root of the Born probability is the Hilbert amplitude. -/
theorem sqrt_probability_eq_l2_amplitude
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (j₀ : I) (U : Matrix I I ℂ) :
    Real.sqrt (invFreeAmplitude P j₀ U) =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (ApplyGate P (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket j₀)))‖ := by
  rw [probability_eq_l2_amplitude_sq P j₀ U]
  exact Real.sqrt_sq (norm_nonneg _)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

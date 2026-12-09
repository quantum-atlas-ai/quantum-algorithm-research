import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.Module
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-!
# Explicit four-sign pinching and physical known sign gates

All inputs are actual finite matrices. The identity is an equality on the full
space for arbitrary `H`, not a promise about a prepared state or a query program.
The algebraic cancellation uses mutual annihilation of `P` and `Q`; the frozen
idempotence and Hermitian premises also record their physical projector status.
No nonempty-dimension assumption is made.

The sign convention here is `1 - 2P`, the negative of the existing
`ReflectionAbout P`. This gives a known unitary gate, not unknown inverse access,
a bound on the four-pulse exponential error, or a Born-readout guarantee.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- The four explicit sign conjugations remove all off-diagonal projector
 blocks. No Hermitian assumption on `H` is used. -/
theorem four_sign_pinching
    {I : Type} [Fintype I] [DecidableEq I] (P Q H : Matrix I I ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    H + (1 - (2 : ℂ) • P) * H * (1 - (2 : ℂ) • P) +
      (1 - (2 : ℂ) • Q) * H * (1 - (2 : ℂ) • Q) +
      ((1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q)) * H *
        ((1 - (2 : ℂ) • Q) * (1 - (2 : ℂ) • P)) =
      (4 : ℂ) • (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) := by
  -- These four premises are needed for the physical interpretation, but the
  -- expanded polynomial identity itself only needs mutual annihilation.
  clear hPid hQid hPh hQh
  have hforward : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q) =
      1 - (2 : ℂ) • (P + Q) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hPQ, smul_zero]
    module
  have hreverse : (1 - (2 : ℂ) • Q) * (1 - (2 : ℂ) • P) =
      1 - (2 : ℂ) • (P + Q) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hQP, smul_zero]
    module
  rw [hforward, hreverse]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_add]
  module

/-- An explicit Hermitian idempotent supplies the legal known sign gate. -/
theorem sign_gate_unitary
    {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ)
    (hPid : P * P = P) (hPh : P.conjTranspose = P) :
    (1 - (2 : ℂ) • P) ∈ Matrix.unitaryGroup I ℂ := by
  have hP : IsOrthogonalProjector P := ⟨hPid, hPh⟩
  have hreflection := reflectionAbout_unitary hP
  have hsign : (1 - (2 : ℂ) • P) = -ReflectionAbout P := by
    simp only [ReflectionAbout, neg_sub]
  rw [hsign, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, neg_mul_neg] using
    (Matrix.mem_unitaryGroup_iff'.mp hreflection)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

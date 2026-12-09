import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.BornBridge.PartialTraceCovariance
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

/-!
# Canonical two-qubit state for the rational partial-entanglement parameter

The only nonzero amplitudes are `7 / sqrt 50` at `(0,0)` and
`η / sqrt 50` at `(1,1)`. A unit-modulus phase therefore gives Schmidt
probabilities `49/50, 1/50`, reduced Bloch length `24/25`, and Schmidt
cross coefficient `7/25`.

This draft attempts normalization and both concrete marginals using the
existing `QState`, `Normalized`, `outerProduct`, and `PartialTrace` APIs.
It does not assume these conclusions. It has not yet been checked by Lean.
The phase maximizing singlet overlap, the Bloch frames, graph tensoring,
and efficient numerical preparation remain separate obligations.
-/

open Matrix
open scoped BigOperators Matrix ComplexOrder

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

/-- Canonical Schmidt ket with an arbitrary complex relative phase. -/
noncomputable def canonicalPairState (η : ℂ) : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2) :=
  fun p => if p = (0, 0) then (7 : ℂ) / (Real.sqrt 50 : ℂ)
    else if p = (1, 1) then η / (Real.sqrt 50 : ℂ)
    else 0

/-- Squared norm of an amplitude divided by the fixed real normalization
factor. No hypothesis on the amplitude is needed. -/
theorem canonicalPairAmplitude_norm_sq (z : ℂ) :
    ‖z / (Real.sqrt 50 : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / 50 := by
  have hsqrt : ‖(Real.sqrt 50 : ℂ)‖ ^ 2 = (50 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 50), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50)]
  rw [norm_div, div_pow, hsqrt]

/-- The diagonal outer-product entry corresponding to a scaled amplitude. -/
theorem canonicalPairAmplitude_mul_conj (z : ℂ) :
    (z / (Real.sqrt 50 : ℂ)) *
        (starRingEnd ℂ) (z / (Real.sqrt 50 : ℂ)) =
      ((‖z‖ ^ 2 / 50 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, canonicalPairAmplitude_norm_sq]

/-- A unit-modulus relative phase makes the actual four-amplitude ket
normalized. The normalization is proved, not supplied as an assumption. -/
theorem canonicalPairState_normalized (η : ℂ) (hη : ‖η‖ = 1) :
    Qatlib.Foundations.PureStateMath.Normalized (canonicalPairState η) := by
  simp only [Qatlib.Foundations.PureStateMath.Normalized, Fintype.sum_prod_type, Fin.sum_univ_two]
  change (‖(7 : ℂ) / (Real.sqrt 50 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) +
    (‖(0 : ℂ)‖ ^ 2 + ‖η / (Real.sqrt 50 : ℂ)‖ ^ 2) = 1
  rw [canonicalPairAmplitude_norm_sq (7 : ℂ), canonicalPairAmplitude_norm_sq η, hη]
  norm_num

/-- The concrete Schmidt marginal, as a numeric two-by-two matrix. -/
noncomputable def canonicalPairMarginal : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(49 : ℂ) / 50, 0; 0, (1 : ℂ) / 50]

/-- Tracing out the second qubit gives the actual prescribed marginal;
the relative phase disappears from the diagonal contractions. -/
theorem canonicalPairState_partialTrace (η : ℂ) (hη : ‖η‖ = 1) :
    PartialTrace (outerProduct (canonicalPairState η)) = canonicalPairMarginal := by
  have hzero : ((7 : ℂ) / (Real.sqrt 50 : ℂ)) *
      (starRingEnd ℂ) ((7 : ℂ) / (Real.sqrt 50 : ℂ)) = (49 : ℂ) / 50 := by
    rw [canonicalPairAmplitude_mul_conj]
    norm_num
  have hone : (η / (Real.sqrt 50 : ℂ)) *
      (starRingEnd ℂ) (η / (Real.sqrt 50 : ℂ)) = (1 : ℂ) / 50 := by
    rw [canonicalPairAmplitude_mul_conj, hη]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [PartialTrace, Fin.sum_univ_two]
  · change ((7 : ℂ) / (Real.sqrt 50 : ℂ)) *
        (starRingEnd ℂ) ((7 : ℂ) / (Real.sqrt 50 : ℂ)) +
        (0 : ℂ) * (starRingEnd ℂ) 0 = (49 : ℂ) / 50
    simpa only [map_zero, mul_zero, add_zero] using hzero
  · change ((7 : ℂ) / (Real.sqrt 50 : ℂ)) * (starRingEnd ℂ) 0 +
        (0 : ℂ) * (starRingEnd ℂ) (η / (Real.sqrt 50 : ℂ)) = 0
    simp
  · change (0 : ℂ) * (starRingEnd ℂ) ((7 : ℂ) / (Real.sqrt 50 : ℂ)) +
        (η / (Real.sqrt 50 : ℂ)) * (starRingEnd ℂ) 0 = 0
    simp
  · change (0 : ℂ) * (starRingEnd ℂ) 0 +
        (η / (Real.sqrt 50 : ℂ)) *
          (starRingEnd ℂ) (η / (Real.sqrt 50 : ℂ)) = (1 : ℂ) / 50
    simpa only [map_zero, mul_zero, zero_add] using hone

/-- Literal-matrix form of the left-marginal theorem. -/
theorem canonicalPairState_partialTrace_matrix (η : ℂ) (hη : ‖η‖ = 1) :
    PartialTrace (outerProduct (canonicalPairState η)) =
      !![(49 : ℂ) / 50, 0; 0, (1 : ℂ) / 50] :=
  canonicalPairState_partialTrace η hη

/-- The canonical Schmidt ket is symmetric under swapping the register
labels, even with a non-real relative phase. -/
theorem canonicalPairState_swap (η : ℂ) (p : Fin 2 × Fin 2) :
    canonicalPairState η (Prod.swap p) = canonicalPairState η p := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- Tracing out the first qubit, expressed using the existing right-discard
API after swapping the two matrix indices, gives the same concrete marginal. -/
theorem canonicalPairState_partialTrace_first (η : ℂ) (hη : ‖η‖ = 1) :
    PartialTrace (fun p q : Fin 2 × Fin 2 =>
      outerProduct (canonicalPairState η) (Prod.swap p) (Prod.swap q)) =
      canonicalPairMarginal := by
  have hswap : (fun p q : Fin 2 × Fin 2 =>
      outerProduct (canonicalPairState η) (Prod.swap p) (Prod.swap q)) =
      outerProduct (canonicalPairState η) := by
    ext p q
    simp only [outerProduct_apply, canonicalPairState_swap]
  rw [hswap]
  exact canonicalPairState_partialTrace η hη

/-- Concrete physical legality of the actual pure-state density matrix. -/
theorem canonicalPairState_density (η : ℂ) (hη : ‖η‖ = 1) :
    (outerProduct (canonicalPairState η)).PosSemidef ∧
      Matrix.trace (outerProduct (canonicalPairState η)) = 1 :=
  outerProduct_density (canonicalPairState_normalized η hη)

/-- Local unitary changes of frame preserve normalization of the actual
pair ket; this uses the library tensor-unitary and state-action theorems. -/
theorem canonicalPairState_normalized_local_unitaries
    (η : ℂ) (hη : ‖η‖ = 1)
    (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Qatlib.Foundations.PureStateMath.Normalized (ApplyGate (TensorGate U V) (canonicalPairState η)) :=
  normalized_applyGate (tensorGate_unitary hU hV) (canonicalPairState_normalized η hη)

/-!
Existing transport APIs for the next consumer (not reproved here):

* `Qatlib.Foundations.PureStateMath.BornBridge.partialTrace_outerProduct_apply_tensorLeft D E A ψ`
  in `Foundations/Channels/PartialTraceCovariance.lean` transports the retained
  marginal to `A * PartialTrace (outerProduct ψ) * A.conjTranspose`.
  Its algebraic equality does not even require `A` to be unitary.
* `Qatlib.Concepts.FiniteLocc.LOCCProgram.partialTrace_outerProduct_apply_tensorRight ψ V hV`
  in `Foundations/Channels/LocalUnitaryDiscard.lean` removes a unitary on the
  discarded register from the reduced state, for arbitrary joint `ψ`.
* `Qatlib.Foundations.PureStateMath.tensorGate_mul` and `Qatlib.Foundations.PureStateMath.applyGate_mul`
  identify sequential left/right frame changes with `ApplyGate (TensorGate U V)`.

Together these give the left marginal `U * canonicalPairMarginal * Uᴴ` for
local unitary frames; the analogous right marginal uses the register swap.
No claim is made here that these frames or the singlet-aligning phase have
already been constructed from an arbitrary pair of rounded Bloch vectors.
-/

end QuantumAlgorithmResearch.QuantumMaxCutConstructive

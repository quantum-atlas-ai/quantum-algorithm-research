import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockExecution
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Foundations.BornMetrics.EventProbability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Canonical coherent Poisson offset in exactly `n + 1` dimensions

Coordinate zero is the fixed reference, and `Fin.succ` indexes the `n` phase
coordinates. The anchor has reference mass `m` and uniform remaining mass
`1 - m`. The known preparation depends on the input and anchor, while the
unknown phases enter only through the diagonal oracle.

The projector is the actual rank-one outer product of this anchor. Its branch
mass is the square of the coherent offset's modulus; the amplitude target is
the nonnegative square root of that mass. This canonical family does not yet
transport an arbitrary projector or arbitrary rank in the original dimension.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped BigOperators Classical

/-- A normalized reference-plus-uniform anchor when `n > 0` and `0 ≤ m ≤ 1`. -/
noncomputable def poissonOffsetAnchor (n : ℕ) (m : ℝ) : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1)) :=
  Fin.cases (Real.sqrt m : ℂ)
    (fun _ => (Real.sqrt ((1 - m) / (n : ℝ)) : ℂ))

/-- Zero is the reference; every other coordinate selects its own phase. -/
def poissonOffsetSelector (n : ℕ) : Fin (n + 1) → Option (Fin n) :=
  Fin.cases none some

/-- The reference is fixed and the `n` remaining coordinates carry the phases. -/
def poissonOffsetDiagonal {n : ℕ} (z : Fin n → ℂ) : Operator (n + 1) :=
  Matrix.diagonal (Fin.cases 1 z)

/-- The canonical rank-one projector in the same `n + 1` dimensional space. -/
noncomputable def poissonOffsetProjector (n : ℕ) (m : ℝ) : Operator (n + 1) :=
  outerProduct (poissonOffsetAnchor n m)

/-- An explicit known unitary sending the supplied input to the anchor.
It is fixed before any phase table is chosen. -/
noncomputable def poissonOffsetPreparation (n : ℕ) (m : ℝ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) : Operator (n + 1) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0 *
    (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0).conjTranspose

/-- One actual family: prepare the anchor, then apply the unknown diagonal. -/
noncomputable def poissonOffsetOracle (n : ℕ) (m : ℝ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (z : Fin n → ℂ) : Operator (n + 1) :=
  poissonOffsetDiagonal z * poissonOffsetPreparation n m v

@[simp] theorem poissonOffsetAnchor_zero (n : ℕ) (m : ℝ) :
    poissonOffsetAnchor n m 0 = (Real.sqrt m : ℂ) := rfl

@[simp] theorem poissonOffsetAnchor_succ (n : ℕ) (m : ℝ) (j : Fin n) :
    poissonOffsetAnchor n m j.succ =
      (Real.sqrt ((1 - m) / (n : ℝ)) : ℂ) := rfl

private theorem sqrt_cast_norm_sq (x : ℝ) (hx : 0 ≤ x) :
    ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]

private theorem sqrt_cast_mul_self (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The normalization uses one reference and exactly `n` phase coordinates. -/
theorem poisson_offset_anchor_normalized (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    Qatlib.Foundations.PureStateMath.Normalized (poissonOffsetAnchor n m) := by
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have ht : 0 ≤ (1 - m) / (n : ℝ) :=
    div_nonneg (sub_nonneg.mpr hm1) (Nat.cast_nonneg n)
  unfold Qatlib.Foundations.PureStateMath.Normalized
  rw [Fin.sum_univ_succ]
  simp only [poissonOffsetAnchor_zero, poissonOffsetAnchor_succ]
  rw [sqrt_cast_norm_sq m hm0]
  simp_rw [sqrt_cast_norm_sq ((1 - m) / (n : ℝ)) ht]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnr] <;> ring

/-- The reference entry is its actual mass, rather than its amplitude. -/
theorem poisson_offset_projector_reference (n : ℕ) (m : ℝ) (hm0 : 0 ≤ m) :
    poissonOffsetProjector n m 0 0 = (m : ℂ) := by
  simpa [poissonOffsetProjector, outerProduct, poissonOffsetAnchor,
    Complex.star_def] using sqrt_cast_mul_self m hm0

/-- Interior offsets give a physical projector that is neither zero nor identity. -/
theorem poisson_offset_projector (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    IsOrthogonalProjector (poissonOffsetProjector n m) ∧
      poissonOffsetProjector n m ≠ 0 ∧ poissonOffsetProjector n m ≠ 1 := by
  refine ⟨isOrthogonalProjector_outerProduct
    (poisson_offset_anchor_normalized n hn m hm0.le hm1.le), ?_, ?_⟩
  · intro h
    have he : (m : ℂ) = 0 := by
      simpa [poisson_offset_projector_reference n m hm0.le] using
        congrArg (fun A : Operator (n + 1) => A 0 0) h
    have hm : m = 0 := by exact_mod_cast he
    exact hm0.ne' hm
  · intro h
    have he : (m : ℂ) = 1 := by
      simpa [poisson_offset_projector_reference n m hm0.le] using
        congrArg (fun A : Operator (n + 1) => A 0 0) h
    have hm : m = 1 := by exact_mod_cast he
    exact hm1.ne hm

/-- The fixed preparation is physical and prepares the anchor from any known
normalized complex input in the original `n + 1` dimensional space. -/
theorem poisson_offset_preparation (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    poissonOffsetPreparation n m v ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ ∧
      ApplyGate (poissonOffsetPreparation n m v) v = poissonOffsetAnchor n m := by
  have ha := Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary (poissonOffsetAnchor n m)
    (0 : Fin (n + 1)) (poisson_offset_anchor_normalized n hn m hm0 hm1)
  have hvU := Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary v (0 : Fin (n + 1)) hv
  have hVV : (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0).conjTranspose *
      Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hvU
  have hinv : ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0).conjTranspose v =
      Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1)) := by
    calc
      _ = ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0).conjTranspose
          (ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0) (Qatlib.Foundations.PureStateMath.Ket 0)) :=
        congrArg (ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0).conjTranspose)
          (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket v 0).symm
      _ = ApplyGate ((Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0).conjTranspose *
          Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v 0) (Qatlib.Foundations.PureStateMath.Ket 0) := (applyGate_mul _ _ _).symm
      _ = Qatlib.Foundations.PureStateMath.Ket 0 := by rw [hVV, applyGate_one]
  constructor
  · exact (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem ha
      (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hvU)
  · rw [poissonOffsetPreparation, applyGate_mul, hinv]
    exact Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket (poissonOffsetAnchor n m) 0

/-- This is literally the selected-phase oracle from the clock execution model. -/
theorem poisson_offset_diagonal_selected_phase {n k : ℕ}
    (z : Fin k → ℂ) (omega : Fin n → Fin k) :
    poissonOffsetDiagonal (fun j => z (omega j)) =
      poissonSelectedPhase (poissonOffsetSelector n) z omega := by
  unfold poissonOffsetDiagonal poissonSelectedPhase
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- Unit phases make the actual diagonal physical, including the fixed reference. -/
theorem poisson_offset_diagonal_unitary (n : ℕ) (z : Fin n → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) :
    poissonOffsetDiagonal z ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  simpa only [← poisson_offset_diagonal_selected_phase] using
    poisson_selected_phase_unitary (poissonOffsetSelector n) z hz (fun j => j)

/-- The original-space oracle is unitary whenever every phase has unit modulus. -/
theorem poisson_offset_oracle_unitary (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    poissonOffsetOracle n m v z ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem
    (poisson_offset_diagonal_unitary n z hz)
    (poisson_offset_preparation n hn m hm0 hm1 v hv).1

/-- Compute the actual overlap from the squared reference and phase coefficients.
Unit modulus of `z` is unnecessary for this algebraic equality. -/
theorem poisson_offset_overlap (n : ℕ) (m : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (z : Fin n → ℂ) :
    Qatlib.Foundations.PureStateMath.Inner (poissonOffsetAnchor n m)
        (ApplyGate (poissonOffsetDiagonal z) (poissonOffsetAnchor n m)) =
      (m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ)) := by
  have ht : 0 ≤ (1 - m) / (n : ℝ) :=
    div_nonneg (sub_nonneg.mpr hm1) (Nat.cast_nonneg n)
  rw [inner_apply, Fin.sum_univ_succ]
  simp only [ApplyGate, poissonOffsetDiagonal, Matrix.mulVec_diagonal,
    poissonOffsetAnchor_zero, poissonOffsetAnchor_succ, Fin.cases_zero,
    Fin.cases_succ, Complex.conj_ofReal, one_mul]
  calc
    _ = (m : ℂ) + ∑ j : Fin n, (((1 - m) / (n : ℝ) : ℝ) : ℂ) * z j := by
      rw [sqrt_cast_mul_self m hm0]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ((Real.sqrt ((1 - m) / (n : ℝ)) : ℂ) *
            (Real.sqrt ((1 - m) / (n : ℝ)) : ℂ)) * z j := by ring
        _ = _ := by rw [sqrt_cast_mul_self ((1 - m) / (n : ℝ)) ht]
    _ = (m : ℂ) + (((1 - m) / (n : ℝ) : ℝ) : ℂ) * (∑ j, z j) := by
      rw [Finset.mul_sum]
    _ = _ := by
      simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_natCast]
      ring

/-- The actual projected output is the coherent offset times the anchor. -/
theorem poisson_offset_projected_state (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (z : Fin n → ℂ) :
    ApplyGate (poissonOffsetProjector n m) (ApplyGate (poissonOffsetOracle n m v z) v) =
      ((m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))) •
        poissonOffsetAnchor n m := by
  rw [poissonOffsetOracle, applyGate_mul,
    (poisson_offset_preparation n hn m hm0 hm1 v hv).2]
  change outerProduct (poissonOffsetAnchor n m) *ᵥ
    (ApplyGate (poissonOffsetDiagonal z) (poissonOffsetAnchor n m)) = _
  rw [outerProduct_mulVec, poisson_offset_overlap n m hm0 hm1 z]

/-- The Born mass is the square of the modulus, with no phase promise needed. -/
theorem poisson_offset_branch_mass (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (z : Fin n → ℂ) :
    branchMass (ApplyGate (poissonOffsetProjector n m)
        (ApplyGate (poissonOffsetOracle n m v z) v)) =
      ‖(m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))‖ ^ 2 := by
  rw [poisson_offset_projected_state n hn m hm0 hm1 v hv z]
  change Qatlib.Foundations.PureStateMath.MeasureProb
    (((m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))) • poissonOffsetAnchor n m)
    Finset.univ = _
  rw [measureProb_smul,
    measureProb_univ (poisson_offset_anchor_normalized n hn m hm0 hm1), mul_one]

/-- The original amplitude target, explicitly using the Hilbert square root.
It is proved from the constructed projector and oracle, without an amplitude
identity or unit-modulus promise as a hypothesis. -/
theorem poisson_offset_amplitude (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (z : Fin n → ℂ) :
    Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector n m)
        (ApplyGate (poissonOffsetOracle n m v z) v))) =
      ‖(m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))‖ := by
  rw [poisson_offset_branch_mass n hn m hm0 hm1 v hv z]
  exact Real.sqrt_sq (norm_nonneg _)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

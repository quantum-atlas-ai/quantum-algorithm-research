import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonCanonicalLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOffsetGeometry
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Same-dimension transport to a supplied normalized complex vector

The explicit known preparation matrices rotate the canonical Poisson anchor
to any supplied normalized complex vector in the same `Fin (n + 1)` space.
Inner products, projected states, and their Born masses are transported by
this rotation. The amplitude identity applies to arbitrary input vectors and
arbitrary matrices, including zero and unnormalized branches.

Only the known anchor preparation is adjointed in the construction. No
adjoint access to an unknown oracle is used. The target projector is exactly
`outerProduct u`; no statement about projectors of larger rank is made.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped Classical

/-- A known rotation from the canonical anchor to the supplied complex vector,
without adding a data or auxiliary dimension. -/
noncomputable def poissonRankOneRotation (n : ℕ) (m : ℝ)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) : Operator (n + 1) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare u 0 *
    (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0).conjTranspose

/-- The original Hilbert amplitude for the supplied outer-product projector. -/
noncomputable def poissonRankOneAmplitude {n : ℕ}
    (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (U : Operator (n + 1)) : ℝ :=
  Real.sqrt (branchMass (ApplyGate (outerProduct u) (ApplyGate U v)))

/-- The explicitly constructed rotation is unitary and sends the actual
canonical anchor to the supplied normalized complex vector. -/
theorem poisson_rankOne_rotation (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) :
    poissonRankOneRotation n m u ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ ∧
      ApplyGate (poissonRankOneRotation n m u) (poissonOffsetAnchor n m) = u := by
  have hgU := Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary (poissonOffsetAnchor n m)
    (0 : Fin (n + 1)) (poisson_offset_anchor_normalized n hn m hm0 hm1)
  have huU := Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary u (0 : Fin (n + 1)) hu
  have hGG : (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0).conjTranspose *
      Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hgU
  have hinv : ApplyGate
      (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0).conjTranspose
      (poissonOffsetAnchor n m) = Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1)) := by
    calc
      _ = ApplyGate
          (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0).conjTranspose
          (ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0) (Qatlib.Foundations.PureStateMath.Ket 0)) :=
        congrArg
          (ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0).conjTranspose)
          (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket (poissonOffsetAnchor n m) 0).symm
      _ = ApplyGate
          ((Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0).conjTranspose *
            Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0) (Qatlib.Foundations.PureStateMath.Ket 0) :=
        (applyGate_mul _ _ _).symm
      _ = Qatlib.Foundations.PureStateMath.Ket 0 := by rw [hGG, applyGate_one]
  constructor
  · exact (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem huU
      (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hgU)
  · rw [poissonRankOneRotation, applyGate_mul, hinv]
    exact Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket u 0

/-- Unitarity and the proved anchor image transport the overlap with any vector.
The input vector has no normalization requirement. -/
theorem poisson_rankOne_inner_transport (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u)
    (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    Qatlib.Foundations.PureStateMath.Inner u (ApplyGate (poissonRankOneRotation n m u) x) =
      Qatlib.Foundations.PureStateMath.Inner (poissonOffsetAnchor n m) x := by
  have hL := poisson_rankOne_rotation n hn m hm0 hm1 u hu
  calc
    _ = Qatlib.Foundations.PureStateMath.Inner
        (ApplyGate (poissonRankOneRotation n m u) (poissonOffsetAnchor n m))
        (ApplyGate (poissonRankOneRotation n m u) x) := by rw [hL.2]
    _ = _ := inner_applyGate hL.1 (poissonOffsetAnchor n m) x

/-- Projection after rotation equals rotation after the canonical projection,
on every vector in the original data dimension. -/
theorem poisson_rankOne_projected_state_transport (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u)
    (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    ApplyGate (outerProduct u) (ApplyGate (poissonRankOneRotation n m u) x) =
      ApplyGate (poissonRankOneRotation n m u)
        (ApplyGate (poissonOffsetProjector n m) x) := by
  change outerProduct u *ᵥ (ApplyGate (poissonRankOneRotation n m u) x) =
    ApplyGate (poissonRankOneRotation n m u)
      (outerProduct (poissonOffsetAnchor n m) *ᵥ x)
  simp only [outerProduct_mulVec]
  rw [poisson_rankOne_inner_transport n hn m hm0 hm1 u hu x]
  change (Qatlib.Foundations.PureStateMath.Inner (poissonOffsetAnchor n m) x) • u =
    poissonRankOneRotation n m u *ᵥ
      ((Qatlib.Foundations.PureStateMath.Inner (poissonOffsetAnchor n m) x) • poissonOffsetAnchor n m)
  rw [Matrix.mulVec_smul]
  change (Qatlib.Foundations.PureStateMath.Inner (poissonOffsetAnchor n m) x) • u =
    (Qatlib.Foundations.PureStateMath.Inner (poissonOffsetAnchor n m) x) •
      ApplyGate (poissonRankOneRotation n m u) (poissonOffsetAnchor n m)
  rw [(poisson_rankOne_rotation n hn m hm0 hm1 u hu).2]

/-- Unitary transport preserves the full projected Born mass, including zero
and unnormalized branches. -/
theorem poisson_rankOne_branch_mass_transport (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u)
    (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    branchMass (ApplyGate (outerProduct u)
        (ApplyGate (poissonRankOneRotation n m u) x)) =
      branchMass (ApplyGate (poissonOffsetProjector n m) x) := by
  rw [poisson_rankOne_projected_state_transport n hn m hm0 hm1 u hu x]
  exact measureProb_applyGate_univ
    (poisson_rankOne_rotation n hn m hm0 hm1 u hu).1
    (ApplyGate (poissonOffsetProjector n m) x)

/-- The original amplitude is transported algebraically, with no normalization
of `v`, unitarity of `U`, or caller-supplied target-identity certificate. -/
theorem poisson_rankOne_amplitude_transport (n : ℕ) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (U : Operator (n + 1)) :
    poissonRankOneAmplitude u v (poissonRankOneRotation n m u * U) =
      poissonCanonicalAmplitude m v U := by
  unfold poissonRankOneAmplitude poissonCanonicalAmplitude
  rw [applyGate_mul,
    poisson_rankOne_branch_mass_transport n hn m hm0 hm1 u hu (ApplyGate U v)]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

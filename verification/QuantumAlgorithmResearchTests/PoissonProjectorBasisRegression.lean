import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonProjectorBasis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Strict consumers of the produced arbitrary-rank projector basis

The three public interfaces have independently stated complete expected types.
The concrete original-space projector is the rank-two complement of the complex
unit vector `(3/5, 4i/5, 0)` in `Fin 3`. Its nonzero imaginary cross entry makes
it a non-computational-basis projector. The original rank is proved independently
by its actual preparation conjugation, and the producer is consumed with a
nonempty dormant accepted block at both `m = 0` and `m = 1`.

The zero and identity projectors cannot satisfy the producer's conclusion:
their rank and dimension contradict the required positive kernel block.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonProjectorBasisRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators

-- Full independent expected types, including arbitrary rank, the original
-- Fin d, both nontriviality assumptions, and the exact rank/dimension equalities.
example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) :
    ∃ (t : Fin d → ℝ) (V : Operator d),
      V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (∀ i, t i = 0 ∨ t i = 1) ∧
      (∃ i, t i = 0) ∧ (∃ i, t i = 1) ∧
      Pi * V = V * Matrix.diagonal (fun i => (t i : ℂ)) ∧
      Matrix.rank Pi = Fintype.card {i : Fin d // t i ≠ 0} :=
  poisson_projector_spectral_basis Pi hPi h0 h1

example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) :
    ∃ (n r : ℕ) (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d) (V : Operator d),
      0 < n ∧ V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      Pi * V = V * poissonBlockGate e (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1)))) ∧
      d = n + 1 + r ∧ Matrix.rank Pi = r + 1 :=
  poisson_projector_reference_basis Pi hPi h0 h1

example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∃ (n r : ℕ) (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d) (W : Operator d),
      0 < n ∧ W ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      Pi * W = W * poissonBlockGate e (poissonOffsetProjector n m) ∧
      d = n + 1 + r ∧ Matrix.rank Pi = r + 1 :=
  poisson_projector_block_basis Pi hPi h0 h1 m hm0 hm1

private noncomputable def rejectedVector : Qatlib.Foundations.PureStateMath.QState (Fin 3) :=
  fun i => if i.val = 0 then (3/5 : ℂ) else if i.val = 1 then 4*Complex.I/5 else 0

private theorem rejected_vector_normalized : Qatlib.Foundations.PureStateMath.Normalized rejectedVector := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, rejectedVector, Fin.sum_univ_succ,
    Complex.star_def, map_ofNat ]
  ring_nf
  norm_num [Complex.I_sq]

private noncomputable def rankTwoProjector : Operator 3 :=
  1 - outerProduct rejectedVector

private theorem rank_two_projector : IsOrthogonalProjector rankTwoProjector :=
  isOrthogonalProjector_compl (isOrthogonalProjector_outerProduct rejected_vector_normalized)

private theorem rank_two_ne_zero : rankTwoProjector ≠ 0 := by
  intro h
  have he := congrArg (fun A : Operator 3 => A 2 2) h
  change (1 : ℂ) - 0 * star (0 : ℂ) = 0 at he
  norm_num at he

private theorem rank_two_ne_one : rankTwoProjector ≠ 1 := by
  intro h
  have he := congrArg (fun A : Operator 3 => (A 0 0).re) h
  norm_num [rankTwoProjector, Matrix.one_apply, outerProduct, rejectedVector,
    Complex.star_def, map_ofNat ] at he

-- The accepted projector has an actual nonzero complex off-diagonal entry.
example : (rankTwoProjector 0 1).im = (12 / 25 : ℝ) := by
  norm_num [rankTwoProjector, Matrix.one_apply, outerProduct, rejectedVector,
    Complex.star_def, map_ofNat ]

example : rankTwoProjector 0 1 ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  norm_num [rankTwoProjector, Matrix.one_apply, outerProduct, rejectedVector,
    Complex.star_def, map_ofNat ] at he

private noncomputable def rejectedPreparation : Operator 3 :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare rejectedVector 0

private noncomputable def acceptedDiagonal : Operator 3 :=
  1 - outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))

private theorem rejected_preparation_unitary :
    rejectedPreparation ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary rejectedVector 0 rejected_vector_normalized

private theorem rejected_preparation_image :
    ApplyGate rejectedPreparation (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) = rejectedVector :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket rejectedVector 0

private theorem rank_two_conjugation :
    rankTwoProjector = rejectedPreparation * acceptedDiagonal *
      rejectedPreparation.conjTranspose := by
  have hinner (x : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
      Qatlib.Foundations.PureStateMath.Inner rejectedVector (ApplyGate rejectedPreparation x) = Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket 0) x := by
    calc
      _ = Qatlib.Foundations.PureStateMath.Inner (ApplyGate rejectedPreparation (Qatlib.Foundations.PureStateMath.Ket 0))
          (ApplyGate rejectedPreparation x) := by rw [rejected_preparation_image]
      _ = _ := inner_applyGate rejected_preparation_unitary (Qatlib.Foundations.PureStateMath.Ket 0) x
  have hPQ : rankTwoProjector * rejectedPreparation =
      rejectedPreparation * acceptedDiagonal := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have he : rankTwoProjector *ᵥ (rejectedPreparation *ᵥ x) =
        rejectedPreparation *ᵥ (acceptedDiagonal *ᵥ x) := by
      simp only [rankTwoProjector, acceptedDiagonal, Matrix.sub_mulVec,
        Matrix.one_mulVec, outerProduct_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
      change rejectedPreparation *ᵥ x -
          (Qatlib.Foundations.PureStateMath.Inner rejectedVector (ApplyGate rejectedPreparation x)) • rejectedVector =
        rejectedPreparation *ᵥ x -
          (Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket 0) x) • ApplyGate rejectedPreparation (Qatlib.Foundations.PureStateMath.Ket 0)
      rw [hinner, rejected_preparation_image]
    simpa only [Matrix.mulVec_mulVec] using he
  have hQQ : rejectedPreparation * rejectedPreparation.conjTranspose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp rejected_preparation_unitary
  calc
    _ = rankTwoProjector * (rejectedPreparation * rejectedPreparation.conjTranspose) := by
      rw [hQQ, Matrix.mul_one]
    _ = (rankTwoProjector * rejectedPreparation) * rejectedPreparation.conjTranspose :=
      (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [hPQ]

private theorem accepted_diagonal_rank : Matrix.rank acceptedDiagonal = 2 := by
  have hD : acceptedDiagonal = Matrix.diagonal
      (fun i : Fin 3 => if i = 0 then (0 : ℂ) else 1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;>
        simp [acceptedDiagonal, outerProduct, Qatlib.Foundations.PureStateMath.Ket,
          hi]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp_all [acceptedDiagonal, outerProduct, Qatlib.Foundations.PureStateMath.Ket,
          ]
  rw [hD, Matrix.rank_diagonal]
  calc
    _ = Fintype.card {i : Fin 3 // i ≠ 0} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro i
      by_cases hi : i = 0 <;> simp [hi]
    _ = 2 := by simp [Fintype.card_subtype_compl]

-- Independently establish rank two; the producer is not used to justify it.
private theorem rank_two_rank : Matrix.rank rankTwoProjector = 2 := by
  have hdet : IsUnit rejectedPreparation.det :=
    Matrix.UnitaryGroup.det_isUnit ⟨rejectedPreparation, rejected_preparation_unitary⟩
  have hdet' : IsUnit rejectedPreparation.conjTranspose.det :=
    Matrix.UnitaryGroup.det_isUnit
      ⟨rejectedPreparation.conjTranspose, Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary rejected_preparation_unitary⟩
  rw [rank_two_conjugation,
    Matrix.rank_mul_eq_left_of_isUnit_det rejectedPreparation.conjTranspose
      (rejectedPreparation * acceptedDiagonal) hdet',
    Matrix.rank_mul_eq_right_of_isUnit_det rejectedPreparation acceptedDiagonal hdet,
    accepted_diagonal_rank]

example : IsOrthogonalProjector rankTwoProjector ∧ rankTwoProjector ≠ 0 ∧
    rankTwoProjector ≠ 1 ∧ Matrix.rank rankTwoProjector = 2 :=
  ⟨rank_two_projector, rank_two_ne_zero, rank_two_ne_one, rank_two_rank⟩

private theorem rank_two_poisson_basis (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∃ (e : (Fin 2 ⊕ Fin 1) ≃ Fin 3) (W : Operator 3),
      W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      rankTwoProjector * W = W * poissonBlockGate e (poissonOffsetProjector 1 m) := by
  obtain ⟨n, r, e, W, hn, hW, hPW, hdim, hrank⟩ :=
    poisson_projector_block_basis rankTwoProjector rank_two_projector rank_two_ne_zero
      rank_two_ne_one m hm0 hm1
  rw [rank_two_rank] at hrank
  have hr : r = 1 := by omega
  have hnn : n = 1 := by omega
  subst n
  subst r
  exact ⟨e, W, hW, hPW⟩

-- These consume rank two with an actual one-dimensional accepted dormant block.
example : ∃ (e : (Fin 2 ⊕ Fin 1) ≃ Fin 3) (W : Operator 3),
    W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    rankTwoProjector * W = W * poissonBlockGate e (poissonOffsetProjector 1 0) :=
  rank_two_poisson_basis 0 (by norm_num) (by norm_num)

example : ∃ (e : (Fin 2 ⊕ Fin 1) ≃ Fin 3) (W : Operator 3),
    W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    rankTwoProjector * W = W * poissonBlockGate e (poissonOffsetProjector 1 1) :=
  rank_two_poisson_basis 1 (by norm_num) (by norm_num)

example : ∃ (e : (Fin 2 ⊕ Fin 1) ≃ Fin 3) (W : Operator 3),
    W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    rankTwoProjector * W = W * poissonBlockGate e (poissonOffsetProjector 1 (1 / 2)) :=
  rank_two_poisson_basis (1 / 2) (by norm_num) (by norm_num)

-- Neither excluded projector can satisfy even the exact proposed conclusion.
example (d : ℕ) (m : ℝ) :
    ¬ ∃ (n r : ℕ) (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d) (W : Operator d),
      0 < n ∧ W ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (0 : Operator d) * W = W * poissonBlockGate e (poissonOffsetProjector n m) ∧
      d = n + 1 + r ∧ Matrix.rank (0 : Operator d) = r + 1 := by
  rintro ⟨n, r, e, W, hn, hW, hPW, hdim, hrank⟩
  simp only [Matrix.rank_zero] at hrank
  omega

example (d : ℕ) (m : ℝ) :
    ¬ ∃ (n r : ℕ) (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d) (W : Operator d),
      0 < n ∧ W ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (1 : Operator d) * W = W * poissonBlockGate e (poissonOffsetProjector n m) ∧
      d = n + 1 + r ∧ Matrix.rank (1 : Operator d) = r + 1 := by
  rintro ⟨n, r, e, W, hn, hW, hPW, hdim, hrank⟩
  simp only [Matrix.rank_one, Fintype.card_fin] at hrank
  omega

#print axioms poisson_projector_spectral_basis
#print axioms poisson_projector_reference_basis
#print axioms poisson_projector_block_basis
#print axioms rejected_vector_normalized
#print axioms rank_two_conjugation
#print axioms rank_two_rank
#print axioms rank_two_poisson_basis

end Qatlib.Tests.PoissonProjectorBasisRegression

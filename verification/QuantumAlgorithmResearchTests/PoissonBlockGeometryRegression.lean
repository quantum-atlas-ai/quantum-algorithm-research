import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockGeometry
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Independent contracts and actual higher-rank block consumers

All seven full contracts are bound independently below. The concrete full space
is `Fin 3`, with one reference, one phase, and one dormant accepted coordinate.
The target has rank two at the tested endpoint; interior offsets also have
actual nonzero reference mass and complex coherent projected output.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonBlockGeometryRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

@[simp] private theorem block_fin_cases_one {A : Type*} (x : A) (f : Fin 1 → A) :
    Fin.cases x f (1 : Fin 2) = f 0 := rfl

-- Independent complete expectations, including arbitrary finite original bases.
example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) (A B : Operator (n + 1)) :
    poissonBlockGate e (A * B) = poissonBlockGate e A * poissonBlockGate e B :=
  poisson_block_gate_mul e A B

example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) (A : Operator (n + 1))
    (hA : A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    poissonBlockGate e A ∈ Matrix.unitaryGroup I ℂ :=
  poisson_block_gate_unitary e A hA

example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    branchMass (poissonBlockState e x) = branchMass x :=
  poisson_block_state_mass e x

example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) (A : Operator (n + 1))
    (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    ApplyGate (poissonBlockGate e A) (poissonBlockState e x) =
      poissonBlockState e (ApplyGate A x) :=
  poisson_block_gate_apply e A x

example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (v : Qatlib.Foundations.PureStateMath.QState I) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    poissonBlockPreparation e m v ∈ Matrix.unitaryGroup I ℂ ∧
      ApplyGate (poissonBlockPreparation e m v) v =
        poissonBlockState e (poissonOffsetAnchor n m) :=
  poisson_block_preparation e hn m hm0 hm1 v hv

example {n r d s : ℕ} (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d)
    (z : Fin s → ℂ) (w : Fin n → Fin s) :
    poissonBlockGate e (poissonSelectedPhase (poissonOffsetSelector n) z w) =
      poissonSelectedPhase (poissonBlockSelector e) z w :=
  poisson_block_selected_phase e z w

example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) (hn : 0 < n)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (v : Qatlib.Foundations.PureStateMath.QState I) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (z : Fin n → ℂ) :
    poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n m)) v
        (poissonBlockGate e (poissonOffsetDiagonal z) * poissonBlockPreparation e m v) =
      ‖(m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))‖ :=
  poisson_block_amplitude e hn m hm0 hm1 v hv z

private def threeBasis : (Fin 2 ⊕ Fin 1) ≃ Fin 3 := finSumFinEquiv

private def reference : Fin 3 := threeBasis (.inl 0)
private def phase : Fin 3 := threeBasis (.inl (0 : Fin 1).succ)
private def dormant : Fin 3 := threeBasis (.inr 0)

example : reference ≠ phase ∧ phase ≠ dormant ∧ reference ≠ dormant := by
  simp [reference, phase, dormant, threeBasis.injective.eq_iff]

example : poissonBlockSelector threeBasis reference = none ∧
    poissonBlockSelector threeBasis phase = some (0 : Fin 1) ∧
    poissonBlockSelector threeBasis dormant = none := by
  simp [poissonBlockSelector, reference, phase, dormant, poissonOffsetSelector]

example (z : Fin 1 → ℂ) :
    poissonBlockGate threeBasis (poissonOffsetDiagonal z) reference reference = 1 ∧
    poissonBlockGate threeBasis (poissonOffsetDiagonal z) phase phase = z 0 ∧
    poissonBlockGate threeBasis (poissonOffsetDiagonal z) dormant dormant = 1 ∧
    poissonBlockGate threeBasis (poissonOffsetDiagonal z) reference dormant = 0 ∧
    poissonBlockGate threeBasis (poissonOffsetDiagonal z) dormant phase = 0 := by
  simp [poissonBlockGate, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    reference, phase, dormant, poissonOffsetDiagonal]

example : poissonBlockState threeBasis (poissonOffsetAnchor 1 (1 / 2)) reference =
      (Real.sqrt (1 / 2) : ℂ) ∧
    poissonBlockState threeBasis (poissonOffsetAnchor 1 (1 / 2)) phase =
      (Real.sqrt (1 / 2) : ℂ) ∧
    poissonBlockState threeBasis (poissonOffsetAnchor 1 (1 / 2)) dormant = 0 := by
  norm_num [poissonBlockState, relabelState, Function.comp_def, reference, phase, dormant,
    poissonOffsetAnchor]

example : poissonBlockGate threeBasis (poissonOffsetProjector 1 (1 / 2))
      reference reference = (1 / 2 : ℂ) ∧
    poissonBlockGate threeBasis (poissonOffsetProjector 1 (1 / 2)) dormant dormant = 1 ∧
    poissonBlockGate threeBasis (poissonOffsetProjector 1 (1 / 2)) reference dormant = 0 := by
  simp only [poissonBlockGate, relabelGate, Matrix.reindex_apply,
    Matrix.submatrix_apply, reference, dormant, Equiv.symm_apply_apply]
  change poissonOffsetProjector 1 (1/2) 0 0 = (1/2 : ℂ) ∧ (1 : ℂ) = 1 ∧ (0 : ℂ) = 0
  exact ⟨by simpa using poisson_offset_projector_reference 1 (1/2) (by norm_num), rfl, rfl⟩

-- The actual target accepts the dormant direction for every active block.
private theorem dormant_fixed (A : Operator 2) :
    ApplyGate (poissonBlockGate threeBasis A) (Qatlib.Foundations.PureStateMath.Ket dormant) = Qatlib.Foundations.PureStateMath.Ket dormant := by
  have hk : Qatlib.Foundations.PureStateMath.Ket dormant = relabelState threeBasis
      (Qatlib.Foundations.PureStateMath.Ket (Sum.inr (0 : Fin 1) : Fin 2 ⊕ Fin 1)) := by
    funext i
    obtain ⟨i, rfl⟩ := threeBasis.surjective i
    simp [Qatlib.Foundations.PureStateMath.Ket, dormant, relabelState, threeBasis.injective.eq_iff]
  rw [hk, poissonBlockGate, applyGate_relabelGate]
  apply congrArg (relabelState threeBasis)
  funext i
  cases i <;>
    simp [ApplyGate, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket]

example : ApplyGate (poissonBlockGate threeBasis (poissonOffsetProjector 1 (1 / 2)))
    (Qatlib.Foundations.PureStateMath.Ket dormant) = Qatlib.Foundations.PureStateMath.Ket dormant := dormant_fixed _

example : ApplyGate (poissonBlockGate threeBasis (poissonOffsetDiagonal (fun _ => Complex.I)))
    (Qatlib.Foundations.PureStateMath.Ket dormant) = Qatlib.Foundations.PureStateMath.Ket dormant := dormant_fixed _

-- Rank two is checked on a full-space target, rather than on the active block.
private theorem endpoint_diagonal :
    poissonBlockGate threeBasis (poissonOffsetProjector 1 1) =
      Matrix.diagonal (fun i : Fin 3 => if i = phase then 0 else 1) := by
  ext i j
  obtain ⟨i, rfl⟩ := threeBasis.surjective i
  obtain ⟨j, rfl⟩ := threeBasis.surjective j
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      refine Fin.cases ?_ (fun a => ?_) a
      · refine Fin.cases ?_ (fun b => ?_) b
        · simp [poissonBlockGate, relabelGate, Matrix.reindex_apply,
            Matrix.submatrix_apply, poissonOffsetProjector, outerProduct,
            poissonOffsetAnchor, phase, threeBasis.injective.eq_iff]
        · have hb : b = 0 := Subsingleton.elim _ _
          subst b
          simp [poissonBlockGate, relabelGate, Matrix.reindex_apply,
            Matrix.submatrix_apply, poissonOffsetProjector, outerProduct,
            poissonOffsetAnchor, phase, threeBasis.injective.eq_iff]
      · have ha : a = 0 := Subsingleton.elim _ _
        subst a
        refine Fin.cases ?_ (fun b => ?_) b
        · simp [poissonBlockGate, relabelGate, Matrix.reindex_apply,
            Matrix.submatrix_apply, poissonOffsetProjector, outerProduct,
            poissonOffsetAnchor, phase, threeBasis.injective.eq_iff]
        · have hb : b = 0 := Subsingleton.elim _ _
          subst b
          simp [poissonBlockGate, relabelGate, Matrix.reindex_apply,
            Matrix.submatrix_apply, poissonOffsetProjector, outerProduct,
            poissonOffsetAnchor, phase]
    | inr b =>
      simp [poissonBlockGate, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
        phase, threeBasis.injective.eq_iff]
  | inr a =>
    cases j <;>
      simp [poissonBlockGate, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply, Matrix.one_apply, phase, threeBasis.injective.eq_iff]

example : Matrix.rank (poissonBlockGate threeBasis (poissonOffsetProjector 1 1)) = 2 := by
  rw [endpoint_diagonal, Matrix.rank_diagonal]
  have hw (i : Fin 3) : (if i = phase then (0 : ℂ) else 1) ≠ 0 ↔ i ≠ phase := by
    by_cases hi : i = phase <;> simp [hi]
  simp_rw [hw]
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

-- Preparing from a dormant input also exercises genuinely full-space preparation.
example : poissonBlockPreparation threeBasis (1 / 2) (Qatlib.Foundations.PureStateMath.Ket dormant) ∈
      Matrix.unitaryGroup (Fin 3) ℂ ∧
    ApplyGate (poissonBlockPreparation threeBasis (1 / 2) (Qatlib.Foundations.PureStateMath.Ket dormant)) (Qatlib.Foundations.PureStateMath.Ket dormant) =
      poissonBlockState threeBasis (poissonOffsetAnchor 1 (1 / 2)) :=
  poisson_block_preparation threeBasis (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    (Qatlib.Foundations.PureStateMath.Ket dormant) (normalized_ket dormant)

example : poissonBlockGate threeBasis (poissonOffsetDiagonal (fun _ => Complex.I)) ∈
    Matrix.unitaryGroup (Fin 3) ℂ :=
  poisson_block_gate_unitary threeBasis _
    (poisson_offset_diagonal_unitary 1 (fun _ => Complex.I) (by intro j; simp))

example : ApplyGate (poissonBlockGate threeBasis (poissonOffsetProjector 1 (1 / 2)))
      (ApplyGate (poissonBlockGate threeBasis (poissonOffsetDiagonal (fun _ => Complex.I)) *
        poissonBlockPreparation threeBasis (1 / 2) (Qatlib.Foundations.PureStateMath.Ket dormant)) (Qatlib.Foundations.PureStateMath.Ket dormant)) =
    poissonBlockState threeBasis
      ((1 / 2 + Complex.I / 2 : ℂ) • poissonOffsetAnchor 1 (1 / 2)) := by
  rw [applyGate_mul,
    (poisson_block_preparation threeBasis (by norm_num) (1 / 2) (by norm_num)
      (by norm_num) (Qatlib.Foundations.PureStateMath.Ket dormant) (normalized_ket dormant)).2,
    poisson_block_gate_apply, poisson_block_gate_apply]
  change poissonBlockState threeBasis (outerProduct (poissonOffsetAnchor 1 (1 / 2)) *ᵥ
    (ApplyGate (poissonOffsetDiagonal (fun _ => Complex.I)) (poissonOffsetAnchor 1 (1 / 2)))) = _
  rw [outerProduct_mulVec, poisson_offset_overlap 1 (1 / 2) (by norm_num) (by norm_num)]
  congr 2
  norm_num [Fin.sum_univ_succ]
  ring

example : poissonBlockAmplitude
      (poissonBlockGate threeBasis (poissonOffsetProjector 1 (1 / 2))) (Qatlib.Foundations.PureStateMath.Ket dormant)
      (poissonBlockGate threeBasis (poissonOffsetDiagonal (fun _ => Complex.I)) *
        poissonBlockPreparation threeBasis (1 / 2) (Qatlib.Foundations.PureStateMath.Ket dormant)) =
    ‖(1 / 2 + Complex.I / 2 : ℂ)‖ := by
  rw [poisson_block_amplitude threeBasis (by norm_num) (1 / 2) (by norm_num)
    (by norm_num) (Qatlib.Foundations.PureStateMath.Ket dormant) (normalized_ket dormant) (fun _ => Complex.I)]
  congr 1
  norm_num [Fin.sum_univ_succ]
  ring

-- Nonunit phases are permitted in the algebraic amplitude contract.
example : poissonBlockAmplitude
      (poissonBlockGate threeBasis (poissonOffsetProjector 1 (4 / 9))) (Qatlib.Foundations.PureStateMath.Ket dormant)
      (poissonBlockGate threeBasis (poissonOffsetDiagonal (fun _ => 0)) *
        poissonBlockPreparation threeBasis (4 / 9) (Qatlib.Foundations.PureStateMath.Ket dormant)) = (4 / 9 : ℝ) := by
  rw [poisson_block_amplitude threeBasis (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) (Qatlib.Foundations.PureStateMath.Ket dormant) (normalized_ket dormant) (fun _ => 0)]
  simp only [Finset.sum_const_zero, zero_div, mul_zero, add_zero]
  rw [Complex.norm_real, Real.norm_eq_abs]
  norm_num

-- Destructive interference in the same rank-two family gives amplitude 1/9.
example : poissonBlockAmplitude
      (poissonBlockGate threeBasis (poissonOffsetProjector 1 (4 / 9))) (Qatlib.Foundations.PureStateMath.Ket dormant)
      (poissonBlockGate threeBasis (poissonOffsetDiagonal (fun _ => (-1 : ℂ))) *
        poissonBlockPreparation threeBasis (4 / 9) (Qatlib.Foundations.PureStateMath.Ket dormant)) = (1 / 9 : ℝ) := by
  rw [poisson_block_amplitude threeBasis (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) (Qatlib.Foundations.PureStateMath.Ket dormant) (normalized_ket dormant) (fun _ => -1)]
  have hc : ((4 / 9 : ℝ) : ℂ) + (1 - (4 / 9 : ℝ) : ℂ) *
      ((∑ _j : Fin 1, (-1 : ℂ)) / (1 : ℂ)) = ((-1 / 9 : ℝ) : ℂ) := by
    norm_num [Fin.sum_univ_succ, Complex.ext_iff]
  rw [Nat.cast_one, hc, Complex.norm_real, Real.norm_eq_abs]
  norm_num

private noncomputable def unnormalized : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  Fin.cases (2 : ℂ) (fun _ => Complex.I)

example : branchMass (poissonBlockState threeBasis unnormalized) = 5 := by
  rw [poisson_block_state_mass]
  norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, unnormalized, Fin.sum_univ_succ]

example (A : Operator 2) :
    ApplyGate (poissonBlockGate threeBasis A) (poissonBlockState threeBasis unnormalized) =
      poissonBlockState threeBasis (ApplyGate A unnormalized) :=
  poisson_block_gate_apply threeBasis A unnormalized

example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) :
    branchMass (poissonBlockState e (0 : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1)))) = 0 := by
  rw [poisson_block_state_mass]
  simp [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

example {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ I) (A : Operator (n + 1)) :
    ApplyGate (poissonBlockGate e A) (poissonBlockState e (0 : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1)))) =
      poissonBlockState e 0 := by
  rw [poisson_block_gate_apply]
  simp [ApplyGate]

private def noDormantBasis (n : ℕ) : (Fin (n + 1) ⊕ Fin 0) ≃ Fin (n + 1) :=
  finSumFinEquiv

example (n : ℕ) (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    branchMass (poissonBlockState (noDormantBasis n) x) = branchMass x :=
  poisson_block_state_mass (noDormantBasis n) x

example (n : ℕ) (A B : Operator (n + 1)) :
    poissonBlockGate (noDormantBasis n) (A * B) =
      poissonBlockGate (noDormantBasis n) A * poissonBlockGate (noDormantBasis n) B :=
  poisson_block_gate_mul (noDormantBasis n) A B

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (z : Fin n → ℂ) :
    poissonBlockAmplitude (poissonBlockGate (noDormantBasis n) (poissonOffsetProjector n m)) v
      (poissonBlockGate (noDormantBasis n) (poissonOffsetDiagonal z) *
        poissonBlockPreparation (noDormantBasis n) m v) =
      ‖(m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))‖ :=
  poisson_block_amplitude (noDormantBasis n) hn m hm0 hm1 v hv z

#print axioms poisson_block_gate_mul
#print axioms poisson_block_gate_unitary
#print axioms poisson_block_state_mass
#print axioms poisson_block_gate_apply
#print axioms poisson_block_preparation
#print axioms poisson_block_selected_phase
#print axioms poisson_block_amplitude

end Qatlib.Tests.PoissonBlockGeometryRegression

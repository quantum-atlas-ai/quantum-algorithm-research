module

public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.NormalizedTargetPrecision
public import Qatlib.Papers.Clifford3Des15.MainResults.Vocabulary
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Concepts.ChannelTheory.TwirlChannel
import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
import Qatlib.Foundations.PureStateMath.Tensor
import Mathlib.Tactic.Ring

/-!
# Tensor-square moments determine a paid instrument twirl

The same unitary is used before the supplied instrument and inverted
after it. A reshuffling of the input and output indices relates each
coarse flag to the forward tensor-square moments of the ensemble.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChannelTheory.TwirlChannel
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Clifford3Des15.MainResults
open scoped BigOperators

/-- Use the tensor-product basis to expose the balanced fourth moments
of a finite unitary ensemble as an averaged conjugation. -/
@[expose] public noncomputable def ensembleSquareAverage {J : Type} [Fintype J] {D : ℕ}
    (E : Ensemble J D) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  ∑ s : J, (E.wt s : ℂ) • (TensorGate (E.op s) (E.op s) * X * (TensorGate (E.op s) (E.op s))ᴴ)

/-- The corrected operation for one chosen unitary. -/
@[expose] public noncomputable def ensembleSandwichBranch {D : ℕ}
    (U : Operator D) (T : Operator D →ₗ[ℂ] Operator D) : Operator D →ₗ[ℂ] Operator D :=
  (conjBranch Uᴴ).comp (T.comp (conjBranch U))

/-- The weighted average obtained by forgetting the shared unitary label. -/
@[expose] public noncomputable def ensembleSandwichTwirl {J : Type} [Fintype J] {D : ℕ}
    (E : Ensemble J D) (T : Operator D →ₗ[ℂ] Operator D) : Operator D →ₗ[ℂ] Operator D :=
  ∑ s : J, (E.wt s : ℂ) • ensembleSandwichBranch (E.op s) T

private theorem conjugated_single_entry {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (c d a b : I) :
    (U * Matrix.single c d (1 : ℂ) * Uᴴ : Matrix I I ℂ) a b = U a c * star (U b d) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · simp only [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro x _ hx
    rw [Matrix.mul_single_apply_of_ne 1 c d a x hx, zero_mul]
  · simp

/-- The balanced four-entry moment is the corresponding tensor-square
matrix-unit probe of the supplied physical ensemble. -/
public theorem ensemble_square_probe {J : Type} [Fintype J] {D : ℕ} (E : Ensemble J D)
    (c d a b i j k l : Fin D) :
    ensembleSquareAverage E (Matrix.single (c, b) (d, a) 1) (k, j) (l, i) =
      ∑ s : J, (E.wt s : ℂ) *
        ((E.op s k c * E.op s j b) * star (E.op s l d * E.op s i a)) := by
  simp only [ensembleSquareAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjugated_single_entry, tensorGate_apply]

private theorem sandwich_matrix_unit_entry {D : ℕ} (U : Operator D)
    (T : Operator D →ₗ[ℂ] Operator D) (c d a b : Fin D) :
    ensembleSandwichBranch U T (matrixUnit c d) a b =
      ∑ ij : Fin D × Fin D, ∑ kl : Fin D × Fin D,
        ((U kl.1 c * U ij.2 b) * star (U kl.2 d * U ij.1 a)) *
          ChoiMatrix T (kl.1, ij.1) (kl.2, ij.2) := by
  let X := U * matrixUnit c d * Uᴴ
  have hT (i j : Fin D) :
      T X i j = ∑ k : Fin D, ∑ l : Fin D,
        (U k c * star (U l d)) * ChoiMatrix T (k, i) (l, j) := by
    rw [apply_eq_choiSum]
    simp only [X, matrixUnit, conjugated_single_entry]
  simp only [ensembleSandwichBranch, LinearMap.comp_apply, conjBranch_apply,
    Matrix.conjTranspose_conjTranspose]
  change (Uᴴ * T X * U) a b = _
  calc
    _ = ∑ i : Fin D, ∑ j : Fin D, star (U i a) * (T X i j * U j b) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    _ = _ := by
      simp only [hT, Fintype.sum_prod_type, star_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- A single tensor-square matrix-unit probe determines the entire
reshuffled contraction for the specified Choi entry. -/
public theorem ensemble_sandwich_choi_from_square {J : Type} [Fintype J] {D : ℕ}
    (E : Ensemble J D) (T : Operator D →ₗ[ℂ] Operator D) (c d a b : Fin D) :
    ChoiMatrix (ensembleSandwichTwirl E T) (c, a) (d, b) =
      ∑ ij : Fin D × Fin D, ∑ kl : Fin D × Fin D,
        ensembleSquareAverage E (Matrix.single (c, b) (d, a) 1) (kl.1, ij.2) (kl.2, ij.1) *
          ChoiMatrix T (kl.1, ij.1) (kl.2, ij.2) := by
  change ensembleSandwichTwirl E T (matrixUnit c d) a b = _
  simp only [ensembleSandwichTwirl, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sandwich_matrix_unit_entry]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro kl _
  rw [ensemble_square_probe, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Equal tensor-square averages give equal complete operations for every
supplied branch, including non-Hermitian linear inputs. -/
public theorem ensemble_twirl_eq_of_square {J K : Type} [Fintype J] [Fintype K] {D : ℕ}
    (E : Ensemble J D) (F : Ensemble K D)
    (h : ∀ x y : Fin D × Fin D,
      ensembleSquareAverage E (Matrix.single x y 1) = ensembleSquareAverage F (Matrix.single x y 1))
    (T : Operator D →ₗ[ℂ] Operator D) :
    ensembleSandwichTwirl E T = ensembleSandwichTwirl F T := by
  have hChoi : ChoiMatrix (ensembleSandwichTwirl E T) = ChoiMatrix (ensembleSandwichTwirl F T) := by
    apply Matrix.ext
    rintro ⟨c, a⟩ ⟨d, b⟩
    rw [ensemble_sandwich_choi_from_square, ensemble_sandwich_choi_from_square]
    simp_rw [h]
  apply LinearMap.ext
  intro A
  apply Matrix.ext
  intro a b
  rw [apply_eq_choiSum, apply_eq_choiSum, hChoi]

/-- Draw a weighted unitary, run one call to the original instrument
between that unitary and its inverse, and retain the original flag. -/
@[expose] public noncomputable def ensembleSandwichInstrument {J O : Type}
    [Fintype J] [Fintype O] [DecidableEq O] {D : ℕ}
    (E : Ensemble J D) (I : Instrument O D D) : Instrument O D D :=
  let fine : Instrument (J × O) D D := Instrument.ofBranches
    (fun z => (E.wt z.1 : ℂ) • ensembleSandwichBranch (E.op z.1) (I.branch z.2))
    (fun z => completelyPositive_real_smul
      ((completelyPositive_conjBranch (E.op z.1)ᴴ).comp
        ((I.cp z.2).comp (completelyPositive_conjBranch (E.op z.1)))) (E.wt_nonneg z.1))
    (by
      intro A
      have ht (s : J) :
          (∑ o : O, Matrix.trace (ensembleSandwichBranch (E.op s) (I.branch o) A)) =
            Matrix.trace A := by
        have hU : E.op s ∈ Matrix.unitaryGroup (Fin D) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
          exact (E.op_unitary s).1
        simp only [ensembleSandwichBranch, LinearMap.comp_apply,
          trace_conjBranch_unitary _ (adjoint_unitary hU)]
        rw [← Matrix.trace_sum, I.total, trace_conjBranch_unitary _ hU]
      calc
        _ = ∑ s : J, (E.wt s : ℂ) *
            ∑ o : O, Matrix.trace (ensembleSandwichBranch (E.op s) (I.branch o) A) := by
          simp only [Fintype.sum_prod_type, LinearMap.smul_apply, Matrix.trace_sum,
            Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
        _ = _ := by
          simp only [ht]
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, E.wt_sum_one, Complex.ofReal_one, one_mul])
  fine.coarsen Prod.snd

/-- Each sandwich fixes a commuting target, including the kernel of
a target that is singular on a spectral block. -/
public theorem ensemble_sandwich_commuting_target {D : ℕ}
    (U M : Operator D) (hU : IsUnitaryMatrix U) (hMU : Commute M U) :
    ensembleSandwichBranch U (conjBranch M) = conjBranch M := by
  simp only [ensembleSandwichBranch, conjBranch_comp]
  change conjBranch (Uᴴ * (M * U)) = conjBranch M
  rw [hMU.eq, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]

/-- Keeping only the original flag yields the weighted superoperator twirl. -/
public theorem ensemble_sandwich_instrument_branch {J O : Type} [Fintype J] [Fintype O]
    [DecidableEq O] {D : ℕ} (E : Ensemble J D) (I : Instrument O D D) (o : O) :
    (ensembleSandwichInstrument E I).branch o = ensembleSandwichTwirl E (I.branch o) := by
  classical
  change (∑ z ∈ Finset.univ.filter (fun z : J × O => z.2 = o),
    (E.wt z.1 : ℂ) • ensembleSandwichBranch (E.op z.1) (I.branch z.2)) = _
  simp [Finset.sum_filter, Fintype.sum_prod_type, ensembleSandwichTwirl]

/-- Replacing an ensemble by one with the same tensor-square moments
preserves each actual flag, and hence all reference-amplified outputs. -/
public theorem ensemble_instrument_flag_eq_of_square {J K O : Type} [Fintype J] [Fintype K]
    [Fintype O] [DecidableEq O] {D : ℕ} (E : Ensemble J D) (F : Ensemble K D)
    (h : ∀ x y : Fin D × Fin D,
      ensembleSquareAverage E (Matrix.single x y 1) = ensembleSquareAverage F (Matrix.single x y 1))
    (I : Instrument O D D) (o : O) :
    (ensembleSandwichInstrument E I).branch o = (ensembleSandwichInstrument F I).branch o := by
  rw [ensemble_sandwich_instrument_branch, ensemble_sandwich_instrument_branch]
  exact ensemble_twirl_eq_of_square E F h (I.branch o)

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

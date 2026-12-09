import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticInput
import Mathlib.LinearAlgebra.Matrix.IsDiag
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The actual chain is diagonal at zero transverse parameter, for every
real coupling. Every original recursive Suzuki position retains this
property, including the negatively scaled central blocks. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open Qatlib.Concepts.TensorRegisters.RegisterModel
open TrotterConnectedIsingResearch (edgeLeft edgeRight Z)
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem axisX_isDiag : axisX.IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [axisX, TrotterPauliResearch.iZ]

private theorem physicalZ_isDiag : Z.IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Z]

private theorem productMatrix_isDiag {N : ℕ}
    (As : Fin N → Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.LocalMatrix)
    (hAs : ∀ j, (As j).IsDiag) : (productMatrix As).IsDiag := by
  intro x y hxy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
  change (∏ i : Fin N, As i (x i) (y i)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hAs j hj)

private theorem slot_isDiag {N : ℕ} (j : Fin N)
    (A : Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.LocalMatrix) (hA : A.IsDiag) :
    (slot j A).IsDiag := by
  unfold slot
  apply productMatrix_isDiag
  intro k
  by_cases h : k = j
  · simpa only [if_pos h] using hA
  · simpa only [if_neg h] using
      (Matrix.isDiag_one : (1 : Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.LocalMatrix).IsDiag)

private theorem isDiag_mul {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.IsDiag) (hB : B.IsDiag) : (A*B).IsDiag := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, diagonal_mul_diagonal]
  exact isDiag_diagonal _

private theorem diagonal_commute {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.IsDiag) (hB : B.IsDiag) : Commute A B := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag]
  exact commute_diagonal _ _

private theorem local_zero_epsilon_isDiag (g : ℝ) :
    (localA 0 g).IsDiag ∧ (localB 0 g).IsDiag := by
  rw [localA_formula, localB_formula]
  simp only [zero_smul, add_zero]
  exact ⟨(axisX_isDiag.smul (1+g)).smul (1/2 : ℝ),
    (axisX_isDiag.smul (g-1)).smul (1/2 : ℝ)⟩

private theorem bond_isDiag {N : ℕ} (g : ℝ) (e : Fin (N-1)) :
    (bond g e).IsDiag := by
  exact ((isDiag_mul (slot_isDiag (edgeLeft e) Z physicalZ_isDiag)
    (slot_isDiag (edgeRight e) Z physicalZ_isDiag)).smul Complex.I).smul g

/-- Every actual source matrix is diagonal at epsilon zero. No assumption
on the coupling or source positions is introduced. -/
theorem input_zero_epsilon_isDiag (N : ℕ) (g : ℝ) :
    ∀ X ∈ input N 0 g, X.IsDiag := by
  intro X hX
  rcases List.mem_append.mp hX with h | h
  · change X ∈ (interleavedTags N (localA 0 g) (localB 0 g)).map
      (fun z => slot z.1 z.2) at h
    obtain ⟨⟨j,C⟩,hC,rfl⟩ := List.mem_map.mp h
    change (j,C) ∈ (List.finRange N).flatMap
      (fun i => [(i,localA 0 g),(i,localB 0 g)]) at hC
    obtain ⟨i,_,hp⟩ := List.mem_flatMap.mp hC
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    apply slot_isDiag
    rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (local_zero_epsilon_isDiag g).1
    · exact (local_zero_epsilon_isDiag g).2
  · obtain ⟨e,rfl⟩ := List.mem_ofFn.mp h
    exact bond_isDiag g e

/-- Pairwise commutation of the original zero-epsilon input, on the
original full spin register and for every real coupling. -/
theorem input_zero_epsilon_commute (N : ℕ) (g : ℝ)
    (X Y : RegisterMatrix N) (hX : X ∈ input N 0 g) (hY : Y ∈ input N 0 g) :
    Commute X Y :=
  diagonal_commute (input_zero_epsilon_isDiag N g X hX)
    (input_zero_epsilon_isDiag N g Y hY)

private theorem recursive_stages_isDiag {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (hhs : ∀ X ∈ hs, X.IsDiag) (k : ℕ) :
    ∀ X ∈ recursiveSuzukiGenerators hs k, X.IsDiag := by
  induction k with
  | zero =>
    intro X hX
    rcases List.mem_append.mp hX with h | h
    · obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp h
      exact (hhs Y hY).smul (1/2 : ℝ)
    · obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp h
      exact (hhs Y (List.mem_reverse.mp hY)).smul (1/2 : ℝ)
  | succ k ih =>
    have hscale (a : ℝ) (X : Matrix I I ℂ)
        (hX : X ∈ (recursiveSuzukiGenerators hs k).map (fun Y => a • Y)) : X.IsDiag := by
      obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hX
      exact (ih Y hY).smul a
    intro X hX
    simp only [recursiveSuzukiGenerators, List.mem_append, or_assoc] at hX
    rcases hX with h | h | h | h | h
    · exact hscale _ X h
    · exact hscale _ X h
    · exact hscale _ X h
    · exact hscale _ X h
    · exact hscale _ X h

/-- Every original stage at every Suzuki level is diagonal at epsilon
zero, with all repeated and negatively scaled positions retained. -/
theorem stage_zero_epsilon_isDiag (N k : ℕ) (g : ℝ) :
    ∀ X ∈ recursiveSuzukiGenerators (input N 0 g) k, X.IsDiag :=
  recursive_stages_isDiag (input N 0 g) (input_zero_epsilon_isDiag N g) k

theorem stage_zero_epsilon_commute (N k : ℕ) (g : ℝ)
    (X Y : RegisterMatrix N)
    (hX : X ∈ recursiveSuzukiGenerators (input N 0 g) k)
    (hY : Y ∈ recursiveSuzukiGenerators (input N 0 g) k) : Commute X Y :=
  diagonal_commute (stage_zero_epsilon_isDiag N k g X hX)
    (stage_zero_epsilon_isDiag N k g Y hY)

#print axioms input_zero_epsilon_isDiag
#print axioms input_zero_epsilon_commute
#print axioms stage_zero_epsilon_isDiag
#print axioms stage_zero_epsilon_commute
end TrotterNonquadraticResearch

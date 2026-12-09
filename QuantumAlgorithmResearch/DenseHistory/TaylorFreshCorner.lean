import Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPositivePower
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-!
Raw bank/data algebra for a later actual SELECT consumer. No finite paid word,
PREPARE weighting, oracle implementation, or caller-supplied corner law is
asserted here. The order is chronological: each new stage multiplies on the
left. V is arbitrary, and seed is an actual auxiliary basis label.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFreshCorner

open Matrix
open scoped Classical

/-- Actual finite stage indices retained by the active predicate. -/
def selectedSlots (K l : ℕ) : List (Fin K) :=
  (List.finRange K).filter (fun j => decide (j.val + 1 ≤ l ∧ l ≤ K))

@[simp] theorem selectedSlots_mem (K l : ℕ) (j : Fin K) :
    j ∈ selectedSlots K l ↔ j.val + 1 ≤ l ∧ l ≤ K := by
  simp [selectedSlots]

theorem selectedSlots_nodup (K l : ℕ) : (selectedSlots K l).Nodup :=
  (List.nodup_finRange K).filter _

theorem selectedSlots_length_of_le (K l : ℕ) (hl : l ≤ K) :
    (selectedSlots K l).length = l := by
  classical
  rw [← List.toFinset_card_of_nodup (selectedSlots_nodup K l)]
  have hc : (selectedSlots K l).toFinset.card =
      (Finset.univ : Finset (Fin l)).card := by
    apply Finset.card_bij
      (fun j hj => (⟨j.val, by
        have hm : j ∈ selectedSlots K l := List.mem_toFinset.mp hj
        have hb := (selectedSlots_mem K l j).mp hm
        omega⟩ : Fin l))
    · intro _ _
      exact Finset.mem_univ _
    · intro j _hj k _hk he
      exact Fin.ext (congrArg (fun z : Fin l => z.val) he)
    · intro i _hi
      let j : Fin K := ⟨i.val, lt_of_lt_of_le i.isLt hl⟩
      have hj : j ∈ (selectedSlots K l).toFinset := by
        apply List.mem_toFinset.mpr
        apply (selectedSlots_mem K l j).mpr
        exact ⟨by dsimp [j]; omega, hl⟩
      exact ⟨j, hj, Fin.ext rfl⟩
  simpa using hc

theorem selectedSlots_overflow (K l : ℕ) (hl : K < l) :
    selectedSlots K l = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  exact (not_le.mpr hl) ((selectedSlots_mem K l j).mp hj).2

theorem selectedSlots_length (K l : ℕ) :
    (selectedSlots K l).length = if l ≤ K then l else 0 := by
  by_cases hl : l ≤ K
  · simpa [hl] using selectedSlots_length_of_le K l hl
  · simp [selectedSlots_overflow K l (by omega), hl]

@[simp] theorem selectedSlots_zero (K : ℕ) : selectedSlots K 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  have h := ((selectedSlots_mem K 0 j).mp hj).1
  omega

@[simp] theorem selectedSlots_empty_bank (l : ℕ) : selectedSlots 0 l = [] := by
  simp [selectedSlots]

section Matrices

variable {B I : Type*} [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

/-- Full raw bank/data matrix, retaining every inactive stage as identity. -/
noncomputable def targetStageFold (K l : ℕ) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) :
    Matrix ((Fin K → B) × I) ((Fin K → B) × I) ℂ :=
  ((List.finRange K).map (fun j =>
    if j.val + 1 ≤ l ∧ l ≤ K then ζ • freshLift j V else 1)).foldl
      (fun acc W => W * acc) 1

private theorem fold_chronological_cons {X : Type*} [Fintype X] [DecidableEq X]
    (W : Matrix X X ℂ) (ws : List (Matrix X X ℂ)) :
    (W :: ws).foldl (fun acc T => T * acc) 1 =
      ws.foldl (fun acc T => T * acc) 1 * W := by
  simpa only [List.foldl_cons, Matrix.mul_one] using positiveMacro_fold_acc ws W

private theorem fold_if_filter {A X : Type*} [Fintype X] [DecidableEq X]
    (p : A → Prop) [DecidablePred p] (f : A → Matrix X X ℂ) (xs : List A)
    (U : Matrix X X ℂ) :
    (xs.map (fun x => if p x then f x else 1)).foldl (fun acc W => W * acc) U =
      ((xs.filter (fun x => decide (p x))).map f).foldl
        (fun acc W => W * acc) U := by
  induction xs generalizing U with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x
    · simpa [hx] using ih (f x * U)
    · simpa [hx] using ih U

/-- Remove only inactive identity factors; no order permutation is used. -/
theorem targetStageFold_eq_filtered (K l : ℕ) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) :
    targetStageFold K l ζ V =
      ((selectedSlots K l).map (fun j => ζ • freshLift j V)).foldl
        (fun acc W => W * acc) 1 := by
  exact fold_if_filter (fun j : Fin K => j.val + 1 ≤ l ∧ l ≤ K)
    (fun j => ζ • freshLift j V) (List.finRange K) 1

private theorem fresh_phase_fold {K : ℕ} (js : List (Fin K)) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) :
    (js.map (fun j => ζ • freshLift j V)).foldl (fun acc W => W * acc) 1 =
      ζ ^ js.length •
        (js.map (fun j => freshLift j V)).foldl (fun acc W => W * acc) 1 := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, fold_chronological_cons, List.length_cons]
    rw [ih]
    simp only [pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm ζ]

/-- Extract the actual number of active phase factors. No unit-modulus premise. -/
theorem targetStageFold_eq_phase (K l : ℕ) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) :
    targetStageFold K l ζ V = ζ ^ (selectedSlots K l).length •
      ((selectedSlots K l).map (fun j => freshLift j V)).foldl
        (fun acc W => W * acc) 1 := by
  rw [targetStageFold_eq_filtered]
  exact fresh_phase_fold (selectedSlots K l) ζ V

/-- The genuine uniform clean-bank corner is a power of the single-slot corner.
No positivity, unitarity, normalization, or supplied polynomial law is needed. -/
theorem targetStageFold_corner (K l : ℕ) (seed : B) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) :
    compress (encodingFiber (fun _ : Fin K => seed)) (targetStageFold K l ζ V)
      (encodingFiber (fun _ : Fin K => seed)) =
      ζ ^ (selectedSlots K l).length •
        (compress (encodingFiber seed) V (encodingFiber seed)) ^
          (selectedSlots K l).length := by
  rw [targetStageFold_eq_phase, compress_smul,
    fresh_product_corner (selectedSlots K l) (selectedSlots_nodup K l) seed V]

theorem targetStageFold_corner_of_le (K l : ℕ) (hl : l ≤ K) (seed : B) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) :
    compress (encodingFiber (fun _ : Fin K => seed)) (targetStageFold K l ζ V)
      (encodingFiber (fun _ : Fin K => seed)) =
      ζ ^ l • (compress (encodingFiber seed) V (encodingFiber seed)) ^ l := by
  rw [targetStageFold_corner, selectedSlots_length_of_le K l hl]

theorem targetStageFold_overflow (K l : ℕ) (hl : K < l) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) : targetStageFold K l ζ V = 1 := by
  rw [targetStageFold_eq_filtered, selectedSlots_overflow K l hl]
  rfl

theorem targetStageFold_corner_overflow (K l : ℕ) (hl : K < l) (seed : B) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) :
    compress (encodingFiber (fun _ : Fin K => seed)) (targetStageFold K l ζ V)
      (encodingFiber (fun _ : Fin K => seed)) = 1 := by
  rw [targetStageFold_corner, selectedSlots_overflow K l hl]
  simp

@[simp] theorem targetStageFold_zero (K : ℕ) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) : targetStageFold K 0 ζ V = 1 := by
  rw [targetStageFold_eq_filtered, selectedSlots_zero]
  rfl

@[simp] theorem targetStageFold_empty_bank (l : ℕ) (ζ : ℂ)
    (V : Matrix (B × I) (B × I) ℂ) : targetStageFold 0 l ζ V = 1 := by
  rw [targetStageFold_eq_filtered, selectedSlots_empty_bank]
  rfl

end Matrices

end QuantumAlgorithmResearch.DenseHistory.TaylorFreshCorner

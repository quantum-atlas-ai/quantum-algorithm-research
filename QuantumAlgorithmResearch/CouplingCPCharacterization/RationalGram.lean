import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDLSource
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
open Qatlib.Concepts.AdaptiveCP.BranchTrace
/-! # Computed positive-pivot columns and one common normalized Gram

Compression retains the positive pivots of the actual LDL in increasing
original index order. Its data remain rational. Real square roots specify
the ideal common Gram and normalized positive-probability columns; they
are not an executable finite-precision coordinate generator. The rational
radicands and their signs are derived for that next interface. The
positive-pivot count is not asserted to equal minimal matrix rank here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators

def positivePivots {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (0 < F.diagonal j))

theorem positivePivots_length {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) : (positivePivots F).length ≤ n := by
  simpa [positivePivots] using List.length_filter_le (fun j => decide (0 < F.diagonal j)) (List.finRange n)

theorem positivePivots_mem {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) (j : Fin n) :
    j ∈ positivePivots F ↔ 0 < F.diagonal j := by simp [positivePivots]

theorem positivePivots_ordered {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) :
    (positivePivots F).Pairwise (fun i j => i < j) :=
  (List.pairwise_lt_finRange n).filter _

theorem positivePivots_sum {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) (f : Fin n → ℝ)
    (hz : ∀ j, ¬0 < F.diagonal j → f j = 0) :
    ∑ j : Fin (positivePivots F).length, f ((positivePivots F).get j) = ∑ j, f j := by
  have hl (l : List (Fin n)) : ((l.filter (fun j => decide (0 < F.diagonal j))).map f).sum = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : 0 < F.diagonal a
      · simp [h,ih]
      · simp [h,ih,hz a h]
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ (positivePivots F).get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]
  rw [positivePivots,hl]
  simp [List.finRange,List.map_ofFn,List.sum_ofFn]

structure Compression (n : ℕ) where
  indices : List (Fin n)
  lower : Matrix (Fin n) (Fin indices.length) ℚ
  diagonal : Fin indices.length → ℚ

def compress {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) : Compression n :=
  let indices := positivePivots F
  { indices := indices
    lower := fun i j => F.lower i (indices.get j)
    diagonal := fun j => F.diagonal (indices.get j) }

noncomputable def gram {n : ℕ} (Q : Compression n) : Matrix (Fin n) (Fin Q.indices.length) ℝ :=
  fun i j => (Q.lower i j : ℝ) * Real.sqrt (Q.diagonal j : ℝ)

theorem compress_positive {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) (j : Fin (compress F).indices.length) :
    0 < (compress F).diagonal j := by
  exact (positivePivots_mem F _).mp (List.get_mem _ j)

theorem compress_gram {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) (hd : ∀ j, 0 ≤ F.diagonal j) :
    gram (compress F) * (gram (compress F))ᵀ = Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.factor F) := by
  ext i k
  rw [Matrix.mul_apply]
  change (∑ j : Fin (positivePivots F).length,
    ((F.lower i ((positivePivots F).get j) : ℝ) * Real.sqrt (F.diagonal ((positivePivots F).get j) : ℝ)) *
    ((F.lower k ((positivePivots F).get j) : ℝ) * Real.sqrt (F.diagonal ((positivePivots F).get j) : ℝ))) = _
  have hterm (j : Fin n) :
      ((F.lower i j : ℝ) * Real.sqrt (F.diagonal j : ℝ)) *
      ((F.lower k j : ℝ) * Real.sqrt (F.diagonal j : ℝ)) =
      (F.lower i j : ℝ) * (F.diagonal j : ℝ) * (F.lower k j : ℝ) := by
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ (F.diagonal j : ℝ) by exact_mod_cast hd j)
    calc
      _ = (F.lower i j : ℝ) *
        (Real.sqrt (F.diagonal j : ℝ) * Real.sqrt (F.diagonal j : ℝ)) * (F.lower k j : ℝ) := by ring
      _ = _ := by rw [hs]
  simp_rw [hterm]
  have hz (j : Fin n) (hj : ¬0 < F.diagonal j) :
      (F.lower i j : ℝ) * (F.diagonal j : ℝ) * (F.lower k j : ℝ) = 0 := by
    have hd0 : F.diagonal j = 0 := le_antisymm (le_of_not_gt hj) (hd j)
    simp [hd0]
  rw [positivePivots_sum F (fun j => (F.lower i j : ℝ) * (F.diagonal j : ℝ) * (F.lower k j : ℝ)) hz]
  change _ = (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.factor F i k : ℝ)
  rw [Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.factor_entry]
  simp

def sourceCompression (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) :
    Option (Compression (n*n)) := (sourceCompute n C).map compress

theorem sourceCompression_sound (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q) :
    Q.indices.length ≤ n*n ∧ (∀ j, 0 < Q.diagonal j) ∧
    gram Q * (gram Q)ᵀ = Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (sourceMatrix n C) := by
  cases hF : sourceCompute n C with
  | none => simp [sourceCompression,hF] at hQ
  | some F =>
    have he : compress F = Q := by simpa [sourceCompression,hF] using hQ
    subst Q
    obtain ⟨hEq,hd,_,_⟩ := sourceCompute_factor C F hF
    refine ⟨positivePivots_length F,compress_positive F,?_⟩
    rw [compress_gram F hd]
    exact congrArg Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix hEq

noncomputable def normalizedRow {m : ℕ} (Q : Compression m) (p : ℚ) (i : Fin m) :
    Fin Q.indices.length → ℝ := fun j => (Q.lower i j : ℝ) * Real.sqrt ((Q.diagonal j : ℝ)/(p : ℝ))

theorem normalizedRow_entry {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (i : Fin m) (j : Fin Q.indices.length) :
    normalizedRow Q p i j = gram Q i j / Real.sqrt (p : ℝ) := by
  have hj : (0 : ℝ) ≤ (Q.diagonal j : ℝ) := by exact_mod_cast hd j
  simp only [normalizedRow,gram,Real.sqrt_div hj]
  ring

theorem sourceCompression_orthonormal {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q)
    (a b x : Fin n) (ha : 0 < P a x) (hb : 0 < P b x) :
    ∑ j, normalizedRow Q (P a x) (finProdFinEquiv (a,x)) j *
      normalizedRow Q (P b x) (finProdFinEquiv (b,x)) j = if a = b then 1 else 0 := by
  obtain ⟨_,hd,hG⟩ := sourceCompression_sound n C Q hQ
  have hdot : (∑ j, gram Q (finProdFinEquiv (a,x)) j * gram Q (finProdFinEquiv (b,x)) j) =
      if a = b then (P a x : ℝ) else 0 := by
    have he := congrArg (fun A => A (finProdFinEquiv (a,x)) (finProdFinEquiv (b,x))) hG
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix,sourceMatrix_entry,hC,S.absorbing,← hP] using he
  simp_rw [normalizedRow_entry Q (fun j => le_of_lt (hd j)),div_mul_div_comm]
  rw [← Finset.sum_div,hdot]
  by_cases hab : a = b
  · subst b
    have hpa : (0 : ℝ) < (P a x : ℝ) := by exact_mod_cast ha
    rw [if_pos rfl,Real.mul_self_sqrt (le_of_lt hpa),div_self (ne_of_gt hpa),if_pos rfl]
  · simp [hab]
theorem sourceCompression_data (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q) :
    ∃ F, sourceCompute n C = some F ∧ Q = compress F := by
  cases hF : sourceCompute n C with
  | none => simp [sourceCompression,hF] at hQ
  | some F => exact ⟨F,rfl,by simpa [sourceCompression,hF] using hQ.symm⟩

theorem sourceCompression_cp_iff {n : ℕ} (S : General.CouplingSource (Fin n))
    (π : General.StationaryLaw S) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) :
    (∃ Q, sourceCompression n C = some Q) ↔ CompletelyPositive (General.weightedMap S π) := by
  rw [← sourceCompute_cp_iff S π C hC]
  constructor
  · rintro ⟨Q,hQ⟩
    obtain ⟨F,hF,_⟩ := sourceCompression_data n C Q hQ
    exact ⟨F,hF⟩
  · rintro ⟨F,hF⟩
    exact ⟨compress F,by simp [sourceCompression,hF]⟩

theorem sourceCompression_nonempty {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q) (x : Fin n) :
    0 < Q.indices.length := by
  by_contra hz
  have hzero : Q.indices.length = 0 := Nat.eq_zero_of_not_pos hz
  letI : IsEmpty (Fin Q.indices.length) := by rw [hzero]; infer_instance
  obtain ⟨_,_,hG⟩ := sourceCompression_sound n C Q hQ
  have hk (a : Fin n) : S.kernel a x = 0 := by
    have he := congrArg (fun A => A (finProdFinEquiv (a,x)) (finProdFinEquiv (a,x))) hG
    simpa [Matrix.mul_apply,Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix,sourceMatrix_entry,hC,S.absorbing] using he.symm
  have hs := S.stochastic x
  simp [hk] at hs

def normalizedRadicand {m : ℕ} (Q : Compression m) (p : ℚ) (i : Fin m)
    (j : Fin Q.indices.length) : ℚ := Q.lower i j ^ 2 * Q.diagonal j / p

theorem normalizedRow_sq {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (hp : 0 < p) (i : Fin m) (j : Fin Q.indices.length) :
    normalizedRow Q p i j ^ 2 = (normalizedRadicand Q p i j : ℝ) := by
  have hj : (0 : ℝ) ≤ (Q.diagonal j : ℝ) := by exact_mod_cast hd j
  have hpa : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simp only [normalizedRow,mul_pow,Real.sq_sqrt (div_nonneg hj (le_of_lt hpa)),normalizedRadicand]
  push_cast
  ring

theorem sourceCompression_radicand {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q)
    (a x : Fin n) (ha : 0 < P a x) (j : Fin Q.indices.length) :
    0 ≤ normalizedRadicand Q (P a x) (finProdFinEquiv (a,x)) j ∧
      normalizedRadicand Q (P a x) (finProdFinEquiv (a,x)) j ≤ 1 := by
  obtain ⟨_,hd,_⟩ := sourceCompression_sound n C Q hQ
  have hn : ∀ k, 0 ≤ Q.diagonal k := fun k => le_of_lt (hd k)
  have hunit : (∑ k, normalizedRow Q (P a x) (finProdFinEquiv (a,x)) k ^ 2) = 1 := by
    simpa [pow_two] using sourceCompression_orthonormal S C P hC hP Q hQ a a x ha ha
  have hle := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin Q.indices.length))) =>
    sq_nonneg (normalizedRow Q (P a x) (finProdFinEquiv (a,x)) k)) (Finset.mem_univ j)
  rw [hunit,normalizedRow_sq Q hn (P a x) ha] at hle
  have hnonneg := sq_nonneg (normalizedRow Q (P a x) (finProdFinEquiv (a,x)) j)
  rw [normalizedRow_sq Q hn (P a x) ha] at hnonneg
  exact ⟨by exact_mod_cast hnonneg,by exact_mod_cast hle⟩
theorem normalizedRow_signed_sqrt {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j)
    (p : ℚ) (hp : 0 < p) (i : Fin m) (j : Fin Q.indices.length) :
    normalizedRow Q p i j = if 0 ≤ Q.lower i j then
      Real.sqrt (normalizedRadicand Q p i j : ℝ) else -Real.sqrt (normalizedRadicand Q p i j : ℝ) := by
  have hs : Real.sqrt (normalizedRadicand Q p i j : ℝ) = |normalizedRow Q p i j| := by
    rw [← normalizedRow_sq Q hd p hp,Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ Q.lower i j
  · have hw : 0 ≤ normalizedRow Q p i j := by
      apply mul_nonneg _ (Real.sqrt_nonneg _)
      exact_mod_cast h
    rw [if_pos h,hs,abs_of_nonneg hw]
  · have hw : normalizedRow Q p i j ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.sqrt_nonneg _)
      exact_mod_cast le_of_not_ge h
    rw [if_neg h,hs,abs_of_nonpos hw,neg_neg]
end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

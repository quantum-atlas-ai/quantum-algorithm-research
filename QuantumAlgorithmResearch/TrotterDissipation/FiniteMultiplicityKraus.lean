module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityKrausModel
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! The concrete fixed post-elimination Kraus instrument. All accepted labels
are grouped into a single success event. Raw output identities hold on every
complex matrix, without positivity, normalization, or pure-input assumptions.
No arbitrary-channel classification or circuit-cost assertion is made here. -/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

theorem liftSuccessMap_cp (l m : ℕ) (κ p C e c : ℝ) :
    (liftSuccessMap l m κ p C e c).IsCompletelyPositive :=
  MatrixMap.of_kraus_isCompletelyPositive _

private lemma lift_coefficients (m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e) :
    (((Real.sqrt p * c / κ : ℝ) : ℂ) ^ 2 +
      ((Real.sqrt (p * (C - (m : ℝ) * e - c ^ 2)) / κ : ℝ) : ℂ) ^ 2 =
      ((p * (C - (m : ℝ) * e) / κ ^ 2 : ℝ) : ℂ)) ∧
    (((Real.sqrt p * c / κ : ℝ) : ℂ) * (Real.sqrt p : ℂ) =
      ((p * c / κ : ℝ) : ℂ)) ∧
    (((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2 = ((p * e / κ ^ 2 : ℝ) : ℂ)) ∧
    ((Real.sqrt p : ℂ) ^ 2 = (p : ℂ)) := by
  have ha : 0 ≤ p * (C - (m : ℝ) * e - c ^ 2) := mul_nonneg hp (sub_nonneg.mpr hc)
  have hpe : 0 ≤ p * e := mul_nonneg hp he
  have hlow : (Real.sqrt p * c / κ) ^ 2 +
      (Real.sqrt (p * (C - (m : ℝ) * e - c ^ 2)) / κ) ^ 2 =
      p * (C - (m : ℝ) * e) / κ ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hp, div_pow, Real.sq_sqrt ha]
    field_simp [ne_of_gt hκ]
    ring
  have hcross : (Real.sqrt p * c / κ) * Real.sqrt p = p * c / κ := by
    calc
      (Real.sqrt p * c / κ) * Real.sqrt p = (Real.sqrt p) ^ 2 * c / κ := by ring
      _ = p * c / κ := by rw [Real.sq_sqrt hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast hlow
  · exact_mod_cast hcross
  · exact_mod_cast (show (Real.sqrt (p * e) / κ) ^ 2 = p * e / κ ^ 2 by
      rw [div_pow, Real.sq_sqrt hpe])
  · exact_mod_cast Real.sq_sqrt hp

private lemma lift_jump_effect (l m : ℕ) (κ p e : ℝ) (j : Fin m) (i : Fin l) :
    (liftJumpKraus l m κ p e j i)ᴴ * liftJumpKraus l m κ p e j i =
      Matrix.single (Sum.inl i) (Sum.inl i) (((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2) := by
  simp [liftJumpKraus, Matrix.conjTranspose_single, pow_two]

private lemma lift_jump_output (l m : ℕ) (κ p e : ℝ) (j : Fin m) (i : Fin l)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftJumpKraus l m κ p e j i * X * (liftJumpKraus l m κ p e j i)ᴴ =
      Matrix.single (Sum.inr j) (Sum.inr j)
        ((((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2) * X (Sum.inl i) (Sum.inl i)) := by
  simp [liftJumpKraus, Matrix.conjTranspose_single, Matrix.single_mul_mul_single]
  congr 1
  ring

private lemma lift_jump_effect_sum (l m : ℕ) (κ p e : ℝ) :
    (∑ j : Fin m, ∑ i : Fin l,
      (liftJumpKraus l m κ p e j i)ᴴ * liftJumpKraus l m κ p e j i) =
      Matrix.diagonal (Sum.elim
        (fun _ : Fin l => (m : ℂ) * ((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2)
        (fun _ : Fin m => 0)) := by
  simp_rw [lift_jump_effect]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply, nsmul_eq_mul]
  rename_i a b
  by_cases h : a = b
  · subst b; simp
  · have hz (x : Fin l) : ¬(x = a ∧ x = b) := by
      rintro ⟨ha, hb⟩
      exact h (ha.symm.trans hb)
    simp [hz, h]

private lemma lift_jump_output_sum (l m : ℕ) (κ p e : ℝ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (∑ j : Fin m, ∑ i : Fin l,
      liftJumpKraus l m κ p e j i * X * (liftJumpKraus l m κ p e j i)ᴴ) =
      Matrix.fromBlocks 0 0 0
        (((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2 •
          ((Matrix.trace (Matrix.toBlocks₁₁ X)) • (1 : Matrix (Fin m) (Fin m) ℂ))) := by
  simp_rw [lift_jump_output]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Matrix.trace, Matrix.toBlocks₁₁,
      Finset.mul_sum, mul_comm]
  rename_i a b
  by_cases h : a = b
  · subst b; simp
  · have hz (x : Fin m) : ¬(x = a ∧ x = b) := by
      rintro ⟨ha, hb⟩
      exact h (ha.symm.trans hb)
    simp [hz, h]

set_option maxHeartbeats 1500000 in
theorem lift_success_effect (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e) :
    (∑ s, (liftSuccessKraus l m κ p C e c s)ᴴ * liftSuccessKraus l m κ p C e c s) =
      liftExpectedEffect l m κ p C := by
  obtain ⟨hlow, hcross, hjump, hpSq⟩ := lift_coefficients m κ p C e c hκ hp he hc
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type]
  simp only [liftSuccessKraus, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [lift_jump_effect_sum]
  unfold liftCoherenceKraus liftRemainderKraus liftExpectedEffect
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add]
  congr 1
  funext a
  cases a <;>
    simp only [Pi.star_apply,
      Sum.elim_inl, Sum.elim_inr, Complex.star_def, Complex.conj_ofReal,
      mul_zero, add_zero, ← sq]
  · rw [hlow, hjump]
    push_cast
    ring
  · exact hpSq

set_option maxHeartbeats 1500000 in
theorem lift_success_output (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftSuccessMap l m κ p C e c X = liftExpectedOutput l m κ p C e c X := by
  obtain ⟨hlow, hcross, hjump, hpSq⟩ := lift_coefficients m κ p C e c hκ hp he hc
  simp only [liftSuccessMap, MatrixMap.of_kraus, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type]
  simp only [liftSuccessKraus, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [lift_jump_output_sum, hjump]
  ext a b
  cases a <;> cases b <;>
    simp only [liftCoherenceKraus, liftRemainderKraus, liftExpectedOutput,
      Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, map_zero, mul_zero, zero_mul, add_zero,
      Matrix.of_apply, Matrix.zero_apply]
  all_goals first
    | linear_combination hlow * X _ _
    | linear_combination hcross * X _ _
    | linear_combination hpSq * X _ _

theorem lift_all_complete (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    (∑ o, (liftAllKraus l m κ p C e c o)ᴴ * liftAllKraus l m κ p C e c o) = 1 := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hfl : (Real.sqrt (1 - p * C / κ ^ 2) : ℂ) ^ 2 =
      ((1 - p * C / κ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hκ2).mpr htni))
  have hfh : (Real.sqrt (1 - p) : ℂ) ^ 2 = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hp1)
  rw [Fintype.sum_option]
  simp only [liftAllKraus]
  rw [lift_success_effect l m κ p C e c hκ hp he hc]
  unfold liftFailureKraus liftExpectedEffect
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext a
  cases a <;>
    simp only [Pi.star_apply,
      Sum.elim_inl, Sum.elim_inr, Complex.star_def, Complex.conj_ofReal, ← sq]
  · rw [hfl]; push_cast; ring
  · rw [hfh]; push_cast; ring

private lemma lift_pack_mul (l m : ℕ)
    (X Y : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftSplitToFin l m (X * Y) = liftSplitToFin l m X * liftSplitToFin l m Y :=
  (Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))).map_mul X Y

private lemma lift_pack_add (l m : ℕ)
    (X Y : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftSplitToFin l m (X + Y) = liftSplitToFin l m X + liftSplitToFin l m Y :=
  (Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))).map_add X Y

private lemma lift_pack_star (l m : ℕ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftSplitToFin l m X)ᴴ = liftSplitToFin l m Xᴴ := rfl

private lemma lift_pack_sum (l m : ℕ) {A : Type*} [Fintype A]
    (f : A → Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftSplitToFin l m (∑ a, f a) = ∑ a, liftSplitToFin l m (f a) :=
  map_sum (Matrix.reindexAlgEquiv ℂ ℂ
    (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))) f Finset.univ

private lemma lift_pack_one (l m : ℕ) :
    liftSplitToFin l m (1 : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) = 1 :=
  (Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))).map_one

theorem lift_packed_complete (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    (∑ o, (liftKrausFin l m κ p C e c o)ᴴ * liftKrausFin l m κ p C e c o) = 1 := by
  simp only [liftKrausFin, lift_pack_star, ← lift_pack_mul, ← lift_pack_sum]
  rw [lift_all_complete l m κ p C e c hκ hp hp1 he hc htni, lift_pack_one]

noncomputable def liftInstrument (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument Bool (l + m) (l + m) :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (liftKrausFin l m κ p C e c)
    (lift_packed_complete l m κ p C e c hκ hp hp1 he hc htni)).coarsen liftSuccessFlag

private lemma lift_success_apply (l m : ℕ) (κ p C e c : ℝ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftSuccessMap l m κ p C e c X =
      ∑ s, liftSuccessKraus l m κ p C e c s * X * (liftSuccessKraus l m κ p C e c s)ᴴ := by
  simp only [liftSuccessMap, MatrixMap.of_kraus, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

theorem liftInstrument_success (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch true (liftSplitToFin l m X) =
      liftSplitToFin l m (liftSuccessMap l m κ p C e c X) := by
  simp only [liftInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen, LinearMap.sum_apply,
    Finset.sum_filter]
  rw [Fintype.sum_option]
  simp [liftSuccessFlag, liftKrausFin, liftAllKraus]
  rw [lift_success_apply]
  simp only [lift_pack_star, ← lift_pack_mul, ← lift_pack_sum,
    Fintype.sum_sum_type, Fin.sum_univ_two, lift_pack_add]

theorem liftInstrument_failure (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch false (liftSplitToFin l m X) =
      liftSplitToFin l m (liftFailureKraus l m κ p C * X * (liftFailureKraus l m κ p C)ᴴ) := by
  simp only [liftInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen, LinearMap.sum_apply,
    Finset.sum_filter]
  rw [Fintype.sum_option]
  simp [liftSuccessFlag, liftKrausFin, liftAllKraus]
  simp only [lift_pack_star, ← lift_pack_mul]

theorem liftInstrument_success_output (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch true (liftSplitToFin l m X) =
      liftSplitToFin l m (liftExpectedOutput l m κ p C e c X) := by
  rw [liftInstrument_success, lift_success_output l m κ p C e c hκ hp he hc]

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalWordFrameRecovery
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCellFrame


/-!
# An inverse-filter lower bound for all length-two recovery coefficients

Every literal filtered word is evaluated internally. The finite sum proof
allows arbitrary complex coefficients and any finite family of words.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

local macro "cell_arith" : tactic => `(tactic|
  norm_num [Complex.ext_iff, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.conj_re, Complex.conj_im] <;> ring)

theorem dual_identity : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (1 : Operator 4) = 0 := by
  change (0:ℂ) + 2*0 + 0 + 2*0 = 0
  norm_num

theorem dual_original_ix : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) = 4 := by
  change (0:ℂ) + 2*1 + 0 + 2*1 = 4
  norm_num

theorem dual_filtered (r t u : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u k) = (t:ℂ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.letterDual k := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered_eq_entries]
  fin_cases k <;> simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filteredEntries, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.letterDual] <;> cell_arith

/-- Exact evaluation of all 36 ordered products, including repeated sources. -/
theorem dual_filtered_pair (r t u : ℝ) (k l : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u l) =
      (t:ℂ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pairDual k l := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered_eq_entries, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered_eq_entries]
  fin_cases k <;> fin_cases l <;>
    simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filteredEntries, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pairDual] <;>
    cell_arith

theorem letterDual_norm_le (k : Fin 6) : ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.letterDual k‖ ≤ (4:ℝ) := by
  fin_cases k <;> norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.letterDual]

theorem pairDual_norm_le (k l : Fin 6) : ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pairDual k l‖ ≤ (4:ℝ) := by
  fin_cases k <;> fin_cases l <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pairDual, norm_mul, norm_neg, Complex.norm_I]

/-- The complete dictionary: one empty word, six letters and 36 ordered pairs. -/
abbrev WordIndex := Unit ⊕ (Fin 6 ⊕ (Fin 6 × Fin 6))

def words : WordIndex → List (Fin 6)
  | .inl _ => []
  | .inr (.inl k) => [k]
  | .inr (.inr (k,l)) => [k,l]

theorem word_count : Fintype.card WordIndex = 43 := by
  norm_num [WordIndex, Fintype.card_sum, Fintype.card_prod]

theorem word_length (w : WordIndex) : (words w).length ≤ 2 := by
  rcases w with u | k | ⟨k,l⟩ <;> simp [words]

theorem words_exhaustive (v : List (Fin 6)) (hv : v.length ≤ 2) :
    ∃ w : WordIndex, words w = v := by
  cases v with
  | nil => exact ⟨.inl (), rfl⟩
  | cons k v =>
    cases v with
    | nil => exact ⟨.inr (.inl k), rfl⟩
    | cons l v =>
      cases v with
      | nil => exact ⟨.inr (.inr (k,l)), rfl⟩
      | cons j v => simp at hv

theorem norm_dual_letter (r t u : ℝ) (ht : 0 ≤ t) (k : Fin 6) :
    ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u k)‖ ≤ 4*t := by
  rw [dual_filtered, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (letterDual_norm_le k) ht

theorem norm_dual_pair (r t u : ℝ) (ht : 0 ≤ t) (k l : Fin 6) :
    ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u l)‖ ≤ 4*t := by
  rw [dual_filtered_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (pairDual_norm_le k l) ht

/-- All length-at-most-two words obey the bound, with no restrictions on r and u. -/
theorem norm_dual_short_word (r t u : ℝ) (ht : 0 ≤ t)
    (v : List (Fin 6)) (hv : v.length ≤ 2) :
    ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (recoveryWordValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) v)‖ ≤ 4*t := by
  obtain ⟨w,rfl⟩ := words_exhaustive v hv
  rcases w with v | k | ⟨k,l⟩
  · simp [words, recoveryWordValue, dual_identity, ht]
  · simpa [words, recoveryWordValue] using norm_dual_letter r t u ht k
  · simpa [words, recoveryWordValue] using norm_dual_pair r t u ht k l

theorem dual_finite_sum_bound {A : Type*} [Fintype A]
    (W : A → Operator 4) (c : A → ℂ) :
    ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (∑ a, c a • W a)‖ ≤ ∑ a, ‖c a‖ * ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (W a)‖ := by
  calc
    ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (∑ a, c a • W a)‖ = ‖∑ a, c a * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (W a)‖ := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    _ ≤ ∑ a, ‖c a * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (W a)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul]

/-- An exact recovery of IX requires at least unit total dual response. -/
theorem recovery_mass_product {A : Type*} [Fintype A]
    (r t u : ℝ) (ht : 0 ≤ t) (v : A → List (Fin 6)) (c : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) v c = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    1 ≤ t * ∑ a, ‖c a‖ := by
  have h : (4:ℝ) ≤ (∑ a, ‖c a‖) * (4*t) := by
    calc
      4 = ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3)‖ := by rw [dual_original_ix]; norm_num
      _ = ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) v c)‖ := by rw [hrec]
      _ ≤ ∑ a, ‖c a‖ * ‖Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.dual (recoveryWordValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) (v a))‖ :=
        dual_finite_sum_bound _ _
      _ ≤ ∑ a, ‖c a‖ * (4*t) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (norm_dual_short_word r t u ht (v a) (hv a))
          (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  nlinarith [h]

/-- Arbitrary complex coefficients, repeated words and any finite label set
are allowed. Only the literal word-length bound is required. -/
theorem recovery_mass_lower {A : Type*} [Fintype A]
    (r t u : ℝ) (ht : 0 < t) (v : A → List (Fin 6)) (c : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) v c = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    1/t ≤ ∑ a, ‖c a‖ := by
  apply (div_le_iff₀ ht).2
  simpa [mul_comm] using recovery_mass_product r t u ht.le v c hv hrec

/-- The full 43-column dictionary cannot improve the inverse-t loss. -/
theorem full_dictionary_mass_lower (r t u : ℝ) (ht : 0 < t) (c : WordIndex → ℂ)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) words c = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    1/t ≤ ∑ a, ‖c a‖ :=
  recovery_mass_lower r t u ht words c word_length hrec

theorem no_recovery_at_zero {A : Type*} [Fintype A]
    (r u : ℝ) (v : A → List (Fin 6)) (c : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2) :
    recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r 0 u) v c ≠ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3 := by
  intro hrec
  have h := recovery_mass_product r 0 u (by norm_num) v c hv hrec
  norm_num at h

/-- The evenly spaced cell has t=q^4; the exponent four holds for all
positive q, hence in particular throughout the physical interval (0,1]. -/
theorem fourth_order_mass_lower {A : Type*} [Fintype A]
    (q : ℝ) (hq : 0 < q) (v : A → List (Fin 6)) (c : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered q (q^4) q) v c = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    1/q^4 ≤ ∑ a, ‖c a‖ :=
  recovery_mass_lower q (q^4) q (pow_pos hq _) v c hv hrec

/-- Every fixed spectral ratio has an explicit Gaussian recovery obstruction.
This is a coefficient bound, not a physical spectral-gap asymptotic. -/
theorem gaussian_recovery_mass_lower {A : Type*} [Fintype A]
    (x c : ℝ) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource x c) v d = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    Real.exp ((c*x)^2/8) ≤ ∑ a, ‖d a‖ := by
  have hs : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource x c =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered (Real.exp (-x^2/8)) (Real.exp (-(c*x)^2/8))
        (Real.exp (-((c-1)*x)^2/8)) := by
    funext k
    exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource_eq_filtered x c k
  rw [hs] at hrec
  have h := recovery_mass_lower _ _ _ (Real.exp_pos _) v d hv hrec
  have hn : -(c*x)^2/8 = -((c*x)^2/8) := by ring
  simpa only [hn, Real.exp_neg, one_div, inv_inv] using h

theorem gaussian_evenly_spaced_mass_lower {A : Type*} [Fintype A]
    (β b : ℝ) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource (β*b) 2) v d = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    Real.exp ((β*b)^2/2) ≤ ∑ a, ‖d a‖ := by
  have h := gaussian_recovery_mass_lower (β*b) 2 v d hv hrec
  have he : (2*(β*b))^2/8 = (β*b)^2/2 := by ring
  simpa only [he] using h

/-- Original physical coordinates use the established Pauli reindexing;
the six labels are bijective, so no source is dropped. -/
def physicalFiltered (r t u : ℝ) (k : Fin 6) :
    Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) :=
  ∑ i : Fin 3, ∑ j : Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.weights r t u i j •
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors i) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel k) * Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors j))

theorem physicalFiltered_eq_lift (r t u : ℝ) (k : Fin 6) :
    physicalFiltered r t u k = Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u k) := by
  simp only [physicalFiltered, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.original_source, map_sum, map_smul, map_mul]

theorem lift_recovery {A : Type*} [Fintype A]
    (Q : Fin 6 → Operator 4) (v : A → List (Fin 6)) (d : A → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (recoveryWordRow Q v d) =
      recoveryWordRow (fun k => Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Q k)) v d := by
  simp only [recoveryWordRow, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  unfold recoveryWordValue
  induction v a with
  | nil => simp
  | cons k ks ih => simpa [List.map_cons, List.prod_cons, map_mul] using congrArg (fun X => Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Q k) * X) ih

theorem physical_recovery_mass_lower {A : Type*} [Fintype A]
    (r t u : ℝ) (ht : 0 < t) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (physicalFiltered r t u) v d =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0)) :
    1/t ≤ ∑ a, ‖d a‖ := by
  apply recovery_mass_lower r t u ht v d hv
  apply Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.injective
  rw [lift_recovery]
  have hs : physicalFiltered r t u = fun k => Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u k) := by
    funext k
    exact physicalFiltered_eq_lift r t u k
  rw [← hs, hrec]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.original_source 3


theorem physical_full_dictionary_mass_lower
    (r t u : ℝ) (ht : 0 < t) (d : WordIndex → ℂ)
    (hrec : recoveryWordRow (physicalFiltered r t u) words d =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0)) :
    1/t ≤ ∑ a, ‖d a‖ :=
  physical_recovery_mass_lower r t u ht words d word_length hrec

theorem physical_gaussian_mass_lower {A : Type*} [Fintype A]
    (x c : ℝ) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow
      (physicalFiltered (Real.exp (-x^2/8)) (Real.exp (-(c*x)^2/8))
        (Real.exp (-((c-1)*x)^2/8))) v d = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0)) :
    Real.exp ((c*x)^2/8) ≤ ∑ a, ‖d a‖ := by
  have h := physical_recovery_mass_lower _ _ _ (Real.exp_pos _) v d hv hrec
  have hn : -(c*x)^2/8 = -((c*x)^2/8) := by ring
  simpa only [hn, Real.exp_neg, one_div, inv_inv] using h

#print axioms full_dictionary_mass_lower
#print axioms gaussian_evenly_spaced_mass_lower
#print axioms physical_recovery_mass_lower

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual

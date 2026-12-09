import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelWordDualRegression

set_option autoImplicit false
set_option warningAsError true

-- The declared 43 columns contain every literal word of length at most two.
example : Fintype.card WordIndex = 43 := word_count

example (v : List (Fin 6)) (hv : v.length ≤ 2) :
    ∃ w : WordIndex, words w = v := words_exhaustive v hv

-- Spectral semantics and original six-source identification are actual inputs.
example : Function.Bijective Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel_bijective

example (k : Fin 6) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel k) = Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.original_source k

example (i j : Fin 3) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors j = if i=j then Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors i else 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors_mul i j

example (i : Fin 3) : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors i).IsHermitian := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors_hermitian i

example : (∑ i : Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors i) = 1 := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors_sum

example (s x c : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.cellHamiltonian s x c =
      (s:ℂ) • (1:Operator 4) + (x:ℂ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pOne + ((c*x):ℂ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.cellHamiltonian_formula s x c

example (x : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource x 2 k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered (Real.exp (-x^2/8)) ((Real.exp (-x^2/8))^4)
        (Real.exp (-x^2/8)) k :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussian_evenly_spaced_eq x k

-- Arbitrary real r,u and complex coefficients are retained; no filter cone is assumed.
theorem complete43_literal_ix (r t u : ℝ) (ht : 0 < t) (d : WordIndex → ℂ)
    (hrec : (∑ a, d a • recoveryWordValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) (words a)) =
      (!![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0] : Operator 4)) :
    1/t ≤ ∑ a, ‖d a‖ :=
  full_dictionary_mass_lower r t u ht d hrec

theorem arbitrary_short_words {A : Type*} [Fintype A]
    (r t u : ℝ) (ht : 0 < t) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : (∑ a, d a • recoveryWordValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered r t u) (v a)) =
      (!![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0] : Operator 4)) :
    1/t ≤ ∑ a, ‖d a‖ :=
  recovery_mass_lower r t u ht v d hv hrec

theorem zero_t_weight_obstruction (d : WordIndex → ℂ) :
    (∑ a, d a • recoveryWordValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered 1 0 1) (words a)) ≠
      (!![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0] : Operator 4) :=
  no_recovery_at_zero 1 1 words d word_length

theorem dyadic_budget_sixteen (d : WordIndex → ℂ)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered (1/2) ((1/2)^4) (1/2)) words d = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    16 ≤ ∑ a, ‖d a‖ := by
  have h := fourth_order_mass_lower (1/2) (by norm_num) words d word_length hrec
  norm_num at h
  simpa using h

example (d : WordIndex → ℂ)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered 1 1 1) words d = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    1 ≤ ∑ a, ‖d a‖ := by
  simpa using full_dictionary_mass_lower 1 1 1 (by norm_num) d hrec

theorem gaussian_actual_levels {A : Type*} [Fintype A]
    (x c : ℝ) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource x c) v d = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    Real.exp ((c*x)^2/8) ≤ ∑ a, ‖d a‖ :=
  gaussian_recovery_mass_lower x c v d hv hrec

example (d : WordIndex → ℂ)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource (-2) 2) words d = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    Real.exp 2 ≤ ∑ a, ‖d a‖ := by
  have h := gaussian_recovery_mass_lower (-2) 2 words d word_length hrec
  norm_num at h
  simpa using h

theorem gaussian_beta_b {A : Type*} [Fintype A]
    (β b : ℝ) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource (β*b) 2) v d = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) :
    Real.exp ((β*b)^2/2) ≤ ∑ a, ‖d a‖ :=
  gaussian_evenly_spaced_mass_lower β b v d hv hrec

theorem original_register_full43 (r t u : ℝ) (ht : 0 < t) (d : WordIndex → ℂ)
    (hrec : recoveryWordRow (physicalFiltered r t u) words d =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0)) :
    1/t ≤ ∑ a, ‖d a‖ :=
  physical_full_dictionary_mass_lower r t u ht d hrec

theorem original_register_gaussian {A : Type*} [Fintype A]
    (x c : ℝ) (v : A → List (Fin 6)) (d : A → ℂ)
    (hv : ∀ a, (v a).length ≤ 2)
    (hrec : recoveryWordRow
      (physicalFiltered (Real.exp (-x^2/8)) (Real.exp (-(c*x)^2/8))
        (Real.exp (-((c-1)*x)^2/8))) v d = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0)) :
    Real.exp ((c*x)^2/8) ≤ ∑ a, ‖d a‖ :=
  physical_gaussian_mass_lower x c v d hv hrec

#print axioms complete43_literal_ix
#print axioms zero_t_weight_obstruction
#print axioms gaussian_beta_b
#print axioms original_register_gaussian

end QuantumAlgorithmResearchTests.GibbsThreeLevelWordDualRegression

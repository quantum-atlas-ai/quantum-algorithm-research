import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingActualRemainder
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthNorm
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError
/-! Norm and increment budgets for the same actual real execution. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped BigOperators Matrix.Norms.L2Operator

theorem complexification_skew {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) :
    (realParticleComplexification n K)ᴴ = -(realParticleComplexification n K) := by
  change (K.map Complex.ofReal)ᴴ = -(K.map Complex.ofReal)
  ext p q
  change star ((K q p : ℝ) : ℂ) = -((K p q : ℝ) : ℂ)
  rw [Complex.star_def,Complex.conj_ofReal,hK q p,Complex.ofReal_neg]

theorem realExpProduct_norm_le_one {n : ℕ} (xs : List (SingleParticle n)) (t : ℝ)
    (hxs : ∀ K ∈ xs, IsSkew K) : ‖realExpProduct xs t‖ ≤ 1 := by
  rw [←realParticleComplexification_norm,realExpProduct_complexification]
  apply l2_norm_unitary_le_one
  apply pf_word_unitary
  intro K hK
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hK
  exact complexification_skew L (hxs L hL)

theorem real_exp_norm_le_one {n : ℕ} (K : SingleParticle n) (t : ℝ)
    (hK : IsSkew K) : ‖NormedSpace.exp (t • K)‖ ≤ 1 := by
  simpa [realExpProduct] using realExpProduct_norm_le_one [K] t (by simpa using hK)

theorem real_word_increment_small {n : ℕ} (xs : List (SingleParticle n))
    (hx : (xs.map norm).sum ≤ 10) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖realExpProduct xs t-1‖ ≤ (1000/999 : ℝ)*(xs.map norm).sum*|t| := by
  have hm0 := general_trotter_mass_nonneg (xs.map (realParticleComplexification n))
  rw [realParticleComplexification_mass] at hm0
  have hsmall : |t| * (xs.map norm).sum ≤ 1/1000 := by
    calc
      _ ≤ (1/60000 : ℝ)*10 := mul_le_mul ht hx hm0 (by norm_num)
      _ ≤ _ := by norm_num
  have he := real_taylor_exp_inflation _ (mul_nonneg (abs_nonneg _) hm0) hsmall
  have htail : ‖realExpProduct xs t-1‖ ≤
      Real.exp (|t| * (xs.map norm).sum)*(|t| * (xs.map norm).sum) := by
    simpa using real_word_taylor_tail xs t 1
  calc
    _ ≤ _ := htail
    _ ≤ (1000/999 : ℝ)*(|t| * (xs.map norm).sum) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (abs_nonneg _) hm0)
    _ = _ := by ring

theorem actual_ising_step_increment (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖realExpProduct (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1) t-1‖ +
      ‖NormedSpace.exp (t • (fieldMatrix n+bondMatrix n))-1‖ ≤ 14*|t| := by
  have hx := actual_fourth_group_mass_le n
  have hy := groupedHamiltonian_norm_le_four n
  have hw := real_word_increment_small
    (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1) (by linarith) t ht
  have hu : ‖NormedSpace.exp (t • (fieldMatrix n+bondMatrix n))-1‖ ≤
      (1000/999 : ℝ)*‖fieldMatrix n+bondMatrix n‖*|t| := by
    simpa [realExpProduct] using real_word_increment_small [fieldMatrix n+bondMatrix n]
      (by simpa using hy.trans (by norm_num : (4 : ℝ) ≤ 10)) t ht
  have hbudget : (1000/999 : ℝ)*((realSuzukiGenerators
      [fieldMatrix n,bondMatrix n] 1).map norm).sum +
      (1000/999 : ℝ)*‖fieldMatrix n+bondMatrix n‖ ≤ 14 := by linarith
  calc
    _ ≤ _ := add_le_add hw hu
    _ = ((1000/999 : ℝ)*((realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1).map norm).sum +
      (1000/999 : ℝ)*‖fieldMatrix n+bondMatrix n‖)*|t| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (abs_nonneg t)

theorem actual_ising_inverse_increment (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖NormedSpace.exp ((-t) • (fieldMatrix n+bondMatrix n))-1‖ ≤ (40/9 : ℝ)*|t| := by
  have hy := groupedHamiltonian_norm_le_four n
  have h := real_word_increment_small [fieldMatrix n+bondMatrix n]
    (by simpa using hy.trans (by norm_num : (4 : ℝ) ≤ 10)) (-t) (by simpa using ht)
  have h0 : ‖NormedSpace.exp ((-t) • (fieldMatrix n+bondMatrix n))-1‖ ≤
      (1000/999 : ℝ)*‖fieldMatrix n+bondMatrix n‖*|t| := by
    simpa only [realExpProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,List.sum_cons,List.sum_nil,add_zero,abs_neg] using h
  exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))

theorem isingFifthCoefficient_norm_le_nine_halves (n : ℕ) :
    ‖isingFifthCoefficient n‖ ≤ (9/2 : ℝ) := by
  rw [isingFifthCoefficient_eq_lie]
  have ha : 0 ≤ recursiveSuzukiScale 0 := by linarith [(recursiveSuzukiScale_bounds 0).1]
  have h := fourthFifthLie_norm _ _ (fieldMatrix_norm_le_two n) (bondMatrix_norm_le_two n)
    _ ha first_recursive_scale_lt_five_twelfths.le
  linarith

#print axioms complexification_skew
#print axioms realExpProduct_norm_le_one
#print axioms real_exp_norm_le_one
#print axioms real_word_increment_small
#print axioms actual_ising_step_increment
#print axioms actual_ising_inverse_increment
#print axioms isingFifthCoefficient_norm_le_nine_halves
end TrotterConnectedIsingResearch

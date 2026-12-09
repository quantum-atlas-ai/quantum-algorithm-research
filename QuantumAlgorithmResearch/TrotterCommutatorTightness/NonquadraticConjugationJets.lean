import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPrefixConeEval
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationWordRemainders Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (coefficientWord)
open scoped Classical BigOperators Matrix.Norms.L2Operator ContDiff Topology

private theorem conjugationWord_coefficient {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (n : ℕ) :
    PowerSeries.coeff n (coefficientWord xs) = suzukiSeries xs n := by
  simpa using TrotterNearOppositeResearch.coefficientWord_matrix_map
    (AlgHom.id ℝ (Matrix I I ℂ)) xs n

private theorem sandwichWord_jet {I : Type} [Fintype I] [DecidableEq I]
    (xs ys : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (n : ℕ) :
    iteratedDeriv n
      (fun t : ℝ => suzukiExponentialWord xs t * (B * suzukiExponentialWord ys t)) 0 =
      (n.factorial : ℝ) • PowerSeries.coeff n
        (coefficientWord xs * (PowerSeries.C B * coefficientWord ys)) := by
  have hy (m : ℕ) :
      iteratedDeriv m (fun t : ℝ => B * suzukiExponentialWord ys t) 0 =
        B * ((m.factorial : ℝ) • suzukiSeries ys m) := by
    rw [iteratedDeriv_const_mul B
      ((general_trotter_word_contDiff ys).contDiffAt.of_le
        (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))), word_normalized_jet]
  rw [iteratedDeriv_fun_mul
    ((general_trotter_word_contDiff xs).contDiffAt.of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
    ((contDiff_const.mul (general_trotter_word_contDiff ys)).contDiffAt.of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))]
  simp_rw [hy, word_normalized_jet]
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_C_mul, conjugationWord_coefficient]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  have hf : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n-j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hc (M : Matrix I I ℂ) : (n.choose j : Matrix I I ℂ) * M =
      (n.choose j : ℝ) • M := by
    rw [← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
  rw [hc]
  simp only [smul_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc
    _ = (n.choose j : ℝ) * (j.factorial : ℝ) * ((n-j).factorial : ℝ) := by ring
    _ = (n.factorial : ℝ) := hf

/-- Every coefficient of the noncommutative conjugation series is the
factorial-normalized derivative of the actual conjugation word. -/
theorem matrixConjSeries_jet {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (n : ℕ) :
    iteratedDeriv n (pfConjWord xs B) 0 =
      (n.factorial : ℝ) • PowerSeries.coeff n (matrixConjSeries xs B) := by
  have he : pfConjWord xs B = fun t : ℝ =>
      suzukiExponentialWord xs t * (B * suzukiExponentialWord (xs.reverse.map Neg.neg) t) := by
    funext t
    rw [pfConjWord_eq_word_conjugation, matrix_reverse_neg_word, mul_assoc]
  rw [he, matrixConjSeries, mul_assoc]
  exact sandwichWord_jet xs (xs.reverse.map Neg.neg) B n

/-- The convergent matrix series and the frozen ordered-conjugation
coefficients agree in every degree, including degree zero. -/
theorem matrixConjSeries_coefficient_eq_pfConjCoeff {I : Type}
    [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (n : ℕ) :
    PowerSeries.coeff n (matrixConjSeries xs B) = pfConjCoeff xs B n := by
  have h := (matrixConjSeries_jet xs B n).symm.trans (pfConjWord_jet xs B n)
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hi := congrArg (fun M : Matrix I I ℂ => ((n.factorial : ℝ)⁻¹) • M) h
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hi

#print axioms matrixConjSeries_jet
#print axioms matrixConjSeries_coefficient_eq_pfConjCoeff

end TrotterNonquadraticResearch

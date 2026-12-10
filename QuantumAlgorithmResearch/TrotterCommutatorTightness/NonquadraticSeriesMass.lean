import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCommutingLayer
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NearOppositePolynomialWord
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Factorial joint-coefficient majorants for complete formal source words
and conjugations. Only the original coefficient ring carries a norm. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open TrotterConnectedIsingResearch (coefficientExp coefficientExp_coeff coefficientExp_smul coefficientWord)
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {R : Type} [NormedRing R]

def jointListMass (xs : List (Joint R)) : ℝ := (xs.map jointMass).sum

theorem jointListMass_nonneg (xs : List (Joint R)) : 0 ≤ jointListMass xs := by
  unfold jointListMass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact jointMass_nonneg p

@[simp] theorem jointListMass_reverse (xs : List (Joint R)) :
    jointListMass xs.reverse = jointListMass xs := by
  simp only [jointListMass, List.map_reverse, List.sum_reverse]

@[simp] theorem jointMass_one [NormOneClass R] : jointMass (1 : Joint R) = 1 := by
  rw [← Polynomial.C_1, jointMass_C, ← Polynomial.C_1, polynomialMass_C, norm_one]

theorem jointMass_pow [NormOneClass R] (p : Joint R) (n : ℕ) :
    jointMass (p^n) ≤ jointMass p^n := by
  induction n with
  | zero => simp only [pow_zero, jointMass_one, le_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (jointMass_mul _ _).trans
      (mul_le_mul_of_nonneg_right ih (jointMass_nonneg p))

variable [NormedAlgebra ℝ R]

theorem jointListMass_smul (xs : List (Joint R)) (a : ℝ) :
    jointListMass (xs.map (fun p => a • p)) = |a| * jointListMass xs := by
  induction xs with
  | nil => simp [jointListMass]
  | cons p xs ih =>
    change jointMass (a • p)+jointListMass (xs.map (fun p => a • p)) =
      |a| * (jointMass p+jointListMass xs)
    rw [jointMass_smul, ih, mul_add]

variable [NormOneClass R]

theorem jointExp_coefficient_mass (p : Joint R) (n : ℕ) :
    jointMass (PowerSeries.coeff n (coefficientExp p 1)) ≤
      jointMass p^n/(n.factorial : ℝ) := by
  rw [coefficientExp_coeff, jointMass_smul]
  have hf : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
  simp only [one_pow, one_div, abs_of_nonneg hf]
  rw [div_eq_mul_inv, mul_comm (jointMass p^n)]
  exact mul_le_mul_of_nonneg_left (jointMass_pow p n) hf

theorem jointWord_coefficient_mass (xs : List (Joint R)) (n : ℕ) :
    jointMass (PowerSeries.coeff n (coefficientWord xs)) ≤
      jointListMass xs^n/(n.factorial : ℝ) := by
  induction xs generalizing n with
  | nil => cases n <;> simp [coefficientWord, jointListMass]
  | cons p xs ih =>
    change jointMass (PowerSeries.coeff n (coefficientExp p 1 * coefficientWord xs)) ≤ _
    rw [PowerSeries.coeff_mul]
    calc
      _ ≤ ∑ kl ∈ Finset.antidiagonal n, jointMass
          (PowerSeries.coeff kl.1 (coefficientExp p 1) *
            PowerSeries.coeff kl.2 (coefficientWord xs)) := jointMass_sum _ _
      _ ≤ ∑ kl ∈ Finset.antidiagonal n,
          (jointMass p^kl.1/(kl.1.factorial : ℝ)) *
            (jointListMass xs^kl.2/(kl.2.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro kl _
        exact (jointMass_mul _ _).trans
          (mul_le_mul (jointExp_coefficient_mass p kl.1) (ih kl.2)
            (jointMass_nonneg _)
            (div_nonneg (pow_nonneg (jointMass_nonneg p) _) (Nat.cast_nonneg _)))
      _ = (jointMass p+jointListMass xs)^n/(n.factorial : ℝ) :=
        scalar_exp_convolution _ _ _
      _ = _ := by simp only [jointListMass, List.map_cons, List.sum_cons]

/-- The target remains between the two complete words; no commutation is
needed, and the antidiagonal convolution retains its inverse factorials. -/
theorem jointWord_constWord_coefficient_mass (xs ys : List (Joint R))
    (q : Joint R) (n : ℕ) :
    jointMass (PowerSeries.coeff n
      (coefficientWord xs * PowerSeries.C q * coefficientWord ys)) ≤
        jointMass q*(jointListMass xs+jointListMass ys)^n/(n.factorial : ℝ) := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mul_C]
  calc
    _ ≤ ∑ kl ∈ Finset.antidiagonal n, jointMass
        ((PowerSeries.coeff kl.1 (coefficientWord xs)*q) *
          PowerSeries.coeff kl.2 (coefficientWord ys)) := jointMass_sum _ _
    _ ≤ ∑ kl ∈ Finset.antidiagonal n,
        (jointListMass xs^kl.1/(kl.1.factorial : ℝ))*jointMass q*
          (jointListMass ys^kl.2/(kl.2.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro kl _
      have hleft : jointMass (PowerSeries.coeff kl.1 (coefficientWord xs)*q) ≤
          (jointListMass xs^kl.1/(kl.1.factorial : ℝ))*jointMass q :=
        (jointMass_mul _ _).trans
          (mul_le_mul_of_nonneg_right (jointWord_coefficient_mass xs kl.1) (jointMass_nonneg q))
      exact (jointMass_mul _ _).trans
        (mul_le_mul hleft (jointWord_coefficient_mass ys kl.2)
          (jointMass_nonneg _)
          (mul_nonneg (div_nonneg (pow_nonneg (jointListMass_nonneg xs) _) (Nat.cast_nonneg _))
            (jointMass_nonneg q)))
    _ = jointMass q * (∑ kl ∈ Finset.antidiagonal n,
        (jointListMass xs^kl.1/(kl.1.factorial : ℝ))*
          (jointListMass ys^kl.2/(kl.2.factorial : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro kl _
      ring
    _ = _ := by rw [scalar_exp_convolution]; ring

private theorem sourceSeriesWord_eq_jointWord {N : ℕ} (xs : List (TaggedStage N)) (a : ℝ) :
    sourceSeriesWord xs a = coefficientWord ((xs.map taggedValue).map (fun p => a • p)) := by
  simp only [sourceSeriesWord, sourceSeriesExp, coefficientWord, List.map_map,
    Function.comp_def, coefficientExp_smul, one_mul]

theorem sourceSeriesWord_coefficient_mass {N : ℕ} (xs : List (TaggedStage N))
    (a : ℝ) (n : ℕ) :
    jointMass (PowerSeries.coeff n (sourceSeriesWord xs a)) ≤
      (|a| * (xs.map (fun z => jointMass (taggedValue z))).sum)^n/(n.factorial : ℝ) := by
  rw [sourceSeriesWord_eq_jointWord]
  have h := jointWord_coefficient_mass ((xs.map taggedValue).map (fun p => a • p)) n
  rw [jointListMass_smul] at h
  simpa only [jointListMass, List.map_map, Function.comp_def] using h

theorem sourceSeriesConjList_coefficient_mass_scale {N : ℕ} (xs : List (TaggedStage N))
    (q : Joint (RegisterMatrix N)) (a : ℝ) (n : ℕ) :
    jointMass (PowerSeries.coeff n (sourceSeriesConjList xs a (PowerSeries.C q))) ≤
      jointMass q*(2*|a| * (xs.map (fun z => jointMass (taggedValue z))).sum)^n/
        (n.factorial : ℝ) := by
  rw [sourceSeriesConjList, sourceSeriesWord_eq_jointWord, sourceSeriesWord_eq_jointWord]
  have h := jointWord_constWord_coefficient_mass
    ((xs.map taggedValue).map (fun p => a • p))
    ((xs.reverse.map taggedValue).map (fun p => (-a) • p)) q n
  rw [jointListMass_smul, jointListMass_smul, abs_neg] at h
  have hr : jointListMass (xs.reverse.map taggedValue) = jointListMass (xs.map taggedValue) := by
    rw [List.map_reverse, jointListMass_reverse]
  rw [hr] at h
  have he : |a| * jointListMass (xs.map taggedValue) + |a| * jointListMass (xs.map taggedValue) =
      2*|a| * (xs.map (fun z => jointMass (taggedValue z))).sum := by
    simp only [jointListMass, List.map_map, Function.comp_def]
    ring
  rw [he] at h
  exact h

/-- Complete formal conjugation by the actual source list has a factorial
joint-coefficient bound, including n=0, empty words, and N=0. -/
theorem sourceSeriesConjList_coefficient_mass {N : ℕ} (xs : List (TaggedStage N))
    (q : Joint (RegisterMatrix N)) (n : ℕ) :
    jointMass (PowerSeries.coeff n (sourceSeriesConjList xs 1 (PowerSeries.C q))) ≤
      jointMass q*(2*(xs.map (fun z => jointMass (taggedValue z))).sum)^n/
        (n.factorial : ℝ) := by
  simpa only [abs_one, mul_one] using sourceSeriesConjList_coefficient_mass_scale xs q 1 n

#print axioms jointListMass
#print axioms jointListMass_nonneg
#print axioms jointListMass_reverse
#print axioms jointMass_one
#print axioms jointMass_pow
#print axioms jointListMass_smul
#print axioms jointExp_coefficient_mass
#print axioms jointWord_coefficient_mass
#print axioms jointWord_constWord_coefficient_mass
#print axioms sourceSeriesWord_coefficient_mass
#print axioms sourceSeriesConjList_coefficient_mass_scale
#print axioms sourceSeriesConjList_coefficient_mass
end TrotterNonquadraticResearch

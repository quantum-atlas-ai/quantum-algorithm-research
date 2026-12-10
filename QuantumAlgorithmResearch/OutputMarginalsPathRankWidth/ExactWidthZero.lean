import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.WidthZero
import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Phases
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Real.Irrational

/-! Exact rational coordinates for the edgeless prefix marginal. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- The exact coordinate ring for the real quadratic output field. -/
abbrev Qsqrt2 := QuadraticAlgebra ℚ 2 0

/-- Interpret the two rational coordinates as a complex number in the real subfield. -/
noncomputable def embedQsqrt2 : Qsqrt2 →+* ℂ :=
  (QuadraticAlgebra.lift (a := (2 : ℚ)) (b := 0) (A := ℂ)
    ⟨(Real.sqrt 2 : ℂ), by
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
      norm_num
    ⟩).toRingHom

/-- The complex embedding acts by the usual two-coordinate evaluation. -/
theorem embedQsqrt2_apply (z : Qsqrt2) :
    embedQsqrt2 z = (z.re : ℂ) + (z.im : ℂ) * (Real.sqrt 2 : ℂ) := by
  change z.re • (1 : ℂ) + z.im • (Real.sqrt 2 : ℂ) = _
  simp [Algebra.smul_def]

/-- Exact cosine values for the eight legal one-body coefficients. -/
def oneBodyExact (a : Fin 8) : Qsqrt2 :=
  ![⟨1, 0⟩, ⟨0, 1 / 2⟩, ⟨0, 0⟩, ⟨0, -(1 / 2)⟩,
    ⟨-1, 0⟩, ⟨0, -(1 / 2)⟩, ⟨0, 0⟩, ⟨0, 1 / 2⟩] a

/-- The executable cosine table is the corresponding quantum phase correlation. -/
theorem oneBodyExact_correct (a : Fin 8) :
    embedQsqrt2 (oneBodyExact a) = oneBodyWeight a := by
  have h3 : omega8 ^ 3 = omega8 * Complex.I := by
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, omega8_sq]
  have h5 : omega8 ^ 5 = -omega8 := by
    rw [show (5 : ℕ) = 1 + 4 by decide, pow_add, pow_one, omega8_four, mul_neg_one]
  have h6 : omega8 ^ 6 = -Complex.I := by
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add, omega8_sq, omega8_four, mul_neg_one]
  have h7 : omega8 ^ 7 = -(omega8 * Complex.I) := by
    rw [show (7 : ℕ) = 3 + 4 by decide, pow_add, h3, omega8_four, mul_neg_one]
  fin_cases a <;>
    norm_num [oneBodyExact, oneBodyWeight, embedQsqrt2_apply,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, omega8_sq, omega8_four, h3, h5, h6, h7] <;>
    apply Complex.ext <;>
    (simp [omega8, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im]; try ring)

/-- The coefficient of vertex `i` in the binary row representation. -/
def SparseRow.coeff {V : Type*} [DecidableEq V] : SparseRow V → V → Bit
  | .zero, _ => 0
  | .pin j, i => if i = j then 1 else 0
  | .pair j k, i => (if i = j then 1 else 0) + (if i = k then 1 else 0)

/-- The coefficients reproduce sparse row evaluation, even for repeated indices. -/
theorem SparseRow.eval_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (row : SparseRow V) (d : Bits V) : row.eval d = ∑ i, row.coeff i * d i := by
  cases row with
  | zero => simp [SparseRow.eval, SparseRow.coeff]
  | pin j => simp [SparseRow.eval, SparseRow.coeff, ite_mul]
  | pair j k =>
    simp [SparseRow.eval, SparseRow.coeff, add_mul, ite_mul, Finset.sum_add_distrib]

/-- The signed one-body coefficients induced by the observed prefix. -/
def observedCoefficients {V O : Type*} [DecidableEq V] [Fintype O]
    (obs : O → SparseRow V) (v : Bits O) : Bits V :=
  fun i => ∑ o, v o * (obs o).coeff i

/-- The observed output character is the product of signed one-body factors. -/
theorem walsh_sparseMap {V O K : Type*} [Fintype V] [DecidableEq V] [Fintype O] [CommRing K]
    (obs : O → SparseRow V) (v : Bits O) (d : Bits V) :
    walsh K v (sparseMap obs d) =
      ∏ i, bitSign K (observedCoefficients obs v i * d i) := by
  simp only [walsh, sparseMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, SparseRow.eval_eq_sum,
    observedCoefficients, Finset.mul_sum, Finset.sum_mul, ← bitSign_sum, mul_assoc]
  congr 1
  exact Finset.sum_comm

/-- The weighted component calculation in exact rational coordinates. -/
def widthZeroPrefixFactor {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (a : V → Fin 8) (obs : Fin r → SparseRow V) (unobs : List (SparseRow V))
    (v : Bits (Fin r)) : Qsqrt2 :=
  widthZeroEvaluate unobs (fun i => bitSign Qsqrt2 (observedCoefficients obs v i) * oneBodyExact (a i))

/-- The prefix marginal of an edgeless phase is exactly the scaled component calculation. -/
theorem widthZeroPrefixFactor_correct {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (a : V → Fin 8) (obs : Fin r → SparseRow V) (unobs : List (SparseRow V))
    (v : Bits (Fin r)) (global κ : ℂ) (hg : global * conj global = 1) :
    prefixProbability (sparseMap obs) (sparseMap unobs.get) (edgelessPhase a global) κ v =
      (κ * conj κ * (2 : ℂ) ^ (unobs.length + Fintype.card V)) *
        embedQsqrt2 (widthZeroPrefixFactor a obs unobs v) := by
  classical
  have hkernel (d : Bits V) : sparseMap unobs.get d = 0 ↔ ∀ row ∈ unobs, row.eval d = 0 := by
    constructor
    · intro h row hr
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      exact congrFun h i
    · intro h
      funext i
      exact h _ (List.get_mem _ _)
  have hmap (w : V → Qsqrt2) : embedQsqrt2 (widthZeroEvaluate unobs w) =
      widthZeroEvaluate unobs (fun i => embedQsqrt2 (w i)) := by
    simp [widthZeroEvaluate, componentProduct, effectiveWeights, apply_ite]
  have hsign (b : Bit) : embedQsqrt2 (bitSign Qsqrt2 b) = bitSign ℂ b := by
    unfold bitSign
    split <;> simp
  rw [prefixProbability_fourier, widthZeroPrefixFactor, hmap, ← widthZeroEvaluate_correct]
  simp only [map_mul, hsign, oneBodyExact_correct, Fintype.card_fin]
  rw [pow_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [hkernel]
  split_ifs with hd
  · rw [edgeless_correlation _ _ hg, walsh_sparseMap]
    have hp : (∏ i, bitSign ℂ (observedCoefficients obs v i * d i) *
        (if d i = 0 then 1 else oneBodyWeight (a i))) =
        ∏ i, localWeight (fun i => bitSign ℂ (observedCoefficients obs v i) * oneBodyWeight (a i)) i (d i) := by
      apply Finset.prod_congr rfl
      intro i _
      rcases bit_zero_or_one (d i) with h | h <;> simp [h, localWeight, bitSign]
    rw [← hp, Finset.prod_mul_distrib]
    ring
  · simp

instance : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨(irrational_sqrt_ratCast_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)).mp
    (by simpa using irrational_sqrt_two)⟩

/-- Eager component calculation of the signed marginal factor. -/
def widthZeroPrefixFactorFast {m r : ℕ} (a : Fin m → Fin 8) (obs : Fin r → SparseRow (Fin m))
    (unobs : List (SparseRow (Fin m))) (v : Bits (Fin r)) : Qsqrt2 :=
  widthZeroEvaluateFast unobs
    (fun i => bitSign Qsqrt2 (observedCoefficients obs v i) * oneBodyExact (a i))

/-- The eager implementation yields the same exact signed factor. -/
theorem widthZeroPrefixFactorFast_correct {m r : ℕ} (a : Fin m → Fin 8)
    (obs : Fin r → SparseRow (Fin m)) (unobs : List (SparseRow (Fin m))) (v : Bits (Fin r)) :
    widthZeroPrefixFactorFast a obs unobs v = widthZeroPrefixFactor a obs unobs v :=
  widthZeroEvaluateFast_correct _ _

/-- The exact standard pair of rational coordinates for a normalized width-zero prefix. -/
def widthZeroPrefixExact {m r : ℕ} (a : Fin m → Fin 8) (obs : Fin r → SparseRow (Fin m))
    (unobs : List (SparseRow (Fin m))) (v : Bits (Fin r)) : Qsqrt2 :=
  widthZeroPrefixFactorFast a obs unobs v /
    ((2 : Qsqrt2) ^ r *
      widthZeroPrefixFactorFast a (Fin.elim0 : Fin 0 → SparseRow (Fin m)) (unobs ++ List.ofFn obs) 0)

/-- For a normalized shared path representation, the executable result is its exact prefix probability. -/
theorem widthZeroPrefixExact_correct {m r : ℕ} (a : Fin m → Fin 8)
    (obs : Fin r → SparseRow (Fin m)) (unobs : List (SparseRow (Fin m))) (v : Bits (Fin r))
    (global κ : ℂ) (hg : global * conj global = 1)
    (hnormalized : prefixProbability (sparseMap (Fin.elim0 : Fin 0 → SparseRow (Fin m)))
      (sparseMap (unobs ++ List.ofFn obs).get) (edgelessPhase a global) κ 0 = 1) :
    embedQsqrt2 (widthZeroPrefixExact a obs unobs v) =
      prefixProbability (sparseMap obs) (sparseMap unobs.get) (edgelessPhase a global) κ v := by
  let emptyObs : Fin 0 → SparseRow (Fin m) := Fin.elim0
  let A := κ * conj κ * (2 : ℂ) ^ (unobs.length + m)
  let D := (2 : ℂ) ^ r *
    embedQsqrt2 (widthZeroPrefixFactor a emptyObs (unobs ++ List.ofFn obs) 0)
  have hD : A * D = 1 := by
    have hn := (widthZeroPrefixFactor_correct a emptyObs (unobs ++ List.ofFn obs) 0 global κ hg).symm
    rw [hnormalized] at hn
    simp only [List.length_append, List.length_ofFn, Fintype.card_fin] at hn
    unfold A D
    rw [show unobs.length + r + m = (unobs.length + m) + r by omega, pow_add] at hn
    simpa only [mul_assoc] using hn
  have hne : D ≠ 0 := by
    intro h
    simp [h] at hD
  rw [widthZeroPrefixExact, widthZeroPrefixFactorFast_correct, widthZeroPrefixFactorFast_correct,
    map_div₀, map_mul, map_pow, map_ofNat, widthZeroPrefixFactor_correct _ _ _ _ _ _ hg,
    Fintype.card_fin]
  change embedQsqrt2 (widthZeroPrefixFactor a obs unobs v) / D =
    A * embedQsqrt2 (widthZeroPrefixFactor a obs unobs v)
  apply (div_eq_iff hne).mpr
  rw [mul_right_comm, hD, one_mul]

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

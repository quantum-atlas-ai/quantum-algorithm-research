module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SpectralSampling
import Mathlib.Tactic.LinearCombination

/-!

# Real edge energies as complex Hermitian quadratic forms
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

variable {I : Type} [Fintype I]

/-- The bilinear form computed from a real matrix in vertex coordinates. -/
noncomputable def realPair (A : Matrix I I ℝ) (u v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * A i j * v j

/-- The real quadratic form of the same matrix. -/
noncomputable def realForm (A : Matrix I I ℝ) (x : I → ℝ) : ℝ := realPair A x x

theorem realPair_comm {A : Matrix I I ℝ} (hA : ∀ i j, A i j = A j i) (u v : I → ℝ) :
    realPair A u v = realPair A v u := by
  unfold realPair
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hA i j]
  ring

theorem realPair_add_left (A : Matrix I I ℝ) (u v x : I → ℝ) :
    realPair A (u + v) x = realPair A u x + realPair A v x := by
  simp only [realPair, Pi.add_apply, add_mul, sum_add_distrib]

theorem realPair_add_right (A : Matrix I I ℝ) (u v x : I → ℝ) :
    realPair A u (v + x) = realPair A u v + realPair A u x := by
  simp only [realPair, Pi.add_apply, mul_add, sum_add_distrib]

theorem realPair_single [DecidableEq I] (A : Matrix I I ℝ) (i j : I) :
    realPair A (Pi.single i 1) (Pi.single j 1) = A i j := by
  unfold realPair
  simp only [Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte]

/-- Symmetric real matrices are recovered from their quadratic forms. -/
theorem realForm_ext [DecidableEq I] {A B : Matrix I I ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (h : ∀ x, realForm A x = realForm B x) : A = B := by
  ext i j
  have hSum := h (Pi.single i 1 + Pi.single j 1)
  have hi := h (Pi.single i 1)
  have hj := h (Pi.single j 1)
  simp only [realForm, realPair_add_left, realPair_add_right, realPair_single] at hSum hi hj
  rw [hA j i, hB j i] at hSum
  linarith only [hi, hj, hSum]

theorem realForm_add (A B : Matrix I I ℝ) (x : I → ℝ) :
    realForm (A + B) x = realForm A x + realForm B x := by
  simp only [realForm, realPair, Matrix.add_apply, mul_add, add_mul, sum_add_distrib]

theorem realForm_sub (A B : Matrix I I ℝ) (x : I → ℝ) :
    realForm (A - B) x = realForm A x - realForm B x := by
  simp only [realForm, realPair, Matrix.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem realForm_smul (c : ℝ) (A : Matrix I I ℝ) (x : I → ℝ) :
    realForm (c • A) x = c * realForm A x := by
  simp only [realForm, realPair, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem realForm_sum {J : Type} (s : Finset J) (A : J → Matrix I I ℝ) (x : I → ℝ) :
    realForm (∑ j ∈ s, A j) x = ∑ j ∈ s, realForm (A j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realForm, realPair]
  | insert j s hj ih => simp only [sum_insert hj, realForm_add, ih]

theorem realForm_one [DecidableEq I] (x : I → ℝ) :
    realForm (1 : Matrix I I ℝ) x = ∑ i, x i ^ 2 := by
  unfold realForm realPair
  simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, zero_mul, mul_zero,
    sum_ite_eq, mem_univ, ↓reduceIte, pow_two]

theorem realForm_outer (u x : I → ℝ) :
    realForm (vecMulVec u u) x = (∑ i, u i * x i) ^ 2 := by
  unfold realForm realPair
  rw [pow_two, sum_mul]
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [vecMulVec_apply]
  ring

/-- Treat a real matrix as a complex matrix with zero imaginary entries. -/
noncomputable def complexify (A : Matrix I I ℝ) : Matrix I I ℂ := A.map Complex.ofReal

omit [Fintype I] in
theorem complexify_sub (A B : Matrix I I ℝ) : complexify (A - B) = complexify A - complexify B := by
  ext i j
  simp [complexify]

omit [Fintype I] in
theorem complexify_smul (t : ℝ) (A : Matrix I I ℝ) : complexify (t • A) = t • complexify A := by
  ext i j
  simp only [complexify, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.real_smul]

omit [Fintype I] in
theorem complexify_one [DecidableEq I] : complexify (1 : Matrix I I ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexify, Matrix.one_apply, h]

omit [Fintype I] in
theorem complexify_sum {J : Type} (s : Finset J) (A : J → Matrix I I ℝ) :
    complexify (∑ j ∈ s, A j) = ∑ j ∈ s, complexify (A j) := by
  ext i k
  simp only [complexify, Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]

/-- The complex Hermitian form splits into the real and imaginary quadratic forms
because the mixed terms cancel by real symmetry. -/
theorem complexify_form (A : Matrix I I ℝ) (hs : ∀ i j, A i j = A j i) (z : I → ℂ) :
    star z ⬝ᵥ (complexify A *ᵥ z) =
      ((realForm A (fun i => (z i).re) + realForm A (fun i => (z i).im) : ℝ) : ℂ) := by
  have hExpand (i j : I) :
      star (z i) * ((A i j : ℝ) : ℂ) * z j =
        ((z i).re * A i j * (z j).re + (z i).im * A i j * (z j).im : ℝ) +
          ((z i).re * A i j * (z j).im - (z i).im * A i j * (z j).re : ℝ) * Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  conv_lhs =>
    simp only [dotProduct, mulVec, complexify, Matrix.map_apply, Pi.star_apply,
      Finset.mul_sum, ← mul_assoc]
  simp only [hExpand, sum_add_distrib, ← Complex.ofReal_sum, ← sum_mul, sum_sub_distrib]
  have hCross := realPair_comm hs (fun i => (z i).re) (fun i => (z i).im)
  unfold realPair at hCross
  rw [hCross, sub_self]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, realForm, realPair]

/-- Checking the real quadratic form suffices for positivity of the complex matrix. -/
theorem complexify_posSemidef (A : Matrix I I ℝ) (hs : ∀ i j, A i j = A j i)
    (h : ∀ x, 0 ≤ realForm A x) : (complexify A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, complexify, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, hs j i]
  · intro z
    rw [complexify_form A hs]
    exact Complex.nonneg_iff.mpr ⟨add_nonneg (h (fun i => (z i).re)) (h (fun i => (z i).im)), rfl⟩

/-- A matrix order certificate implies the corresponding real quadratic order. -/
theorem realForm_le_of_complexify_le {A B : Matrix I I ℝ} (hs : ∀ i j, (B - A) i j = (B - A) j i)
    (h : complexify A ≤ complexify B) (x : I → ℝ) :
    realForm A x ≤ realForm B x := by
  have hp : (complexify (B - A)).PosSemidef := by rwa [complexify_sub, ← Matrix.le_iff]
  have hz := hp.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  rw [complexify_form _ hs] at hz
  have hz' : 0 ≤ realForm (B - A) x := by
    simpa only [Complex.ofReal_re, Complex.ofReal_im, realForm, realPair, mul_zero, sum_const_zero,
      add_zero] using (Complex.nonneg_iff.mp hz).1
  exact sub_nonneg.mp ((realForm_sub B A x) ▸ hz')

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTContextModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetimePipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableFootprint
set_option backward.isDefEq.respectTransparency false
/-! Aggregate buffer sizes: source conversion is linear in encoded payload;
defects and toNat copies are controlled by their actual input word lengths. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private theorem context_shift_bits (e b : ℕ) (z : ℤ) :
    (gaussianShortShiftScalar e b z).natAbs.size ≤ z.natAbs.size + b := by
  rw [gaussian_short_shift_scalar_eq]
  exact (gaussian_shift_scalar_bits e b z).trans (by omega)

/-- G323: summing source words avoids a spurious N times input-payload bound. -/
theorem gaussian_fft_context_source_bound (d b : ℕ) (input : GaussianDyadicArray d) :
    gaussianVectorFootprint (gaussianBinarySourceArray d b input).values ≤
      gaussianArrayPayload input + 2 * (d + 1) * b + (d + 1).size + 1 := by
  rw [gaussian_binary_source_array_value]
  dsimp only [gaussianVectorFootprint]
  simp only [Vector.getElem_ofFn, gaussianShortShiftReencode, gaussianArrayInput]
  have point (i : Fin (d + 1)) := Nat.add_le_add
    (context_shift_bits input.precision b input.coefficients[i.val].1)
    (context_shift_bits input.precision b input.coefficients[i.val].2)
  calc
    _ ≤ (d + 1).size + 1 + ∑ i : Fin (d + 1),
        (input.coefficients[i.val].1.natAbs.size + input.coefficients[i.val].2.natAbs.size + 2 + 2 * b) := by
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum (fun i _ => by have h := point i; omega)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      dsimp only [gaussianArrayPayload]
      nlinarith only [Nat.zero_le input.precision.size]

private theorem context_defect_word (b s : ℕ) (x : GaussianDyadicScalar) :
    (gaussianIntegerDefect b s x).natAbs.size + 1 ≤
      4 * (x.1.natAbs.size + x.2.natAbs.size + 2) + (2 * b + s + 8) := by
  let m := x.1.natAbs.size + x.2.natAbs.size
  have power (e : ℕ) : ((2 : ℤ) ^ e).natAbs.size = e + 1 := by
    simp only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow]
  have hr := gaussian_integer_mul_bits x.1 x.1 _ _ (le_refl _) (le_refl _)
  have hi := gaussian_integer_mul_bits x.2 x.2 _ _ (le_refl _) (le_refl _)
  have hs0 := gaussian_integer_add_bits (x.1 * x.1) (x.2 * x.2) _ _ hr hi
  have hs : (x.1 * x.1 + x.2 * x.2).natAbs.size ≤ 2 * m + 1 := by
    dsimp only [m]; omega
  have hp := gaussian_integer_mul_bits ((2 : ℤ) ^ s) (x.1 * x.1 + x.2 * x.2)
    (s + 1) (2 * m + 1) (le_of_eq (power s)) hs
  have hd := gaussian_integer_add_bits ((2 : ℤ) ^ (2 * b + s)) ((2 : ℤ) ^ (2 * b))
    (2 * b + s + 1) (2 * b + 1) (le_of_eq (power _)) (le_of_eq (power _))
  have hn : (-((2 : ℤ) ^ s * (x.1 * x.1 + x.2 * x.2))).natAbs.size ≤
      s + 1 + (2 * m + 1) := by simpa only [Int.natAbs_neg] using hp
  have h := gaussian_integer_add_bits
    ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b))
    (-((2 : ℤ) ^ s * (x.1 * x.1 + x.2 * x.2))) _ _ hd hn
  change (gaussianIntegerDefect b s x).natAbs.size ≤ _ at h
  dsimp only [m] at h
  omega

private theorem context_nat_footprint {n : ℕ} (xs : Vector ℤ n) :
    gaussianNatVectorFootprint (xs.map Int.toNat) ≤ gaussianIntVectorFootprint xs := by
  dsimp only [gaussianNatVectorFootprint, gaussianIntVectorFootprint]
  simp only [Vector.getElem_map]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  have h : xs[j.val].toNat ≤ xs[j.val].natAbs := by
    cases xs[j.val] <;> simp
  exact Nat.add_le_add_right (Nat.size_le_size h) 1

/-- G324: data buffers, not scalar scratch or fee-record payloads. -/
theorem gaussian_fft_context_defect_buffers (n b s : ℕ) (xs : Vector GaussianDyadicScalar n) :
    let ds := xs.map (gaussianIntegerDefect b s)
    gaussianIntVectorFootprint ds ≤ 4 * gaussianVectorFootprint xs + n * (2 * b + s + 8) ∧
    gaussianNatVectorFootprint (ds.map Int.toNat) ≤ gaussianIntVectorFootprint ds := by
  refine ⟨?_, context_nat_footprint _⟩
  dsimp only [gaussianIntVectorFootprint, gaussianVectorFootprint]
  simp only [Vector.getElem_map]
  calc
    _ ≤ n.size + 1 + ∑ j : Fin n,
        (4 * (xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size + 2) + (2 * b + s + 8)) := by
      exact Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => context_defect_word b s xs[j.val])) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

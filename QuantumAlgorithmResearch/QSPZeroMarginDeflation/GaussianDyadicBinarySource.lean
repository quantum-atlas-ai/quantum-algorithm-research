module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySourceModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Source scan fees depend on encoded exponent length, not its value.
The old short-shift semantics and coefficient vector are preserved exactly. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- All three branches preserve the original total downward conversion. -/
theorem gaussian_binary_source_scalar_value (e b : ℕ) (n : ℤ) :
    (gaussianBinarySourceScalar e b n).value = gaussianShortShiftScalar e b n := by
  unfold gaussianBinarySourceScalar gaussianShortShiftScalar
  split_ifs <;> simp only [(gaussian_signed_mul_certificate _ _).1,
    (gaussian_charged_signed_certificate _ _).1, (gaussian_signed_division_correct _ _).1,
    Nat.cast_pow, Nat.cast_ofNat]

/-- G222: the upward branch uses the operand-sensitive multiplication bound;
the downward full-division branch can only construct a short denominator. -/
theorem gaussian_binary_source_scalar_certificate (e b : ℕ) (n : ℤ) :
    let r := gaussianBinarySourceScalar e b n
    r.value = gaussianShortShiftScalar e b n ∧
      r.charge ≤ 2048 * (n.natAbs.size + 1) * (n.natAbs.size + b + e.size + b.size + 8) := by
  refine ⟨gaussian_binary_source_scalar_value e b n, ?_⟩
  let m := n.natAbs.size
  let S := m + b + e.size + b.size + 8
  let base := 8 * (m + e.size + b.size + b + 2)
  have hS : 8 ≤ S := by dsimp only [S]; omega
  have hbase : base ≤ 8 * S := by dsimp only [base, S]; omega
  have hmS : m + 1 ≤ S := by dsimp only [S]; omega
  have hunit : S ≤ (m + 1) * S := Nat.le_mul_of_pos_left _ (by omega)
  change (gaussianBinarySourceScalar e b n).charge ≤ 2048 * (m + 1) * S
  by_cases he : e ≤ b
  · simp only [gaussianBinarySourceScalar, if_pos he]
    change base + (b - e + 1) + (gaussianSignedMul n ((2 : ℤ) ^ (b - e))).charge ≤ _
    have hbits : ((2 : ℤ) ^ (b - e)).natAbs.size = b - e + 1 := by
      norm_num [Int.natAbs_pow, Nat.size_pow]
    have hc := gaussian_signed_mul_operand_charge n ((2 : ℤ) ^ (b - e))
    rw [hbits] at hc
    have hsmall : m + (b - e + 1) + 2 ≤ S := by dsimp only [S]; omega
    have hpow : b - e + 1 ≤ S := by dsimp only [S]; omega
    have hinit : b - e + 1 + 1 ≤ S := by dsimp only [S]; omega
    have hmul : (gaussianSignedMul n ((2 : ℤ) ^ (b - e))).charge ≤ S + 16 * m * S + 6 * S := by
      apply hc.trans
      change b - e + 1 + 1 + 16 * m * (m + (b - e + 1) + 2) + 6 * (m + (b - e + 1) + 2) ≤ _
      gcongr
    calc
      _ ≤ 8 * S + S + (S + 16 * m * S + 6 * S) := Nat.add_le_add (Nat.add_le_add hbase hpow) hmul
      _ = 16 * (m + 1) * S := by ring
      _ ≤ 2048 * (m + 1) * S := by gcongr; norm_num
  · by_cases hs : n.natAbs.size ≤ e - b
    · simp only [gaussianBinarySourceScalar, if_neg he, if_pos hs]
      change base + 2 ≤ _
      nlinarith only [hbase, hS, hunit]
    · simp only [gaussianBinarySourceScalar, if_neg he, if_neg hs]
      change base + (e - b + 1) + (gaussianChargedSignedDivision n (2 ^ (e - b))).charge ≤ _
      have hden : (2 ^ (e - b) : ℕ).size ≤ m := by rw [Nat.size_pow]; dsimp only [m]; omega
      have hc := (gaussian_charged_signed_certificate n (2 ^ (e - b))).2
      have hquad : (gaussianChargedSignedDivision n (2 ^ (e - b))).charge ≤ 256 * (m + 1) ^ 2 := by
        apply hc.trans
        have h := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left
          (show n.natAbs.size + (2 ^ (e - b) : ℕ).size + 2 ≤ 2 * (m + 1) by dsimp only [m] at *; omega) 2)
        nlinarith only [h]
      have hprod := Nat.mul_le_mul_left (m + 1) hmS
      have hpow : e - b + 1 ≤ S := by rw [Nat.size_pow] at hden; omega
      nlinarith only [hbase, hquad, hprod, hpow, hunit]

/-- Every returned pair is the old source conversion at the same index. -/
theorem gaussian_binary_source_array_value (d b : ℕ) (input : GaussianDyadicArray d) :
    (gaussianBinarySourceArray d b input).values =
      Vector.ofFn (gaussianShortShiftReencode (gaussianArrayInput input) b) := by
  apply Vector.ext
  intro i hi
  simp only [gaussianBinarySourceArray, Vector.getElem_map, Vector.getElem_ofFn,
    gaussian_binary_source_scalar_value, gaussianShortShiftReencode, gaussianArrayInput]

/-- G223: summing the operand-sensitive fees gives a quadratic encoded-input
bound, not a factor of the numeric source exponent or an arbitrary closure cost. -/
theorem gaussian_binary_source_array_certificate (d b : ℕ) (input : GaussianDyadicArray d) :
    let r := gaussianBinarySourceArray d b input
    r.values = Vector.ofFn (gaussianShortShiftReencode (gaussianArrayInput input) b) ∧
      r.charge ≤ 8192 * (gaussianArrayPayload input + b + 8) ^ 2 := by
  refine ⟨gaussian_binary_source_array_value d b input, ?_⟩
  let c (i : Fin (d + 1)) := input.coefficients[i.val].1.natAbs.size +
    input.coefficients[i.val].2.natAbs.size + 2
  let C := ∑ i : Fin (d + 1), c i
  let L := gaussianArrayPayload input
  let U := L + b + 8
  have hLC : L = input.precision.size + C := rfl
  have hCL : C ≤ L := by omega
  have hU : 8 ≤ U := by dsimp only [U]; omega
  have hCs (i : Fin (d + 1)) : c i ≤ C :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  have hcount : 2 * (d + 1) ≤ C := by
    calc
      _ = ∑ _i : Fin (d + 1), (2 : ℕ) := by simp [mul_comm]
      _ ≤ C := Finset.sum_le_sum (fun i _ => by dsimp only [c]; omega)
  have hC : C ≤ U := by dsimp only [U]; omega
  have hbsize : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hNsize : (d + 1).size ≤ d + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hN : d + 1 ≤ U := by omega
  have hNs : (d + 1).size + 1 ≤ U := by omega
  have hheader : input.precision.size + b.size + 2 ≤ U := by dsimp only [U]; omega
  have hfees (i : Fin (d + 1)) :
      (gaussianBinarySourceScalar input.precision b input.coefficients[i.val].1).charge +
      (gaussianBinarySourceScalar input.precision b input.coefficients[i.val].2).charge ≤ 4096 * c i * U := by
    have hci := hCs i
    have h1 := (gaussian_binary_source_scalar_certificate input.precision b input.coefficients[i.val].1).2
    have h2 := (gaussian_binary_source_scalar_certificate input.precision b input.coefficients[i.val].2).2
    have hs1 : input.coefficients[i.val].1.natAbs.size + b + input.precision.size + b.size + 8 ≤ 2 * U := by
      dsimp only [c] at hci
      dsimp only [U]
      omega
    have hs2 : input.coefficients[i.val].2.natAbs.size + b + input.precision.size + b.size + 8 ≤ 2 * U := by
      dsimp only [c] at hci
      dsimp only [U]
      omega
    have hm1 := Nat.mul_le_mul_left (2048 * (input.coefficients[i.val].1.natAbs.size + 1)) hs1
    have hm2 := Nat.mul_le_mul_left (2048 * (input.coefficients[i.val].2.natAbs.size + 1)) hs2
    dsimp only [c]
    nlinarith only [h1, h2, hm1, hm2]
  have hsum : (∑ i : Fin (d + 1),
      ((gaussianBinarySourceScalar input.precision b input.coefficients[i.val].1).charge +
       (gaussianBinarySourceScalar input.precision b input.coefficients[i.val].2).charge)) ≤ 4096 * C * U := by
    calc
      _ ≤ ∑ i : Fin (d + 1), 4096 * c i * U := Finset.sum_le_sum (fun i _ => hfees i)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hcprod : 4096 * C * U ≤ 4096 * U ^ 2 := by
    have h := Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right U hC)
    nlinarith only [h]
  have hindex : (d + 1) * (4 * ((d + 1).size + 1)) ≤ 4 * U ^ 2 := by
    have h := Nat.mul_le_mul hN hNs
    nlinarith only [h]
  have hUsq : U ≤ U ^ 2 := by nlinarith only [hU]
  change (gaussianBinarySourceArray d b input).charge ≤ 8192 * U ^ 2
  dsimp only [gaussianBinarySourceArray]
  simp only [Vector.getElem_map, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib] at hsum
  nlinarith only [hsum, hcprod, hindex, hheader, hUsq]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

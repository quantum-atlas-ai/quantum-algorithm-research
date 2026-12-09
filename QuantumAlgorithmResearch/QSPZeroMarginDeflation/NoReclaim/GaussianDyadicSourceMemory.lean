import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceMemoryModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicMulMemory
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlannedScanModel
import Mathlib.Algebra.BigOperators.Group.List.Basic
set_option backward.isDefEq.respectTransparency false
/-! Complete SOURCE record erasure and original-encoded-input arena bounds.
The following consumer passes the actual converted values to the generic R31
body; no storage bound on that subsequent body is asserted. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

private theorem source_power_value (m : ℕ) : Nat.shiftLeft 1 m = 2 ^ m := by
  change (1 : ℕ) <<< m = 2 ^ m
  exact Nat.one_shiftLeft m

/-- G290: value AND the full old receipt. No reference producer supplies data. -/
theorem gaussian_memory_source_scalar_erasure (e b : ℕ) (n : ℤ) :
    (gaussianMemorySourceScalar e b n).erasure = gaussianBinarySourceScalar e b n := by
  simp only [gaussianMemorySourceScalar, gaussianBinarySourceScalar,
    gaussianScanNatSize, gaussianScanNatSub, gaussianScanNatPow2, gaussianScanNatCast,
    source_power_value, gaussian_memory_signed_mul_erasure,
    gaussian_memory_signed_erasure, Nat.cast_pow, Nat.cast_ofNat, gaussianScanIntNeg]
  split_ifs <;> rfl

theorem gaussian_source_scalar_width (e b : ℕ) (n : ℤ) :
    (gaussianBinarySourceScalar e b n).value.natAbs.size ≤ n.natAbs.size + b + 1 := by
  unfold gaussianBinarySourceScalar
  split_ifs with he hs hn
  · dsimp only
    rw [(gaussian_signed_mul_certificate _ _).1]
    have hp : ((2 : ℤ) ^ (b-e)).natAbs.size = b-e+1 := by
      norm_num [Int.natAbs_pow, Nat.size_pow]
    have hm := gaussian_integer_mul_bits n ((2 : ℤ) ^ (b-e)) n.natAbs.size (b-e+1)
      (by rfl) (by omega)
    omega
  · simp
  · simp
  · dsimp only
    rw [(gaussian_charged_signed_certificate _ _).1,
      (gaussian_signed_division_correct _ _).1]
    have hsize := Nat.size_le_size (Int.natAbs_ediv_le_natAbs n (2 ^ (e-b) : ℕ))
    omega

theorem gaussian_source_scalar_copy_charge (e b : ℕ) (n : ℤ) :
    (gaussianBinarySourceScalar e b n).value.natAbs.size + n.natAbs.size + b + 2 ≤
      (gaussianBinarySourceScalar e b n).charge := by
  have hw := gaussian_source_scalar_width e b n
  unfold gaussianBinarySourceScalar at hw ⊢
  split_ifs at * <;> dsimp only at * <;> omega

/-- G291: actual primitive allocations and all scalar copies fit the old fee. -/
theorem gaussian_memory_source_scalar_allocation (e b : ℕ) (n : ℤ) :
    gaussianDivisionAllocated (gaussianMemorySourceScalar e b n).allocations ≤
      4096 * (gaussianBinarySourceScalar e b n).charge := by
  have hw : n.natAbs.size.size ≤ n.natAbs.size := Nat.size_le.mpr Nat.lt_two_pow_self
  by_cases he : e ≤ b
  · have hd := Nat.size_le_size (Nat.sub_le b e)
    have hp : ((2 : ℤ) ^ (b-e)).natAbs.size = b-e+1 := by
      norm_num [Int.natAbs_pow, Nat.size_pow]
    have ha := gaussian_memory_signed_mul_allocation n ((2 : ℤ) ^ (b-e))
    have hv : (gaussianSignedMul n ((2 : ℤ) ^ (b-e))).value.natAbs.size ≤
        n.natAbs.size + (b-e+1) := by
      rw [(gaussian_signed_mul_certificate _ _).1]
      exact gaussian_integer_mul_bits _ _ _ _ (by rfl) hp.le
    simp only [gaussianMemorySourceScalar, gaussianBinarySourceScalar, if_pos he,
      gaussianScanNatSize, gaussianScanNatSub, gaussianScanNatPow2, gaussianScanNatCast,
      source_power_value, Nat.cast_pow, Nat.cast_ofNat,
      gaussian_memory_signed_mul_erasure, gaussian_division_allocated_append,
      gaussianDivisionAllocated, GaussianDivisionCell.bits,
      Nat.size_pow, Nat.add_zero]
    omega
  · have hd := Nat.size_le_size (Nat.sub_le e b)
    by_cases hs : n.natAbs.size ≤ e-b
    · simp only [gaussianMemorySourceScalar, gaussianBinarySourceScalar, if_neg he,
        gaussianScanNatSize, gaussianScanNatSub, if_pos hs, gaussianScanIntNeg]
      split_ifs <;> simp [gaussianDivisionAllocated,
        GaussianDivisionCell.bits] <;> omega
    · have ha := (gaussian_memory_signed_certificate n (2 ^ (e-b))).2
      have hv : (gaussianChargedSignedDivision n (2 ^ (e-b))).value.quotient.natAbs.size ≤
          n.natAbs.size := by
        rw [(gaussian_charged_signed_certificate _ _).1,
          (gaussian_signed_division_correct _ _).1]
        exact Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
      simp only [gaussianMemorySourceScalar, gaussianBinarySourceScalar, if_neg he,
        gaussianScanNatSize, gaussianScanNatSub, if_neg hs, gaussianScanNatPow2,
        source_power_value, gaussian_memory_signed_erasure,
        gaussian_division_allocated_append, gaussianDivisionAllocated,
        GaussianDivisionCell.bits, Nat.size_pow, Nat.add_zero]
      omega

/-- Symbolic short-branch ledger: no power, cast, multiplication or division
cells can occur, however large the encoded exponent is. -/
theorem gaussian_memory_source_short_trace (e b : ℕ) (n : ℤ)
    (he : b < e) (hs : n.natAbs.size ≤ e-b) :
    (gaussianMemorySourceScalar e b n).allocations =
      [.natural n.natAbs, .natural n.natAbs.size, .natural (e-b), .control 32,
        .integer (if n < 0 then -1 else 0), .integer (if n < 0 then -1 else 0), .control 4] := by
  simp only [gaussianMemorySourceScalar, if_neg (Nat.not_le.mpr he),
    gaussianScanNatSize, gaussianScanNatSub, if_pos hs, gaussianScanIntNeg]
  split_ifs <;> rfl

/-- G292: full array record equality, including every scalar's old charge. -/
theorem gaussian_memory_source_array_erasure (d b : ℕ) (input : GaussianDyadicArray d) :
    (gaussianMemorySourceArray d b input).erasure = gaussianBinarySourceArray d b input := by
  simp only [gaussianMemorySourceArray, gaussianBinarySourceArray, Vector.map_map,
    Function.comp_def, Vector.getElem_map, gaussian_memory_source_scalar_erasure]

private theorem source_allocated_ofFn {n : ℕ} (f : Fin n → List GaussianDivisionCell) :
    gaussianDivisionAllocated ((List.ofFn f).flatten) =
      ∑ i, gaussianDivisionAllocated (f i) := by
  induction n with
  | zero => simp [gaussianDivisionAllocated]
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, gaussian_division_allocated_append, ih,
      Fin.sum_univ_succ]

theorem gaussian_source_array_initial_cells (d b : ℕ) (input : GaussianDyadicArray d) :
    gaussianDivisionAllocated (gaussianSourceArrayInitialCells d b input) =
      gaussianSourceArrayInputBits d b input := by
  simp only [gaussianSourceArrayInitialCells, gaussian_division_allocated_append,
    gaussianDivisionAllocated, GaussianDivisionCell.bits, source_allocated_ofFn,
    gaussianSourceMemoryPairCells, gaussianSourceArrayInputBits, gaussianArrayPayload,
    Nat.add_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  omega

private theorem source_frame_allocation (d b : ℕ) (input : GaussianDyadicArray d)
    (i : Fin (d + 1)) :
    let re := gaussianMemorySourceScalar input.precision b input.coefficients[i.val].1
    let im := gaussianMemorySourceScalar input.precision b input.coefficients[i.val].2
    gaussianDivisionAllocated (gaussianSourceMemoryFrame i.val input.coefficients[i.val] re im) +
      gaussianDivisionAllocated (gaussianSourceMemoryPairCells (re.erasure.value, im.erasure.value)) ≤
    8192 * ((gaussianBinarySourceScalar input.precision b input.coefficients[i.val].1).charge +
      (gaussianBinarySourceScalar input.precision b input.coefficients[i.val].2).charge +
      4 * ((d + 1).size + 1)) := by
  have h1 := gaussian_memory_source_scalar_allocation input.precision b input.coefficients[i.val].1
  have h2 := gaussian_memory_source_scalar_allocation input.precision b input.coefficients[i.val].2
  have hc1 := gaussian_source_scalar_copy_charge input.precision b input.coefficients[i.val].1
  have hc2 := gaussian_source_scalar_copy_charge input.precision b input.coefficients[i.val].2
  have hi := Nat.size_le_size (Nat.le_of_lt i.isLt)
  have hn := Nat.size_le_size (show i.val + 1 ≤ d + 1 by omega)
  dsimp only
  simp only [gaussianSourceMemoryFrame, gaussianSourceMemoryPairCells,
    gaussianScanNatAdd, gaussian_division_allocated_append, gaussianDivisionAllocated,
    GaussianDivisionCell.bits, gaussian_memory_source_scalar_erasure, Nat.add_zero]
  omega

/-- An intermediate bridge to the original actual source fee, without changing
the final G293 original-input target. Both array maps are counted. -/
theorem gaussian_memory_source_array_allocation (d b : ℕ) (input : GaussianDyadicArray d) :
    gaussianDivisionAllocated (gaussianMemorySourceArray d b input).allocations ≤
      8192 * ((gaussianBinarySourceArray d b input).charge + gaussianArrayPayload input +
        (d + 1).size + b.size + 16) := by
  have hsum := Finset.sum_le_sum (fun (i : Fin (d + 1)) (_ : i ∈ Finset.univ) =>
    source_frame_allocation d b input i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [gaussianMemorySourceArray, gaussian_division_allocated_append,
    gaussianDivisionAllocated, GaussianDivisionCell.bits, source_allocated_ofFn,
    Vector.getElem_map, gaussianBinarySourceArray, Nat.add_zero]
  omega

private theorem source_input_count (d : ℕ) (input : GaussianDyadicArray d) :
    2 * (d + 1) ≤ gaussianArrayPayload input := by
  have hc : 2 * (d + 1) ≤ ∑ i : Fin (d + 1),
      (input.coefficients[i.val].1.natAbs.size + input.coefficients[i.val].2.natAbs.size + 2) := by
    calc
      _ = ∑ _i : Fin (d + 1), (2 : ℕ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by omega)
  dsimp only [gaussianArrayPayload]
  omega

/-- G293: actual arena peak, including the original representation. The encoded
source exponent contributes only through `gaussianArrayPayload`. -/
theorem gaussian_memory_source_array_peak (d b : ℕ) (input : GaussianDyadicArray d) :
    let r := gaussianMemorySourceArray d b input
    let initial := gaussianSourceArrayInputBits d b input
    gaussianDivisionArenaPeak initial r.allocations =
      initial + gaussianDivisionAllocated r.allocations ∧
    initial + gaussianDivisionAllocated r.allocations ≤
      2 ^ 40 * (gaussianArrayPayload input + b + 16) ^ 2 := by
  refine ⟨gaussian_division_arena_peak _ _, ?_⟩
  have ha := gaussian_memory_source_array_allocation d b input
  have hc := (gaussian_binary_source_array_certificate d b input).2
  have hn := source_input_count d input
  have hns : (d+1).size ≤ d+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hbs : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  let U := gaussianArrayPayload input + b + 16
  have hi : gaussianSourceArrayInputBits d b input ≤ 8 * U := by
    dsimp only [gaussianSourceArrayInputBits, U]; omega
  have he : gaussianArrayPayload input + (d+1).size + b.size + 16 ≤ 3 * U := by
    dsimp only [U]; omega
  have hq : (gaussianArrayPayload input + b + 8)^2 ≤ U^2 :=
    Nat.pow_le_pow_left (by dsimp only [U]; omega) 2
  have hu : U ≤ U^2 := by dsimp only [U]; nlinarith
  change gaussianSourceArrayInputBits d b input +
    gaussianDivisionAllocated (gaussianMemorySourceArray d b input).allocations ≤ 2^40 * U^2
  norm_num at *
  nlinarith only [ha, hc, hi, he, hq, hu]

/-- Genuine consumer: this is the R31 generic body called with this conversion's
own materialized values. It does not construct another public plan/pipeline. -/
def gaussianMemorySourcePlannedBody (d k s : ℕ) (P : GaussianFourierPrecisions) (E : ℕ)
    (input : GaussianDyadicArray d) : GaussianPlannedScanStages d k :=
  let source := gaussianMemorySourceArray d P.first input
  generalFloorPlannedScanRun d k s P E source.erasure.values

/-- Full returned-stage identity transports every field, not just a selected
coefficient. The memory bound above applies only to the source prefix. -/
theorem gaussian_memory_source_planned_body_erasure (d k s : ℕ)
    (P : GaussianFourierPrecisions) (E : ℕ) (input : GaussianDyadicArray d) :
    gaussianMemorySourcePlannedBody d k s P E input =
      generalFloorPlannedScanRun d k s P E (gaussianBinarySourceArray d P.first input).values := by
  simp only [gaussianMemorySourcePlannedBody, gaussian_memory_source_array_erasure]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

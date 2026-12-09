import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicMulMemory
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicFFTMemoryModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControl
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

theorem fft_memory_signed_division_quotient_size (n : ℤ) (D : ℕ) :
    (gaussianChargedSignedDivision n D).value.quotient.natAbs.size ≤ n.natAbs.size := by
  by_cases hD : D = 0
  · simp [gaussianChargedSignedDivision, hD]
  · rw [(gaussian_charged_signed_certificate n D).1,
      (gaussian_signed_division_correct n D).1]
    exact gaussian_integer_div_bits n D _ (Nat.pos_of_ne_zero hD) (le_refl _)

theorem fft_memory_signed_mul_sizes (x y : ℤ) :
    (gaussianSignedMul x y).value.natAbs.size +
      (gaussianSignedMul x y).rounds.size + x.natAbs.size + y.natAbs.size + 2 ≤
        (gaussianSignedMul x y).charge := by
  have hc := gaussian_signed_mul_certificate x y
  have hv : (gaussianSignedMul x y).value.natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
    rw [hc.1]
    exact gaussian_integer_mul_bits x y _ _ (le_refl _) (le_refl _)
  have hr : (gaussianSignedMul x y).rounds.size ≤ x.natAbs.size := by
    rw [hc.2.1]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  change _ ≤ (gaussianNaturalMul x.natAbs y.natAbs).charge +
    6 * (x.natAbs.size + y.natAbs.size + 2)
  omega

theorem fft_memory_signed_division_fee_lower (n : ℤ) (D : ℕ) :
    n.natAbs.size + 1 ≤ (gaussianChargedSignedDivision n D).charge := by
  unfold gaussianChargedSignedDivision
  split_ifs <;> simp only <;> omega

theorem fft_memory_complex_mul_erasure (D : ℕ) (x y : GaussianDyadicScalar) :
    (gaussianMemoryComplexMul D x y).erasure = gaussianBinaryComplexMul D x y := by
  simp only [gaussianMemoryComplexMul, gaussian_memory_signed_mul_erasure,
    gaussianScanIntSub, gaussianScanIntAdd, gaussian_memory_signed_erasure,
    gaussianBinaryComplexMul]

theorem fft_memory_complex_mul_allocation (D : ℕ) (x y : GaussianDyadicScalar) :
    gaussianDivisionAllocated (gaussianMemoryComplexMul D x y).allocations ≤
      65536 * (gaussianBinaryComplexMul D x y).charge := by
  have hac := gaussian_memory_signed_mul_allocation x.1 y.1
  have hbd := gaussian_memory_signed_mul_allocation x.2 y.2
  have had := gaussian_memory_signed_mul_allocation x.1 y.2
  have hbc := gaussian_memory_signed_mul_allocation x.2 y.1
  have hacsize := fft_memory_signed_mul_sizes x.1 y.1
  let nr := (gaussianSignedMul x.1 y.1).value - (gaussianSignedMul x.2 y.2).value
  let ni := (gaussianSignedMul x.1 y.2).value + (gaussianSignedMul x.2 y.1).value
  have hre := (gaussian_memory_signed_certificate nr D).2
  have him := (gaussian_memory_signed_certificate ni D).2
  have hnre := fft_memory_signed_division_fee_lower nr D
  have hnim := fft_memory_signed_division_fee_lower ni D
  have hqre := fft_memory_signed_division_quotient_size nr D
  have hqim := fft_memory_signed_division_quotient_size ni D
  simp only [gaussianMemoryComplexMul, gaussian_memory_signed_mul_erasure,
    gaussianScanIntSub, gaussianScanIntAdd, gaussian_memory_signed_erasure,
    gaussianFFTMemoryScalarCells, gaussian_division_allocated_append,
    gaussianDivisionAllocated, GaussianDivisionCell.bits, Nat.add_zero,
    gaussianBinaryComplexMul]
  dsimp only [nr, ni] at hre him hnre hnim hqre hqim
  omega



theorem fft_memory_scalar_alloc (x : GaussianDyadicScalar) :
    gaussianDivisionAllocated (gaussianFFTMemoryScalarCells x) =
      x.1.natAbs.size + x.2.natAbs.size + 7 := by
  simp [gaussianFFTMemoryScalarCells, gaussianDivisionAllocated, GaussianDivisionCell.bits]
  omega

theorem fft_memory_flatten_alloc (cs : List (List GaussianDivisionCell)) :
    gaussianDivisionAllocated cs.flatten = (cs.map gaussianDivisionAllocated).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [gaussian_division_allocated_append, ih]

theorem fft_memory_ofFn_alloc {n : ℕ} (cs : Fin n → List GaussianDivisionCell) :
    gaussianDivisionAllocated (List.ofFn cs).flatten =
      ∑ j : Fin n, gaussianDivisionAllocated (cs j) := by
  rw [fft_memory_flatten_alloc, List.map_ofFn, List.sum_ofFn]
  rfl

theorem fft_memory_collect_alloc {n : ℕ} {α : Type}
    (rs : Vector (GaussianDivisionMemoryResult α) n) :
    gaussianDivisionAllocated (gaussianFFTMemoryCollect rs) =
      ∑ j : Fin n, gaussianDivisionAllocated rs[j.val].allocations := by
  exact fft_memory_ofFn_alloc _

theorem fft_memory_entry_alloc (k : ℕ) (x : GaussianDyadicScalar) :
    gaussianDivisionAllocated (gaussianFFTMemoryEntry k x) ≤ 8 * gaussianFFTMoveCharge k x := by
  simp only [gaussianFFTMemoryEntry, gaussian_division_allocated_append,
    fft_memory_scalar_alloc, gaussianDivisionAllocated, GaussianDivisionCell.bits,
    Nat.add_zero, gaussianFFTMoveCharge]
  omega

theorem fft_memory_entries_alloc {n : ℕ} (k : ℕ) (xs : Vector GaussianDyadicScalar n) :
    gaussianDivisionAllocated (gaussianFFTMemoryEntries k xs) ≤
      8 * ∑ j : Fin n, gaussianFFTMoveCharge k xs[j.val] := by
  unfold gaussianFFTMemoryEntries
  rw [fft_memory_ofFn_alloc, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => fft_memory_entry_alloc k xs[j.val])

theorem fft_memory_butterfly_alloc (k : ℕ) (b : Bool) (x y : GaussianDyadicScalar) :
    gaussianDivisionAllocated (gaussianMemoryFFTButterfly k b x y).allocations ≤
      16 * (gaussianFFTMoveCharge k x + gaussianFFTMoveCharge k y +
        gaussianFFTMoveCharge k (gaussianMemoryFFTButterfly k b x y).erasure) := by
  cases b <;>
    simp only [gaussianMemoryFFTButterfly, Bool.false_eq_true, ↓reduceIte,
      gaussianScanIntAdd, gaussianScanIntSub, gaussian_division_allocated_append,
      gaussianFFTMemoryEntry, fft_memory_scalar_alloc, gaussianDivisionAllocated,
      GaussianDivisionCell.bits, Nat.add_zero, gaussianFFTMoveCharge] <;> omega

theorem fft_memory_conjugate_alloc (k : ℕ) (x : GaussianDyadicScalar) :
    gaussianDivisionAllocated (gaussianMemoryFFTConjugate k x).allocations ≤
      16 * gaussianFFTMoveCharge k x := by
  simp only [gaussianMemoryFFTConjugate, gaussianScanIntNeg,
    gaussian_division_allocated_append, gaussianFFTMemoryEntry, fft_memory_scalar_alloc,
    gaussianDivisionAllocated, GaussianDivisionCell.bits, Nat.add_zero,
    gaussianFFTMoveCharge, Int.natAbs_neg]
  omega

theorem fft_memory_product_copies_alloc (k : ℕ) (x y z : GaussianDyadicScalar) :
    gaussianDivisionAllocated (gaussianFFTMemoryEntry k x ++ gaussianFFTMemoryScalarCells y ++
      [.control 4]) ≤
      16 * (gaussianFFTMoveCharge k x + gaussianFFTMoveCharge k y + gaussianFFTMoveCharge k z) := by
  simp only [gaussianFFTMemoryEntry, gaussian_division_allocated_append,
    fft_memory_scalar_alloc, gaussianDivisionAllocated, GaussianDivisionCell.bits,
    Nat.add_zero, gaussianFFTMoveCharge]
  omega

private theorem complex_erasure (D : ℕ) (x y : GaussianDyadicScalar) :
    (gaussianMemoryComplexMul D x y).erasure = gaussianBinaryComplexMul D x y := by
  simp only [gaussianMemoryComplexMul, gaussian_memory_signed_mul_erasure,
    gaussianScanIntSub, gaussianScanIntAdd, gaussian_memory_signed_erasure,
    gaussianBinaryComplexMul]

private theorem butterfly_erasure (k : ℕ) (b : Bool) (x y : GaussianDyadicScalar) :
    (gaussianMemoryFFTButterfly k b x y).erasure =
      if b then gaussianScalarSub x y else gaussianScalarAdd x y := by
  cases b <;> rfl

private theorem vector_map_ofFn {α β : Type} {n : ℕ} (f : α → β) (g : Fin n → α) :
    (Vector.ofFn g).map f = Vector.ofFn (fun i => f (g i)) := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map, Vector.getElem_ofFn]

private theorem butterfly_decide (k n : ℕ) (x y : GaussianDyadicScalar) :
    (if (decide (¬ n < 2 ^ k)) then gaussianScalarSub x y else gaussianScalarAdd x y) =
      if n < 2 ^ k then gaussianScalarAdd x y else gaussianScalarSub x y := by
  by_cases h : n < 2 ^ k <;> simp only [h, not_true_eq_false, not_false_eq_true,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem pow2_erasure (k : ℕ) : (gaussianScanNatPow2 k).value = 2 ^ k :=
  Nat.one_shiftLeft k

theorem gaussian_memory_fft_control_erasure (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianMemoryFFTControl D k t xs).erasure = gaussianFFTControl D k t xs := by
  induction k with
  | zero =>
    simp only [gaussianMemoryFFTControl, gaussianFFTControl]
    have hm : xs.map (fun x => (x.1, x.2)) = xs := by
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_map]
    rw [hm]
  | succ k ih =>
    simp only [gaussianMemoryFFTControl, gaussianFFTControl, gaussianScanNatAdd,
      pow2_erasure, ih, Vector.getElem_ofFn, complex_erasure,
      butterfly_erasure, vector_map_ofFn, butterfly_decide, ← two_mul]

theorem gaussian_memory_fft_control_positive_erasure (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianMemoryFFTControlPositive D k t xs).erasure = gaussianFFTControlPositive D k t xs := by
  simp only [gaussianMemoryFFTControlPositive, gaussianFFTControlPositive,
    Vector.map_map, gaussianMemoryFFTConjugate, gaussianScanIntNeg,
    gaussian_memory_fft_control_erasure, Function.comp_def]
  rfl

theorem fft_memory_old_metadata (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTControl D k t xs).binary.run.products.size ≤ 2 * k + 1 ∧
    (gaussianFFTControl D k t xs).binary.run.additions.size ≤ 2 * k + 1 := by
  rw [gaussian_fft_control_value, gaussian_binary_fft_value]
  have hc := gaussian_shared_fft_counts (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val])
  have hk : k ≤ (2 : ℕ) ^ k := (show k < 2 ^ k from Nat.lt_two_pow_self).le
  have hm := Nat.mul_le_mul_right (2 ^ k) hk
  rw [← pow_add] at hm
  have hb : (k * 2 ^ k).size ≤ 2 * k + 1 := by
    simpa only [Nat.size_pow, two_mul] using Nat.size_le_size hm
  have hp : (gaussianSharedFFT (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val])).products ≤ k * 2 ^ k := by
    nlinarith only [hc.1]
  exact ⟨(Nat.size_le_size hp).trans hb, hc.2 ▸ hb⟩



private theorem node_power_value (m : ℕ) : Nat.shiftLeft 1 m = 2 ^ m := by
  change (1 : ℕ) <<< m = 2 ^ m
  exact Nat.one_shiftLeft m

private theorem node_add_size (n m : ℕ) : (n + m).size ≤ max n.size m.size + 1 := by
  have h := gaussian_integer_add_bits (n : ℤ) (m : ℤ) n.size m.size (by simp) (by simp)
  simpa only [← Nat.cast_add, Int.natAbs_natCast] using h

set_option maxHeartbeats 1000000 in
theorem gaussian_fft_memory_node_allocation (k ep op ea oa : ℕ)
    (hep : ep.size ≤ 2*k+1) (hop : op.size ≤ 2*k+1)
    (hea : ea.size ≤ 2*k+1) (hoa : oa.size ≤ 2*k+1) :
    gaussianDivisionAllocated (gaussianFFTMemoryNodeCells k ep op ea oa) ≤
      64 * (k + 2) := by
  have hk : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hkn : (k+1).size ≤ k+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp : (ep+op).size ≤ 2*k+2 :=
    (node_add_size ep op).trans (by omega)
  have ha : (ea+oa).size ≤ 2*k+2 :=
    (node_add_size ea oa).trans (by omega)
  have hpc : (ep+op+2^k).size ≤ 2*k+3 := by
    have hs := node_add_size (ep+op) (2^k)
    simp only [Nat.size_pow] at hs
    omega
  have hac : (ea+oa+2^(k+1)).size ≤ 2*k+3 := by
    have hs := node_add_size (ea+oa) (2^(k+1))
    simp only [Nat.size_pow] at hs
    omega
  simp only [gaussianFFTMemoryNodeCells, gaussianScanNatAdd, gaussianScanNatPow2,
    node_power_value, gaussianDivisionAllocated, GaussianDivisionCell.bits,
    Nat.size_pow, Nat.add_zero]
  omega

theorem gaussian_fft_memory_node_header (D k ep op ea oa : ℕ)
    (hep : ep.size ≤ 2*k+1) (hop : op.size ≤ 2*k+1)
    (hea : ea.size ≤ 2*k+1) (hoa : oa.size ≤ 2*k+1) :
    gaussianDivisionAllocated (gaussianFFTMemoryNodeCells k ep op ea oa) ≤
      gaussianFFTHeaderCharge D (k+1) := by
  have hn := gaussian_fft_memory_node_allocation k ep op ea oa hep hop hea hoa
  dsimp only [gaussianFFTHeaderCharge]
  nlinarith only [hn]

theorem gaussian_fft_memory_positive_header (D k p a : ℕ)
    (hp : p.size ≤ 2*k+1) (ha : a.size ≤ 2*k+1) :
    gaussianDivisionAllocated [.natural (gaussianScanNatPow2 k).value,
      .natural (gaussianScanNatPow2 k).value, .natural (gaussianScanNatPow2 k).value,
      .natural (gaussianScanNatPow2 k).value, .natural p, .natural a, .control 32] ≤
      gaussianFFTHeaderCharge D k := by
  simp only [gaussianScanNatPow2, node_power_value, gaussianDivisionAllocated,
    GaussianDivisionCell.bits, Nat.size_pow, Nat.add_zero, gaussianFFTHeaderCharge]
  nlinarith only [hp, ha]



theorem gaussian_memory_fft_control_allocation (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    gaussianDivisionAllocated (gaussianMemoryFFTControl D k t xs).allocations ≤
      2 ^ 22 * ((gaussianFFTControl D k t xs).binary.charge + (gaussianFFTControl D k t xs).controlCharge) := by
  induction k with
  | zero =>
    have h := fft_memory_entries_alloc 0 xs
    simp only [gaussianMemoryFFTControl, gaussianFFTControl,
      gaussian_division_allocated_append, gaussianDivisionAllocated, GaussianDivisionCell.bits,
      Nat.size_zero, Nat.size_one, Nat.add_zero, Nat.zero_add]
    dsimp only [gaussianFFTHeaderCharge]
    omega
  | succ k ih =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) =>
      xs[(gaussianScanNatAdd j.val j.val).value]'(by
        simp only [gaussianScanNatAdd]; rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) =>
      xs[(gaussianScanNatAdd (gaussianScanNatAdd j.val j.val).value 1).value]'(by
        simp only [gaussianScanNatAdd]; rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianMemoryFFTControl D k lower ev
    let o := gaussianMemoryFFTControl D k lower od
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianMemoryComplexMul D (gaussianFFTTableRead t (Fin.last k) j) o.erasure.binary.run.values[j.val])
    let butterflies := Vector.ofFn (fun j : Fin (2 ^ (k + 1)) =>
      let i := gaussianFFTRoute k j
      gaussianMemoryFFTButterfly (k + 1) (decide (¬j.val < 2 ^ k))
        e.erasure.binary.run.values[i.val] products[i.val].erasure.value)
    let values := butterflies.map (fun r => r.erasure)
    let productCopies := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianFFTMemoryEntry (k + 1) (gaussianFFTTableRead t (Fin.last k) j) ++
        gaussianFFTMemoryScalarCells o.erasure.binary.run.values[j.val] ++ [.control 4])
    let X := ∑ j : Fin (2 ^ (k + 1)), gaussianFFTMoveCharge (k + 1) xs[j.val]
    let P := ∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge (k + 1) (gaussianFFTTableRead t (Fin.last k) j) +
      gaussianFFTMoveCharge (k + 1) o.erasure.binary.run.values[j.val] +
      gaussianFFTMoveCharge (k + 1) products[j.val].erasure.value)
    let B := ∑ j : Fin (2 ^ (k + 1)), (gaussianFFTMoveCharge (k + 1) e.erasure.binary.run.values[(gaussianFFTRoute k j).val] +
      gaussianFFTMoveCharge (k + 1) products[(gaussianFFTRoute k j).val].erasure.value +
      gaussianFFTMoveCharge (k + 1) values[j.val])
    let M := ∑ j : Fin (2 ^ k), products[j.val].erasure.charge
    let A := ∑ j : Fin (2 ^ (k + 1)), gaussianButterflyCharge
      e.erasure.binary.run.values[(gaussianFFTRoute k j).val] products[(gaussianFFTRoute k j).val].erasure.value
    have he := ih lower ev
    have ho := ih lower od
    rw [← gaussian_memory_fft_control_erasure D k lower ev] at he
    rw [← gaussian_memory_fft_control_erasure D k lower od] at ho
    change gaussianDivisionAllocated e.allocations ≤ 2 ^ 22 * (e.erasure.binary.charge + e.erasure.controlCharge) at he
    change gaussianDivisionAllocated o.allocations ≤ 2 ^ 22 * (o.erasure.binary.charge + o.erasure.controlCharge) at ho
    have hx := fft_memory_entries_alloc (k + 1) xs
    change gaussianDivisionAllocated (gaussianFFTMemoryEntries (k + 1) xs) ≤ 8 * X at hx
    have hp : gaussianDivisionAllocated (List.ofFn (fun j : Fin (2 ^ k) => productCopies[j.val])).flatten ≤ 16 * P := by
      rw [fft_memory_ofFn_alloc, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      simp only [productCopies, Vector.getElem_ofFn]
      exact fft_memory_product_copies_alloc (k + 1) _ _ _
    have hm : gaussianDivisionAllocated (gaussianFFTMemoryCollect products) ≤ 65536 * M := by
      rw [fft_memory_collect_alloc, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      simp only [products, Vector.getElem_ofFn, fft_memory_complex_mul_erasure]
      exact fft_memory_complex_mul_allocation D _ _
    have hb : gaussianDivisionAllocated (gaussianFFTMemoryCollect butterflies) ≤ 16 * B := by
      rw [fft_memory_collect_alloc, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      simp only [butterflies, values, Vector.getElem_map, Vector.getElem_ofFn]
      exact fft_memory_butterfly_alloc (k + 1) _ _ _
    have hmetaE := fft_memory_old_metadata D k lower ev
    have hmetaO := fft_memory_old_metadata D k lower od
    rw [← gaussian_memory_fft_control_erasure D k lower ev] at hmetaE
    rw [← gaussian_memory_fft_control_erasure D k lower od] at hmetaO
    have hn := gaussian_fft_memory_node_header D k e.erasure.binary.run.products o.erasure.binary.run.products
      e.erasure.binary.run.additions o.erasure.binary.run.additions
      hmetaE.1 hmetaO.1 hmetaE.2 hmetaO.2
    rw [← gaussian_memory_fft_control_erasure D (k + 1) t xs]
    change gaussianDivisionAllocated (gaussianFFTMemoryNodeCells k e.erasure.binary.run.products o.erasure.binary.run.products
        e.erasure.binary.run.additions o.erasure.binary.run.additions ++
      gaussianFFTMemoryEntries (k + 1) xs ++ e.allocations ++ o.allocations ++
      (List.ofFn (fun j : Fin (2 ^ k) => productCopies[j.val])).flatten ++
      gaussianFFTMemoryCollect products ++ gaussianFFTMemoryCollect butterflies) ≤
      2 ^ 22 * ((e.erasure.binary.charge + o.erasure.binary.charge + M + A) +
        (e.erasure.controlCharge + o.erasure.controlCharge + gaussianFFTHeaderCharge D (k + 1) + (X + P + B)))
    simp only [gaussian_division_allocated_append]
    norm_num only [Nat.reducePow] at he ho ⊢
    omega



/-- G297: the frozen complete complex record and actual allocation bound. -/
theorem gaussian_memory_complex_certificate (D : ℕ) (x y : GaussianDyadicScalar) :
    let r := gaussianMemoryComplexMul D x y
    r.erasure = gaussianBinaryComplexMul D x y ∧
    gaussianDivisionAllocated r.allocations ≤ 65536 * ((gaussianBinaryComplexMul D x y).charge + 1) := by
  exact ⟨fft_memory_complex_mul_erasure D x y,
    (fft_memory_complex_mul_allocation D x y).trans (by omega)⟩

theorem fft_memory_old_header_lower (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    gaussianFFTHeaderCharge D k ≤ (gaussianFFTControl D k t xs).controlCharge := by
  cases k with
  | zero => change _ ≤ gaussianFFTHeaderCharge D 0 + _; omega
  | succ k => change _ ≤ _ + _ + gaussianFFTHeaderCharge D (k + 1) + _; omega

theorem gaussian_memory_fft_control_positive_allocation (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    gaussianDivisionAllocated (gaussianMemoryFFTControlPositive D k t xs).allocations ≤
      2 ^ 24 * ((gaussianFFTControlPositive D k t xs).binary.charge +
        (gaussianFFTControlPositive D k t xs).controlCharge) := by
  let inputs := xs.map (gaussianMemoryFFTConjugate k)
  let ys := inputs.map (fun r => r.erasure)
  let r := gaussianMemoryFFTControl D k t ys
  let outputs := r.erasure.binary.run.values.map (gaussianMemoryFFTConjugate k)
  have hi : gaussianDivisionAllocated (gaussianFFTMemoryCollect inputs) ≤
      16 * ∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val] := by
    rw [fft_memory_collect_alloc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [inputs, Vector.getElem_map] using fft_memory_conjugate_alloc k xs[j.val]
  have ho : gaussianDivisionAllocated (gaussianFFTMemoryCollect outputs) ≤
      16 * ∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.erasure.binary.run.values[j.val] := by
    rw [fft_memory_collect_alloc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [outputs, Vector.getElem_map] using
      fft_memory_conjugate_alloc k r.erasure.binary.run.values[j.val]
  have hm := fft_memory_old_metadata D k t ys
  have hh := gaussian_fft_memory_positive_header D k
    r.erasure.binary.run.products r.erasure.binary.run.additions
    (by simpa only [r, gaussian_memory_fft_control_erasure] using hm.1)
    (by simpa only [r, gaussian_memory_fft_control_erasure] using hm.2)
  have hhl : gaussianFFTHeaderCharge D k ≤ r.erasure.controlCharge := by
    simpa only [r, gaussian_memory_fft_control_erasure] using fft_memory_old_header_lower D k t ys
  have hn : gaussianDivisionAllocated r.allocations ≤
      2 ^ 22 * (r.erasure.binary.charge + r.erasure.controlCharge) := by
    simpa only [r, gaussian_memory_fft_control_erasure] using
      gaussian_memory_fft_control_allocation D k t ys
  rw [← gaussian_memory_fft_control_positive_erasure D k t xs]
  change gaussianDivisionAllocated
    ([.natural (gaussianScanNatPow2 k).value, .natural (gaussianScanNatPow2 k).value,
      .natural (gaussianScanNatPow2 k).value, .natural (gaussianScanNatPow2 k).value,
      .natural r.erasure.binary.run.products, .natural r.erasure.binary.run.additions, .control 32] ++
      gaussianFFTMemoryCollect inputs ++ r.allocations ++ gaussianFFTMemoryCollect outputs) ≤
    2 ^ 24 * (r.erasure.binary.charge +
      (∑ j : Fin (2 ^ k), (xs[j.val].2.natAbs.size + 1)) +
      (∑ j : Fin (2 ^ k), (r.erasure.binary.run.values[j.val].2.natAbs.size + 1)) +
      (r.erasure.controlCharge + (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val]) +
      (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.erasure.binary.run.values[j.val])))
  simp only [gaussian_division_allocated_append]
  norm_num1 at hn ⊢
  omega



/-- G300: both original sign-change sums, all fields and actual allocations. -/
theorem gaussian_memory_fft_control_positive_certificate (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    let r := gaussianMemoryFFTControlPositive D k t xs
    r.erasure = gaussianFFTControlPositive D k t xs ∧
    gaussianDivisionAllocated r.allocations ≤
      2 ^ 24 * ((gaussianFFTControlPositive D k t xs).binary.charge +
        (gaussianFFTControlPositive D k t xs).controlCharge) :=
  ⟨gaussian_memory_fft_control_positive_erasure D k t xs,
    gaussian_memory_fft_control_positive_allocation D k t xs⟩

/-- Actual initially supplied buffers only: borrowed denominator, input-vector
header and payload, stored-table header, every actual row header and payload.
Each scalar pays two signed cells, its pair header/fields and one entry reference
(eight fixed bits beyond the magnitude sizes). Vector length/header is size+5;
each stored row additionally pays its table entry reference. Arbitrary supplied
row lengths are counted, even when the table is not shaped. This initial arena
does not include the construction of these buffers or a surrounding pipeline. -/
def gaussianFFTMemoryInitialBits (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) : ℕ :=
  D.size + 1 + ((2 ^ k).size + 5) +
    (∑ j : Fin (2 ^ k), (xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size + 8)) +
    (k.size + 5) +
    ∑ l : Fin k, (t[l.val].size.size + 6 +
      ∑ j : Fin t[l.val].size, (t[l.val][j.val].1.natAbs.size +
        t[l.val][j.val].2.natAbs.size + 8))

/-- No-release arena peak for the negative FFT, including the actual initially
supplied buffers. Table shape and the existing word certificate are used only
to interpret the old FFT charge bound; the allocation-to-fee theorem is total. -/
theorem gaussian_memory_fft_control_initial_peak (D k W : ℕ)
    (t : GaussianFFTStoredTable k) (xs : Vector GaussianDyadicScalar (2 ^ k))
    (ht : GaussianFFTTableShaped t)
    (hw : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => xs[j.val]) (2 ^ W - 1)) :
    gaussianDivisionArenaPeak (gaussianFFTMemoryInitialBits D k t xs)
      (gaussianMemoryFFTControl D k t xs).allocations ≤
      gaussianFFTMemoryInitialBits D k t xs +
        2 ^ 36 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2 := by
  rw [gaussian_division_arena_peak]
  have ha := gaussian_memory_fft_control_allocation D k t xs
  have hc := (gaussian_fft_control_certificate D k W t xs ht).1 hw
  calc
    _ ≤ gaussianFFTMemoryInitialBits D k t xs +
        2 ^ 22 * (16384 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2) :=
      Nat.add_le_add_left (ha.trans (Nat.mul_le_mul_left _ hc)) _
    _ = _ := by norm_num; ring



end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

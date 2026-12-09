import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryFFT
set_option backward.isDefEq.respectTransparency false
/-! Whole-record preservation and explicit array/structural scan bounds. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private theorem route_eq_mod (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    (gaussianFFTRoute k j).val = j.val % 2 ^ k := by
  have hj := lt_of_lt_of_eq j.isLt (pow_succ (2 : ℕ) k)
  unfold gaussianFFTRoute
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · dsimp only
    rw [Nat.mod_eq_sub_mod (by omega : 2 ^ k ≤ j.val), Nat.mod_eq_of_lt (by omega)]

private theorem table_lower_read {k : ℕ} (t : GaussianFFTStoredTable (k + 1)) :
    gaussianFFTTableRead (gaussianFFTTableLower t) = fun (l : Fin k) => gaussianFFTTableRead t l.castSucc := by
  funext l j
  simp only [gaussianFFTTableRead, gaussianFFTTableLower, Vector.getElem_ofFn]
  rfl

private theorem vector_readback {n : ℕ} (xs : Vector GaussianDyadicScalar n) :
    Vector.ofFn (fun j : Fin n => xs[j.val]) = xs := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]

/-- New structural copies leave the entire numerical execution unchanged. -/
theorem gaussian_fft_control_value (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTControl D k t xs).binary =
      gaussianBinaryFFT D k (gaussianFFTTableRead t) (fun j => xs[j.val]) := by
  induction k with
  | zero => simp only [gaussianFFTControl, gaussianBinaryFFT, vector_readback]
  | succ k ih =>
    simp only [gaussianFFTControl, gaussianBinaryFFT, ih, Vector.getElem_ofFn,
      table_lower_read, route_eq_mod]

/-- Positive sign also retains both actual numerical conjugation sums. -/
theorem gaussian_fft_control_positive_value (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTControlPositive D k t xs).binary =
      gaussianBinaryPositiveFFT D k (gaussianFFTTableRead t) (fun j => xs[j.val]) := by
  simp only [gaussianFFTControlPositive, gaussianBinaryPositiveFFT,
    gaussian_fft_control_value, Vector.getElem_map]

/-- G233. -/
theorem gaussian_fft_control_both_value (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTControl D k t xs).binary = gaussianBinaryFFT D k (gaussianFFTTableRead t) (fun j => xs[j.val]) ∧
    (gaussianFFTControlPositive D k t xs).binary =
      gaussianBinaryPositiveFFT D k (gaussianFFTTableRead t) (fun j => xs[j.val]) :=
  ⟨gaussian_fft_control_value D k t xs, gaussian_fft_control_positive_value D k t xs⟩

/-- G235: direct storage is legal, with exactly the old generated values. -/
theorem gaussian_fft_direct_storage_correct (b k : ℕ) :
    GaussianFFTTableShaped (gaussianFFTDirectStorage b k) ∧
    gaussianFFTTableRead (gaussianFFTDirectStorage b k) = gaussianDirectTwiddles b k := by
  refine ⟨?_, rfl⟩
  intro l
  simp only [gaussianFFTDirectStorage, Vector.getElem_ofFn, Vector.size_toArray]


private theorem control_bits (z : ℤ) (W : ℕ) (h : z.natAbs ≤ 2 ^ W - 1) : z.natAbs.size ≤ W := by
  have hp : 0 < (2 : ℕ) ^ W := by positivity
  exact Nat.size_le.mpr (by omega)

private theorem control_denominator_bits (D k W : ℕ) (t : GaussianTwiddleTable k)
    (f : Fin (2 ^ k) → GaussianDyadicScalar)
    (h : GaussianFFTIntegerBounded (D : ℤ) k t f (2 ^ W - 1)) : D.size ≤ W := by
  induction k with
  | zero => exact control_bits (D : ℤ) W h.1
  | succ k ih => exact ih _ _ h.1

private theorem control_move_bound (k W : ℕ) (x : GaussianDyadicScalar) (h : GaussianScalarBits x W) :
    gaussianFFTMoveCharge k x ≤ 16 * (W + k + 2) := by
  obtain ⟨h1, h2⟩ := h
  dsimp only [gaussianFFTMoveCharge]
  omega

private theorem control_header_bound (D k W : ℕ) (hD : D.size ≤ W) :
    gaussianFFTHeaderCharge D k ≤ 128 * (W + k + 2) ^ 2 := by
  have h1 := Nat.pow_le_pow_left (show k + 1 ≤ W + k + 2 by omega) 2
  have h2 : W + k + 2 ≤ (W + k + 2) ^ 2 := by nlinarith
  dsimp only [gaussianFFTHeaderCharge]
  nlinarith only [h1, h2, hD]

/-- Structural scans follow the actual copies/routing at every node. -/
theorem gaussian_fft_control_structure_bound (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val]) (2 ^ W - 1)) :
    (gaussianFFTControl D k t xs).controlCharge ≤ 4096 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2 := by
  induction k with
  | zero =>
    have hh := control_header_bound D 0 W (control_denominator_bits D 0 W _ _ h)
    have hx := gaussian_fft_audit_input_bits (D : ℤ) 0 W _ _ h
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2 ^ 0)))) =>
      control_move_bound 0 W _ (hx j))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_zero] at hs
    change gaussianFFTHeaderCharge D 0 + (∑ j : Fin (2 ^ 0), gaussianFFTMoveCharge 0 xs[j.val]) ≤ _
    simp only [Nat.zero_add, Nat.add_zero, pow_zero, mul_one] at hh hs ⊢
    have hsq : W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    nlinarith only [hh, hs, hsq]
  | succ k ih =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val]'(by rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val + 1]'(by rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianFFTControl D k lower ev
    let o := gaussianFFTControl D k lower od
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianBinaryComplexMul D (gaussianFFTTableRead t (Fin.last k) j) o.binary.run.values[j.val])
    let values := (gaussianFFTControl D (k + 1) t xs).binary.run.values
    let V := W + (k + 1) + 2
    have heh : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead lower)
        (fun j => ev[j.val]) (2 ^ W - 1) := by
      simpa only [ev, lower, Vector.getElem_ofFn, table_lower_read] using h.1
    have hoh : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead lower)
        (fun j => od[j.val]) (2 ^ W - 1) := by
      simpa only [od, lower, Vector.getElem_ofFn, table_lower_read] using h.2.1
    have he : e.controlCharge ≤ 4096 * (k + 1) * 2 ^ k * V ^ 2 :=
      (ih lower ev heh).trans (by dsimp only [V]; gcongr; omega)
    have ho : o.controlCharge ≤ 4096 * (k + 1) * 2 ^ k * V ^ 2 :=
      (ih lower od hoh).trans (by dsimp only [V]; gcongr; omega)
    have heb (j : Fin (2 ^ k)) : GaussianScalarBits e.binary.run.values[j.val] W := by
      dsimp only [e]
      rw [gaussian_fft_control_value, gaussian_binary_fft_value]
      exact gaussian_fft_audit_output_bits (D : ℤ) k W _ _ heh j
    have hob (j : Fin (2 ^ k)) : GaussianScalarBits o.binary.run.values[j.val] W := by
      dsimp only [o]
      rw [gaussian_fft_control_value, gaussian_binary_fft_value]
      exact gaussian_fft_audit_output_bits (D : ℤ) k W _ _ hoh j
    have hw (j : Fin (2 ^ k)) :
        ∀ z ∈ gaussianMulWork (D : ℤ) (gaussianFFTTableRead t (Fin.last k) j) o.binary.run.values[j.val],
          z.natAbs.size ≤ W := by
      dsimp only [o]
      rw [gaussian_fft_control_value, gaussian_binary_fft_value]
      intro z hz
      apply control_bits z W
      simp only [lower, od, Vector.getElem_ofFn, table_lower_read] at hz
      exact h.2.2.1 j z hz
    have htb (j : Fin (2 ^ k)) : GaussianScalarBits (gaussianFFTTableRead t (Fin.last k) j) W :=
      ⟨hw j _ (by simp [gaussianMulWork]), hw j _ (by simp [gaussianMulWork])⟩
    have hpb (j : Fin (2 ^ k)) : GaussianScalarBits products[j.val].value W := by
      dsimp only [products]
      simp only [Vector.getElem_ofFn, gaussian_binary_complex_value]
      exact ⟨hw j _ (by simp [gaussianMulWork]), hw j _ (by simp [gaussianMulWork])⟩
    have hxb := gaussian_fft_audit_input_bits (D : ℤ) (k + 1) W _ _ h
    have hvb (j : Fin (2 ^ (k + 1))) : GaussianScalarBits values[j.val] W := by
      dsimp only [values]
      rw [gaussian_fft_control_value, gaussian_binary_fft_value]
      exact gaussian_fft_audit_output_bits (D : ℤ) (k + 1) W _ _ h j
    have hmove (x : GaussianDyadicScalar) (hx : GaussianScalarBits x W) :
        gaussianFFTMoveCharge (k + 1) x ≤ 16 * V := control_move_bound (k + 1) W x hx
    have hxsum : (∑ j : Fin (2 ^ (k + 1)), gaussianFFTMoveCharge (k + 1) xs[j.val]) ≤ 2 ^ (k + 1) * (16 * V) := by
      calc
        _ ≤ ∑ _j : Fin (2 ^ (k + 1)), 16 * V := Finset.sum_le_sum (fun j _ => hmove _ (hxb j))
        _ = _ := by simp
    have hpsum : (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge (k + 1) (gaussianFFTTableRead t (Fin.last k) j) +
        gaussianFFTMoveCharge (k + 1) o.binary.run.values[j.val] + gaussianFFTMoveCharge (k + 1) products[j.val].value)) ≤
        2 ^ k * (48 * V) := by
      calc
        _ ≤ ∑ _j : Fin (2 ^ k), 48 * V := Finset.sum_le_sum (fun j _ => by
          have h1 := hmove _ (htb j); have h2 := hmove _ (hob j); have h3 := hmove _ (hpb j); omega)
        _ = _ := by simp
    have hvsum : (∑ j : Fin (2 ^ (k + 1)), (gaussianFFTMoveCharge (k + 1) e.binary.run.values[(gaussianFFTRoute k j).val] +
        gaussianFFTMoveCharge (k + 1) products[(gaussianFFTRoute k j).val].value + gaussianFFTMoveCharge (k + 1) values[j.val])) ≤
        2 ^ (k + 1) * (48 * V) := by
      calc
        _ ≤ ∑ _j : Fin (2 ^ (k + 1)), 48 * V := Finset.sum_le_sum (fun j _ => by
          have h1 := hmove _ (heb (gaussianFFTRoute k j)); have h2 := hmove _ (hpb (gaussianFFTRoute k j))
          have h3 := hmove _ (hvb j); omega)
        _ = _ := by simp
    have hh := control_header_bound D (k + 1) W (control_denominator_bits D (k + 1) W _ _ h)
    change gaussianFFTHeaderCharge D (k + 1) ≤ 128 * V ^ 2 at hh
    have hV : V ≤ V ^ 2 := by dsimp only [V]; nlinarith
    have hN : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
    have hscale := Nat.mul_le_mul_left (2 ^ k) hV
    have hheader := Nat.mul_le_mul_right (128 * V ^ 2) hN
    change e.controlCharge + o.controlCharge + gaussianFFTHeaderCharge D (k + 1) +
      ((∑ j : Fin (2 ^ (k + 1)), gaussianFFTMoveCharge (k + 1) xs[j.val]) +
      (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge (k + 1) (gaussianFFTTableRead t (Fin.last k) j) +
        gaussianFFTMoveCharge (k + 1) o.binary.run.values[j.val] + gaussianFFTMoveCharge (k + 1) products[j.val].value)) +
      (∑ j : Fin (2 ^ (k + 1)), (gaussianFFTMoveCharge (k + 1) e.binary.run.values[(gaussianFFTRoute k j).val] +
        gaussianFFTMoveCharge (k + 1) products[(gaussianFFTRoute k j).val].value + gaussianFFTMoveCharge (k + 1) values[j.val]))) ≤
      4096 * (k + 1 + 1) * 2 ^ (k + 1) * V ^ 2
    conv at hxsum => rhs; rw [pow_succ]
    conv at hvsum => rhs; rw [pow_succ]
    conv_rhs => rw [pow_succ]
    nlinarith only [he, ho, hh, hxsum, hpsum, hvsum, hscale, hheader]


/-- Both materialized conjugation passes are part of the structural scope. -/
theorem gaussian_fft_control_positive_structure_bound (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1)) :
    (gaussianFFTControlPositive D k t xs).controlCharge ≤ 8192 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2 := by
  let ys := xs.map gaussianScalarConj
  let r := gaussianFFTControl D k t ys
  let V := W + k + 2
  have hy : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => ys[j.val]) (2 ^ W - 1) := by simpa only [ys, Vector.getElem_map] using h
  have hc := gaussian_fft_control_structure_bound D k W t ys hy
  change r.controlCharge ≤ 4096 * (k + 1) * 2 ^ k * V ^ 2 at hc
  have hx (j : Fin (2 ^ k)) : GaussianScalarBits xs[j.val] W := by
    have hi := gaussian_fft_audit_input_bits (D : ℤ) k W _ _ h j
    simpa only [GaussianScalarBits, gaussianScalarConj, Int.natAbs_neg] using hi
  have ho (j : Fin (2 ^ k)) : GaussianScalarBits r.binary.run.values[j.val] W := by
    dsimp only [r]
    rw [gaussian_fft_control_value, gaussian_binary_fft_value]
    exact gaussian_fft_audit_output_bits (D : ℤ) k W _ _ hy j
  have h1 : (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val]) ≤ 2 ^ k * (16 * V) := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 16 * V := Finset.sum_le_sum (fun j _ => control_move_bound k W _ (hx j))
      _ = _ := by simp
  have h2 : (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.binary.run.values[j.val]) ≤ 2 ^ k * (16 * V) := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 16 * V := Finset.sum_le_sum (fun j _ => control_move_bound k W _ (ho j))
      _ = _ := by simp
  have hv : V ≤ V ^ 2 := by dsimp only [V]; nlinarith
  have hvn := Nat.mul_le_mul_left (2 ^ k) hv
  have hkn : 2 ^ k * V ^ 2 ≤ (k + 1) * 2 ^ k * V ^ 2 := by
    have hh := Nat.mul_le_mul_right (2 ^ k * V ^ 2) (show 1 ≤ k + 1 by omega)
    nlinarith only [hh]
  change r.controlCharge + (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val]) +
    (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.binary.run.values[j.val]) ≤ 8192 * (k + 1) * 2 ^ k * V ^ 2
  nlinarith only [hc, h1, h2, hvn, hkn]

/-- G234: one explicit-array FFT's numerical and structural scan fees. -/
theorem gaussian_fft_control_certificate (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) (_ht : GaussianFFTTableShaped t) :
    (GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val]) (2 ^ W - 1) →
      let r := gaussianFFTControl D k t xs
      r.binary.charge + r.controlCharge ≤ 16384 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2) ∧
    (GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
        (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1) →
      let r := gaussianFFTControlPositive D k t xs
      r.binary.charge + r.controlCharge ≤ 16384 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2) := by
  constructor
  · intro h
    have hn := gaussian_binary_fft_charge D k W (gaussianFFTTableRead t) (fun j => xs[j.val]) h
    rw [← gaussian_fft_control_value D k t xs] at hn
    have hc := gaussian_fft_control_structure_bound D k W t xs h
    have hu : 2048 * k * 2 ^ k * (W + 1) ^ 2 ≤ 2048 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2 := by
      gcongr <;> omega
    dsimp only
    nlinarith only [hn, hc, hu, Nat.zero_le ((k + 1) * 2 ^ k * (W + k + 2) ^ 2)]
  · intro h
    have hn := gaussian_binary_positive_charge D k W (gaussianFFTTableRead t) (fun j => xs[j.val]) h
    rw [← gaussian_fft_control_positive_value D k t xs] at hn
    have hc := gaussian_fft_control_positive_structure_bound D k W t xs h
    have hu : 4096 * (k + 1) * 2 ^ k * (W + 1) ^ 2 ≤ 4096 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2 := by
      gcongr <;> omega
    dsimp only
    nlinarith only [hn, hc, hu, Nat.zero_le ((k + 1) * 2 ^ k * (W + k + 2) ^ 2)]


/-- G239: the actual radix metadata fits the header allowance; optional reads
on a shaped table never silently select the fallback zero. -/
theorem gaussian_fft_control_metadata (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) (ht : GaussianFFTTableShaped t) :
    (gaussianFFTControl D k t xs).binary.run.products.size ≤ 2 * k + 1 ∧
    (gaussianFFTControl D k t xs).binary.run.additions.size ≤ 2 * k + 1 ∧
    (∀ (l : Fin k) (j : Fin (2 ^ l.val)), ∃ z : GaussianDyadicScalar,
      t[l.val][j.val]? = some z ∧ gaussianFFTTableRead t l j = z) := by
  rw [gaussian_fft_control_value, gaussian_binary_fft_value]
  have hc := gaussian_shared_fft_counts (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val])
  have hk : k ≤ (2 : ℕ) ^ k := (show k < 2 ^ k from Nat.lt_two_pow_self).le
  have hm := Nat.mul_le_mul_right (2 ^ k) hk
  rw [← pow_add] at hm
  have hb : (k * 2 ^ k).size ≤ 2 * k + 1 := by
    simpa only [Nat.size_pow, two_mul] using Nat.size_le_size hm
  have hp : (gaussianSharedFFT (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val])).products ≤ k * 2 ^ k := by
    nlinarith only [hc.1]
  refine ⟨(Nat.size_le_size hp).trans hb, hc.2 ▸ hb, ?_⟩
  intro l j
  have hj : j.val < t[l.val].size := by rw [ht l]; exact j.isLt
  refine ⟨t[l.val][j.val], Array.getElem?_eq_getElem hj, ?_⟩
  simp only [gaussianFFTTableRead, Array.getElem?_eq_getElem hj, Option.getD_some]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

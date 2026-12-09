import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControl
set_option backward.isDefEq.respectTransparency false
/-! Whole-record erasure and vector-slot residency. The old recursive data
audit supplies each intermediate word bound; scalar scratch stays separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem gaussian_fft_lifetime_previous (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTLifetime D k t xs).previous = gaussianFFTControl D k t xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gaussianFFTLifetime, gaussianFFTControl, ih]

theorem gaussian_fft_lifetime_positive_previous (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTLifetimePositive D k t xs).previous = gaussianFFTControlPositive D k t xs := by
  simp only [gaussianFFTLifetimePositive, gaussianFFTControlPositive, gaussian_fft_lifetime_previous]

/-- G315: all numerical fields and both old scan ledgers are preserved. -/
theorem gaussian_fft_lifetime_records (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTLifetime D k t xs).previous = gaussianFFTControl D k t xs ∧
    (gaussianFFTLifetimePositive D k t xs).previous = gaussianFFTControlPositive D k t xs :=
  ⟨gaussian_fft_lifetime_previous D k t xs, gaussian_fft_lifetime_positive_previous D k t xs⟩

/-- G316: signed data and a length header, including empty vectors. -/
theorem gaussian_vector_footprint_bound (n W : ℕ) (xs : Vector GaussianDyadicScalar n)
    (h : ∀ j : Fin n, GaussianScalarBits xs[j.val] W) :
    gaussianVectorFootprint xs ≤ n.size + 1 + n * (2 * W + 2) := by
  unfold gaussianVectorFootprint
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j : Fin n, (2 * W + 2) := Finset.sum_le_sum (fun j _ => by
      obtain ⟨hr, hi⟩ := h j
      omega)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem lifetime_vector_bound (k W : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : ∀ j : Fin (2 ^ k), GaussianScalarBits xs[j.val] W) :
    gaussianVectorFootprint xs ≤ 2 * 2 ^ k * (W + k + 2) := by
  have hv := gaussian_vector_footprint_bound (2 ^ k) W xs h
  rw [Nat.size_pow] at hv
  have hn : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
  have hh := Nat.mul_le_mul_right (k + 2) hn
  nlinarith only [hv, hh]

private theorem lifetime_lower_read {k : ℕ} (t : GaussianFFTStoredTable (k + 1)) :
    gaussianFFTTableRead (gaussianFFTTableLower t) = fun l : Fin k => gaussianFFTTableRead t l.castSucc := by
  funext l j
  simp only [gaussianFFTTableRead, gaussianFFTTableLower, Vector.getElem_ofFn]
  rfl

private theorem lifetime_merge_edges (xs ev od e o products out ep op : ℕ) :
    xs ≤ gaussianFFTLiveMerge xs ev od e o products out ep op ∧
    out ≤ gaussianFFTLiveMerge xs ev od e o products out ep op := by
  dsimp only [gaussianFFTLiveMerge]
  omega

private theorem lifetime_positive_edges (x y r v p : ℕ) :
    x ≤ max (x + p) (x + y + r + v) ∧ v ≤ max (x + p) (x + y + r + v) := by omega

/-- G319: the schedule cannot forget its original input or returned data. -/
theorem gaussian_fft_lifetime_resident_bounds (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianVectorFootprint xs ≤ (gaussianFFTLifetime D k t xs).peak ∧
      gaussianVectorFootprint (gaussianFFTLifetime D k t xs).previous.binary.run.values ≤
        (gaussianFFTLifetime D k t xs).peak) ∧
    (gaussianVectorFootprint xs ≤ (gaussianFFTLifetimePositive D k t xs).peak ∧
      gaussianVectorFootprint (gaussianFFTLifetimePositive D k t xs).previous.binary.run.values ≤
        (gaussianFFTLifetimePositive D k t xs).peak) := by
  constructor
  · cases k with
    | zero => exact ⟨le_refl _, le_refl _⟩
    | succ k => exact lifetime_merge_edges _ _ _ _ _ _ _ _ _
  · exact lifetime_positive_edges _ _ _ _ _

private theorem lifetime_merge_bound (Q xs ev od e o products out ep op : ℕ)
    (hx : xs ≤ 4 * Q) (hev : ev ≤ 2 * Q) (hod : od ≤ 2 * Q)
    (he : e ≤ 2 * Q) (ho : o ≤ 2 * Q) (hp : products ≤ 2 * Q)
    (hv : out ≤ 4 * Q) (hep : ep ≤ 32 * Q) (hop : op ≤ 32 * Q) :
    gaussianFFTLiveMerge xs ev od e o products out ep op ≤ 64 * Q := by
  dsimp only [gaussianFFTLiveMerge]
  omega

private theorem lifetime_small_bits (z : ℤ) (W : ℕ) (h : z.natAbs ≤ 2 ^ W - 1) :
    z.natAbs.size ≤ W := by
  have hp : 0 < (2 : ℕ) ^ W := by positivity
  exact Nat.size_le.mpr (by omega)

/-- G317: a sequential peak, not the sum of two child peaks. -/
theorem gaussian_fft_lifetime_peak_bound (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => xs[j.val]) (2 ^ W - 1)) :
    (gaussianFFTLifetime D k t xs).peak ≤ 32 * 2 ^ k * (W + k + 2) := by
  induction k with
  | zero =>
    have hv := lifetime_vector_bound 0 W xs (gaussian_fft_audit_input_bits (D : ℤ) 0 W _ _ h)
    change gaussianVectorFootprint xs ≤ _
    simp only [pow_zero, mul_one, Nat.add_zero] at hv ⊢
    omega
  | succ k ih =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val]'(by rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val + 1]'(by rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianFFTLifetime D k lower ev
    let o := gaussianFFTLifetime D k lower od
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianBinaryComplexMul D (gaussianFFTTableRead t (Fin.last k) j) o.previous.binary.run.values[j.val])
    let values := (gaussianFFTLifetime D (k + 1) t xs).previous.binary.run.values
    let V := W + (k + 1) + 2
    have heh : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead lower)
        (fun j => ev[j.val]) (2 ^ W - 1) := by
      simpa only [ev, lower, Vector.getElem_ofFn, lifetime_lower_read] using h.1
    have hoh : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead lower)
        (fun j => od[j.val]) (2 ^ W - 1) := by
      simpa only [od, lower, Vector.getElem_ofFn, lifetime_lower_read] using h.2.1
    have he : e.peak ≤ 32 * (2 ^ k * V) := by
      have h := ih lower ev heh
      apply h.trans
      dsimp only [V]
      nlinarith only [Nat.zero_le ((2 : ℕ) ^ k)]
    have ho : o.peak ≤ 32 * (2 ^ k * V) := by
      have h := ih lower od hoh
      apply h.trans
      dsimp only [V]
      nlinarith only [Nat.zero_le ((2 : ℕ) ^ k)]
    have heb (j : Fin (2 ^ k)) : GaussianScalarBits e.previous.binary.run.values[j.val] W := by
      dsimp only [e]
      rw [gaussian_fft_lifetime_previous, gaussian_fft_control_value, gaussian_binary_fft_value]
      exact gaussian_fft_audit_output_bits (D : ℤ) k W _ _ heh j
    have hob (j : Fin (2 ^ k)) : GaussianScalarBits o.previous.binary.run.values[j.val] W := by
      dsimp only [o]
      rw [gaussian_fft_lifetime_previous, gaussian_fft_control_value, gaussian_binary_fft_value]
      exact gaussian_fft_audit_output_bits (D : ℤ) k W _ _ hoh j
    have hw (j : Fin (2 ^ k)) :
        ∀ z ∈ gaussianMulWork (D : ℤ) (gaussianFFTTableRead t (Fin.last k) j) o.previous.binary.run.values[j.val],
          z.natAbs.size ≤ W := by
      dsimp only [o]
      rw [gaussian_fft_lifetime_previous, gaussian_fft_control_value, gaussian_binary_fft_value]
      intro z hz
      apply lifetime_small_bits z W
      simp only [lower, od, Vector.getElem_ofFn, lifetime_lower_read] at hz
      exact h.2.2.1 j z hz
    have hpb (j : Fin (2 ^ k)) : GaussianScalarBits products[j.val].value W := by
      dsimp only [products]
      simp only [Vector.getElem_ofFn, gaussian_binary_complex_value]
      exact ⟨hw j _ (by simp [gaussianMulWork]), hw j _ (by simp [gaussianMulWork])⟩
    have hxb := gaussian_fft_audit_input_bits (D : ℤ) (k + 1) W _ _ h
    have hvb (j : Fin (2 ^ (k + 1))) : GaussianScalarBits values[j.val] W := by
      dsimp only [values]
      rw [gaussian_fft_lifetime_previous, gaussian_fft_control_value, gaussian_binary_fft_value]
      exact gaussian_fft_audit_output_bits (D : ℤ) (k + 1) W _ _ h j
    have small (ys : Vector GaussianDyadicScalar (2 ^ k))
        (hy : ∀ j : Fin (2 ^ k), GaussianScalarBits ys[j.val] W) :
        gaussianVectorFootprint ys ≤ 2 * (2 ^ k * V) := by
      apply (lifetime_vector_bound k W ys hy).trans
      dsimp only [V]
      nlinarith only [Nat.zero_le ((2 : ℕ) ^ k)]
    have large (ys : Vector GaussianDyadicScalar (2 ^ (k + 1)))
        (hy : ∀ j : Fin (2 ^ (k + 1)), GaussianScalarBits ys[j.val] W) :
        gaussianVectorFootprint ys ≤ 4 * (2 ^ k * V) := by
      have hb := lifetime_vector_bound (k + 1) W ys hy
      calc
        _ ≤ 2 * 2 ^ (k + 1) * (W + (k + 1) + 2) := hb
        _ = _ := by dsimp only [V]; rw [pow_succ]; ring
    have hev := gaussian_fft_audit_input_bits (D : ℤ) k W _ _ heh
    have hod := gaussian_fft_audit_input_bits (D : ℤ) k W _ _ hoh
    have hpv : ∀ j : Fin (2 ^ k), GaussianScalarBits (products.map (fun z => z.value))[j.val] W := by
      simpa only [Vector.getElem_map] using hpb
    change gaussianFFTLiveMerge (gaussianVectorFootprint xs)
      (gaussianVectorFootprint ev) (gaussianVectorFootprint od)
      (gaussianVectorFootprint e.previous.binary.run.values)
      (gaussianVectorFootprint o.previous.binary.run.values)
      (gaussianVectorFootprint (products.map (fun z => z.value)))
      (gaussianVectorFootprint values) e.peak o.peak ≤ 32 * 2 ^ (k + 1) * V
    calc
      _ ≤ 64 * (2 ^ k * V) := lifetime_merge_bound _ _ _ _ _ _ _ _ _ _
        (large xs hxb) (small ev hev) (small od hod) (small _ heb) (small _ hob)
        (small _ hpv) (large values hvb) he ho
      _ = _ := by rw [pow_succ]; ring

/-- G318: original input, conjugated input and returned conjugate are resident. -/
theorem gaussian_fft_lifetime_positive_peak_bound (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1)) :
    (gaussianFFTLifetimePositive D k t xs).peak ≤ 64 * 2 ^ k * (W + k + 2) := by
  let ys := xs.map gaussianScalarConj
  let r := gaussianFFTLifetime D k t ys
  let vs := r.previous.binary.run.values.map gaussianScalarConj
  let V := W + k + 2
  have hy : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => ys[j.val]) (2 ^ W - 1) := by simpa only [ys, Vector.getElem_map] using h
  have hp := gaussian_fft_lifetime_peak_bound D k W t ys hy
  have hx (j : Fin (2 ^ k)) : GaussianScalarBits xs[j.val] W := by
    have hb := gaussian_fft_audit_input_bits (D : ℤ) k W _ _ h j
    simpa only [GaussianScalarBits, gaussianScalarConj, Int.natAbs_neg] using hb
  have hys := gaussian_fft_audit_input_bits (D : ℤ) k W _ _ hy
  have hr (j : Fin (2 ^ k)) : GaussianScalarBits r.previous.binary.run.values[j.val] W := by
    dsimp only [r]
    rw [gaussian_fft_lifetime_previous, gaussian_fft_control_value, gaussian_binary_fft_value]
    exact gaussian_fft_audit_output_bits (D : ℤ) k W _ _ hy j
  have hv (j : Fin (2 ^ k)) : GaussianScalarBits vs[j.val] W := by
    simpa only [vs, Vector.getElem_map, GaussianScalarBits, gaussianScalarConj, Int.natAbs_neg] using hr j
  have f1 := lifetime_vector_bound k W xs hx
  have f2 := lifetime_vector_bound k W ys hys
  have f3 := lifetime_vector_bound k W r.previous.binary.run.values hr
  have f4 := lifetime_vector_bound k W vs hv
  change max (gaussianVectorFootprint xs + r.peak)
    (gaussianVectorFootprint xs + gaussianVectorFootprint ys +
      gaussianVectorFootprint r.previous.binary.run.values + gaussianVectorFootprint vs) ≤
    64 * 2 ^ k * V
  apply max_le
  · change r.peak ≤ 32 * 2 ^ k * V at hp
    change gaussianVectorFootprint xs ≤ 2 * 2 ^ k * V at f1
    nlinarith only [hp, f1, Nat.zero_le (2 ^ k * V)]
  · change gaussianVectorFootprint xs ≤ 2 * 2 ^ k * V at f1
    change gaussianVectorFootprint ys ≤ 2 * 2 ^ k * V at f2
    change gaussianVectorFootprint r.previous.binary.run.values ≤ 2 * 2 ^ k * V at f3
    change gaussianVectorFootprint vs ≤ 2 * 2 ^ k * V at f4
    nlinarith only [f1, f2, f3, f4, Nat.zero_le (2 ^ k * V)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

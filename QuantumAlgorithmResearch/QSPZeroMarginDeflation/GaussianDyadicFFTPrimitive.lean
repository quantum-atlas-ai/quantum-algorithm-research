import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTPrimitiveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicComplexLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetime
set_option backward.isDefEq.respectTransparency false
/-! The same new FFT supplies data, old vector residency and primitive peaks. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem gaussian_fft_primitive_previous (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTPrimitiveLive D k t xs).previous = gaussianFFTLifetime D k t xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gaussianFFTPrimitiveLive, gaussianFFTLifetime, ih,
      gaussian_complex_mul_live_previous, Vector.getElem_ofFn, Vector.map_ofFn, Function.comp_def]

theorem gaussian_fft_primitive_positive_previous (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTPrimitiveLivePositive D k t xs).previous = gaussianFFTLifetimePositive D k t xs := by
  simp only [gaussianFFTPrimitiveLivePositive, gaussianFFTLifetimePositive, gaussian_fft_primitive_previous]

/-- G337: full records, including vector peaks and both old fee fields. -/
theorem gaussian_fft_primitive_records (D k : ℕ) (t : GaussianFFTStoredTable k) (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTPrimitiveLive D k t xs).previous = gaussianFFTLifetime D k t xs ∧
    (gaussianFFTPrimitiveLivePositive D k t xs).previous = gaussianFFTLifetimePositive D k t xs :=
  ⟨gaussian_fft_primitive_previous D k t xs, gaussian_fft_primitive_positive_previous D k t xs⟩

private theorem primitive_table_lower {k : ℕ} (t : GaussianFFTStoredTable (k + 1)) :
    gaussianFFTTableRead (gaussianFFTTableLower t) = fun l : Fin k => gaussianFFTTableRead t l.castSucc := by
  funext l j
  simp only [gaussianFFTTableRead, gaussianFFTTableLower, Vector.getElem_ofFn]
  rfl

/-- G338: only one primitive call is active; the bound has no N or k factor. -/
theorem gaussian_fft_primitive_peak (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val]) (2 ^ W - 1)) :
    (gaussianFFTPrimitiveLive D k t xs).peak ≤ 16384 * (W + 4) ^ 2 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val]'(by rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val + 1]'(by rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianFFTPrimitiveLive D k lower ev
    let o := gaussianFFTPrimitiveLive D k lower od
    have he : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead lower)
        (fun j => ev[j.val]) (2 ^ W - 1) := by
      simpa only [ev, lower, Vector.getElem_ofFn, primitive_table_lower] using h.1
    have ho : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead lower)
        (fun j => od[j.val]) (2 ^ W - 1) := by
      simpa only [od, lower, Vector.getElem_ofFn, primitive_table_lower] using h.2.1
    have work (j : Fin (2 ^ k)) :
        ∀ z ∈ gaussianMulWork (D : ℤ) (gaussianFFTTableRead t (Fin.last k) j)
          o.previous.previous.binary.run.values[j.val], z.natAbs.size ≤ W := by
      dsimp only [o]
      rw [gaussian_fft_primitive_previous, gaussian_fft_lifetime_previous,
        gaussian_fft_control_value, gaussian_binary_fft_value]
      intro z hz
      have hp : 0 < (2 : ℕ) ^ W := by positivity
      apply Nat.size_le.mpr
      have hb : z.natAbs ≤ 2 ^ W - 1 := by
        simp only [lower, od, Vector.getElem_ofFn, primitive_table_lower] at hz
        exact h.2.2.1 j z hz
      omega
    dsimp only [gaussianFFTPrimitiveLive]
    simp only [Vector.getElem_ofFn]
    apply max_le (ih lower ev he)
    apply max_le (ih lower od ho)
    exact Finset.sup_le (fun j _ => gaussian_complex_mul_live_peak D W _ _ (work j))

/-- G339: conjugation retains its prior vector model and one primitive maximum. -/
theorem gaussian_fft_primitive_positive_peak (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1)) :
    (gaussianFFTPrimitiveLivePositive D k t xs).peak ≤ 16384 * (W + 4) ^ 2 := by
  apply gaussian_fft_primitive_peak
  simpa only [Vector.getElem_map] using h

/-- G340: simultaneous vector and primitive scopes of the very same FFT. -/
theorem gaussian_fft_primitive_combined (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1)) :
    let r := gaussianFFTPrimitiveLivePositive D k t xs
    r.previous = gaussianFFTLifetimePositive D k t xs ∧
    r.previous.peak + r.peak ≤ 64 * 2 ^ k * (W + k + 2) + 16384 * (W + 4) ^ 2 := by
  refine ⟨gaussian_fft_primitive_positive_previous D k t xs, ?_⟩
  have hv := gaussian_fft_lifetime_positive_peak_bound D k W t xs h
  have hp := gaussian_fft_primitive_positive_peak D k W t xs h
  rw [← gaussian_fft_primitive_positive_previous D k t xs] at hv
  exact Nat.add_le_add hv hp

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

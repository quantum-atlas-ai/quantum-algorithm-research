import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioInputs
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def paidRatioNegativeRuns (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  (strictRetainedThird d p input).previous.previous.binary.run.values.map paidFiniteRatioNegConj

def paidRatioNegativeValues (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  (paidRatioNegativeRuns d p input).map (fun x => x.value)

def paidRatioExponential (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianExpLiveSplitArray p.half (p.s+2) p.last (paidRatioNegativeValues d p input)

def paidRatioProductRuns (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  Vector.ofFn (fun j : Fin (2^p.k) => gaussianScanComplexMulLive
    (strictRetainedFirst d p input).previous.previous.binary.run.values[j.val]
    (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values[j.val])

def paidRatioProductValues (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  (paidRatioProductRuns d p input).map (fun x => x.previous.value)

def paidRatioFourth (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) :=
  gaussianFFTPrimitiveLive ((2:ℕ)^(p.first+p.last)) p.k
    (gaussianTableExpStorage (p.first+p.last) p.k).previous.previous.previous (paidRatioProductValues d p input)

/-- The live split value has linear returned words from the actual real budget. -/
theorem paid_ratio_split_value_bits (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re|≤(B:ℝ)) :
    GaussianScalarBits (gaussianSplitExp a x B b) (b+2*B+3) := by
  let y := gaussianScalarDecode a x
  have he := gaussian_split_exp_error a B b x hx
  have href : ‖Complex.exp y‖≤(2:ℝ)^(2*B) := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (abs_le.mp hx).2).trans (gaussian_exp_nat_real_bound B)
  have hsmall : 2/(2:ℝ)^b≤2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [one_le_pow₀ (by norm_num : 1≤(2:ℝ)) (n:=b)]
  have htri := norm_le_norm_add_norm_sub (Complex.exp y) (gaussianScalarDecode b (gaussianSplitExp a x B b))
  rw [norm_sub_rev] at htri
  have hnorm : ‖gaussianScalarDecode b (gaussianSplitExp a x B b)‖≤(2:ℝ)^(2*B+2) := by
    rw [pow_add]
    norm_num only [show (2:ℝ)^2=4 by norm_num]
    have hM : 1≤(2:ℝ)^(2*B) := one_le_pow₀ (by norm_num)
    nlinarith only [he,href,hsmall,htri,hM]
  have hn := gaussian_scalar_numerator_bound b (2^(2*B+2)) (gaussianSplitExp a x B b)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hnorm)
  have hr := Nat.size_le_size hn.1
  have hi := Nat.size_le_size hn.2
  rw [← pow_add,Nat.size_pow] at hr hi
  exact ⟨by omega,by omega⟩

theorem paid_ratio_neg_value (x : GaussianDyadicScalar) : (paidFiniteRatioNegConj x).value=strictFiniteRatioNegConj x := by
  simp only [paidFiniteRatioNegConj,gaussianScanIntSub,zero_sub,strictFiniteRatioNegConj]

theorem paid_ratio_neg_bits (W : ℕ) (x : GaussianDyadicScalar) (hx : GaussianScalarBits x W) :
    GaussianScalarBits (strictFiniteRatioNegConj x) W := by
  simpa only [GaussianScalarBits,strictFiniteRatioNegConj,Int.natAbs_neg] using hx

theorem paid_ratio_neg_real (a B : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re|≤(B:ℝ)) :
    |(gaussianScalarDecode a (strictFiniteRatioNegConj x)).re|≤(B:ℝ) := by
  rw [strict_finite_ratio_neg_decode]
  simpa only [Complex.star_def,Complex.neg_re,Complex.conj_re,abs_neg] using hx

theorem paid_ratio_live_product_bits (a b : ℕ) (x y : GaussianDyadicScalar)
    (hx : GaussianScalarBits x a) (hy : GaussianScalarBits y b) :
    GaussianScalarBits (gaussianScanComplexMulLive x y).previous.value (a+b+1) := by
  rw [gaussian_scan_complex_mul_live_previous,gaussian_scan_complex_mul_value]
  exact gaussian_integer_pair_mul_bits x y a b hx hy

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

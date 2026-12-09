import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointBounds
set_option backward.isDefEq.respectTransparency false
/-! Complete array-call resources, including writing its actual coefficient
scale. This generic bound honestly depends on the scale exponent's value;
the compact point producer separately makes that value target-controlled. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_point_nat_mul_bits (x y a b : ℕ) (hx : x.size≤a) (hy : y.size≤b) :
    (x*y).size≤a+b := by
  have h := gaussian_integer_mul_bits (x:ℤ) (y:ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [←Int.natCast_mul,Int.natAbs_natCast] using h

private theorem array_fee_join (r p m c B : ℕ) (hr : r≤1048576*B)
    (hp : p≤3*B) (hm : m≤2048*B) (hc : c≤128*B) :
    r+p+m+c≤(2:ℕ)^26*B := by norm_num only [Nat.reducePow]; omega

/-- G552: the complete array evaluation, not just its Horner subcall. -/
theorem gaussian_point_array_resources : ∀ (d W : ℕ) (a : GaussianDyadicArray d) (z : GaussianIntegerFraction),
  1≤W → z.denominator.size≤W → GaussianScalarBits z.numerator W →
  (∀ i : Fin (d+1), GaussianScalarBits a.coefficients[i.val] W) →
  let r := gaussianPointArrayEval d a z
  r.value.denominator.size≤a.precision+(d+1)*W+2 ∧
  GaussianScalarBits r.value.numerator ((d+2)*(W+2)) ∧
  r.charge≤(2:ℕ)^26*(d+2)^3*(a.precision+W+8)^2 := by
  intro d W a z hW hD hz hc
  let cs := List.ofFn (fun i : Fin (d+1) => a.coefficients[i.val])
  let r := gaussianPointHorner z.numerator z.denominator cs
  have hcs : ∀ c∈cs,GaussianScalarBits c W := by
    intro c h
    rcases List.mem_ofFn.mp h with ⟨i,rfl⟩
    exact hc i
  have hw := gaussian_point_horner_cost cs z.numerator z.denominator W hW hD hz hcs
  have hlen : cs.length=d+1 := List.length_ofFn
  rw [hlen] at hw
  change r.value.denominator.size≤(d+1)*W+1 ∧
    GaussianScalarBits r.value.numerator ((d+2)*(W+2)) ∧
    r.charge≤1048576*(d+2)^3*(W+2)^2 at hw
  have hpow : ((2:ℕ)^a.precision).size=a.precision+1 := by simp [Nat.size_pow]
  have hden := gaussian_point_nat_mul_bits (2^a.precision) r.value.denominator
    (a.precision+1) ((d+1)*W+1) hpow.le hw.1
  have hv : (gaussianPointArrayEval d a z).value=
      ⟨r.value.numerator,2^a.precision*r.value.denominator⟩ := by
    simp only [gaussianPointArrayEval,gaussian_scan_pow2_value,gaussian_scan_nat_mul_value]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [hv]
    exact hden.trans (by omega)
  · rw [hv]
    exact hw.2.1
  · let U := (d+2)*(a.precision+W+8)
    let B := (d+2)^3*(a.precision+W+8)^2
    have hU : 16≤U := by dsimp [U]; nlinarith
    have haU : a.precision≤U := by dsimp [U]; nlinarith
    have hdU : d+1≤U := by dsimp [U]; nlinarith
    have hrU : r.value.denominator.size≤U := hw.1.trans (by dsimp [U]; nlinarith)
    have hnU : (d+2)*(W+2)≤U := by dsimp [U]; nlinarith
    have hnewU : (2^a.precision*r.value.denominator).size≤U := hden.trans (by dsimp [U]; nlinarith)
    have hrd : gaussianPointWords r.value≤3*U+3 := by
      have h1 := hw.2.1.1.trans hnU
      have h2 := hw.2.1.2.trans hnU
      dsimp only [gaussianPointWords]
      omega
    have hU2 : U^2≤B := by
      dsimp only [U,B]
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by omega) (by decide : 2≤3))
    have hUB : U≤B := (show U≤U^2 by nlinarith).trans hU2
    have hmul := gaussian_scan_nat_mul_charge (2^a.precision) r.value.denominator
    rw [hpow] at hmul
    have hm : (gaussianScanNatMul (2^a.precision) r.value.denominator).charge≤2048*B := by
      apply hmul.trans
      have ht : a.precision+1+r.value.denominator.size+2≤4*U := by omega
      have hs := Nat.pow_le_pow_left ht 2
      nlinarith only [hs,hU2]
    have haSize : a.precision.size≤a.precision := Nat.size_le.mpr Nat.lt_two_pow_self
    have hdSize : (d+1).size≤d+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hcopy : 8*(a.precision.size+(d+1).size+gaussianPointWords r.value+
        (2^a.precision*r.value.denominator).size+8)≤128*B := by omega
    have hscale : (gaussianScanNatPow2 a.precision).charge≤3*B := by
      dsimp only [gaussianScanNatPow2]
      omega
    have hh : r.charge≤1048576*B := hw.2.2.trans (by
      have h := Nat.mul_le_mul_left (1048576*(d+2)^3)
        (Nat.pow_le_pow_left (show W+2≤a.precision+W+8 by omega) 2)
      simpa only [B,Nat.mul_assoc] using h)
    have hid : (gaussianPointArrayEval d a z).charge=r.charge+
        (gaussianScanNatPow2 a.precision).charge+
        (gaussianScanNatMul (2^a.precision) r.value.denominator).charge+
        8*(a.precision.size+(d+1).size+gaussianPointWords r.value+
          (2^a.precision*r.value.denominator).size+8) := by
      simp only [gaussianPointArrayEval,gaussian_scan_pow2_value,gaussian_scan_nat_mul_value]
      rfl
    exact hid.trans_le (by
      simpa only [B,Nat.mul_assoc] using array_fee_join _ _ _ _ B hh hscale hm hcopy)

/-- The old exact query really pays for expanding the original exponent.
This lower bound is a comparison fact, not a modification of that producer. -/
theorem gaussian_point_array_precision_cost (d : ℕ) (a : GaussianDyadicArray d)
    (z : GaussianIntegerFraction) : a.precision≤(gaussianPointArrayEval d a z).charge := by
  dsimp only [gaussianPointArrayEval,gaussianScanNatPow2]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

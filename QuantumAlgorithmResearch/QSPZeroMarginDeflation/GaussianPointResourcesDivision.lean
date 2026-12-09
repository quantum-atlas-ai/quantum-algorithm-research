import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointResourcesArray
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointDivision
set_option backward.isDefEq.respectTransparency false
/-! All quotient cross-products, divisor construction, two real binary
quotients and copied outputs are charged, including total zero-divisor cases. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem point_toNat_size (n : ℤ) : n.toNat.size≤n.natAbs.size := by
  cases n <;> simp

private theorem point_div_size (n : ℤ) (D : ℕ) : (n/(D:ℤ)).natAbs.size≤n.natAbs.size := by
  by_cases hD : D=0
  · subst D; simp
  · exact gaussian_integer_div_bits n D _ (by omega) le_rfl

/-- G553: resources of the actual complete complex division program. -/
theorem gaussian_point_divide_resources : ∀ (b W : ℕ) (x y : GaussianIntegerFraction),
  1≤W → x.denominator.size≤W → y.denominator.size≤W →
  GaussianScalarBits x.numerator W → GaussianScalarBits y.numerator W →
  let r := gaussianPointDivide b x y
  r.divisor.size≤3*W+2 ∧ GaussianScalarBits r.value (b+3*W+4) ∧
  r.charge≤(2:ℕ)^26*(b+W+8)^2 := by
  intro b W x y hW hxD hyD hx hy
  let v : GaussianDyadicScalar := (y.numerator.1,-y.numerator.2)
  let m := gaussianIntegerMul x.numerator v
  let s := y.numerator.1*y.numerator.1+y.numerator.2*y.numerator.2
  let n := s.toNat
  let D := x.denominator*n
  let scale := 2^b*y.denominator
  let re : ℤ := (scale:ℤ)*m.1
  let im : ℤ := (scale:ℤ)*m.2
  have hv : GaussianScalarBits v W := ⟨hy.1,by simpa only [v,Int.natAbs_neg] using hy.2⟩
  have hm : GaussianScalarBits m (2*W+1) := by
    simpa only [two_mul] using gaussian_integer_pair_mul_bits x.numerator v W W hx hv
  have hrr := gaussian_integer_mul_bits y.numerator.1 y.numerator.1 W W hy.1 hy.1
  have hii := gaussian_integer_mul_bits y.numerator.2 y.numerator.2 W W hy.2 hy.2
  have hs : s.natAbs.size≤2*W+1 := by
    simpa only [max_self,two_mul] using gaussian_integer_add_bits _ _ (W+W) (W+W) hrr hii
  have hn : n.size≤2*W+1 := (point_toNat_size s).trans hs
  have hd : D.size≤3*W+1 := (gaussian_point_nat_mul_bits _ _ W (2*W+1) hxD hn).trans (by omega)
  have hp : ((2:ℕ)^b).size=b+1 := by simp [Nat.size_pow]
  have hscale : scale.size≤b+W+1 :=
    (gaussian_point_nat_mul_bits _ _ (b+1) W hp.le hyD).trans (by omega)
  have hre : re.natAbs.size≤b+3*W+2 := (gaussian_integer_mul_bits (scale:ℤ) m.1
    (b+W+1) (2*W+1) (by simpa only [Int.natAbs_natCast] using hscale) hm.1).trans (by omega)
  have him : im.natAbs.size≤b+3*W+2 := (gaussian_integer_mul_bits (scale:ℤ) m.2
    (b+W+1) (2*W+1) (by simpa only [Int.natAbs_natCast] using hscale) hm.2).trans (by omega)
  have hqr := (point_div_size re D).trans hre
  have hqi := (point_div_size im D).trans him
  have hdval : (gaussianPointDivide b x y).divisor=D := by
    simp only [gaussianPointDivide,gaussian_scan_nat_mul_value,gaussian_scan_int_mul_value,
      gaussianScanIntAdd,gaussianScanIntToNat]
    rfl
  have hval : (gaussianPointDivide b x y).value=(re/(D:ℤ),im/(D:ℤ)) := by
    simp only [gaussianPointDivide,gaussian_scan_nat_mul_value,gaussian_scan_int_mul_value,
      gaussian_scan_complex_mul_value,gaussian_scan_pow2_value,gaussian_scan_int_div_value,
      gaussianScanIntNeg,gaussianScanIntAdd,gaussianScanIntToNat,gaussianScanNatCast]
    rfl
  refine ⟨by rw [hdval]; omega,?_,?_⟩
  · rw [hval]
    exact ⟨hqr.trans (by omega),hqi.trans (by omega)⟩
  · let S := b+W+8
    have hS : 8≤S := by dsimp [S]; omega
    have hSS : S≤S^2 := by nlinarith
    have mulfee (a c : ℤ) (h : a.natAbs.size+c.natAbs.size+2≤8*S) :
        (gaussianScanIntMul a c).charge≤8192*S^2 := by
      apply (gaussian_scan_int_mul_charge a c).trans
      have hh := Nat.pow_le_pow_left h 2
      nlinarith only [hh]
    have natfee (a c : ℕ) (h : a.size+c.size+2≤8*S) :
        (gaussianScanNatMul a c).charge≤8192*S^2 := by
      apply (gaussian_scan_nat_mul_charge a c).trans
      have hh := Nat.pow_le_pow_left h 2
      nlinarith only [hh]
    have divfee (a : ℤ) (h : a.natAbs.size+D.size+2≤8*S) :
        (gaussianScanIntDiv a D).charge≤8192*S^2 := by
      apply (gaussian_scan_int_div_charge a D).trans
      have hh := Nat.pow_le_pow_left h 2
      nlinarith only [hh]
    have h1 := mulfee y.numerator.1 y.numerator.1 (by have h:=hy.1; dsimp [S]; omega)
    have h2 := mulfee y.numerator.2 y.numerator.2 (by have h:=hy.2; dsimp [S]; omega)
    have h3 := natfee x.denominator n (by dsimp [S]; omega)
    have h4 := natfee (2^b) y.denominator (by dsimp [S]; omega)
    have h5 := mulfee (scale:ℤ) m.1 (by simp only [Int.natAbs_natCast]; have h:=hm.1; dsimp [S]; omega)
    have h6 := mulfee (scale:ℤ) m.2 (by simp only [Int.natAbs_natCast]; have h:=hm.2; dsimp [S]; omega)
    have h7 := divfee re (by dsimp [S]; omega)
    have h8 := divfee im (by dsimp [S]; omega)
    have h9 : (gaussianScanComplexMul x.numerator v).charge≤4096*S^2 :=
      (gaussian_scan_complex_mul_charge _ _ W hx hv).trans
        (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left (by dsimp [S]; omega) 2))
    have hbsize : b.size≤b := Nat.size_le.mpr Nat.lt_two_pow_self
    have hxwords : gaussianPointWords x≤3*W+3 := by
      have h1:=hx.1; have h2:=hx.2; dsimp [gaussianPointWords]; omega
    have hywords : gaussianPointWords y≤3*W+3 := by
      have h1:=hy.1; have h2:=hy.2; dsimp [gaussianPointWords]; omega
    have hneg : (gaussianScanIntNeg y.numerator.2).charge≤2*S := by
      have h:=hy.2; dsimp [gaussianScanIntNeg,S]; omega
    have hsum : (gaussianScanIntAdd (y.numerator.1*y.numerator.1)
        (y.numerator.2*y.numerator.2)).charge≤16*S := by
      dsimp [gaussianScanIntAdd,S]; omega
    have hnat : (gaussianScanIntToNat s).charge≤2*S := by dsimp [gaussianScanIntToNat,S]; omega
    have hpowfee : (gaussianScanNatPow2 b).charge≤2*S := by dsimp [gaussianScanNatPow2,S]; omega
    have hcast : (gaussianScanNatCast scale).charge≤2*S := by dsimp [gaussianScanNatCast,S]; omega
    have hcopy : 8*(b.size+gaussianPointWords x+gaussianPointWords y+D.size+
        (re/(D:ℤ)).natAbs.size+(im/(D:ℤ)).natAbs.size+8)≤256*S := by dsimp [S]; omega
    have hid : (gaussianPointDivide b x y).charge=
        (gaussianScanIntNeg y.numerator.2).charge+(gaussianScanComplexMul x.numerator v).charge+
        (gaussianScanIntMul y.numerator.1 y.numerator.1).charge+
        (gaussianScanIntMul y.numerator.2 y.numerator.2).charge+
        (gaussianScanIntAdd (y.numerator.1*y.numerator.1) (y.numerator.2*y.numerator.2)).charge+
        (gaussianScanIntToNat s).charge+(gaussianScanNatMul x.denominator n).charge+
        (gaussianScanNatPow2 b).charge+(gaussianScanNatMul (2^b) y.denominator).charge+
        (gaussianScanNatCast scale).charge+(gaussianScanIntMul (scale:ℤ) m.1).charge+
        (gaussianScanIntMul (scale:ℤ) m.2).charge+(gaussianScanIntDiv re D).charge+
        (gaussianScanIntDiv im D).charge+
        8*(b.size+gaussianPointWords x+gaussianPointWords y+D.size+
          (re/(D:ℤ)).natAbs.size+(im/(D:ℤ)).natAbs.size+8) := by
      simp only [gaussianPointDivide,gaussian_scan_nat_mul_value,gaussian_scan_int_mul_value,
        gaussian_scan_complex_mul_value,gaussian_scan_pow2_value,gaussian_scan_int_div_value,
        gaussianScanIntNeg,gaussianScanIntAdd,gaussianScanIntToNat,gaussianScanNatCast]
      rfl
    apply hid.trans_le
    change _≤(2:ℕ)^26*S^2
    norm_num only [Nat.reducePow]
    omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

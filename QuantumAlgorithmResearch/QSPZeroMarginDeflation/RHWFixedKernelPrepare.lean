import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_kernel_nat_mul_bits (x y A B : ℕ) (hx : x.size≤A) (hy : y.size≤B) :
    (x*y).size≤A+B := by
  have h := gaussian_integer_mul_bits (x:ℤ) (y:ℤ) A B
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [←Int.natCast_mul,Int.natAbs_natCast] using h

theorem rhw_kernel_size_self (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem rhw_kernel_prepare_value (e K p : ℕ) :
    (rhwKernelPrepare e K p).value=
    ⟨((K:ℤ)^2-1)*(2:ℤ)^e,(2:ℤ)^e*(2:ℤ)^p,K^2*2^e*2^p,2^p⟩ := by
  simp only [rhwKernelPrepare,gaussian_scan_nat_mul_value,gaussian_scan_pow2_value,
    gaussianScanNatCast,gaussianScanIntSub,gaussian_scan_int_mul_value]
  congr 1 <;> push_cast <;> ring

private theorem prepare_bounds (e K p W : ℕ) (he : e≤W) (hp : p≤W) (hK : K.size≤W) :
    (rhwKernelPrepare e K p).value.factor.natAbs.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.rhs.natAbs.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.denominator.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.scale.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).charge≤(2:ℕ)^20*(W+1)^2 := by
  let kk := gaussianScanNatMul K K
  let dd := gaussianScanNatPow2 e
  let pp := gaussianScanNatPow2 p
  let kc := gaussianScanNatCast kk.value
  let dc := gaussianScanNatCast dd.value
  let sub := gaussianScanIntSub kc.value 1
  let factor := gaussianScanIntMul sub.value dc.value
  let rhs := gaussianScanNatMul dd.value pp.value
  let den := gaussianScanNatMul kk.value rhs.value
  let rc := gaussianScanNatCast rhs.value
  have hkk : kk.value.size≤2*W := by
    rw [gaussian_scan_nat_mul_value]
    simpa only [two_mul] using rhw_kernel_nat_mul_bits K K W W hK hK
  have hdd : dd.value.size≤W+1 := by rw [gaussian_scan_pow2_value,Nat.size_pow]; omega
  have hpp : pp.value.size≤W+1 := by rw [gaussian_scan_pow2_value,Nat.size_pow]; omega
  have hkc : kc.value.natAbs.size≤2*W := by simpa only [kc,gaussianScanNatCast,Int.natAbs_natCast] using hkk
  have hdc : dc.value.natAbs.size≤W+1 := by simpa only [dc,gaussianScanNatCast,Int.natAbs_natCast] using hdd
  have hsub : sub.value.natAbs.size≤2*W+2 := by
    change (kc.value-1).natAbs.size≤_
    have h := gaussian_integer_add_bits kc.value (-1) (2*W) 1 hkc (by decide)
    exact h.trans (by omega)
  have hfactor : factor.value.natAbs.size≤3*W+3 := by
    rw [gaussian_scan_int_mul_value]
    exact (gaussian_integer_mul_bits _ _ _ _ hsub hdc).trans (by omega)
  have hrhs : rhs.value.size≤2*W+2 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ _ _ hdd hpp).trans (by omega)
  have hden : den.value.size≤4*W+2 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ _ _ hkk hrhs).trans (by omega)
  have hrc : rc.value.natAbs.size≤2*W+2 := by simpa only [rc,gaussianScanNatCast,Int.natAbs_natCast] using hrhs
  have fkk : kk.charge≤128*(2*W+2)^2 := (gaussian_scan_nat_mul_charge K K).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have fd : dd.charge≤2*W+3 := by
    change e+e.size+3≤_
    have hs := rhw_kernel_size_self e
    omega
  have fp : pp.charge≤2*W+3 := by
    change p+p.size+3≤_
    have hs := rhw_kernel_size_self p
    omega
  have ff : factor.charge≤128*(3*W+5)^2 := (gaussian_scan_int_mul_charge sub.value dc.value).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have fr : rhs.charge≤128*(2*W+4)^2 := (gaussian_scan_nat_mul_charge dd.value pp.value).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have fn : den.charge≤128*(4*W+4)^2 := (gaussian_scan_nat_mul_charge kk.value rhs.value).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  refine ⟨hfactor.trans (by omega),hrc.trans (by omega),hden.trans (by omega),hpp.trans (by omega),?_⟩
  change kk.charge+dd.charge+pp.charge+(kk.value.size+1)+(dd.value.size+1)+
    4*(kc.value.natAbs.size+(1:ℤ).natAbs.size+2)+factor.charge+rhs.charge+den.charge+
    (rhs.value.size+1)+16*(e.size+K.size+p.size+factor.value.natAbs.size+rhs.value.size+den.value.size+pp.value.size+8)≤_
  norm_num only [Int.natAbs_one,Nat.size_one]
  have es := rhw_kernel_size_self e
  have ps := rhw_kernel_size_self p
  nlinarith only [fkk,fd,fp,ff,fr,fn,hkk,hdd,hkc,hfactor,hrhs,hden,hpp,es,ps,he,hp,hK,Nat.zero_le W,Nat.zero_le (W^2)]

/-- G636: all numerical per-step setup executes, and writes its own denominators. -/
theorem rhw_kernel_prepare_certificate : ∀ e K p : ℕ,
  (rhwKernelPrepare e K p).value=
    ⟨((K:ℤ)^2-1)*(2:ℤ)^e,(2:ℤ)^e*(2:ℤ)^p,K^2*2^e*2^p,2^p⟩ ∧
  (0<K → 0<(rhwKernelPrepare e K p).value.denominator) ∧
  ∀ W : ℕ, e≤W → p≤W → K.size≤W →
    (rhwKernelPrepare e K p).value.factor.natAbs.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.rhs.natAbs.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.denominator.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.scale.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).charge≤(2:ℕ)^20*(W+1)^2 := by
  intro e K p
  refine ⟨rhw_kernel_prepare_value e K p,?_,prepare_bounds e K p⟩
  intro hK
  rw [rhw_kernel_prepare_value]
  dsimp only
  positivity

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

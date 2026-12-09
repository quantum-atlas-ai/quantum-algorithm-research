import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioBudgets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def paidRatioNegativeCharge (k : ℕ) (xs : Vector GaussianDyadicScalar (2^k)) : ℕ :=
  let rs := xs.map paidFiniteRatioNegConj
  let ys := rs.map (fun r => r.value)
  (2^k:ℕ).size+8+∑ j : Fin (2^k), (rs[j.val].charge+8*(j.val.size+
    xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+8))

def paidRatioProductCharge (k : ℕ) (xs ys : Vector GaussianDyadicScalar (2^k)) : ℕ :=
  let rs := Vector.ofFn (fun j : Fin (2^k) => gaussianScanComplexMulLive xs[j.val] ys[j.val])
  let zs := rs.map (fun r => r.previous.value)
  (2^k:ℕ).size+8+∑ j : Fin (2^k), (rs[j.val].previous.charge+8*(j.val.size+
    xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+
    zs[j.val].1.natAbs.size+zs[j.val].2.natAbs.size+8))

private theorem ratio_neg_scalar_fee (A : ℕ) (x : GaussianDyadicScalar) (hA : 16≤A) (hx : GaussianScalarBits x (128*A)) :
    (paidFiniteRatioNegConj x).charge≤1024*A := by
  have hr := hx.1
  have hi := hx.2
  dsimp only [paidFiniteRatioNegConj,gaussianScanIntSub]
  norm_num only [Int.natAbs_zero,Nat.size_zero]
  omega

theorem paid_ratio_negative_array_fee (A k : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hA : 16≤A) (hk : k≤A) (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] (128*A)) :
    paidRatioNegativeCharge k xs≤(2:ℕ)^20*2^k*A^2 := by
  let rs := xs.map paidFiniteRatioNegConj
  let ys := rs.map (fun r => r.value)
  have hpoint (j : Fin (2^k)) : rs[j.val].charge+8*(j.val.size+
      xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+8)≤16384*A := by
    have hj : j.val.size≤k := Nat.size_le.mpr j.isLt
    have hr : rs[j.val]=paidFiniteRatioNegConj xs[j.val] := by simp only [rs,Vector.getElem_map]
    have hy : ys[j.val]=strictFiniteRatioNegConj xs[j.val] := by
      simp only [ys,rs,Vector.getElem_map]
      exact paid_ratio_neg_value _
    have hb := paid_ratio_neg_bits _ _ (hx j)
    have hf := ratio_neg_scalar_fee A xs[j.val] hA (hx j)
    rw [hr,hy]
    obtain ⟨hx1,hx2⟩ := hx j
    obtain ⟨hy1,hy2⟩ := hb
    omega
  have hsum : (∑ j : Fin (2^k), (rs[j.val].charge+8*(j.val.size+
      xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+8)))≤16384*2^k*A := by
    calc
      _ ≤ ∑ _j : Fin (2^k), 16384*A := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring
  have hsz : (2^k:ℕ).size=k+1 := by simp [Nat.size_pow]
  have hN : 1≤(2:ℕ)^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hAsq : A≤A^2 := by nlinarith
  have hNA := Nat.mul_le_mul_left ((2:ℕ)^k) hAsq
  have hAN : A≤2^k*A := Nat.le_mul_of_pos_left _ (by omega)
  change (2^k:ℕ).size+8+(∑ j : Fin (2^k), (rs[j.val].charge+8*(j.val.size+
    xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+8)))≤_
  rw [hsz]
  norm_num only [Nat.reducePow]
  nlinarith only [hsum,hNA,hAN,hk,hA]

private theorem ratio_product_scalar_fee (A : ℕ) (x y : GaussianDyadicScalar)
    (hA : 16≤A) (hx : GaussianScalarBits x (164*A)) (hy : GaussianScalarBits y (128*A)) :
    (gaussianScanComplexMulLive x y).previous.charge≤(2:ℕ)^28*A^2 := by
  have hy' : GaussianScalarBits y (164*A) := ⟨hy.1.trans (by omega),hy.2.trans (by omega)⟩
  have hf := (gaussian_scan_complex_mul_live_certificate x y (164*A) hx hy').2.1
  have hm := Nat.pow_le_pow_left (by omega : 164*A+2≤166*A) 2
  norm_num only [Nat.reducePow]
  nlinarith only [hf,hm]

theorem paid_ratio_product_array_fee (A k : ℕ) (xs ys : Vector GaussianDyadicScalar (2^k))
    (hA : 16≤A) (hk : k≤A)
    (hx : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] (164*A))
    (hy : ∀ j : Fin (2^k), GaussianScalarBits ys[j.val] (128*A)) :
    paidRatioProductCharge k xs ys≤(2:ℕ)^32*2^k*A^2 := by
  let rs := Vector.ofFn (fun j : Fin (2^k) => gaussianScanComplexMulLive xs[j.val] ys[j.val])
  let zs := rs.map (fun r => r.previous.value)
  have hpoint (j : Fin (2^k)) : rs[j.val].previous.charge+8*(j.val.size+
      xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+
      zs[j.val].1.natAbs.size+zs[j.val].2.natAbs.size+8)≤(2:ℕ)^30*A^2 := by
    have hj : j.val.size≤k := Nat.size_le.mpr j.isLt
    have hr : rs[j.val]=gaussianScanComplexMulLive xs[j.val] ys[j.val] := by simp only [rs,Vector.getElem_ofFn]
    have hz : zs[j.val]=(gaussianScanComplexMulLive xs[j.val] ys[j.val]).previous.value := by
      simp only [zs,Vector.getElem_map,rs,Vector.getElem_ofFn]
    have hb := paid_ratio_live_product_bits (164*A) (128*A) _ _ (hx j) (hy j)
    have hf := ratio_product_scalar_fee A xs[j.val] ys[j.val] hA (hx j) (hy j)
    rw [hr,hz]
    obtain ⟨hx1,hx2⟩ := hx j
    obtain ⟨hy1,hy2⟩ := hy j
    obtain ⟨hz1,hz2⟩ := hb
    norm_num only [Nat.reducePow] at hf ⊢
    nlinarith only [hf,hx1,hx2,hy1,hy2,hz1,hz2,hj,hk,hA]
  have hsum : (∑ j : Fin (2^k), (rs[j.val].previous.charge+8*(j.val.size+
      xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+
      zs[j.val].1.natAbs.size+zs[j.val].2.natAbs.size+8)))≤(2:ℕ)^30*2^k*A^2 := by
    calc
      _ ≤ ∑ _j : Fin (2^k), (2:ℕ)^30*A^2 := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring
  have hsz : (2^k:ℕ).size=k+1 := by simp [Nat.size_pow]
  have hN : 1≤(2:ℕ)^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA2 : A≤A^2 := by nlinarith
  have hAN : A^2≤2^k*A^2 := Nat.le_mul_of_pos_left _ (by omega)
  change (2^k:ℕ).size+8+(∑ j : Fin (2^k), (rs[j.val].previous.charge+8*(j.val.size+
    xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+ys[j.val].1.natAbs.size+ys[j.val].2.natAbs.size+
    zs[j.val].1.natAbs.size+zs[j.val].2.natAbs.size+8)))≤_
  rw [hsz]
  norm_num only [Nat.reducePow] at hsum ⊢
  nlinarith only [hsum,hA2,hAN,hk,hA]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

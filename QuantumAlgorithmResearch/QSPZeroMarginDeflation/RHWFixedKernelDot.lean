import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_kernel_dot_value (xs : List (ℤ × ℤ)) : (rhwKernelDot xs).value=(xs.map (fun x => x.1*x.2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rhwKernelDot,gaussianScanIntAdd,gaussian_scan_int_mul_value,List.map_cons,List.sum_cons,ih]

theorem rhw_kernel_dot_bound (xs : List (ℤ × ℤ)) (W : ℕ)
    (h : ∀ x∈xs,x.1.natAbs.size≤W ∧ x.2.natAbs.size≤W) :
    (rhwKernelDot xs).value.natAbs.size≤2*W+xs.length ∧
    (rhwKernelDot xs).charge≤1024*(xs.length+1)^2*(W+1)^2 := by
  induction xs with
  | nil =>
    constructor
    · simp [rhwKernelDot]
    · change 1≤1024*(0+1)^2*(W+1)^2
      have hpow : 1≤(W+1)^2 := one_le_pow₀ (by omega)
      nlinarith only [hpow]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hm : (gaussianScanIntMul x.1 x.2).value.natAbs.size≤2*W := by
      rw [gaussian_scan_int_mul_value]
      simpa only [two_mul] using gaussian_integer_mul_bits x.1 x.2 W W hx.1 hx.2
    have hs : (gaussianScanIntAdd (gaussianScanIntMul x.1 x.2).value (rhwKernelDot xs).value).value.natAbs.size≤2*W+xs.length+1 := by
      exact (gaussian_integer_add_bits _ _ _ _ hm ht.1).trans (by omega)
    have hmc := (gaussian_scan_int_mul_charge x.1 x.2).trans
      (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (show x.1.natAbs.size+x.2.natAbs.size+2≤2*W+2 by omega) 2))
    refine ⟨?_,?_⟩
    · change (gaussianScanIntAdd _ _).value.natAbs.size≤2*W+(x::xs).length
      simpa only [List.length_cons,Nat.add_assoc] using hs
    · change (rhwKernelDot xs).charge+(gaussianScanIntMul x.1 x.2).charge+
        4*((gaussianScanIntMul x.1 x.2).value.natAbs.size+(rhwKernelDot xs).value.natAbs.size+2)+
        8*(x.1.natAbs.size+x.2.natAbs.size+(gaussianScanIntMul x.1 x.2).value.natAbs.size+
          (rhwKernelDot xs).value.natAbs.size+(gaussianScanIntAdd _ _).value.natAbs.size+1)≤_
      simp only [List.length_cons]
      nlinarith only [ht.2,hmc,hx.1,hx.2,hm,ht.1,hs,Nat.zero_le (xs.length*W),Nat.zero_le (xs.length*W^2),Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le xs.length]
/-- G635: actual products and partial sums, including all declared dot charges. -/
theorem rhw_kernel_dot_certificate : ∀ xs : List (ℤ × ℤ),
  (rhwKernelDot xs).value=(xs.map (fun x => x.1*x.2)).sum ∧
  ∀ W : ℕ, (∀ x∈xs,x.1.natAbs.size≤W ∧ x.2.natAbs.size≤W) →
    (rhwKernelDot xs).value.natAbs.size≤2*W+xs.length ∧
    (rhwKernelDot xs).charge≤1024*(xs.length+1)^2*(W+1)^2 := by
  intro xs
  exact ⟨rhw_kernel_dot_value xs,fun W h => rhw_kernel_dot_bound xs W h⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

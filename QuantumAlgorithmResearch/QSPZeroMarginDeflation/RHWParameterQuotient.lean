import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelLoop
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_parameter_quotient_value (e n : ℕ) : (rhwParameterQuotient e n).value=n/2^e := by
  unfold rhwParameterQuotient
  split_ifs with h
  · exact (Nat.div_eq_of_lt (Nat.size_le.mp h)).symm
  · change (gaussianScanIntDiv (n:ℤ) (2^e)).value.toNat=n/2^e
    rw [gaussian_scan_int_div_value,←Int.natCast_ediv,Int.toNat_natCast]

theorem rhw_parameter_quotient_bounds (e n : ℕ) : (rhwParameterQuotient e n).value.size≤n.size ∧
    (rhwParameterQuotient e n).charge≤1024*(n.size+e.size+8)^2 := by
  refine ⟨?_,?_⟩
  · rw [rhw_parameter_quotient_value]
    exact Nat.size_le_size (Nat.div_le_self _ _)
  · unfold rhwParameterQuotient
    split_ifs with h
    · have hs : 1≤n.size+e.size+8 := by omega
      nlinarith only [sq_nonneg (n.size+e.size+8:ℤ)]
    · have hd : (2^e:ℕ).size≤n.size := by rw [Nat.size_pow]; omega
      have hc := (gaussian_scan_int_div_charge (n:ℤ) (2^e)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show (n:ℤ).natAbs.size+(2^e:ℕ).size+2≤2*(n.size+1) by simp only [Int.natAbs_natCast]; omega) 2))
      have hv : (gaussianScanIntDiv (n:ℤ) (2^e)).value.natAbs.size≤n.size := by
        rw [gaussian_scan_int_div_value]
        exact gaussian_integer_div_bits _ _ _ (by positivity) (by simp)
      change 16*(n.size+e.size+2)+(e+1)+(gaussianScanIntDiv (n:ℤ) (2^e)).charge+
        (gaussianScanIntDiv (n:ℤ) (2^e)).value.natAbs.size+1≤_
      have hsmall : e+1≤n.size := by omega
      nlinarith only [hc,hv,hsmall,Nat.zero_le n.size,Nat.zero_le e.size,Nat.zero_le (n.size*e.size),Nat.zero_le (e.size^2)]

/-- G648: short-exponent quotient semantics and its own encoding-based charge. -/
theorem rhw_parameter_quotient_certificate : ∀ e n : ℕ,
  (rhwParameterQuotient e n).value=n/2^e ∧
  (rhwParameterQuotient e n).value.size≤n.size ∧
  (rhwParameterQuotient e n).charge≤1024*(n.size+e.size+8)^2 := by
  intro e n
  exact ⟨rhw_parameter_quotient_value e n,rhw_parameter_quotient_bounds e n⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

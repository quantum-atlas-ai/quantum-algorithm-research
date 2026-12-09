import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelDot
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelPrepare
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_kernel_row_value (b : RHWKernelSetup) (rhs v : ℤ) (xs : List (ℤ × ℤ)) :
    (rhwKernelRow b rhs v xs).value=
      ((b.scale:ℤ)*(b.factor*v-(xs.map (fun x => x.1*x.2)).sum+rhs))/(b.denominator:ℤ) := by
  simp only [rhwKernelRow,gaussian_scan_int_div_value,gaussian_scan_int_mul_value,
    gaussianScanNatCast,gaussianScanIntAdd,gaussianScanIntSub,rhw_kernel_dot_value]

private theorem row_bounds (b : RHWKernelSetup) (rhs v : ℤ) (xs : List (ℤ × ℤ)) (W : ℕ)
    (hf : b.factor.natAbs.size≤W) (hr : rhs.natAbs.size≤W) (hv : v.natAbs.size≤W)
    (hp : b.scale.size≤W) (hD : b.denominator.size≤W)
    (hxs : ∀ x∈xs,x.1.natAbs.size≤W ∧ x.2.natAbs.size≤W) :
    (rhwKernelRow b rhs v xs).value.natAbs.size≤3*W+xs.length+2 ∧
    (rhwKernelRow b rhs v xs).charge≤(2:ℕ)^20*(xs.length+1)^2*(W+1)^2 := by
  let n := xs.length
  let U := (n+1)*(W+1)
  have hU : 1≤U := by dsimp only [U]; nlinarith only [Nat.zero_le n,Nat.zero_le W,Nat.zero_le (n*W)]
  have hWU : W≤U := by dsimp only [U]; nlinarith only [Nat.zero_le n,Nat.zero_le (n*W)]
  have hnU : n≤U := by dsimp only [U]; nlinarith only [Nat.zero_le W,Nat.zero_le (n*W)]
  have hU2 : U≤U^2 := by nlinarith only [hU]
  let dot := rhwKernelDot xs
  let mul := gaussianScanIntMul b.factor v
  let sub := gaussianScanIntSub mul.value dot.value
  let add := gaussianScanIntAdd sub.value rhs
  let sc := gaussianScanNatCast b.scale
  let num := gaussianScanIntMul sc.value add.value
  let out := gaussianScanIntDiv num.value b.denominator
  have hd := rhw_kernel_dot_bound xs W hxs
  have hm : mul.value.natAbs.size≤2*W := by
    rw [gaussian_scan_int_mul_value]
    exact (gaussian_integer_mul_bits _ _ _ _ hf hv).trans (by omega)
  have hs : sub.value.natAbs.size≤2*W+n+1 := by
    change (mul.value-dot.value).natAbs.size≤_
    have hn : (-dot.value).natAbs.size≤2*W+n := by simpa only [Int.natAbs_neg] using hd.1
    exact (gaussian_integer_add_bits _ _ _ _ hm hn).trans (by omega)
  have ha : add.value.natAbs.size≤2*W+n+2 :=
    (gaussian_integer_add_bits sub.value rhs _ _ hs hr).trans (by omega)
  have hsc : sc.value.natAbs.size≤W := by simpa only [sc,gaussianScanNatCast,Int.natAbs_natCast] using hp
  have hn : num.value.natAbs.size≤3*W+n+2 := by
    rw [gaussian_scan_int_mul_value]
    exact (gaussian_integer_mul_bits _ _ _ _ hsc ha).trans (by omega)
  have ho : out.value.natAbs.size≤3*W+n+2 := by
    rw [gaussian_scan_int_div_value]
    by_cases hz : b.denominator=0
    · simp [hz]
    · exact gaussian_integer_div_bits num.value b.denominator _ (by omega) hn
  have fmul : mul.charge≤32768*U^2 := by
    apply (gaussian_scan_int_mul_charge b.factor v).trans
    calc
      _ ≤ 128*(16*U)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have fnum : num.charge≤32768*U^2 := by
    apply (gaussian_scan_int_mul_charge sc.value add.value).trans
    calc
      _ ≤ 128*(16*U)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have fout : out.charge≤32768*U^2 := by
    apply (gaussian_scan_int_div_charge num.value b.denominator).trans
    calc
      _ ≤ 128*(16*U)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have fdot : dot.charge≤1024*U^2 := hd.2.trans_eq (by dsimp only [U,n]; ring)
  have ns : xs.length.size≤n := rhw_kernel_size_self _
  refine ⟨ho,?_⟩
  change dot.charge+mul.charge+4*(mul.value.natAbs.size+dot.value.natAbs.size+2)+
    4*(sub.value.natAbs.size+rhs.natAbs.size+2)+(b.scale.size+1)+num.charge+out.charge+
    16*(b.factor.natAbs.size+rhs.natAbs.size+v.natAbs.size+b.scale.size+b.denominator.size+
      dot.value.natAbs.size+mul.value.natAbs.size+sub.value.natAbs.size+add.value.natAbs.size+
      num.value.natAbs.size+out.value.natAbs.size+xs.length.size+8)≤_
  have hcost : dot.charge+mul.charge+4*(mul.value.natAbs.size+dot.value.natAbs.size+2)+
    4*(sub.value.natAbs.size+rhs.natAbs.size+2)+(b.scale.size+1)+num.charge+out.charge+
    16*(b.factor.natAbs.size+rhs.natAbs.size+v.natAbs.size+b.scale.size+b.denominator.size+
      dot.value.natAbs.size+mul.value.natAbs.size+sub.value.natAbs.size+add.value.natAbs.size+
      num.value.natAbs.size+out.value.natAbs.size+xs.length.size+8)≤1048576*U^2 := by
    have hdot : dot.value.natAbs.size≤2*W+n := hd.1
    nlinarith only [fdot,fmul,fnum,fout,hf,hr,hv,hp,hD,hdot,hm,hs,ha,hn,ho,ns,hU,hWU,hnU,hU2]
  exact hcost.trans_eq (by dsimp only [U,n]; norm_num; ring)

/-- G637: the actual signed row and its terminal binary quotient share one charge. -/
theorem rhw_kernel_row_certificate : ∀ (b : RHWKernelSetup) (rhs v : ℤ) (xs : List (ℤ × ℤ)),
  (rhwKernelRow b rhs v xs).value=
    ((b.scale:ℤ)*(b.factor*v-(xs.map (fun x => x.1*x.2)).sum+rhs))/(b.denominator:ℤ) ∧
  ∀ W : ℕ, b.factor.natAbs.size≤W → rhs.natAbs.size≤W → v.natAbs.size≤W →
    b.scale.size≤W → b.denominator.size≤W →
    (∀ x∈xs,x.1.natAbs.size≤W ∧ x.2.natAbs.size≤W) →
    (rhwKernelRow b rhs v xs).value.natAbs.size≤3*W+xs.length+2 ∧
    (rhwKernelRow b rhs v xs).charge≤(2:ℕ)^20*(xs.length+1)^2*(W+1)^2 := by
  intro b rhs v xs
  exact ⟨rhw_kernel_row_value b rhs v xs,row_bounds b rhs v xs⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

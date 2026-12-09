import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterMass
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_parameter_mass_length (xs : List ℤ) : xs.length≤rhwParameterMassWords xs := by
  induction xs with
  | nil => simp [rhwParameterMassWords]
  | cons x xs ih => simp only [rhwParameterMassWords,List.map_cons,List.sum_cons,List.length_cons] at *; omega

theorem rhw_parameter_condition_value (d : ℕ) (a : GaussianDyadicArray d) :
    (rhwParameterCondition d a).value=rhwDyadicCondition d a := by
  simp only [rhwParameterCondition,gaussianScanNatAdd,gaussian_scan_nat_mul_value,
    rhw_parameter_mass_value,List.map_ofFn,List.sum_ofFn,rhwDyadicCondition,Function.comp_def]
  ring

theorem rhw_parameter_input_envelope (d : ℕ) (a : GaussianDyadicArray d) :
    16≤rhwParameterInputWords d a ∧ d+1≤rhwParameterInputWords d a ∧
    d.size≤rhwParameterInputWords d a := by
  have hl := rhw_parameter_mass_length (List.ofFn (fun j : Fin (d+1) => a.coefficients[j.val].2))
  rw [List.length_ofFn] at hl
  dsimp only [rhwParameterInputWords]
  omega

private theorem condition_fee_arithmetic (U a b c d e f g h : ℕ)
    (hU : 16≤U) (ha : a≤65536*(U+1)*U^2) (hb : b≤4*(U+3))
    (hc : c≤128*(2*U+4)^2) (hd : d≤128*(2*U+7)^2)
    (he : e≤128*(3*U+7)^2) (hf : f≤4*(3*U+8))
    (hg : g≤32*U*(U+2)) (hh : h≤64*U+112) :
    a+b+c+d+e+f+g+h≤(2:ℕ)^24*U^3 := by
  have h23 : U^2≤U^3 := by nlinarith only [hU,Nat.zero_le (U^2*(U-1))]
  nlinarith only [ha,hb,hc,hd,he,hf,hg,hh,hU,h23,Nat.zero_le (U^2),Nat.zero_le (U^3)]

private theorem condition_bounds (d : ℕ) (a : GaussianDyadicArray d) :
  let U := rhwParameterInputWords d a
  (rhwParameterCondition d a).value.size≤8*U ∧
    (rhwParameterCondition d a).charge≤(2:ℕ)^24*U^3 := by
  let xs := List.ofFn (fun j : Fin (d+1) => a.coefficients[j.val].2)
  let B := rhwParameterMassWords xs
  let U := rhwParameterInputWords d a
  have hU : 16≤U := (rhw_parameter_input_envelope d a).1
  have hcU : d+1≤U := (rhw_parameter_input_envelope d a).2.1
  have hdU : d.size≤U := (rhw_parameter_input_envelope d a).2.2
  have hBU : B≤U := by dsimp only [U,rhwParameterInputWords,B,xs]; omega
  let mass := rhwParameterMass a.precision xs
  let count := gaussianScanNatAdd d 1
  let square := gaussianScanNatMul count.value count.value
  let four := gaussianScanNatMul 4 square.value
  let prod := gaussianScanNatMul four.value mass.value
  let out := gaussianScanNatAdd 1 prod.value
  have hm : mass.value.size≤B := rhw_parameter_mass_bits _ xs
  have hc : count.value.size≤d.size+1 := rhw_parameter_succ_bits _ _ le_rfl
  have hsq : square.value.size≤2*d.size+2 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ _ _ hc hc).trans (by omega)
  have hf : four.value.size≤2*d.size+5 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ 3 _ (by decide) hsq).trans (by omega)
  have hp : prod.value.size≤2*d.size+B+5 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ _ _ hf hm).trans (by omega)
  have ho : out.value.size≤2*d.size+B+6 := by
    change (1+prod.value).size≤_
    rw [Nat.add_comm]
    exact rhw_parameter_succ_bits _ _ hp
  refine ⟨ho.trans (by omega),?_⟩
  have fm : mass.charge≤65536*(U+1)*U^2 := by
    have h := rhw_parameter_mass_charge a.precision xs
    apply h.trans
    have hl : xs.length+1≤U+1 := by rw [List.length_ofFn]; omega
    have hw : a.precision.size+B+8≤U := by dsimp only [U,rhwParameterInputWords,B,xs]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (Nat.pow_le_pow_left hw 2)
  have fs : square.charge≤128*(2*U+4)^2 := (gaussian_scan_nat_mul_charge _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have ff : four.charge≤128*(2*U+7)^2 := (gaussian_scan_nat_mul_charge _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num only [show (4:ℕ).size=3 by decide]; omega) 2))
  have fp : prod.charge≤128*(3*U+7)^2 := (gaussian_scan_nat_mul_charge _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hcs : (d+1).size≤U+1 := hc.trans (by omega)
  have hreads : 32*(d+1)*((d+1).size+1)≤32*U*(U+2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 32 hcU) (by omega)
  have hcount : count.charge≤4*(U+3) := by change 4*(d.size+(1:ℕ).size+2)≤_; norm_num only [Nat.size_one]; omega
  have hout : out.charge≤4*(3*U+8) := by change 4*((1:ℕ).size+prod.value.size+2)≤_; norm_num only [Nat.size_one]; omega
  change mass.charge+count.charge+square.charge+four.charge+prod.charge+out.charge+
    32*(d+1)*((d+1).size+1)+16*(d.size+out.value.size+1)≤(2:ℕ)^24*U^3
  have hcopy : 16*(d.size+out.value.size+1)≤64*U+112 := by omega
  exact condition_fee_arithmetic U _ _ _ _ _ _ _ _ hU fm hcount fs ff fp hout hreads hcopy


/-- G650: the actual K has an input-encoding bound and is never an oracle. -/
theorem rhw_parameter_condition_certificate : ∀ (d : ℕ) (a : GaussianDyadicArray d),
  let r := rhwParameterCondition d a
  let U := rhwParameterInputWords d a
  r.value=rhwDyadicCondition d a ∧ 0<r.value ∧ r.value.size≤8*U ∧
    r.charge≤(2:ℕ)^24*U^3 := by
  intro d a
  refine ⟨rhw_parameter_condition_value d a,?_,condition_bounds d a⟩
  rw [rhw_parameter_condition_value]
  exact lt_of_lt_of_le Nat.zero_lt_one (rhw_dyadic_data_certificate d 0 a).1


/-- The auxiliary imaginary-word envelope is bounded by the original array encoding. -/
theorem rhw_parameter_input_payload (d : ℕ) (a : GaussianDyadicArray d) :
    rhwParameterInputWords d a≤gaussianArrayPayload a+d.size+16 := by
  dsimp only [rhwParameterInputWords,rhwParameterMassWords,gaussianArrayPayload]
  rw [List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply]
  have hs : (∑ j : Fin (d+1), (a.coefficients[j.val].2.natAbs.size+2))≤
      ∑ j : Fin (d+1), (a.coefficients[j.val].1.natAbs.size+a.coefficients[j.val].2.natAbs.size+2) :=
    Finset.sum_le_sum (fun j _ => by omega)
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

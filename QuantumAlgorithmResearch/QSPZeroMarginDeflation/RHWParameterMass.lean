import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterQuotient
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_parameter_add_bits (x y A B : ℕ) (hx : x.size≤A) (hy : y.size≤B) :
    (x+y).size≤ max A B+1 := by
  have h := gaussian_integer_add_bits (x:ℤ) (y:ℤ) A B
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [←Int.natCast_add,Int.natAbs_natCast] using h

theorem rhw_parameter_succ_bits (x A : ℕ) (hx : x.size≤A) : (x+1).size≤A+1 := by
  apply Nat.size_le.mpr
  have h := Nat.size_le.mp hx
  rw [pow_succ]
  have hp : 0<(2:ℕ)^A := by positivity
  omega

theorem rhw_parameter_mass_value (e : ℕ) (xs : List ℤ) :
    (rhwParameterMass e xs).value=(xs.map (fun z => z.natAbs/2^e+1)).sum := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [rhwParameterMass,gaussianScanNatAdd,rhw_parameter_quotient_value,
      List.map_cons,List.sum_cons,ih]

theorem rhw_parameter_mass_bits (e : ℕ) (xs : List ℤ) :
    (rhwParameterMass e xs).value.size≤rhwParameterMassWords xs := by
  induction xs with
  | nil => simp [rhwParameterMass,rhwParameterMassWords]
  | cons z zs ih =>
    have hq := (rhw_parameter_quotient_bounds e z.natAbs).1
    have hh := rhw_parameter_succ_bits _ _ hq
    have ho := rhw_parameter_add_bits _ _ _ _ hh ih
    change ((rhwParameterQuotient e z.natAbs).value+1+(rhwParameterMass e zs).value).size≤_
    exact ho.trans (by simp only [rhwParameterMassWords,List.map_cons,List.sum_cons]; omega)

theorem rhw_parameter_mass_charge (e : ℕ) (xs : List ℤ) :
    (rhwParameterMass e xs).charge≤65536*(xs.length+1)*(e.size+rhwParameterMassWords xs+8)^2 := by
  induction xs with
  | nil =>
    simp only [rhwParameterMass,rhwParameterMassWords,List.map_nil,List.sum_nil,List.length_nil]
    have h : 1≤(e.size+8)^2 := one_le_pow₀ (by omega)
    nlinarith only [h,Nat.zero_le e.size,Nat.zero_le (e.size^2)]
  | cons z zs ih =>
    let B := rhwParameterMassWords (z::zs)
    let U := e.size+B+8
    let q := rhwParameterQuotient e z.natAbs
    let head := gaussianScanNatAdd q.value 1
    let tail := rhwParameterMass e zs
    let out := gaussianScanNatAdd head.value tail.value
    have hB : B=z.natAbs.size+2+rhwParameterMassWords zs := rfl
    have hU : 8≤U := by dsimp only [U]; omega
    have hm : z.natAbs.size≤U := by dsimp only [U]; omega
    have hq : q.value.size≤z.natAbs.size := (rhw_parameter_quotient_bounds e z.natAbs).1
    have hh : head.value.size≤z.natAbs.size+1 := rhw_parameter_succ_bits _ _ hq
    have ht : tail.value.size≤rhwParameterMassWords zs := rhw_parameter_mass_bits e zs
    have ho : out.value.size≤B := rhw_parameter_mass_bits e (z::zs)
    have hqc : q.charge≤1024*U^2 := (rhw_parameter_quotient_bounds e z.natAbs).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [U]; omega) 2))
    have hlinear : head.charge+out.charge+
        8*(z.natAbs.size+head.value.size+tail.value.size+out.value.size+1)≤64*U := by
      change 4*(q.value.size+(1:ℕ).size+2)+4*(head.value.size+tail.value.size+2)+_≤_
      norm_num only [Nat.size_one]
      dsimp only [U]
      omega
    have hsq : U≤U^2 := by nlinarith only [hU]
    have hlocal : q.charge+head.charge+out.charge+
        8*(z.natAbs.size+head.value.size+tail.value.size+out.value.size+1)≤65536*U^2 := by
      nlinarith only [hqc,hlinear,hsq,Nat.zero_le (U^2)]
    have hmono : e.size+rhwParameterMassWords zs+8≤U := by dsimp only [U]; omega
    have hi : tail.charge≤65536*(zs.length+1)*U^2 := ih.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono 2))
    change tail.charge+q.charge+head.charge+out.charge+
      8*(z.natAbs.size+head.value.size+tail.value.size+out.value.size+1)≤65536*((z::zs).length+1)*U^2
    simp only [List.length_cons]
    calc
      _ ≤ 65536*(zs.length+1)*U^2+65536*U^2 := by omega
      _ = _ := by ring

/-- G649: all actual ceiling contributions, including their shared encoded exponent. -/
theorem rhw_parameter_mass_certificate : ∀ (e : ℕ) (xs : List ℤ),
  (rhwParameterMass e xs).value=(xs.map (fun z => z.natAbs/2^e+1)).sum ∧
  (rhwParameterMass e xs).value.size≤rhwParameterMassWords xs ∧
  (rhwParameterMass e xs).charge≤65536*(xs.length+1)*(e.size+rhwParameterMassWords xs+8)^2 := by
  intro e xs
  exact ⟨rhw_parameter_mass_value e xs,rhw_parameter_mass_bits e xs,rhw_parameter_mass_charge e xs⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

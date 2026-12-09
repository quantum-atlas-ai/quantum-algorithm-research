import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointHorner
set_option backward.isDefEq.respectTransparency false
/-! Polynomial-size Horner words and actual listed scan costs. This includes
coefficient and result copying but not a host heap or interpreter bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem nat_mul_bits (x y a b : ℕ) (hx : x.size≤a) (hy : y.size≤b) :
    (x*y).size≤a+b := by
  have h := gaussian_integer_mul_bits (x:ℤ) (y:ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [←Int.natCast_mul,Int.natAbs_natCast] using h

theorem gaussian_point_horner_words (cs : List GaussianDyadicScalar) (z : GaussianDyadicScalar)
    (D W : ℕ) (hD : D.size≤W) (hz : GaussianScalarBits z W)
    (hc : ∀ c∈cs,GaussianScalarBits c W) :
    let r := gaussianPointHorner z D cs
    r.value.denominator.size≤cs.length*W+1 ∧
    GaussianScalarBits r.value.numerator ((cs.length+1)*(W+2)) := by
  induction cs with
  | nil => simp [gaussianPointHorner,GaussianScalarBits]
  | cons c cs ih =>
    have hct := ih (fun x hx => hc x (List.mem_cons_of_mem c hx))
    have hcc := hc c List.mem_cons_self
    let r := gaussianPointHorner z D cs
    have hd := nat_mul_bits r.value.denominator D (cs.length*W+1) W hct.1 hD
    have hm := gaussian_integer_pair_mul_bits r.value.numerator z
      ((cs.length+1)*(W+2)) W hct.2 hz
    let V := (cs.length+1)*(W+2)+W+1
    have hs : GaussianScalarBits (gaussianIntegerScale (r.value.denominator*D) c) V := by
      constructor
      · have h := gaussian_integer_mul_bits ((r.value.denominator*D:ℕ):ℤ) c.1
          (cs.length*W+1+W) W (by simpa only [Int.natAbs_natCast] using hd) hcc.1
        exact h.trans (by dsimp [V]; nlinarith)
      · have h := gaussian_integer_mul_bits ((r.value.denominator*D:ℕ):ℤ) c.2
          (cs.length*W+1+W) W (by simpa only [Int.natAbs_natCast] using hd) hcc.2
        exact h.trans (by dsimp [V]; nlinarith)
    have ha1 := gaussian_integer_add_bits
      (gaussianIntegerScale (r.value.denominator*D) c).1 (gaussianIntegerMul r.value.numerator z).1
      V V hs.1 hm.1
    have ha2 := gaussian_integer_add_bits
      (gaussianIntegerScale (r.value.denominator*D) c).2 (gaussianIntegerMul r.value.numerator z).2
      V V hs.2 hm.2
    simp only [max_self] at ha1 ha2
    dsimp only
    rw [gaussian_point_horner_cons]
    refine ⟨hd.trans (by simp only [List.length_cons]; nlinarith),?_,?_⟩
    · exact ha1.trans (by dsimp [V]; nlinarith)
    · exact ha2.trans (by dsimp [V]; nlinarith)

private theorem horner_step_fee (c : GaussianDyadicScalar) (cs : List GaussianDyadicScalar)
    (z : GaussianDyadicScalar) (D U : ℕ) (hU : 2≤U)
    (hc : GaussianScalarBits c U) (hz : GaussianScalarBits z U) (hD : D.size≤U)
    (hr : gaussianPointWords (gaussianPointHorner z D cs).value≤3*U+3)
    (hrn : GaussianScalarBits (gaussianPointHorner z D cs).value.numerator U)
    (hrD : (gaussianPointHorner z D cs).value.denominator.size≤U)
    (hs : ((gaussianPointHorner z D cs).value.denominator*D).size≤U)
    (hm : GaussianScalarBits (gaussianIntegerMul (gaussianPointHorner z D cs).value.numerator z) U)
    (hscale : GaussianScalarBits (gaussianIntegerScale
      ((gaussianPointHorner z D cs).value.denominator*D) c) U)
    (hout : gaussianPointWords (gaussianPointHorner z D (c::cs)).value≤3*U+3) :
    (gaussianPointHorner z D (c::cs)).charge ≤
      (gaussianPointHorner z D cs).charge+65536*(U+2)^2 := by
  let r := gaussianPointHorner z D cs
  change gaussianPointWords r.value≤3*U+3 at hr
  change GaussianScalarBits r.value.numerator U at hrn
  change r.value.denominator.size≤U at hrD
  change (r.value.denominator*D).size≤U at hs
  change GaussianScalarBits (gaussianIntegerMul r.value.numerator z) U at hm
  change GaussianScalarBits (gaussianIntegerScale (r.value.denominator*D) c) U at hscale
  have hn := gaussian_scan_nat_mul_charge r.value.denominator D
  have hn' : (gaussianScanNatMul r.value.denominator D).charge≤512*(U+2)^2 := by
    apply hn.trans
    have h := Nat.pow_le_pow_left (show r.value.denominator.size+D.size+2≤2*(U+2) by omega) 2
    nlinarith only [h]
  have hc' := gaussian_scan_complex_mul_charge r.value.numerator z U hrn hz
  have mul_fee (v : ℤ) (hv : v.natAbs.size≤U) :
      (gaussianScanIntMul (((r.value.denominator*D:ℕ)):ℤ) v).charge≤512*(U+2)^2 := by
    apply (gaussian_scan_int_mul_charge _ _).trans
    simp only [Int.natAbs_natCast]
    have h := Nat.pow_le_pow_left (show (r.value.denominator*D).size+v.natAbs.size+2≤2*(U+2) by omega) 2
    nlinarith only [h]
  have hrfee := mul_fee c.1 hc.1
  have hifee := mul_fee c.2 hc.2
  have hsq : U+2≤(U+2)^2 := by nlinarith
  let out : GaussianIntegerFraction :=
    ⟨gaussianScalarAdd (gaussianIntegerScale (r.value.denominator*D) c)
      (gaussianIntegerMul r.value.numerator z),r.value.denominator*D⟩
  have hout' : gaussianPointWords out≤3*U+3 := by
    simpa only [gaussian_point_horner_cons] using hout
  have hid : (gaussianPointHorner z D (c::cs)).charge =
      r.charge+(gaussianScanNatMul r.value.denominator D).charge+((r.value.denominator*D).size+1)+
      (gaussianScanComplexMul r.value.numerator z).charge+
      (gaussianScanIntMul ((r.value.denominator*D:ℕ):ℤ) c.1).charge+
      (gaussianScanIntMul ((r.value.denominator*D:ℕ):ℤ) c.2).charge+
      4*((((r.value.denominator*D:ℕ):ℤ)*c.1).natAbs.size+
        (gaussianIntegerMul r.value.numerator z).1.natAbs.size+2)+
      4*((((r.value.denominator*D:ℕ):ℤ)*c.2).natAbs.size+
        (gaussianIntegerMul r.value.numerator z).2.natAbs.size+2)+
      8*(gaussianPointWords r.value+gaussianPointWords out+c.1.natAbs.size+c.2.natAbs.size+
        z.1.natAbs.size+z.2.natAbs.size+D.size+8) := by
    simp only [gaussianPointHorner,gaussian_scan_nat_mul_value,gaussianScanNatCast,
      gaussian_scan_int_mul_value,gaussian_scan_complex_mul_value,gaussianScanIntAdd]
    rfl
  rw [hid]
  change _≤r.charge+65536*(U+2)^2
  have hsc1 : ((((r.value.denominator*D:ℕ):ℤ)*c.1).natAbs.size)≤U := hscale.1
  have hsc2 : ((((r.value.denominator*D:ℕ):ℤ)*c.2).natAbs.size)≤U := hscale.2
  have hm1 := hm.1
  have hm2 := hm.2
  obtain ⟨hc1,hc2⟩ := hc
  obtain ⟨hz1,hz2⟩ := hz
  omega

/-- G546: actual input bits suffice for every word and the full Horner scan sum. -/
theorem gaussian_point_horner_cost : ∀ (cs : List GaussianDyadicScalar)
    (z : GaussianDyadicScalar) (D W : ℕ), 1≤W → D.size≤W → GaussianScalarBits z W →
    (∀ c∈cs,GaussianScalarBits c W) →
    let r := gaussianPointHorner z D cs
    r.value.denominator.size≤cs.length*W+1 ∧
    GaussianScalarBits r.value.numerator ((cs.length+1)*(W+2)) ∧
    r.charge≤1048576*(cs.length+1)^3*(W+2)^2 := by
  intro cs z D W hW hD hz hc
  refine ⟨(gaussian_point_horner_words cs z D W hD hz hc).1,
    (gaussian_point_horner_words cs z D W hD hz hc).2,?_⟩
  induction cs with
  | nil =>
    obtain ⟨hr,hi⟩ := hz
    simp only [gaussianPointHorner,List.length_nil,Nat.zero_add,one_pow,Nat.mul_one]
    have hh : W+2≤(W+2)^2 := by nlinarith
    omega
  | cons c cs ih =>
    have hct : ∀ x∈cs,GaussianScalarBits x W := fun x hx => hc x (List.mem_cons_of_mem c hx)
    have hcc := hc c List.mem_cons_self
    have hw := gaussian_point_horner_words cs z D W hD hz hct
    have hw' := gaussian_point_horner_words (c::cs) z D W hD hz hc
    let U := (cs.length+2)*(W+2)
    have hWU : W≤U := by dsimp [U]; nlinarith
    have hU : 2≤U := by dsimp [U]; nlinarith
    have hden : (gaussianPointHorner z D cs).value.denominator.size≤U := hw.1.trans (by dsimp [U]; nlinarith)
    have hnum : GaussianScalarBits (gaussianPointHorner z D cs).value.numerator U :=
      ⟨hw.2.1.trans (by dsimp [U]; nlinarith),hw.2.2.trans (by dsimp [U]; nlinarith)⟩
    have hs := nat_mul_bits (gaussianPointHorner z D cs).value.denominator D
      (cs.length*W+1) W hw.1 hD
    have hm := gaussian_integer_pair_mul_bits (gaussianPointHorner z D cs).value.numerator z
      ((cs.length+1)*(W+2)) W hw.2 hz
    have hscale : GaussianScalarBits (gaussianIntegerScale
      ((gaussianPointHorner z D cs).value.denominator*D) c) U := by
      constructor
      · exact (gaussian_integer_mul_bits _ _ (cs.length*W+1+W) W
          (by simpa only [Int.natAbs_natCast] using hs) hcc.1).trans (by dsimp [U]; nlinarith)
      · exact (gaussian_integer_mul_bits _ _ (cs.length*W+1+W) W
          (by simpa only [Int.natAbs_natCast] using hs) hcc.2).trans (by dsimp [U]; nlinarith)
    have step := horner_step_fee c cs z D U hU
      ⟨hcc.1.trans hWU,hcc.2.trans hWU⟩ ⟨hz.1.trans hWU,hz.2.trans hWU⟩ (hD.trans hWU)
      (by dsimp [gaussianPointWords]; have h1:=hnum.1; have h2:=hnum.2; omega)
      hnum hden (hs.trans (by dsimp [U]; nlinarith))
      ⟨hm.1.trans (by dsimp [U]; nlinarith),hm.2.trans (by dsimp [U]; nlinarith)⟩ hscale
      (by dsimp [gaussianPointWords]; have h1:=hw'.2.1; have h2:=hw'.2.2; have h3:=hw'.1;
          simp only [List.length_cons] at h1 h2 h3; dsimp [U]; nlinarith)
    have hprev := ih hct
    have hU2 : (U+2)^2≤4*U^2 := by nlinarith
    have hcubic : (cs.length+1)^3+(cs.length+2)^2≤(cs.length+2)^3 := by nlinarith
    have hpoly := Nat.mul_le_mul_right ((W+2)^2) hcubic
    apply step.trans
    simp only [List.length_cons]
    dsimp only [U] at hU2 ⊢
    rw [mul_pow] at hU2
    nlinarith only [hprev,hU2,hpoly]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

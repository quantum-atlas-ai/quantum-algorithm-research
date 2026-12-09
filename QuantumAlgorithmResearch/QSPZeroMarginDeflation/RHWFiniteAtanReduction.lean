import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem atan_mid (x : ℝ) (hx : 0≤x) :
    Real.arctan x=Real.pi/4+Real.arctan ((x-1)/(x+1)) := by
  have hp : 0<x+1 := by linarith
  have hv : (x-1)/(x+1)<1 := (div_lt_one hp).2 (by linarith)
  have ha := Real.arctan_add (x:=1) (y:=(x-1)/(x+1)) (by simpa using hv)
  rw [Real.arctan_one] at ha
  have he : (1+(x-1)/(x+1))/(1-1*((x-1)/(x+1)))=x := by field_simp; ring
  rw [he] at ha
  exact ha.symm

/-- G624: all finite branches keep the correct principal arctangent. -/
theorem rhw_finite_atan_reduction_certificate (M D : ℕ) (hD : 0<D) :
    let r := rhwAtanReduce M D
    0<r.denominator ∧ |(r.numerator:ℝ)/r.denominator|≤1/2 ∧
      Real.arctan ((M:ℝ)/D)=(r.quarters:ℝ)*Real.pi/4+
        (r.direction:ℝ)*Real.arctan ((r.numerator:ℝ)/r.denominator) := by
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hMr : (0:ℝ)≤M := Nat.cast_nonneg M
  by_cases hlow : 2*M≤D
  · simp only [rhwAtanReduce,if_pos hlow,Nat.cast_zero,Int.cast_natCast,Int.cast_one,
      zero_mul,zero_div,one_mul,zero_add,and_true]
    refine ⟨hD,?_⟩
    rw [abs_of_nonneg (div_nonneg hMr hDr.le)]
    apply (div_le_iff₀ hDr).2
    have hh : 2*(M:ℝ)≤D := by exact_mod_cast hlow
    linarith
  · by_cases hmid : M≤2*D
    · have hsum : 0<(M:ℝ)+D := by positivity
      have hl : (D:ℝ)<2*M := by exact_mod_cast (lt_of_not_ge hlow)
      have hu : (M:ℝ)≤2*D := by exact_mod_cast hmid
      simp only [rhwAtanReduce,if_neg hlow,if_pos hmid,Int.cast_sub,Int.cast_natCast,
        Nat.cast_add,Nat.cast_one,Int.cast_one,one_mul]
      refine ⟨by omega,?_,?_⟩
      · rw [abs_div,abs_of_pos hsum]
        apply (div_le_iff₀ hsum).2
        apply abs_le.mpr
        constructor <;> linarith
      · have he : (((M:ℝ)/D)-1)/(((M:ℝ)/D)+1)=((M:ℝ)-D)/(M+D) := by field_simp
        rw [←he]
        exact atan_mid _ (div_nonneg hMr hDr.le)
    · have hM : 0<M := by omega
      have hMp : (0:ℝ)<M := by exact_mod_cast hM
      have hh : 2*(D:ℝ)<M := by exact_mod_cast (lt_of_not_ge hmid)
      simp only [rhwAtanReduce,if_neg hlow,if_neg hmid,Int.cast_natCast,Nat.cast_ofNat,
        Int.cast_neg,Int.cast_one,neg_one_mul]
      refine ⟨hM,?_,?_⟩
      · rw [abs_of_nonneg (div_nonneg hDr.le hMp.le)]
        apply (div_le_iff₀ hMp).2
        linarith
      · have he := Real.arctan_inv_of_pos (div_pos hMp hDr)
        rw [inv_div] at he
        linarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelStability
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_hankel_arctan_lipschitz (x y : ℝ) : |Real.arctan x-Real.arctan y|≤|x-y| := by
  have hf : ∀ t ∈ (Set.univ:Set ℝ), DifferentiableAt ℝ Real.arctan t := fun t _ => Real.differentiableAt_arctan t
  have hb : ∀ t ∈ (Set.univ:Set ℝ), ‖deriv Real.arctan t‖≤1 := by
    intro t _
    rw [Real.deriv_arctan,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(1+t^2))]
    apply (div_le_iff₀ (by positivity : 0<1+t^2)).2
    nlinarith only [sq_nonneg t]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hf hb (convex_univ : Convex ℝ (Set.univ:Set ℝ))
    (x:=y) (y:=x) (Set.mem_univ _) (Set.mem_univ _)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem rhw_hankel_arctan_range (x y : ℝ) : |Real.arctan x-Real.arctan y|≤Real.pi := by
  apply (abs_le).2
  constructor <;> linarith [Real.arctan_lt_pi_div_two x,Real.neg_pi_div_two_lt_arctan x,
    Real.arctan_lt_pi_div_two y,Real.neg_pi_div_two_lt_arctan y]

theorem rhw_hankel_scalar_angle (a b a' b' K Δ : ℝ) (hK : 1≤K) (hΔ : 0≤Δ)
    (ha : 0<a) (ha' : 0<a') (ha1 : a≤1) (hb1 : |b|≤1)
    (hlo : 1/K^2≤a) (hDa : |a-a'|≤Δ) (hDb : |b-b'|≤Δ) :
    |Real.arctan (b/a)-Real.arctan (b'/a')|≤16*K^4*Δ := by
  have hKpos : 0<K := lt_of_lt_of_le zero_lt_one hK
  have hKa : 1≤a*K^2 := (div_le_iff₀ (pow_pos hKpos 2)).1 hlo
  by_cases hsmall : Δ≤a/2
  · have hap : a/2≤a' := by have h := (abs_le.mp hDa).2; linarith only [h,hsmall]
    have hDa' : |a'-a|≤Δ := by simpa only [abs_sub_comm] using hDa
    have haa : |a|≤1 := by simpa only [abs_of_pos ha] using ha1
    have hnum : |b*a'-b'*a|≤2*Δ := by
      calc
        _ = |b*(a'-a)+a*(b-b')| := by congr 1; ring
        _ ≤ |b*(a'-a)|+|a*(b-b')| := abs_add_le _ _
        _ = |b| * |a'-a|+|a| * |b-b'| := by rw [abs_mul,abs_mul]
        _ ≤ 1*Δ+1*Δ := add_le_add
          (mul_le_mul hb1 hDa' (abs_nonneg _) zero_le_one)
          (mul_le_mul haa hDb (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    have he : (b/a-b'/a')*(a*a')=b*a'-b'*a := by field_simp
    have habs := congrArg abs he
    rw [abs_mul,abs_of_pos (mul_pos ha ha')] at habs
    have hprod : a^2/2≤a*a' := by
      have h := mul_le_mul_of_nonneg_left hap ha.le
      nlinarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hprod (abs_nonneg (b/a-b'/a'))
    have hraw : |b/a-b'/a'| * a^2≤4*Δ := by nlinarith only [hmul,habs,hnum]
    have hKasq := (sq_le_sq₀ (by norm_num : 0≤(1:ℝ)) (by positivity : 0≤a*K^2)).2 hKa
    have hKa4 : 1≤a^2*K^4 := by nlinarith only [hKasq]
    have hscale := mul_le_mul_of_nonneg_left hKa4 (abs_nonneg (b/a-b'/a'))
    have hcap := mul_le_mul_of_nonneg_right hraw (pow_nonneg hKpos.le 4)
    have hquot : |b/a-b'/a'|≤4*K^4*Δ := by nlinarith only [hscale,hcap]
    apply (rhw_hankel_arctan_lipschitz (b/a) (b'/a')).trans
    have hp : 0≤K^4*Δ := mul_nonneg (pow_nonneg hKpos.le 4) hΔ
    nlinarith only [hquot,hp]
  · have haΔ : a<2*Δ := by linarith only [lt_of_not_ge hsmall]
    have hL : 1<2*Δ*K^2 := hKa.trans_lt (mul_lt_mul_of_pos_right haΔ (pow_pos hKpos 2))
    have hKsq : 1≤K^2 := one_le_pow₀ hK
    have hK4 : K^2≤K^4 := by nlinarith only [hKsq,sq_nonneg (K^2-1)]
    have hlift := mul_le_mul_of_nonneg_left hK4 (by positivity : 0≤2*Δ)
    have hlarge : 1<2*Δ*K^4 := hL.trans_le hlift
    apply (rhw_hankel_arctan_range (b/a) (b'/a')).trans
    have hπ : Real.pi<4 := Real.pi_lt_four
    nlinarith only [hlarge,hπ]

/-- G562: a global defined-angle bound, not a claim of QSP phase identification. -/
theorem rhw_hankel_angle_stability : ∀ (d k : ℕ) (c c' : Fin (d+1) → ℝ) (ε : ℝ),
  0≤ε → (∀ j : Fin (d+1), |c j-c' j|≤ε) →
  |rhwHankelAngle d k c-rhwHankelAngle d k c'|≤
    64*((d+1:ℕ):ℝ)^2*(rhwHankelCondition d c)^4*ε := by
  intro d k c c' ε hε hc
  have h := rhw_hankel_solution_stability d k c c' ε hε hc
  have hb := rhw_hankel_denominator_certificate d k c
  have hb' := rhw_hankel_denominator_certificate d k c'
  have hscalar := rhw_hankel_scalar_angle (rhwHankelA d k c) (rhwHankelB d k c)
    (rhwHankelA d k c') (rhwHankelB d k c') (rhwHankelCondition d c) (4*((d+1:ℕ):ℝ)^2*ε)
    hb.1 (by positivity) hb.2.2.2.1 hb'.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 hb.2.2.2.2.1 h.2.1 h.2.2
  change |rhwHankelAngle d k c-rhwHankelAngle d k c'|≤_ at hscalar
  convert hscalar using 1
  ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

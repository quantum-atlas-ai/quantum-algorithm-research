import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveData
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem rhw_dyadic_contraction (S : E →ₗ[ℝ] E) (K : ℝ) (hK : 1≤K)
    (hen : ∀ x, inner ℝ x (S x)=‖x‖^2)
    (hS : ∀ x, ‖S x‖≤K*‖x‖) (x : E) :
    ‖x-(1/K^2) • S x‖≤(1-1/(2*K^2))*‖x‖ := by
  have hp : 0<K^2 := by positivity
  have hsq : 1≤K^2 := by nlinarith
  have hn := hS x
  have hn2 : ‖S x‖^2≤K^2*‖x‖^2 := by nlinarith [norm_nonneg (S x),norm_nonneg x]
  have hid : ‖x-(1/K^2) • S x‖^2 = ‖x‖^2-2*(1/K^2)*‖x‖^2+(1/K^2)^2*‖S x‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,hen,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    ring
  have hm := mul_le_mul_of_nonneg_left hn2 (show 0≤(1/K^2)^2 by positivity)
  have heq : (1/K^2)^2*K^2=1/K^2 := by field_simp
  have hbound : ‖x-(1/K^2) • S x‖^2≤(1-1/K^2)*‖x‖^2 := by
    rw [←mul_assoc,heq] at hm
    nlinarith only [hid,hm]
  have hq : 0≤1-1/(2*K^2) := by
    have h := (div_le_one (by positivity : (0:ℝ)<2*K^2)).mpr (by nlinarith : (1:ℝ)≤2*K^2)
    linarith
  have hpoly : 1-1/K^2≤(1-1/(2*K^2))^2 := by
    have h : (1-1/(2*K^2))^2-(1-1/K^2)=(1/(2*K^2))^2 := by field_simp; ring
    nlinarith [sq_nonneg (1/(2*K^2))]
  have hh := mul_le_mul_of_nonneg_right hpoly (sq_nonneg ‖x‖)
  nlinarith [norm_nonneg (x-(1/K^2) • S x),mul_nonneg hq (norm_nonneg x)]

theorem rhw_dyadic_rate_nonneg (K : ℕ) (hK : 1≤K) : 0≤1-1/(2*(K:ℝ)^2) := by
  have h : (1:ℝ)≤K := by exact_mod_cast hK
  have hp : 0<2*(K:ℝ)^2 := by positivity
  have hdiv : 1/(2*(K:ℝ)^2)≤1 := (div_le_one hp).mpr (by nlinarith)
  linarith

theorem rhw_dyadic_rate_decay (K r : ℕ) (hK : 1≤K) :
    (1-1/(2*(K:ℝ)^2))^(2*K^2*(r+2))≤1/(2:ℝ)^(r+2) := by
  have hKr : (0:ℝ)<K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hq := rhw_dyadic_rate_nonneg K hK
  have hbase : 1-1/(2*(K:ℝ)^2)≤Real.exp (-1/(2*(K:ℝ)^2)) := by
    have h := Real.add_one_le_exp (-1/(2*(K:ℝ)^2))
    simpa only [neg_div,sub_eq_add_neg,add_comm] using h
  calc
    _ ≤ (Real.exp (-1/(2*(K:ℝ)^2)))^(2*K^2*(r+2)) := pow_le_pow_left₀ hq hbase _
    _ = (Real.exp (-1))^(r+2) := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    _ ≤ (1/(2:ℝ))^(r+2) := by
      apply pow_le_pow_left₀ (Real.exp_nonneg _) ?_
      rw [Real.exp_neg,one_div]
      exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr (by
        have h := Real.add_one_le_exp (1:ℝ)
        norm_num at h ⊢
        exact h)
    _ = _ := by rw [one_div_pow]

theorem rhw_dyadic_loop_denominator (d k : ℕ) (a : GaussianDyadicArray d) (K n : ℕ) :
    (rhwDyadicLoop d k a K n).denominator=(K^2*2^a.precision)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K^2*2^a.precision*(rhwDyadicLoop d k a K n).denominator=_
    rw [ih,pow_succ]
    exact Nat.mul_comm _ _

/-- G615: contraction of the decoder of the actual integer recurrence. -/
theorem rhw_dyadic_loop_certificate : ∀ (d k n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let x := rhwDyadicLoop d k a K n
  x.denominator=(K^2*2^a.precision)^n ∧ 0<x.denominator ∧
  ‖rhwDyadicDecode x.denominator x.words-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤
    (1-1/(2*(K:ℝ)^2))^n := by
  intro d k n a
  let K := rhwDyadicCondition d a
  let c := rhwDyadicCoefficients a
  let S := rhwHankelSystem d k c
  let w := rhwHankelSolution d k c
  have hK : 1≤K := (rhw_dyadic_data_certificate d k a).1
  have hKp : 0<K := by omega
  have hKr : (1:ℝ)≤K := by exact_mod_cast hK
  have hpos (j : ℕ) : 0<(rhwDyadicLoop d k a K j).denominator := by
    rw [rhw_dyadic_loop_denominator]
    positivity
  refine ⟨rhw_dyadic_loop_denominator d k a K n,hpos n,?_⟩
  have hw := (rhw_hankel_solve_certificate d k c).2.2.2 (rhwHankelUnit d k)
  have he : S w=rhwHankelUnit d k := hw.1
  have hwn : ‖w‖≤1 := by simpa [w, rhwHankelSolution, rhwHankelUnit] using hw.2.2
  have hen : ∀ x, inner ℝ x (S x)=‖x‖^2 :=
    fun x => rhw_hankel_real_energy _ (rhw_hankel_linear_skew d k c) x
  have hs : ∀ x, ‖S x‖≤(K:ℝ)*‖x‖ := rhw_dyadic_system_bound d k a
  have hq := rhw_dyadic_rate_nonneg K hK
  induction n with
  | zero =>
    have hz : rhwDyadicDecode (rhwDyadicLoop d k a K 0).denominator
        (rhwDyadicLoop d k a K 0).words=0 := by
      ext i
      simp [rhwDyadicLoop]
    change ‖rhwDyadicDecode (rhwDyadicLoop d k a K 0).denominator
      (rhwDyadicLoop d k a K 0).words-w‖≤(1-1/(2*(K:ℝ)^2))^0
    rw [hz,zero_sub,norm_neg,pow_zero]
    exact hwn
  | succ n ih =>
    let x := rhwDyadicLoop d k a K n
    let v := rhwDyadicDecode x.denominator x.words
    have hstep := (rhw_dyadic_step_certificate d k a K x hKp (hpos n)).2.2
    have hid : rhwDyadicDecode (rhwDyadicLoop d k a K (n+1)).denominator
        (rhwDyadicLoop d k a K (n+1)).words-w=(v-w)-(1/(K:ℝ)^2) • S (v-w) := by
      rw [show rhwDyadicLoop d k a K (n+1)=rhwDyadicStep d k a K x from rfl,hstep]
      change v+(1/(K:ℝ)^2) • (rhwHankelUnit d k-S v)-w=_
      rw [map_sub,he]
      module
    rw [hid]
    exact (rhw_dyadic_contraction S (K:ℝ) hKr hen hs (v-w)).trans
      ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by rw [pow_succ]; ring))

/-- G616: the advertised finite stopping count reaches the reserved exact budget. -/
theorem rhw_dyadic_stopping_certificate : ∀ (d k r : ℕ) (a : GaussianDyadicArray d),
  let out := rhwDyadicRun d k r a
  out.iterations=2*(rhwDyadicCondition d a)^2*(r+2) ∧
  out.exactState.denominator=((rhwDyadicCondition d a)^2*2^a.precision)^out.iterations ∧
  ‖rhwDyadicDecode out.exactState.denominator out.exactState.words-
    rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^(r+2) := by
  intro d k r a
  have h := rhw_dyadic_loop_certificate d k (rhwDyadicIterations d r a) a
  exact ⟨rfl,h.1,h.2.2.trans (rhw_dyadic_rate_decay _ r (rhw_dyadic_data_certificate d k a).1)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

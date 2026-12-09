import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSolveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveRounding
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G629: the actual rounded child remains close to the same affine update. -/
theorem rhw_fixed_step_certificate : ∀ (d k p : ℕ) (a : GaussianDyadicArray d) (v : RHWDyadicWords d k),
  let K := rhwDyadicCondition d a
  let x : RHWDyadicState d k := ⟨v,2^p⟩
  let y := rhwDyadicStep d k a K x
  let V := rhwDyadicDecode (2^p) v
  (rhwFixedStep d k a K p v)=rhwDyadicRound d k p y ∧
  y.denominator=K^2*2^a.precision*2^p ∧ 0<y.denominator ∧
  ‖rhwDyadicDecode (2^p) (rhwFixedStep d k a K p v)-
    (V+(1/(K:ℝ)^2) • (rhwHankelUnit d k-rhwHankelSystem d k (rhwDyadicCoefficients a) V))‖≤
      (2*(d-k+1):ℕ)/(2:ℝ)^p := by
  intro d k p a v
  have hK : 0<rhwDyadicCondition d a := lt_of_lt_of_le Nat.zero_lt_one (rhw_dyadic_data_certificate d k a).1
  have h := rhw_dyadic_step_certificate d k a (rhwDyadicCondition d a) ⟨v,2^p⟩ hK (by positivity)
  refine ⟨rfl,rfl,h.2.1,?_⟩
  have hr := (rhw_dyadic_rounding_certificate d k p _ h.2.1).2
  rw [h.2.2] at hr
  exact hr

theorem rhw_fixed_affine_contraction (d k : ℕ) (a : GaussianDyadicArray d) (v : RHWHankelSpace d k) :
  let K := rhwDyadicCondition d a
  let w := rhwHankelSolution d k (rhwDyadicCoefficients a)
  ‖v+(1/(K:ℝ)^2) • (rhwHankelUnit d k-rhwHankelSystem d k (rhwDyadicCoefficients a) v)-w‖≤
    (1-1/(2*(K:ℝ)^2))*‖v-w‖ := by
  let K := rhwDyadicCondition d a
  let c := rhwDyadicCoefficients a
  let S := rhwHankelSystem d k c
  let w := rhwHankelSolution d k c
  have hK : (1:ℝ)≤K := by exact_mod_cast (rhw_dyadic_data_certificate d k a).1
  have hw : S w=rhwHankelUnit d k := ((rhw_hankel_solve_certificate d k c).2.2.2 (rhwHankelUnit d k)).1
  have hid : v+(1/(K:ℝ)^2) • (rhwHankelUnit d k-S v)-w=(v-w)-(1/(K:ℝ)^2) • S (v-w) := by
    rw [map_sub,hw]
    module
  change ‖v+(1/(K:ℝ)^2) • (rhwHankelUnit d k-S v)-w‖≤_
  rw [hid]
  exact rhw_dyadic_contraction S (K:ℝ) hK
    (fun x => rhw_hankel_real_energy _ (rhw_hankel_linear_skew d k c) x)
    (rhw_dyadic_system_bound d k a) (v-w)

private theorem accumulated_identity (K : ℝ) (hK : 1≤K) (e : ℝ) :
    (1-1/(2*K^2))*(2*K^2*e)+e=2*K^2*e := by
  have hp : K≠0 := by linarith
  field_simp; ring

/-- G630: accumulated roundoff is geometric, not n times a uniform error. -/
theorem rhw_fixed_loop_certificate : ∀ (d k p n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let v := rhwFixedLoop d k a K p n
  ‖rhwDyadicDecode (2^p) v-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤
    (1-1/(2*(K:ℝ)^2))^n+2*(K:ℝ)^2*(2*(d-k+1):ℕ)/(2:ℝ)^p := by
  intro d k p n a
  let K := rhwDyadicCondition d a
  let w := rhwHankelSolution d k (rhwDyadicCoefficients a)
  let q : ℝ := 1-1/(2*(K:ℝ)^2)
  let e : ℝ := (2*(d-k+1):ℕ)/(2:ℝ)^p
  let B : ℝ := 2*(K:ℝ)^2*(2*(d-k+1):ℕ)/(2:ℝ)^p
  have hK : 1≤K := (rhw_dyadic_data_certificate d k a).1
  have hKr : (1:ℝ)≤K := by exact_mod_cast hK
  have hq : 0≤q := rhw_dyadic_rate_nonneg K hK
  have hB : 0≤B := by dsimp [B,e]; positivity
  have hc : q*B+e=B := by
    have h := accumulated_identity (K:ℝ) hKr e
    have hb : 2*(K:ℝ)^2*e=B := by dsimp [e,B]; ring
    rw [hb] at h
    exact h
  change ‖rhwDyadicDecode (2^p) (rhwFixedLoop d k a K p n)-w‖≤q^n+B
  induction n with
  | zero =>
    have hz : rhwDyadicDecode (2^p) (rhwFixedLoop d k a K p 0)=0 := by
      ext i
      simp [rhwFixedLoop]
    have hw := ((rhw_hankel_solve_certificate d k (rhwDyadicCoefficients a)).2.2.2 (rhwHankelUnit d k)).2.2
    have hwn : ‖w‖≤1 := by simpa [w,rhwHankelSolution,rhwHankelUnit] using hw
    rw [hz,zero_sub,norm_neg,pow_zero]
    linarith
  | succ n ih =>
    let v := rhwFixedLoop d k a K p n
    let V := rhwDyadicDecode (2^p) v
    let Y := V+(1/(K:ℝ)^2) • (rhwHankelUnit d k-rhwHankelSystem d k (rhwDyadicCoefficients a) V)
    have hr : ‖rhwDyadicDecode (2^p) (rhwFixedLoop d k a K p (n+1))-Y‖≤e :=
      (rhw_fixed_step_certificate d k p a v).2.2.2
    have ha : ‖Y-w‖≤q*‖V-w‖ := rhw_fixed_affine_contraction d k a V
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (rhwDyadicDecode (2^p) (rhwFixedLoop d k a K p (n+1))) Y w
    have hm := mul_le_mul_of_nonneg_left ih hq
    change q*‖V-w‖≤q*(q^n+B) at hm
    rw [pow_succ]
    nlinarith only [hr,ha,ht,hm,hc]

/-- The chosen precision absorbs all iterations' rounded errors. -/
theorem rhw_fixed_roundoff_budget (d k r : ℕ) (a : GaussianDyadicArray d) :
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  2*(K:ℝ)^2*(2*(d-k+1):ℕ)/(2:ℝ)^p≤1/(2:ℝ)^(r+3) := by
  let K := rhwDyadicCondition d a
  let J := 2*(d-k+1)
  have hK : (K:ℝ)≤(2:ℝ)^K.size := by exact_mod_cast (Nat.lt_size_self K).le
  have hJ : (J:ℝ)≤(2:ℝ)^J.size := by exact_mod_cast (Nat.lt_size_self J).le
  have hK2 : (K:ℝ)^2≤(2:ℝ)^(2*K.size) := by
    rw [Nat.mul_comm 2 K.size,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hK 2
  have hnum : 2*(K:ℝ)^2*(J:ℝ)≤(2:ℝ)^(2*K.size+J.size+1) := by
    calc
      _ ≤ 2*(2:ℝ)^(2*K.size)*(2:ℝ)^J.size := by gcongr
      _ = _ := by rw [pow_add,pow_add,pow_one]; ring
  change 2*(K:ℝ)^2*(J:ℝ)/(2:ℝ)^(r+J.size+2*K.size+4)≤_
  calc
    _ ≤ (2:ℝ)^(2*K.size+J.size+1)/(2:ℝ)^(r+J.size+2*K.size+4) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by
      rw [show r+J.size+2*K.size+4=(2*K.size+J.size+1)+(r+3) by omega,pow_add (2:ℝ) (2*K.size+J.size+1) (r+3)]
      field_simp

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

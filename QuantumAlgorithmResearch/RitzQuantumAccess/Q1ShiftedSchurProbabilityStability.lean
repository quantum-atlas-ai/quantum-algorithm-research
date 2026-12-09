import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPositiveGuard
import Mathlib.Tactic.GCongr
set_option backward.isDefEq.respectTransparency false
/- Actual source probability stability.
The public final theorem below accepts actual labels and an arithmetic precision
inequality only. Cosine/error/gap/weights are read from the existing source.
This is a probability bridge, not a root circuit or state/factory theorem. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
set_option autoImplicit false

private def rvU (y : ℝ) : ℝ := 3*(1-y)*(5+y)
private def rvV (x y : ℝ) : ℝ := (1+2*y)^2*(1-x)

/-- One scalar estimate, later consumed with actual source values. -/
private theorem rv_probability_stability (N x y xh yh eps : ℝ)
    (hN : 0<N) (heps0 : 0≤eps) (heps : eps≤1/N^2)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1)
    (hxh : -1≤xh ∧ xh≤1) (hyh : -1≤yh ∧ yh≤1)
    (hex : |xh-x|≤4*eps) (hey : |yh-y|≤eps)
    (hgap : 2/N^2≤1-y) :
    0<2*rvU yh+rvV xh yh ∧
    |2*rvU yh/(2*rvU yh+rvV xh yh)-2*rvU y/(2*rvU y+rvV x y)|≤
      (11/2:ℝ)*N^2*eps := by
  have hN2 : 0<N^2 := sq_pos_of_pos hN
  have hinv : 0<1/N^2 := one_div_pos.mpr hN2
  have hUsum : |4+y+yh|≤6 := by apply abs_le.mpr; constructor <;> linarith [hy.1,hy.2,hyh.1,hyh.2]
  have hVsum : |1+y+yh|≤3 := by apply abs_le.mpr; constructor <;> linarith [hy.1,hy.2,hyh.1,hyh.2]
  have hones : |1-x|≤2 := by apply abs_le.mpr; constructor <;> linarith [hx.1,hx.2]
  have hxcomm : |x-xh|≤4*eps := by rwa [abs_sub_comm]
  have hsq : |(1+2*yh)^2|≤9 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hprod : 0≤(3-(1+2*yh))*(3+(1+2*yh)) :=
      mul_nonneg (by linarith [hyh.2]) (by linarith [hyh.1])
    nlinarith
  have hU : |rvU yh-rvU y|≤18*eps := by
    have hf : rvU yh-rvU y = -3*(yh-y)*(4+y+yh) := by unfold rvU; ring
    calc
      |rvU yh-rvU y| = 3* |yh-y| * |4+y+yh| := by rw [hf,abs_mul,abs_mul]; norm_num
      _ ≤ 3*eps*6 := by gcongr
      _ = 18*eps := by ring
  have hV : |rvV xh yh-rvV x y|≤60*eps := by
    have hf : rvV xh yh-rvV x y =
        4*(yh-y)*(1+y+yh)*(1-x)+(1+2*yh)^2*(x-xh) := by unfold rvV; ring
    have hfirst : |4*(yh-y)*(1+y+yh)*(1-x)|≤24*eps := by
      calc
        |4*(yh-y)*(1+y+yh)*(1-x)| = 4* |yh-y| * |1+y+yh| * |1-x| := by
          simp only [abs_mul]; norm_num
        _ ≤ 4*eps*3*2 := by gcongr
        _ = 24*eps := by ring
    have hsecond : |(1+2*yh)^2*(x-xh)|≤36*eps := by
      rw [abs_mul]
      calc
        |(1+2*yh)^2| * |x-xh| ≤ 9*(4*eps) := by gcongr
        _ = 36*eps := by ring
    rw [hf]
    exact (abs_add_le _ _).trans (by linarith)
  let T := 2*rvU y+rvV x y
  let Th := 2*rvU yh+rvV xh yh
  have hTerror : |Th-T|≤96*eps := by
    have hf : Th-T=2*(rvU yh-rvU y)+(rvV xh yh-rvV x y) := by dsimp [T,Th]; ring
    calc
      |Th-T| ≤ 2* |rvU yh-rvU y|+|rvV xh yh-rvV x y| := by
        rw [hf]
        simpa only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] using abs_add_le (2*(rvU yh-rvU y)) (rvV xh yh-rvV x y)
      _ ≤ 96*eps := by linarith
  have hUnonneg : 0≤rvU y := by
    unfold rvU
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hy.2])) (by linarith [hy.1])
  have hVnonneg : 0≤rvV x y := by unfold rvV; exact mul_nonneg (sq_nonneg _) (by linarith [hx.2])
  have hVhnonneg : 0≤rvV xh yh := by unfold rvV; exact mul_nonneg (sq_nonneg _) (by linarith [hxh.2])
  have hUlow : 12*(1-y)≤rvU y := by
    unfold rvU
    have h := mul_nonneg (show 0≤1-y by linarith [hy.2]) (show 0≤1+y by linarith [hy.1])
    nlinarith
  have hUhlow : 12*(1-yh)≤rvU yh := by
    unfold rvU
    have h := mul_nonneg (show 0≤1-yh by linarith [hyh.2]) (show 0≤1+yh by linarith [hyh.1])
    nlinarith
  have hgap' : 2*(1/N^2)≤1-y := by convert hgap using 1; ring
  have hyhlow : 1/N^2≤1-yh := by
    have hh := (abs_le.mp hey).2
    linarith
  have hThlow : 24/N^2≤Th := by
    have hh : 24*(1/N^2)≤Th := by dsimp [Th]; linarith
    convert hh using 1; ring
  have hTh : 0<Th := lt_of_lt_of_le (div_pos (by norm_num) hN2) hThlow
  have hT : 0<T := by dsimp [T]; nlinarith
  let p := 2*rvU y/T
  have hp0 : 0≤p := div_nonneg (by positivity) hT.le
  have hp1 : p≤1 := by
    apply (div_le_iff₀ hT).mpr
    dsimp [T]
    linarith
  have habsp : |p|≤1 := by rw [abs_of_nonneg hp0]; exact hp1
  have hidentity : 2*rvU yh/Th-p =
      (2*(rvU yh-rvU y)-p*(Th-T))/Th := by
    dsimp only [p]
    field_simp [hTh.ne',hT.ne']
    ring
  have hnum : |2*(rvU yh-rvU y)-p*(Th-T)|≤132*eps := by
    calc
      |2*(rvU yh-rvU y)-p*(Th-T)| ≤
          2* |rvU yh-rvU y|+|p| * |Th-T| := by
        simpa only [sub_zero,zero_sub,abs_neg,abs_mul,
          abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] using abs_sub_le (2*(rvU yh-rvU y)) 0 (p*(Th-T))
      _ ≤ 2*(18*eps)+1*(96*eps) := by gcongr
      _ = 132*eps := by ring
  have hprob : |2*rvU yh/Th-p|≤(11/2:ℝ)*N^2*eps := by
    rw [hidentity,abs_div,abs_of_pos hTh]
    apply (div_le_iff₀ hTh).mpr
    have hc : 0≤(11/2:ℝ)*N^2*eps := by positivity
    have hm := mul_le_mul_of_nonneg_left hThlow hc
    have heq : ((11/2:ℝ)*N^2*eps)*(24/N^2)=132*eps := by field_simp [hN.ne']; ring
    rw [heq] at hm
    exact hnum.trans hm
  exact ⟨hTh,hprob⟩

private theorem rv_endpoint_readback (R Y : ℝ) (hR : R≠0) :
    q1ShiftedSchurEndpointNumerator R Y=R^3*rvU (Y/R) := by
  unfold q1ShiftedSchurEndpointNumerator rvU
  field_simp [hR]

private theorem rv_difference_readback (R X Y : ℝ) (hR : R≠0) :
    q1ShiftedSchurDifferenceNumerator R X Y=R^3*rvV (X/R) (Y/R) := by
  unfold q1ShiftedSchurDifferenceNumerator rvV
  field_simp [hR]

/-- Actual native produced endpoint probability approximates the ORIGINAL
physical S column. No supplied cosine, numerical range, gap or weights enter.
The precision premise is arithmetic in N,q only. Denominators are dimensionless
inside rv_probability_stability; actual integer weights have common scale R^3. -/
theorem q1_shifted_schur_actual_probability_error (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) (hne : q1AliasIndex N e l≠0)
    (hprecision : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2) ≤ 1/(N:ℝ)^2) :
    let input := q1NodalGreenInput N k l (0,e)
    let W0 : ℝ := (q1ShiftedSchurProducedWeight N N.size q 0 input : ℝ)
    let W2 : ℝ := (q1ShiftedSchurProducedWeight N N.size q 1 input : ℝ)
    let x := q1PeriodicCos N k
    let y := q1PeriodicCos (2*N) (q1AliasIndex N e l)
    let U := 3*(1-y)*(5+y)
    let V := (1+2*y)^2*(1-x)
    let eps := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    0<2*W0+W2 ∧
      |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤(11/2:ℝ)*(N:ℝ)^2*eps := by
  let A := q1AngleCosineNumerator N k q q q
  let B := q1AngleCosineNumerator N l q q q
  let R : ℤ := (2:ℤ)^(2*q)
  let X : ℤ := 2*A^2-R
  let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
  let d : ℝ := (2:ℝ)^q
  let x := q1PeriodicCos N k
  let y := q1PeriodicCos (2*N) (q1AliasIndex N e l)
  let xh : ℝ := (X:ℝ)/(R:ℝ)
  let yh : ℝ := (Y:ℝ)/(R:ℝ)
  let eps : ℝ := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
  let input := q1NodalGreenInput N k l (0,e)
  let W0 : ℝ := (q1ShiftedSchurProducedWeight N N.size q 0 input : ℝ)
  let W2 : ℝ := (q1ShiftedSchurProducedWeight N N.size q 1 input : ℝ)
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hRi : (0:ℤ)<R := by dsimp [R]; positivity
  have hR : (0:ℝ)<(R:ℝ) := by exact_mod_cast hRi
  have hRcast : (R:ℝ)=d^2 := by
    dsimp only [R,d]
    push_cast
    rw [show 2*q=q*2 by omega,pow_mul]
  have hXcast : (X:ℝ)=2*(A:ℝ)^2-d^2 := by
    have he : (X:ℝ)=2*(A:ℝ)^2-(R:ℝ) := by
      simp only [X,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    rw [he,hRcast]
  have hE : (((if e=1 then 1 else 0):ℤ):ℝ)=(if e=1 then 1 else 0:ℝ) := by split_ifs <;> norm_num
  have hYcast : (Y:ℝ)=d*(1-2*(if e=1 then 1 else 0:ℝ))*(B:ℝ) := by
    dsimp only [Y,d]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,hE]
  have hsource := q1_shifted_schur_full_cosine_error N k l e q
  have hxratio : xh=(2*(A:ℝ)^2-d^2)/d^2 := by dsimp only [xh]; rw [hXcast,hRcast]
  have hyratio : yh=d*(1-2*(if e=1 then 1 else 0:ℝ))*(B:ℝ)/d^2 := by
    dsimp only [yh]; rw [hYcast,hRcast]
  have hxh : -1≤xh ∧ xh≤1 := by rw [hxratio]; exact hsource.1
  have hyh : -1≤yh ∧ yh≤1 := by rw [hyratio]; exact hsource.2.1
  have hex : |xh-x|≤4*eps := by rw [hxratio]; exact hsource.2.2.1
  have hey : |yh-y|≤eps := by rw [hyratio]; exact hsource.2.2.2
  have hx : -1≤x ∧ x≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hy : -1≤y ∧ y≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hgap : 2/(N:ℝ)^2≤1-y := by
    have hg := q1_frequency_periodic_one_sub_cos_lower (2*N) (q1AliasIndex N e l) hne
    have hscale : 8/((2*N:ℕ):ℝ)^2=2/(N:ℝ)^2 := by push_cast; field_simp [hN.ne']; ring
    rw [hscale] at hg
    exact hg
  have hs := rv_probability_stability (N:ℝ) x y xh yh eps hN
    (by dsimp [eps]; positivity) hprecision hx hy hxh hyh hex hey hgap
  have hread := q1_shifted_schur_produced_scaled_numerators N k l e q
  have hw0 : W0=(R:ℝ)^3*rvU yh := by
    have hh : W0=q1ShiftedSchurEndpointNumerator (R:ℝ) (Y:ℝ) := hread.1
    rw [hh,rv_endpoint_readback _ _ hR.ne']
  have hw2 : W2=(R:ℝ)^3*rvV xh yh := by
    have hh : W2=q1ShiftedSchurDifferenceNumerator (R:ℝ) (X:ℝ) (Y:ℝ) := hread.2.1
    rw [hh,rv_difference_readback _ _ _ hR.ne']
  have hTscale : 2*W0+W2=(R:ℝ)^3*(2*rvU yh+rvV xh yh) := by rw [hw0,hw2]; ring
  have hWpos : 0<2*W0+W2 := by rw [hTscale]; exact mul_pos (pow_pos hR _) hs.1
  have hcancel : 2*W0/(2*W0+W2)=2*rvU yh/(2*rvU yh+rvV xh yh) := by
    rw [hTscale,hw0]
    calc
      2*((R:ℝ)^3*rvU yh)/((R:ℝ)^3*(2*rvU yh+rvV xh yh)) =
          ((R:ℝ)^3*(2*rvU yh))/((R:ℝ)^3*(2*rvU yh+rvV xh yh)) := by congr 1; ring
      _ = _ := mul_div_mul_left _ _ (pow_ne_zero 3 hR.ne')
  change 0<2*W0+W2 ∧
    |2*W0/(2*W0+W2)-2*rvU y/(2*rvU y+rvV x y)|≤(11/2:ℝ)*(N:ℝ)^2*eps
  exact ⟨hWpos,by rw [hcancel]; exact hs.2⟩

private theorem rv_dyadic_precision (n t : ℕ) :
    let q := 2*t+2*n+12
    2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2) ≤ 1/((2^n:ℕ):ℝ)^2 := by
  let q := 2*t+2*n+12
  let eps : ℝ := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
  have hm := q1_shifted_schur_full_cosine_precision_margin (2*t+2*n+8)
  rw [show (2*t+2*n+8)+4=2*t+2*n+12 by omega] at hm
  change 4*eps≤1/(2:ℝ)^(2*t+2*n+8) at hm
  have hncast : ((2^n:ℕ):ℝ)=(2:ℝ)^n := by norm_cast
  have hQ : (1:ℝ)≤(2:ℝ)^(2*t+8) := one_le_pow₀ (by norm_num)
  have hden : ((2^n:ℕ):ℝ)^2≤(2:ℝ)^(2*t+2*n+8) := by
    rw [hncast,show 2*t+2*n+8=(2*t+8)+n*2 by omega,pow_add,pow_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg ((2:ℝ)^n))]
  have hn2 : (0:ℝ)<((2^n:ℕ):ℝ)^2 := by positivity
  have hr := one_div_le_one_div_of_le hn2 hden
  have heps : 0≤eps := by dsimp [eps]; positivity
  have hbound := hm.trans hr
  change eps≤1/((2^n:ℕ):ℝ)^2
  linarith

/-- Entirely actual dyadic consumer at qW=2t+2n+12. Inputs are only literal
labels, requested precision and the ORIGINAL transverse nonzero condition.
No correct-cosine, proxy-range, gap, produced-weight or denominator assumption
is accepted. The p ratio is built from actual native integer outputs. -/
theorem q1_shifted_schur_actual_dyadic_probability_error (n t : ℕ)
    (k l : Fin (2^n)) (e : Fin 2) (hne : q1AliasIndex (2^n) e l≠0) :
    let q := 2*t+2*n+12
    let input := q1NodalGreenInput (2^n) k l (0,e)
    let W0 : ℝ := (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 0 input : ℝ)
    let W2 : ℝ := (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 1 input : ℝ)
    let x := q1PeriodicCos (2^n) k
    let y := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    let U := 3*(1-y)*(5+y)
    let V := (1+2*y)^2*(1-x)
    let eps := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    0<2*W0+W2 ∧
      |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤(11/2:ℝ)*((2^n:ℕ):ℝ)^2*eps := by
  exact q1_shifted_schur_actual_probability_error (2^n) k l e
    (2*t+2*n+12) hne (rv_dyadic_precision n t)

end QuantumAlgorithmResearch.RitzQuantumAccess

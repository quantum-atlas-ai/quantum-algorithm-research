import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeightAlgebra
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyGuard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-! Actual-source guard for nonzero transverse normalization.

No supplied cosine or numerical graph is an input. The nonzero condition is
on the actual fine transverse label q1AliasIndex N e l. The generic precision
inequality below is discharged in the final dyadic theorem at q=Q+2*n+4.
It deliberately does not use the all-data-zero bit inherited from GreenEntry,
which would incorrectly include the longitudinal frequency.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
set_option autoImplicit false

/-- Quantitative gap of the actual periodic cosine. The existing sine guard
already reflects frequencies in the upper half-period, so this includes
both fine aliases and in particular e=1,l=N-1 near the positive endpoint. -/
theorem q1_frequency_periodic_one_sub_cos_lower (M : ℕ) [NeZero M]
    (nu : Fin M) (hne : nu≠0) :
    8/(M:ℝ)^2 ≤ 1-q1PeriodicCos M nu := by
  have hM : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
  have hs := q1_frequency_sin_lower M nu hne
  have hs0 : 0≤Real.sin (Real.pi*(nu.val:ℝ)/(M:ℝ)) :=
    (by positivity : (0:ℝ)≤2/(M:ℝ)).trans hs
  have hs2 := mul_le_mul hs hs (by positivity : (0:ℝ)≤2/(M:ℝ)) hs0
  have hscale : (2/(M:ℝ))*(2/(M:ℝ))=4/(M:ℝ)^2 := by ring
  rw [hscale] at hs2
  have htr := Real.sin_sq_add_cos_sq (Real.pi*(nu.val:ℝ)/(M:ℝ))
  change _+(q1AliasCos M nu)^2=1 at htr
  have he : 8/(M:ℝ)^2 = 2*(4/(M:ℝ)^2) := by ring
  rw [he,q1_alias_cos_coarse]
  nlinarith

/-- Literal nonzero transverse input protects the produced integer Y from R,
provided the actual primitive error is below the quantitative frequency gap.
This consumes the real native error theorem, not a promised cosine value. -/
theorem q1_shifted_schur_actual_y_lt_scale_of_precision (N : ℕ) [NeZero N]
    (l : Fin N) (e : Fin 2) (q : ℕ)
    (hne : q1AliasIndex N e l≠0)
    (hprecision : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2) < 2/(N:ℝ)^2) :
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    Y<R := by
  let B := q1AngleCosineNumerator N l q q q
  let R : ℤ := (2:ℤ)^(2*q)
  let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
  let d : ℝ := (2:ℝ)^q
  let eps : ℝ := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hE : (((if e=1 then 1 else 0):ℤ):ℝ) =
      (if e=1 then 1 else 0:ℝ) := by split_ifs <;> norm_num
  have hYcast : (Y:ℝ) = d*(1-2*(if e=1 then 1 else 0:ℝ))*(B:ℝ) := by
    dsimp only [Y,d]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,hE]
  have hRcast : (R:ℝ)=d^2 := by
    dsimp only [R,d]
    push_cast
    rw [show 2*q=q*2 by omega,pow_mul]
  have hgap := q1_frequency_periodic_one_sub_cos_lower (2*N)
    (q1AliasIndex N e l) hne
  have hgapscale : 8/((2*N:ℕ):ℝ)^2=2/(N:ℝ)^2 := by
    push_cast
    field_simp [hN.ne']
    ring
  rw [hgapscale] at hgap
  have herr : |(Y:ℝ)/d^2-q1PeriodicCos (2*N) (q1AliasIndex N e l)|≤eps := by
    rw [hYcast]
    exact (q1_shifted_schur_full_cosine_error N (0:Fin N) l e q).2.2.2
  have hy : (Y:ℝ)/d^2<1 := by
    have hu := (abs_le.mp herr).2
    change eps<2/(N:ℝ)^2 at hprecision
    linarith
  have hd2 : (0:ℝ)<d^2 := by dsimp [d]; positivity
  have hylt : (Y:ℝ)<d^2 := (div_lt_one hd2).mp hy
  have hyR : (Y:ℝ)<(R:ℝ) := by rwa [hRcast]
  change Y<R
  exact_mod_cast hyR

/-- A simple static dyadic request paying for the mesh gap as well as Q.
This is deliberately stronger than the minimal q>=2*n+1 guard. -/
theorem q1_shifted_schur_dyadic_gap_precision (n Q : ℕ) :
    let q := Q+2*n+4
    2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2) < 2/((2^n:ℕ):ℝ)^2 := by
  let q := Q+2*n+4
  let eps : ℝ := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
  have hm := q1_shifted_schur_full_cosine_precision_margin (Q+2*n)
  change 4*eps≤1/(2:ℝ)^(Q+2*n) at hm
  have hQ : (1:ℝ)≤(2:ℝ)^Q := one_le_pow₀ (by norm_num)
  have hncast : ((2^n:ℕ):ℝ)=(2:ℝ)^n := by norm_cast
  have hden : ((2^n:ℕ):ℝ)^2≤(2:ℝ)^(Q+2*n) := by
    rw [hncast,pow_add,show 2*n=n*2 by omega,pow_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg ((2:ℝ)^n))]
  have hn2 : (0:ℝ)<((2^n:ℕ):ℝ)^2 := by positivity
  have hr := one_div_le_one_div_of_le hn2 hden
  have hrec : (0:ℝ)<1/((2^n:ℕ):ℝ)^2 := one_div_pos.mpr hn2
  have hbound : 4*eps≤1/((2^n:ℕ):ℝ)^2 := hm.trans hr
  change eps<2/((2^n:ℕ):ℝ)^2
  rw [show 2/((2^n:ℕ):ℝ)^2 = 2*(1/((2^n:ℕ):ℝ)^2) by ring]
  linarith

/-- Actual nonzero fine transverse labels at q=Q+2*n+4 produce Y<R.
All cosine, alias and integer values are those of the executed source recipe.
No external cosine approximation, matrix entry or positive-gap promise is an input. -/
theorem q1_shifted_schur_actual_dyadic_y_lt_scale (n Q : ℕ)
    (l : Fin (2^n)) (e : Fin 2) (hne : q1AliasIndex (2^n) e l≠0) :
    let q := Q+2*n+4
    let B := q1AngleCosineNumerator (2^n) l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    Y<R := by
  exact q1_shifted_schur_actual_y_lt_scale_of_precision (2^n) l e
    (Q+2*n+4) hne (q1_shifted_schur_dyadic_gap_precision n Q)

/-- The actual native cosine/alias source produces integers in the scaled
clipped range. This is an actual source theorem, not a range promise. -/
theorem q1_shifted_schur_actual_scaled_source_ranges (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) :
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*A^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    0<R ∧ (-R≤X ∧ X≤R) ∧ (-R≤Y ∧ Y≤R) := by
  let A := q1AngleCosineNumerator N k q q q
  let B := q1AngleCosineNumerator N l q q q
  let R : ℤ := (2:ℤ)^(2*q)
  let X : ℤ := 2*A^2-R
  let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
  let d : ℝ := (2:ℝ)^q
  have hR : (0:ℤ)<R := by dsimp [R]; positivity
  have hRreal : (0:ℝ)<(R:ℝ) := by exact_mod_cast hR
  have hRcast : (R:ℝ)=d^2 := by
    dsimp only [R,d]
    push_cast
    rw [show 2*q=q*2 by omega,pow_mul]
  have hXcast : (X:ℝ)=2*(A:ℝ)^2-d^2 := by
    have he : (X:ℝ)=2*(A:ℝ)^2-(R:ℝ) := by
      simp only [X,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    rw [he,hRcast]
  have hE : (((if e=1 then 1 else 0):ℤ):ℝ) =
      (if e=1 then 1 else 0:ℝ) := by split_ifs <;> norm_num
  have hYcast : (Y:ℝ)=d*(1-2*(if e=1 then 1 else 0:ℝ))*(B:ℝ) := by
    dsimp only [Y,d]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,hE]
  have hsource := q1_shifted_schur_full_cosine_error N k l e q
  have hXratio : -1≤(X:ℝ)/(R:ℝ) ∧ (X:ℝ)/(R:ℝ)≤1 := by
    rw [hXcast,hRcast]
    exact hsource.1
  have hYratio : -1≤(Y:ℝ)/(R:ℝ) ∧ (Y:ℝ)/(R:ℝ)≤1 := by
    rw [hYcast,hRcast]
    exact hsource.2.1
  have hXreal : -(R:ℝ)≤(X:ℝ) ∧ (X:ℝ)≤(R:ℝ) := by
    constructor
    · simpa only [neg_one_mul] using ((le_div_iff₀ hRreal).mp hXratio.1)
    · simpa only [one_mul] using ((div_le_iff₀ hRreal).mp hXratio.2)
  have hYreal : -(R:ℝ)≤(Y:ℝ) ∧ (Y:ℝ)≤(R:ℝ) := by
    constructor
    · simpa only [neg_one_mul] using ((le_div_iff₀ hRreal).mp hYratio.1)
    · simpa only [one_mul] using ((div_le_iff₀ hRreal).mp hYratio.2)
  change 0<R ∧ (-R≤X ∧ X≤R) ∧ (-R≤Y ∧ Y≤R)
  refine ⟨hR,?_,?_⟩
  · exact_mod_cast hXreal
  · exact_mod_cast hYreal

/-- Both actual integer output weights are nonnegative for every legal source
label and every precision. Positivity of their total requires the guarded
nonzero transverse branch proved separately below. -/
theorem q1_shifted_schur_actual_produced_weights_nonneg (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) :
    let input := q1NodalGreenInput N k l (0,e)
    0≤q1ShiftedSchurProducedWeight N N.size q 0 input ∧
      0≤q1ShiftedSchurProducedWeight N N.size q 1 input := by
  let A := q1AngleCosineNumerator N k q q q
  let B := q1AngleCosineNumerator N l q q q
  let R : ℤ := (2:ℤ)^(2*q)
  let X : ℤ := 2*A^2-R
  let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
  let input := q1NodalGreenInput N k l (0,e)
  have hr := q1_shifted_schur_actual_scaled_source_ranges N k l e q
  change 0<R ∧ (-R≤X ∧ X≤R) ∧ (-R≤Y ∧ Y≤R) at hr
  have hR : (0:ℝ)<(R:ℝ) := by exact_mod_cast hr.1
  have hX : -(R:ℝ)≤(X:ℝ) ∧ (X:ℝ)≤(R:ℝ) := by exact_mod_cast hr.2.1
  have hY : -(R:ℝ)≤(Y:ℝ) ∧ (Y:ℝ)≤(R:ℝ) := by exact_mod_cast hr.2.2
  have hp := q1_shifted_schur_proxy_weights_nonneg (R:ℝ) (X:ℝ) (Y:ℝ) hR hX hY
  have hread := q1_shifted_schur_produced_scaled_numerators N k l e q
  have hw0 : (q1ShiftedSchurProducedWeight N N.size q 0 input:ℝ)=
      q1ShiftedSchurEndpointNumerator (R:ℝ) (Y:ℝ) := hread.1
  have hw2 : (q1ShiftedSchurProducedWeight N N.size q 1 input:ℝ)=
      q1ShiftedSchurDifferenceNumerator (R:ℝ) (X:ℝ) (Y:ℝ) := hread.2.1
  rw [←hw0,←hw2] at hp
  exact_mod_cast hp

/-- Actual guarded dyadic input has a strictly positive integer PREP total,
including longitudinal k=0. The only branch condition is the literal nonzero
fine transverse frequency. No supplied weight, range, gap or cosine is an input. -/
theorem q1_shifted_schur_actual_dyadic_produced_total_pos (n Q : ℕ)
    (k l : Fin (2^n)) (e : Fin 2) (hne : q1AliasIndex (2^n) e l≠0) :
    let q := Q+2*n+4
    let input := q1NodalGreenInput (2^n) k l (0,e)
    0<2*q1ShiftedSchurProducedWeight (2^n) (2^n).size q 0 input+
      q1ShiftedSchurProducedWeight (2^n) (2^n).size q 1 input := by
  let q := Q+2*n+4
  let A := q1AngleCosineNumerator (2^n) k q q q
  let B := q1AngleCosineNumerator (2^n) l q q q
  let R : ℤ := (2:ℤ)^(2*q)
  let X : ℤ := 2*A^2-R
  let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
  let input := q1NodalGreenInput (2^n) k l (0,e)
  have hr := q1_shifted_schur_actual_scaled_source_ranges (2^n) k l e q
  change 0<R ∧ (-R≤X ∧ X≤R) ∧ (-R≤Y ∧ Y≤R) at hr
  have hy := q1_shifted_schur_actual_dyadic_y_lt_scale n Q l e hne
  change Y<R at hy
  have hR : (0:ℝ)<(R:ℝ) := by exact_mod_cast hr.1
  have hX : -(R:ℝ)≤(X:ℝ) ∧ (X:ℝ)≤(R:ℝ) := by exact_mod_cast hr.2.1
  have hYlo : -(R:ℝ)≤(Y:ℝ) := by exact_mod_cast hr.2.2.1
  have hYhi : (Y:ℝ)<(R:ℝ) := by exact_mod_cast hy
  have hp := q1_shifted_schur_proxy_weight_sum_pos (R:ℝ) (X:ℝ) (Y:ℝ)
    hR hX ⟨hYlo,hYhi⟩
  have hread := q1_shifted_schur_produced_scaled_numerators (2^n) k l e q
  have hw0 : (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 0 input:ℝ)=
      q1ShiftedSchurEndpointNumerator (R:ℝ) (Y:ℝ) := hread.1
  have hw2 : (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 1 input:ℝ)=
      q1ShiftedSchurDifferenceNumerator (R:ℝ) (X:ℝ) (Y:ℝ) := hread.2.1
  rw [←hw0,←hw2] at hp
  exact_mod_cast hp

end QuantumAlgorithmResearch.RitzQuantumAccess

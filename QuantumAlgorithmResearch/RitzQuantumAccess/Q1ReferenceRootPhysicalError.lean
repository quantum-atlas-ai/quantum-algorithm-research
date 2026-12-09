import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootSource
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurProbabilityStability
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurColumnStability
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! candidate. Actual original labels and actual native
source precision imply a TWO-SIDED physical reference-root error. The source
root is inward only relative to its clipped proxy, never asserted inward
relative to the true periodic cosines. No native Num/Den DAG or Run is supplied.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootPhysicalError

open ShiftedSchurReferenceRootSource
set_option autoImplicit false
attribute [local irreducible] q1AngleCosineNumerator q1ShiftedSchurProducedWeight

private noncomputable def coefficient (y : ℝ) : ℝ := (4-y)/(4*(5+y))
private noncomputable def probability (x y : ℝ) : ℝ :=
  2*(3*(1-y)*(5+y))/(2*(3*(1-y)*(5+y))+(1+2*y)^2*(1-x))
private noncomputable def error (q : ℕ) : ℝ :=
  2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)

private theorem coefficient_bounds (y : ℝ) (hy : -1≤y ∧ y≤1) :
    1/8≤coefficient y ∧ coefficient y≤5/16 := by
  have hd : 0<4*(5+y) := by linarith [hy.1]
  unfold coefficient
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith [hy.2]
  · apply (div_le_iff₀ hd).mpr
    linarith [hy.1]

private theorem coefficient_lipschitz (a b : ℝ)
    (ha : -1≤a ∧ a≤1) (hb : -1≤b ∧ b≤1) :
    |coefficient a-coefficient b|≤(9/64:ℝ)*|a-b| := by
  have ha5 : 0<5+a := by linarith [ha.1]
  have hb5 : 0<5+b := by linarith [hb.1]
  have hd : 0<4*(5+a)*(5+b) := by positivity
  have h64 : 64≤4*(5+a)*(5+b) := by
    nlinarith [ha.1,hb.1,mul_nonneg (by linarith [ha.1] : 0≤a+1)
      (by linarith [hb.1] : 0≤b+1)]
  have he : coefficient a-coefficient b =
      -9*(a-b)/(4*(5+a)*(5+b)) := by
    unfold coefficient
    field_simp [ha5.ne',hb5.ne']
    ring
  rw [he,abs_div,abs_of_pos hd,abs_mul]
  norm_num
  apply (div_le_iff₀ hd).mpr
  have hp := mul_nonneg (abs_nonneg (a-b)) (sub_nonneg.mpr h64)
  nlinarith only [hp]

private theorem probability_bounds (x y : ℝ)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1) :
    0≤probability x y ∧ probability x y≤1 := by
  have hU : 0≤3*(1-y)*(5+y) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy.2)) (by linarith [hy.1])
  have hV : 0≤(1+2*y)^2*(1-x) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2)
  have hd : 0≤2*(3*(1-y)*(5+y))+(1+2*y)^2*(1-x) := by positivity
  unfold probability
  exact ⟨div_nonneg (by positivity) hd,div_le_one_of_le₀ (by linarith) hd⟩

private theorem product_error (yh v ph p : ℝ)
    (hyh : -1≤yh ∧ yh≤1) (hv : -1≤v ∧ v≤1) (hp : 0≤p ∧ p≤1) :
    |coefficient yh*ph-coefficient v*p|≤
      (5/16:ℝ)*|ph-p|+(9/64:ℝ)*|yh-v| := by
  have hc := coefficient_bounds yh hyh
  have hc0 : 0≤coefficient yh := by linarith [hc.1]
  have hl := coefficient_lipschitz yh v hyh hv
  calc
    |coefficient yh*ph-coefficient v*p| =
        |coefficient yh*(ph-p)+(coefficient yh-coefficient v)*p| := by congr 1; ring
    _ ≤ |coefficient yh*(ph-p)|+|(coefficient yh-coefficient v)*p| := abs_add_le _ _
    _ = coefficient yh * |ph-p| + |coefficient yh-coefficient v| * p := by
      rw [abs_mul,abs_mul,abs_of_nonneg hc0,abs_of_nonneg hp.1]
    _ ≤ (5/16:ℝ)*|ph-p|+|coefficient yh-coefficient v| := by
      exact add_le_add (mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _))
        (mul_le_of_le_one_right (abs_nonneg _) hp.2)
    _ ≤ (5/16:ℝ)*|ph-p|+(9/64:ℝ)*|yh-v| := add_le_add le_rfl hl

private theorem scaled_coefficient (R Y : ℝ) (hR : 0<R) (hY : -R≤Y) :
    coefficient (Y/R)=(4*R-Y)/(4*(5*R+Y)) := by
  have h5 : 0<5*R+Y := by linarith
  have hy : -1≤Y/R := by
    apply (le_div_iff₀ hR).mpr
    linarith
  have h5r : 0<5+Y/R := by linarith
  have hn : R*5+Y≠0 := by linarith
  unfold coefficient
  field_simp [hR.ne',h5.ne',h5r.ne',hn]

/-- The polynomial reference ratio factors through its existing endpoint
probability; the scale R is retained and then canceled exactly. -/
private theorem ratio_factor (R X Y : ℝ) (hR : 0<R)
    (hX : -R≤X ∧ X≤R) (hY : -R≤Y ∧ Y<R) :
    ShiftedSchurReferenceRootRatio.numerator R Y/
      ShiftedSchurReferenceRootRatio.denominator R X Y =
      coefficient (Y/R)*(2*q1ShiftedSchurEndpointNumerator R Y/
        (2*q1ShiftedSchurEndpointNumerator R Y+q1ShiftedSchurDifferenceNumerator R X Y)) := by
  have ht := q1_shifted_schur_proxy_weight_sum_pos R X Y hR hX hY
  have h5 : 0<5*R+Y := by linarith [hY.1]
  have hn : R*5+Y≠0 := by linarith
  rw [scaled_coefficient R Y hR hY.1]
  unfold ShiftedSchurReferenceRootRatio.numerator ShiftedSchurReferenceRootRatio.denominator
  have he : 3*R*(R-Y)*(4*R-Y) =
      (4*R-Y)/(5*R+Y)*q1ShiftedSchurEndpointNumerator R Y := by
    unfold q1ShiftedSchurEndpointNumerator
    field_simp [h5.ne',hn]
  rw [he]
  field_simp [h5.ne',hn,ht.ne']
  ring

private theorem unit_ratio_factor (x y : ℝ)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y<1) :
    ShiftedSchurReferenceRootRatio.numerator 1 y/
      ShiftedSchurReferenceRootRatio.denominator 1 x y = coefficient y*probability x y := by
  simpa only [probability,q1ShiftedSchurEndpointNumerator,
    q1ShiftedSchurDifferenceNumerator,one_mul,mul_one,div_one] using
    ratio_factor 1 x y (by norm_num) hx hy

noncomputable def physicalMean (n : ℕ) (k l : Fin (2^n)) (e : Fin 2) : ℝ :=
  let u := q1PeriodicCos (2^n) k
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  Real.sqrt (q1ShiftedSchurScaledTau 1 v/
    ShiftedSchurReferenceRootRatio.referenceSymbol 1 u v)/2

noncomputable def proxyRatio (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2) : ℝ :=
  ShiftedSchurReferenceRootRatio.numerator (scale n Q:ℝ) (transverse n Q l e:ℝ)/
    ShiftedSchurReferenceRootRatio.denominator (scale n Q:ℝ)
      (longitudinal n Q k:ℝ) (transverse n Q l e:ℝ)

private theorem physical_ranges (n : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    (-1≤q1PeriodicCos (2^n) k ∧ q1PeriodicCos (2^n) k≤1) ∧
      (-1≤q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l) ∧
        q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)<1) := by
  have hg := q1_frequency_periodic_one_sub_cos_lower
    (2*(2^n)) (q1AliasIndex (2^n) e l) hne
  have hpos : (0:ℝ)<8/(((2*(2^n):ℕ):ℝ)^2) := by positivity
  refine ⟨⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,Real.neg_one_le_cos _,?_⟩
  linarith only [hg,hpos]

private theorem actual_transverse_error (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2) :
    |(transverse n Q l e:ℝ)/(scale n Q:ℝ)-
      q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)|≤error (precision n Q) := by
  let q := precision n Q
  let d : ℝ := (2:ℝ)^q
  let B := q1AngleCosineNumerator (2^n) l q q q
  have hR : (scale n Q:ℝ)=d^2 := by
    dsimp only [scale,d,q]
    push_cast
    rw [show 2*precision n Q=precision n Q*2 by omega,pow_mul]
  have hE : (((if e=1 then 1 else 0):ℤ):ℝ)=(if e=1 then 1 else 0:ℝ) := by
    split_ifs <;> norm_num
  have hY : (transverse n Q l e:ℝ)=d*(1-2*(if e=1 then 1 else 0:ℝ))*(B:ℝ) := by
    dsimp only [transverse,d,B,q]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,hE]
  rw [hR,hY]
  exact (q1_shifted_schur_full_cosine_error (2^n) k l e q).2.2.2

private theorem actual_proxy_factor (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    proxyRatio n Q k l e = coefficient ((transverse n Q l e:ℝ)/(scale n Q:ℝ))*
      (2*(q1ShiftedSchurProducedWeight (2^n) (2^n).size (precision n Q) 0
          (q1NodalGreenInput (2^n) k l (0,e)):ℝ)/
        (2*(q1ShiftedSchurProducedWeight (2^n) (2^n).size (precision n Q) 0
          (q1NodalGreenInput (2^n) k l (0,e)):ℝ)+
          (q1ShiftedSchurProducedWeight (2^n) (2^n).size (precision n Q) 1
          (q1NodalGreenInput (2^n) k l (0,e)):ℝ))) := by
  have hr := actual_source_ranges n Q k l e hne
  have hread := q1_shifted_schur_produced_scaled_numerators (2^n) k l e (precision n Q)
  have h0 : (q1ShiftedSchurProducedWeight (2^n) (2^n).size (precision n Q) 0
      (q1NodalGreenInput (2^n) k l (0,e)):ℝ)=
      q1ShiftedSchurEndpointNumerator (scale n Q:ℝ) (transverse n Q l e:ℝ) := hread.1
  have h2 : (q1ShiftedSchurProducedWeight (2^n) (2^n).size (precision n Q) 1
      (q1NodalGreenInput (2^n) k l (0,e)):ℝ)=
      q1ShiftedSchurDifferenceNumerator (scale n Q:ℝ)
        (longitudinal n Q k:ℝ) (transverse n Q l e:ℝ) := hread.2.1
  rw [h0,h2]
  exact ratio_factor _ _ _ hr.1 hr.2.1 hr.2.2

private theorem ratio_budget (n t : ℕ) :
    (119/64:ℝ)*((2^n:ℕ):ℝ)^2*error (precision n (2*t+8)) =
      (1547/1048576:ℝ)/(2:ℝ)^(2*t) := by
  have he (q : ℕ) : error q=(13/4:ℝ)/(2:ℝ)^q := by
    unfold error
    rw [pow_add]
    norm_num
    ring
  rw [he]
  simp only [precision,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2*t+8)+2*n+4=2*t+n*2+12 by omega,pow_add,pow_add,pow_mul]
  norm_num
  field_simp
  ring

/-- Actual-source squared-reference ratio error. The probability estimate
is the SOURCE theorem, with no search angle or supplied correct probability. -/
theorem actual_ratio_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    let u := q1PeriodicCos (2^n) k
    let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    |proxyRatio n (2*t+8) k l e-
      ShiftedSchurReferenceRootRatio.numerator 1 v/
        ShiftedSchurReferenceRootRatio.denominator 1 u v|≤
      (1547/1048576:ℝ)/(2:ℝ)^(2*t) := by
  let Q := 2*t+8
  let q := precision n Q
  let u := q1PeriodicCos (2^n) k
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  let yh : ℝ := (transverse n Q l e:ℝ)/(scale n Q:ℝ)
  let W0 : ℝ := (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 0
    (q1NodalGreenInput (2^n) k l (0,e)):ℝ)
  let W2 : ℝ := (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 1
    (q1NodalGreenInput (2^n) k l (0,e)):ℝ)
  let ph := 2*W0/(2*W0+W2)
  have hr := actual_source_ranges n Q k l e hne
  have ht := physical_ranges n k l e hne
  have hyh : -1≤yh ∧ yh≤1 := by
    constructor
    · apply (le_div_iff₀ hr.1).mpr
      simpa only [neg_one_mul] using hr.2.2.1
    · apply (div_le_iff₀ hr.1).mpr
      simpa only [one_mul] using hr.2.2.2.le
  have hp := probability_bounds u v ht.1 ⟨ht.2.1,ht.2.2.le⟩
  have hqw : q=2*t+2*n+12 := by dsimp only [q,Q,precision]; omega
  have hprob := q1_shifted_schur_actual_dyadic_probability_error n t k l e hne
  rw [←hqw] at hprob
  have hpe : |ph-probability u v|≤(11/2:ℝ)*((2^n:ℕ):ℝ)^2*error q := hprob.2
  have hye : |yh-v|≤error q := actual_transverse_error n Q k l e
  have hf := product_error yh v ph (probability u v) hyh ⟨ht.2.1,ht.2.2.le⟩ hp
  have hbound := hf.trans (add_le_add
    (mul_le_mul_of_nonneg_left hpe (by norm_num))
    (mul_le_mul_of_nonneg_left hye (by norm_num)))
  have hN : (1:ℝ)≤((2^n:ℕ):ℝ)^2 := by
    have hh : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    have hc : ((2^n:ℕ):ℝ)=(2:ℝ)^n := by norm_cast
    rw [hc]
    nlinarith
  have he0 : 0≤error q := by unfold error; positivity
  have hmul : error q≤((2^n:ℕ):ℝ)^2*error q := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hN) he0]
  have hall : |coefficient yh*ph-coefficient v*probability u v|≤
      (119/64:ℝ)*((2^n:ℕ):ℝ)^2*error q := by
    nlinarith only [hbound,hmul]
  change |proxyRatio n Q k l e-ShiftedSchurReferenceRootRatio.numerator 1 v/
    ShiftedSchurReferenceRootRatio.denominator 1 u v|≤_
  rw [actual_proxy_factor n Q k l e hne,unit_ratio_factor u v ht.1 ht.2]
  exact hall.trans_eq (ratio_budget n t)

/-- Same-source proxy mean versus the original TRUE periodic-cosine mean.
The physical mean is written with the original tau and reference symbol. -/
theorem actual_proxy_mean_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    |proxyMean n (2*t+8) k l e-physicalMean n k l e|≤
      (Real.sqrt 1547/1024)/(2:ℝ)^t := by
  have hr := actual_source_ranges n (2*t+8) k l e hne
  have ht := physical_ranges n k l e hne
  let u := q1PeriodicCos (2^n) k
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  have hp : proxyMean n (2*t+8) k l e=Real.sqrt (proxyRatio n (2*t+8) k l e) :=
    ShiftedSchurReferenceRootRatio.reference_root_mean _ _ _ hr.1 hr.2.1 hr.2.2
  have hv : physicalMean n k l e=Real.sqrt
      (ShiftedSchurReferenceRootRatio.numerator 1 v/
        ShiftedSchurReferenceRootRatio.denominator 1 u v) :=
    ShiftedSchurReferenceRootRatio.reference_root_mean 1 u v (by norm_num) ht.1 ht.2
  have hn0 := (ShiftedSchurReferenceRootRatio.ratio_bounds _ _ _ hr.1 hr.2.1 hr.2.2).1
  have hn1 := (ShiftedSchurReferenceRootRatio.ratio_bounds 1 u v (by norm_num) ht.1 ht.2).1
  have hs := ShiftedSchurColumnStability.sqrt_sub_sq_le_abs hn0 hn1
  have he := actual_ratio_error n t k l e hne
  have hsq : (proxyMean n (2*t+8) k l e-physicalMean n k l e)^2≤
      (1547/1048576:ℝ)/(2:ℝ)^(2*t) := by
    rw [hp,hv]
    exact hs.trans he
  have hbudget : ((Real.sqrt 1547/1024)/(2:ℝ)^t)^2=
      (1547/1048576:ℝ)/(2:ℝ)^(2*t) := by
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤1547),
      show 2*t=t*2 by omega,pow_mul]
    norm_num
  have hc : 0≤(Real.sqrt 1547/1024)/(2:ℝ)^t := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hc).mp
  rw [sq_abs,hbudget]
  exact hsq

theorem actual_proxy_mean_error_strict (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    |proxyMean n (2*t+8) k l e-physicalMean n k l e|<
      (5/128:ℝ)/(2:ℝ)^t := by
  have he := actual_proxy_mean_error n t k l e hne
  have hs : Real.sqrt (1547:ℝ)<40 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num
  have hc : Real.sqrt (1547:ℝ)/1024<(5/128:ℝ) := by linarith
  exact he.trans_lt (div_lt_div_of_pos_right hc (by positivity))

/-- Actual greedy recurrence at t+2 output bits approximates the TRUE
physical reference mean. Only a two-sided absolute bound is claimed. -/
theorem actual_greedy_physical_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    |(booleanRootApprox (unsignedNumerator n (2*t+8) l e)
        (unsignedDenominator n (2*t+8) k l e) (t+2):ℝ)/(2:ℝ)^(t+2)-
      physicalMean n k l e|<(37/128:ℝ)/(2:ℝ)^t := by
  let a : ℝ := (booleanRootApprox (unsignedNumerator n (2*t+8) l e)
    (unsignedDenominator n (2*t+8) k l e) (t+2):ℝ)/(2:ℝ)^(t+2)
  have hr := actual_reference_root_error n (2*t+8) (t+2) k l e hne
  have hp := actual_proxy_mean_error_strict n t k l e hne
  have ha : |a-proxyMean n (2*t+8) k l e|<1/(2:ℝ)^(t+2) := by
    rw [abs_sub_comm,abs_of_nonneg hr.1]
    exact hr.2
  have hb := (abs_sub_le a (proxyMean n (2*t+8) k l e) (physicalMean n k l e)).trans_lt
    (add_lt_add ha hp)
  have he : 1/(2:ℝ)^(t+2)+(5/128:ℝ)/(2:ℝ)^t=(37/128:ℝ)/(2:ℝ)^t := by
    rw [pow_add]
    norm_num
    ring
  exact hb.trans_eq he

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootPhysicalError

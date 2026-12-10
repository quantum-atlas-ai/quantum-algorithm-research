module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochOddCosines
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochReflection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Physical tangential transmission modes
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private theorem bpos : (0 : ℝ) < 1/2 := by norm_num
private theorem seamEnds : (-(1/2 : ℝ)) ≤ 1/2 := by norm_num

private noncomputable def amp : ℝ := 2*Real.sqrt (4097/8193)

private noncomputable def lowPair (K x : ℝ) : ℝ × ℝ :=
  (amp*Real.cos (K*x), -(amp*K)*Real.sin (K*x))

private noncomputable def highPair (K x : ℝ) : ℝ × ℝ :=
  (-(4096/4097)*amp*Real.cos (K*(1/2-x)), -(amp*K)*Real.sin (K*(1/2-x)))

private noncomputable def lowRate (K x : ℝ) : ℝ × ℝ :=
  ((lowPair K x).2, -(K^2)*(lowPair K x).1)

private noncomputable def highRate (K x : ℝ) : ℝ × ℝ :=
  ((4096/4097)*(highPair K x).2, -(K^2)*(4097/4096)*(highPair K x).1)

private noncomputable def joinQuarter (a b : ℝ → ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  if x ≤ 1/4 then a x else b x

private noncomputable def halfPair (n : ℕ) :=
  joinQuarter (lowPair (quarterFrequency n)) (highPair (quarterFrequency n))

private noncomputable def halfRate (n : ℕ) :=
  joinQuarter (lowRate (quarterFrequency n)) (highRate (quarterFrequency n))

private theorem low_deriv (K x : ℝ) : HasDerivAt (lowPair K) (lowRate K x) x := by
  have hh := (hasDerivAt_id x).const_mul K
  have h := (hh.cos.const_mul amp).prodMk (hh.sin.const_mul (-(amp*K)))
  convert h using 1
  · rfl
  · unfold lowRate lowPair
    ext <;> simp only [id_eq,mul_one] <;> ring

private theorem high_deriv (K x : ℝ) : HasDerivAt (highPair K) (highRate K x) x := by
  have hh := ((hasDerivAt_id x).const_sub (1/2)).const_mul K
  have h := (hh.cos.const_mul (-(4096/4097)*amp)).prodMk (hh.sin.const_mul (-(amp*K)))
  convert h using 1
  · rfl
  · unfold highRate highPair
    ext <;> simp only [id_eq,mul_neg,mul_one] <;> ring

private theorem interface (n : ℕ) :
    lowPair (quarterFrequency n) (1/4) = highPair (quarterFrequency n) (1/4) := by
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  have hz := (oddTangentialMode_interface ho).1
  change Real.cos (quarterFrequency n/4) = 0 at hz
  unfold lowPair highPair
  rw [show (1/2 : ℝ)-1/4 = 1/4 by norm_num,
    show quarterFrequency n*(1/4) = quarterFrequency n/4 by ring,hz,mul_zero,mul_zero]

private theorem half_start (n : ℕ) : (halfPair n 0).2 = 0 := by simp [halfPair,joinQuarter,lowPair]
private theorem half_end (n : ℕ) : (halfPair n (1/2)).2 = 0 := by norm_num [halfPair,joinQuarter,highPair]

private theorem half_primitive (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    IntervalIntegrable (halfRate n) volume 0 x ∧
      (∫ t in (0 : ℝ)..x, halfRate n t) = halfPair n x - halfPair n 0 := by
  let K := quarterFrequency n
  have loC : Continuous (lowRate K) := by unfold lowRate lowPair; fun_prop
  have hiC : Continuous (highRate K) := by unfold highRate highPair; fun_prop
  have low {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ 1/4) :
      IntervalIntegrable (halfRate n) volume 0 y ∧
        (∫ t in (0 : ℝ)..y, halfRate n t) = lowPair K y-lowPair K 0 := by
    have hi : IntervalIntegrable (lowRate K) volume 0 y := loC.intervalIntegrable _ _
    have he : EqOn (lowRate K) (halfRate n) (uIoc 0 y) := by
      intro t ht
      rw [uIoc_of_le hy] at ht
      simp only [halfRate,joinQuarter,ite_eq_left (ht.2.trans hb),K]
    refine ⟨hi.congr he,?_⟩
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall he.symm),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => low_deriv K x) hi]
  have hStart : halfPair n 0 = lowPair K 0 := by simp [halfPair,joinQuarter,K]
  by_cases hxt : x ≤ 1/4
  · obtain ⟨hi,hi'⟩ := low hx.1 hxt
    exact ⟨hi,by
      rw [hStart,show halfPair n x = lowPair K x by unfold halfPair joinQuarter; rw [ite_eq_left hxt]]
      exact hi'⟩
  · have hb : 1/4 ≤ x := (not_le.mp hxt).le
    have hi : IntervalIntegrable (highRate K) volume (1/4) x := hiC.intervalIntegrable _ _
    have he : EqOn (highRate K) (halfRate n) (uIoc (1/4) x) := by
      intro t ht
      rw [uIoc_of_le hb] at ht
      simp only [halfRate,joinQuarter,ite_eq_right (not_le_of_gt ht.1),K]
    obtain ⟨hl,hl'⟩ := low (by norm_num : (0 : ℝ) ≤ 1/4) (le_refl _)
    refine ⟨hl.trans (hi.congr he),?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hl (hi.congr he),hl',
      intervalIntegral.integral_congr_ae (Eventually.of_forall he.symm),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => high_deriv K y) hi,hStart]
    change lowPair K (1/4)-lowPair K 0+(highPair K x-highPair K (1/4)) = joinQuarter _ _ x-lowPair K 0
    rw [joinQuarter,ite_eq_right hxt,interface n]
    abel

private noncomputable def fullPair (n : ℕ) := reflectedState (halfPair n)
private noncomputable def fullRate (n : ℕ) := reflectedRate (halfRate n)

private theorem full_primitive (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    IntervalIntegrable (fullRate n) volume (-(1/2)) x ∧
      (∫ t in (-(1/2 : ℝ))..x, fullRate n t) = fullPair n x-fullPair n (-(1/2)) :=
  reflectedPrimitive bpos (fun _ hy => (half_primitive n hy).2)
    (half_primitive n ⟨bpos.le,le_refl _⟩).1 (half_start n) (half_end n) hx

private theorem full_seam (n : ℕ) : fullPair n (-(1/2)) = fullPair n (1/2) := by
  have hn : ¬ (0 : ℝ) ≤ -(1/2) := by norm_num
  unfold fullPair
  simp only [reflectedState,ite_eq_right hn,neg_neg,ite_eq_left bpos.le]
  exact fluxReflection_fixed (half_end n)

private theorem memLp_join_reflection (a b : ℝ → ℝ × ℝ) (ha : Continuous a) (hb : Continuous b)
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    MemLp (fun x => if 0 ≤ x then joinQuarter a b x else L (joinQuarter a b (-x))) 2 cellMeasure := by
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hm : Measurable (joinQuarter a b) := ha.measurable.ite measurableSet_Iic hb.measurable
  have hM : Measurable (fun x : ℝ => if 0 ≤ x then joinQuarter a b x else L (joinQuarter a b (-x))) :=
    hm.ite (measurableSet_Ici (a := (0 : ℝ))) (L.continuous.measurable.comp (hm.comp measurable_id.neg))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.continuousOn : ContinuousOn a (Icc (0 : ℝ) (1/2)))
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn : ContinuousOn b (Icc (0 : ℝ) (1/2)))
  have ha' (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) : ‖joinQuarter a b x‖ ≤ max C D := by
    unfold joinQuarter
    split
    · exact (hC x hx).trans (le_max_left _ _)
    · exact (hD x hx).trans (le_max_right _ _)
  refine MemLp.of_bound hM.aestronglyMeasurable ((1+‖L‖)*max C D)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
  have hn : 0 ≤ max C D := (norm_nonneg _).trans (ha' 0 ⟨le_refl _,bpos.le⟩)
  split
  · rename_i hx₀
    have h := ha' x ⟨hx₀,hx.2⟩
    nlinarith only [h,mul_nonneg (norm_nonneg L) hn]
  · rename_i hx₀
    have h := ha' (-x) ⟨by linarith only [not_le.mp hx₀],by linarith only [hx.1]⟩
    have hL := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg L))
    nlinarith only [hL,hn]

private theorem full_memLp (n : ℕ) :
    MemLp (fullPair n) 2 cellMeasure ∧ MemLp (fullRate n) 2 cellMeasure := by
  refine ⟨memLp_join_reflection _ _ (by unfold lowPair; fun_prop)
    (by unfold highPair; fun_prop) fluxReflection,?_⟩
  exact memLp_join_reflection _ _ (by unfold lowRate lowPair; fun_prop)
    (by unfold highRate highPair; fun_prop) (-fluxReflection)

private noncomputable def projectPair (n : ℕ) (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    PeriodicLineField ℝ where
  value x := L (fullPair n x)
  derivative x := L (fullRate n x)
  valueL2 := (full_memLp n).1.continuousLinearMap_comp L
  derivativeL2 := (full_memLp n).2.continuousLinearMap_comp L
  primitive x hx := by
    obtain ⟨hi,he⟩ := full_primitive n hx
    rw [L.intervalIntegral_comp_comm hi,he,map_sub]
    ring
  seam := congrArg L (full_seam n)

/-- The periodic odd-index tangential eigenmode. -/
public noncomputable def tangentialOddField (n : ℕ) : PeriodicLineField ℝ :=
  projectPair n (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Its periodic physical flux. -/
public noncomputable def tangentialOddFlux (n : ℕ) : PeriodicLineField ℝ :=
  projectPair n (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Tangential conductivity is even away from its two interfaces. -/
public theorem tangentialProfile_reflect_ae : ∀ᵐ x : ℝ ∂volume, tangentialProfile (-x) = tangentialProfile x := by
  have hL : ∀ᵐ x : ℝ ∂volume, x ≠ -(1/4 : ℝ) := by simp [ae_iff]
  have hR : ∀ᵐ x : ℝ ∂volume, x ≠ (1/4 : ℝ) := by simp [ae_iff]
  filter_upwards [hL,hR] with x hl hr
  unfold tangentialProfile
  have h : -x ∈ Ioc (-(1/4 : ℝ)) (1/4) ↔ x ∈ Ioc (-(1/4 : ℝ)) (1/4) := by
    constructor
    · intro h
      have xL : -(1/4 : ℝ) ≤ x := by linarith only [h.2]
      exact ⟨lt_of_le_of_ne xL hl.symm,by linarith only [h.1]⟩
    · intro h
      have xR := lt_of_le_of_ne h.2 hr
      exact ⟨by linarith only [xR],by linarith only [h.1]⟩
  rw [if_congr h rfl rfl]

private theorem odd_flux_id (n : ℕ) :
    ∀ᵐ x ∂cellMeasure,
      (tangentialOddFlux n).value x = tangentialProfile x*(tangentialOddField n).derivative x ∧
      (tangentialOddFlux n).derivative x =
        -(quarterFrequency n)^2*tangentialProfile x*(tangentialOddField n).value x := by
  have hp : ∀ᵐ x ∂cellMeasure, tangentialProfile (-x) = tangentialProfile x :=
    ae_restrict_of_ae tangentialProfile_reflect_ae
  have oneSide (x : ℝ) (hx : 0 ≤ x) :
      (halfPair n x).2 = tangentialProfile x*(halfRate n x).1 ∧
      (halfRate n x).2 = -(quarterFrequency n)^2*tangentialProfile x*(halfPair n x).1 := by
    by_cases h : x ≤ 1/4
    · have hd : x ∈ Ioc (-(1/4 : ℝ)) (1/4) := ⟨by linarith only [hx],h⟩
      simp only [halfPair,halfRate,joinQuarter,ite_eq_left h,tangentialProfile,ite_eq_left hd,lowRate,
        one_mul,mul_one,and_self_iff]
    · have hd : x ∉ Ioc (-(1/4 : ℝ)) (1/4) := fun q => h q.2
      simp only [halfPair,halfRate,joinQuarter,ite_eq_right h,tangentialProfile,ite_eq_right hd,highRate]
      refine ⟨?_,True.intro⟩
      change (highPair (quarterFrequency n) x).2 =
        (4097/4096 : ℝ)*((4096/4097)*(highPair (quarterFrequency n) x).2)
      rw [← mul_assoc,show (4097/4096 : ℝ)*(4096/4097)=1 by norm_num,one_mul]
  filter_upwards [hp] with x hx
  dsimp only [tangentialOddFlux,tangentialOddField,projectPair]
  change (fullPair n x).2 = tangentialProfile x*(fullRate n x).1 ∧
    (fullRate n x).2 = -(quarterFrequency n)^2*tangentialProfile x*(fullPair n x).1
  by_cases h : 0 ≤ x
  · simpa only [fullPair,fullRate,reflectedState,reflectedRate,ite_eq_left h] using oneSide x h
  · have h' : 0 ≤ -x := by linarith only [lt_of_not_ge h]
    obtain ⟨hF,hD⟩ := oneSide (-x) h'
    rw [hx] at hF hD
    simp only [fullPair,fullRate,reflectedState,reflectedRate,ite_eq_right h]
    change -(halfPair n (-x)).2 = tangentialProfile x*(-(halfRate n (-x)).1) ∧
      -(-(halfRate n (-x)).2) = -(quarterFrequency n)^2*tangentialProfile x*(halfPair n (-x)).1
    rw [hF,← mul_neg,neg_neg]
    exact ⟨rfl,hD⟩

/-- The flux and force of the actual odd tangential mode satisfy the
weak eigenvalue equation on each periodic line. -/
public theorem tangentialOdd_weak (n : ℕ) (v : PeriodicLineField ℝ) :
    (∫ x, tangentialProfile x*(tangentialOddField n).derivative x*v.derivative x ∂cellMeasure) =
      quarterFrequency n^2*(∫ x, tangentialProfile x*(tangentialOddField n).value x*v.value x ∂cellMeasure) := by
  have hh := (tangentialOddFlux n).periodic_integrationByParts v
  have hleft : (fun x => (tangentialOddFlux n).value x * v.derivative x) =ᵐ[cellMeasure]
      fun x => tangentialProfile x*(tangentialOddField n).derivative x*v.derivative x := by
    filter_upwards [odd_flux_id n] with x hx
    rw [hx.1]
  have hright : (fun x => (tangentialOddFlux n).derivative x * v.value x) =ᵐ[cellMeasure]
      fun x => -(quarterFrequency n)^2*(tangentialProfile x*(tangentialOddField n).value x*v.value x) := by
    filter_upwards [odd_flux_id n] with x hx
    rw [hx.2]
    ring
  rw [integral_congr_ae hleft,integral_congr_ae hright,integral_const_mul,neg_mul,neg_neg] at hh
  exact hh

/-- On the positive half period the value is exactly the public odd
tangential piecewise cosine. -/
public theorem tangentialOddField_value_pos (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (tangentialOddField n).value x = oddTangentialMode (2*n+1) x := by
  change (fullPair n x).1 = _
  unfold fullPair reflectedState
  rw [ite_eq_left hx]
  unfold halfPair joinQuarter oddTangentialMode lowPair highPair quarterFrequency amp
  split <;> rfl

/-- The reflected tangential value is even on the whole line. -/
public theorem tangentialOddField_even (n : ℕ) (x : ℝ) :
    (tangentialOddField n).value (-x) = (tangentialOddField n).value x := by
  change (fullPair n (-x)).1 = (fullPair n x).1
  unfold fullPair reflectedState
  rcases lt_trichotomy x 0 with h | h | h
  · rw [ite_eq_left (by linarith only [h] : 0 ≤ -x),ite_eq_right (not_le_of_gt h)]
    rfl
  · simp only [h,neg_zero]
  · rw [ite_eq_right (by linarith only [h] : ¬0 ≤ -x),ite_eq_left h.le,neg_neg]
    rfl

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

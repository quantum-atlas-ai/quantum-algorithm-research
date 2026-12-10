module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPhysicalSymmetry
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPeriodicFlux
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Periodic gauge transformation of the physical variational problem
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private theorem ends : (-(1/2 : ℝ)) ≤ 1/2 := by norm_num

private theorem corrected_measurable : Measurable correctedGradient := by
  have hp : Measurable tangentialProfile :=
    measurable_const.ite measurableSet_Ioc measurable_const
  exact (measurable_const.mul hp.inv).sub measurable_const

private theorem corrected_bound (x : ℝ) : ‖correctedGradient x‖ ≤ 1 := by
  unfold correctedGradient tangentialProfile
  split <;> norm_num [Real.norm_eq_abs, abs_le]

/-- The periodic primitive of the material's corrected gradient starts at the seam. -/
@[expose] public noncomputable def gaugePrimitive (x : ℝ) : ℝ :=
  ∫ z in (-(1/2 : ℝ))..x, correctedGradient z

private theorem cellFinite : IsFiniteMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private theorem gaugePrimitive_continuous : Continuous gaugePrimitive := by
  apply intervalIntegral.continuous_primitive
  intro a b
  apply intervalIntegrable_iff.2
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  apply (integrable_const (1 : ℝ)).mono' corrected_measurable.aestronglyMeasurable
  exact ae_of_all _ corrected_bound

private noncomputable def gaugeCorrector : PeriodicLineField ℝ := by
  have : IsFiniteMeasure cellMeasure := cellFinite
  have hi : IntervalIntegrable correctedGradient volume (-(1/2 : ℝ)) (1/2) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ends).2
    exact (MemLp.of_bound (p := 2) corrected_measurable.aestronglyMeasurable 1
      (ae_of_all _ corrected_bound) : MemLp correctedGradient 2 cellMeasure).integrable (by norm_num)
  have hac : AbsolutelyContinuousOnInterval gaugePrimitive (-(1/2 : ℝ)) (1/2) :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (c := -(1/2 : ℝ)) left_mem_uIcc
  have hl : gaugePrimitive (-(1/2 : ℝ)) = 0 := intervalIntegral.integral_same
  have hr : gaugePrimitive (1/2 : ℝ) = 0 := by
    unfold gaugePrimitive
    rw [intervalIntegral.integral_of_le ends, ← cellMeasure, correctedGradient_zero_mean]
  refine ⟨gaugePrimitive, correctedGradient, ?_,
    MemLp.of_bound corrected_measurable.aestronglyMeasurable 1 (ae_of_all _ corrected_bound),
    fun y _ => by rw [hl,zero_add]; rfl, hl.trans hr.symm⟩
  obtain ⟨C,hC⟩ := hac.exists_bound
  rw [uIcc_of_le ends] at hC
  exact MemLp.of_bound gaugePrimitive_continuous.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx)))

/-- Unit-modulus multiplication implementing the tangential Bloch gauge. -/
@[expose] public noncomputable def gaugePhase (θ x : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I * (gaugePrimitive x : ℂ))

private theorem phase_norm (θ x : ℝ) : ‖gaugePhase θ x‖ = 1 := by
  rw [gaugePhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem phase_measurable (θ : ℝ) : Measurable (gaugePhase θ) := by
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp gaugePrimitive_continuous))).measurable

private theorem phase_derivative (θ : ℝ) : ∀ᵐ x ∂cellMeasure,
    HasDerivAt (gaugePhase θ) (gaugePhase θ x * ((θ : ℂ) * Complex.I * (correctedGradient x : ℂ))) x := by
  filter_upwards [gaugeCorrector.ae_hasDerivAt] with x hx
  exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hx).const_mul ((θ : ℂ)*Complex.I)).cexp

private theorem phase_ac (θ : ℝ) :
    AbsolutelyContinuousOnInterval (gaugePhase θ) (-(1/2 : ℝ)) (1/2) := by
  have hc : ContDiff ℝ 1 (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
  have hs : ContDiff ℝ 1 (fun y : ℝ => Complex.exp ((θ : ℂ)*Complex.I*(y : ℂ))) := by fun_prop
  have ha := gaugeCorrector.absolutelyContinuous
  obtain ⟨C,hC⟩ := ha.exists_bound
  have hi : MapsTo gaugeCorrector.value (uIcc (-(1/2 : ℝ)) (1/2)) (Icc (-|C|) |C|) := by
    intro x hx
    have h := (hC x hx).trans (le_abs_self C)
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
  obtain ⟨K,hK⟩ := hs.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (-|C|) |C|) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hi ha

private theorem phase_seam (θ : ℝ) : gaugePhase θ (1/2) = gaugePhase θ (-(1/2)) :=
  congrArg (fun z : ℝ => Complex.exp ((θ : ℂ)*Complex.I*(z : ℂ))) gaugeCorrector.seam.symm

private theorem memLp_phase_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x : X → ℝ} (hx : Measurable x) {u : X → ℂ} (hu : MemLp u 2 μ) (θ : ℝ) :
    MemLp (fun p => gaugePhase θ (x p)*u p) 2 μ :=
  (memLp_top_of_bound ((phase_measurable θ).comp hx).aestronglyMeasurable 1
    (ae_of_all _ fun p => le_of_eq (phase_norm θ (x p)))).mul hu

private theorem memLp_gradient_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x : X → ℝ} (hx : Measurable x) {u : X → ℂ} (hu : MemLp u 2 μ) :
    MemLp (fun p => (correctedGradient (x p) : ℂ)*u p) 2 μ :=
  (memLp_top_of_bound (((Complex.continuous_ofReal.measurable.comp corrected_measurable).comp hx).aestronglyMeasurable) 1 (ae_of_all _ fun p => by
      change ‖(correctedGradient (x p) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]
      exact corrected_bound (x p))).mul hu

private theorem memLp_phase_tangent {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x : X → ℝ} (hx : Measurable x) {u du : X → ℂ} (hu : MemLp u 2 μ)
    (hd : MemLp du 2 μ) (θ : ℝ) :
    MemLp (fun p => gaugePhase θ (x p) *
      (du p + (θ : ℂ)*Complex.I*(correctedGradient (x p) : ℂ)*u p)) 2 μ := by
  refine memLp_phase_mul hx (hd.add ?_) θ
  simpa only [mul_assoc] using (memLp_gradient_mul hx hu).const_mul ((θ : ℂ)*Complex.I)

private theorem complex_primitive_ac (f : ℝ → ℂ) (hi : IntervalIntegrable f volume (-(1/2 : ℝ)) (1/2)) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in (-(1/2 : ℝ))..x, f t) (-(1/2 : ℝ)) (1/2) := by
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  let ofReal := Complex.ofRealCLM
  have hC (L : ℂ →L[ℝ] ℝ) : IntervalIntegrable (fun x => L (f x)) volume a b :=
    ⟨L.integrable_comp hi.1,L.integrable_comp hi.2⟩
  have hRe := (hC Complex.reCLM).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hIm := (hC Complex.imCLM).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have h := (ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval hRe).fun_add
    ((ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval hIm).const_smul Complex.I)
  refine h.congr ?_
  intro x hx
  have hxi := hi.mono_set (show uIcc a x ⊆ uIcc a b by
    rw [uIcc_of_le ends] at hx
    rw [uIcc_of_le hx.1,uIcc_of_le ends]
    exact Icc_subset_Icc_right hx.2)
  change ((∫ v in a..x, Complex.reCLM (f v) : ℝ) : ℂ) +
    Complex.I * ((∫ v in a..x, Complex.imCLM (f v) : ℝ) : ℂ) = ∫ t in a..x, f t
  rw [Complex.reCLM.intervalIntegral_comp_comm hxi,Complex.imCLM.intervalIntegral_comp_comm hxi]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

/-- Complex periodic slice values have the absolutely continuous
representative specified by the supplied primitive. -/
public theorem PeriodicLineField.complex_ac (u : PeriodicLineField ℂ) :
    AbsolutelyContinuousOnInterval u.value (-(1/2 : ℝ)) (1/2) := by
  have hi := complex_primitive_ac _ u.intervalIntegrable_derivative
  have hc := (contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    (f := fun _ => u.value (-(1/2)))).fun_add hi
  refine hc.congr ?_
  intro x hx
  rw [uIcc_of_le ends] at hx
  exact (u.primitive x hx).symm

/-- The complex primitive identity for an absolutely continuous slice
whose derivative is specified almost everywhere. -/
public theorem complex_cell_primitive (f d : ℝ → ℂ)
    (hAC : AbsolutelyContinuousOnInterval f (-(1/2 : ℝ)) (1/2))
    (hi : IntervalIntegrable d volume (-(1/2 : ℝ)) (1/2))
    (hae : ∀ᵐ z ∂cellMeasure, HasDerivAt f (d z) z) {x : ℝ}
    (hx : x ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    f x = f (-(1/2)) + ∫ t in (-(1/2 : ℝ))..x, d t := by
  let a : ℝ := -(1/2)
  have hiAC := complex_primitive_ac d hi
  have hzero : ∀ᵐ z : ℝ ∂volume, z ∈ uIcc a (1/2) →
      HasDerivAt (fun y => f y - ∫ t in a..y, d t) 0 z := by
    have hm := (ae_restrict_iff' measurableSet_Ioc).mp hae
    have hL : ∀ᵐ z : ℝ ∂volume, z ≠ a := by simp [ae_iff]
    filter_upwards [hm,hL,hi.ae_hasDerivAt_integral] with z hz hne hI hzu
    have hz' : z ∈ Ioc a (1/2) := by
      rw [uIcc_of_le ends] at hzu
      exact ⟨lt_of_le_of_ne hzu.1 hne.symm,hzu.2⟩
    simpa only [sub_self] using (hz hz').fun_sub (hI hzu a left_mem_uIcc)
  obtain ⟨C,hC⟩ := (hAC.fun_sub hiAC).const_of_ae_hasDerivAt_zero hzero
  have hc := hC a left_mem_uIcc
  rw [intervalIntegral.integral_same,sub_zero] at hc
  exact sub_eq_iff_eq_add.mp ((hC x (by rw [uIcc_of_le ends]; exact hx)).trans hc.symm)

private noncomputable def PeriodicLineField.phaseTangent (u : PeriodicLineField ℂ) (θ : ℝ) :
    PeriodicLineField ℂ := by
  let f : ℝ → ℂ := fun x => gaugePhase θ x * u.value x
  let d : ℝ → ℂ := fun x => gaugePhase θ x *
      (u.derivative x + (θ : ℂ)*Complex.I*(correctedGradient x : ℂ)*u.value x)
  have hd := memLp_phase_tangent measurable_id u.valueL2 u.derivativeL2 θ
  refine ⟨f,d,memLp_phase_mul measurable_id u.valueL2 θ,hd,?_,?_⟩
  · intro x hx
    let a : ℝ := -(1/2)
    have : IsFiniteMeasure cellMeasure := cellFinite
    have hi : IntervalIntegrable d volume a (1/2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ends).2 (hd.integrable (by norm_num))
    have hAC : AbsolutelyContinuousOnInterval f a (1/2) :=
      (phase_ac θ).smul u.complex_ac
    have hae : ∀ᵐ z ∂cellMeasure, HasDerivAt f (d z) z := by
      filter_upwards [phase_derivative θ,u.ae_hasDerivAt] with z hp hu
      convert hp.mul hu using 1
      unfold d
      ring
    exact complex_cell_primitive f d hAC hi hae hx
  · unfold f
    rw [phase_seam,u.seam]

private noncomputable def PeriodicLineField.phaseNormal (u : PeriodicLineField ℂ) (z : ℂ) :
    PeriodicLineField ℂ := by
  let C : ℂ →L[ℝ] ℂ := z • ContinuousLinearMap.id ℝ ℂ
  refine ⟨fun y => z*u.value y, fun y => z*u.derivative y,
    u.valueL2.const_mul z, u.derivativeL2.const_mul z, ?_, congrArg (z*·) u.seam⟩
  intro y hy
  have hd := u.intervalIntegrable_derivative.mono_set (show
      uIcc (-(1/2 : ℝ)) y ⊆ uIcc (-(1/2 : ℝ)) (1/2) by
        rw [uIcc_of_le hy.1,uIcc_of_le ends]
        exact Icc_subset_Icc_right hy.2)
  change C (u.value y) = C (u.value (-(1/2))) + ∫ t in (-(1/2 : ℝ))..y, C (u.derivative t)
  rw [C.intervalIntegral_comp_comm hd, u.primitive y hy, C.map_add]

/-- The phase acts on both actual periodic slice fields and preserves the
two-dimensional mass. -/
public noncomputable def PeriodicBlochTrial.gauge (u : PeriodicBlochTrial) (θ : ℝ) :
    PeriodicBlochTrial := by
  refine ⟨fun y x => gaugePhase θ x*u.value y x,
    fun y x => gaugePhase θ x*(u.tangent y x+(θ : ℂ)*Complex.I*(correctedGradient x : ℂ)*u.value y x),
    fun y x => gaugePhase θ x*u.normal y x, ?_, ?_,
    memLp_phase_mul measurable_snd u.valueL2 θ,
    memLp_phase_tangent measurable_snd u.valueL2 u.tangentL2 θ,
    memLp_phase_mul measurable_snd u.normalL2 θ, ?_⟩
  · filter_upwards [u.tangentSlice] with y hy
    obtain ⟨v,hv,hd⟩ := hy
    refine ⟨v.phaseTangent θ,?_,?_⟩
    · change (fun x => gaugePhase θ x*v.value x) = _
      rw [hv]
    · change (fun x => gaugePhase θ x*(v.derivative x+
        (θ : ℂ)*Complex.I*(correctedGradient x : ℂ)*v.value x)) = _
      rw [hv,hd]
  · filter_upwards [u.normalSlice] with x hx
    obtain ⟨v,hv,hd⟩ := hx
    refine ⟨v.phaseNormal (gaugePhase θ x),?_,?_⟩
    · exact congrArg (fun f => fun y => gaugePhase θ x*f y) hv
    · exact congrArg (fun f => fun y => gaugePhase θ x*f y) hd
  · simpa only [norm_mul,phase_norm,one_mul] using u.unitMass

/-- The form in the corrector gauge, with the same coefficients and
the same periodic trial space. -/
@[expose] public noncomputable def gaugedBlochForm {M : ℕ} (label : Option (Fin M))
    (θ : ℝ) (u : PeriodicBlochTrial) : ℝ :=
  ∫ p : ℝ × ℝ, tangentialProfile p.2 * normalProfile label p.1 *
    (‖u.tangent p.1 p.2 + (θ : ℂ) * Complex.I * ((1+correctedGradient p.2 : ℝ) : ℂ) *
      u.value p.1 p.2‖^2 + ‖u.normal p.1 p.2‖^2) ∂(cellMeasure.prod cellMeasure)

/-- Gauge equivalence holds on every physical trial and hence at the actual
variational infimum. -/
public theorem materialLowest_eq_gauged {M : ℕ} (label : Option (Fin M)) (θ : ℝ) :
    materialLowest label θ = ⨅ u : PeriodicBlochTrial, gaugedBlochForm label θ u := by
  have h (u : PeriodicBlochTrial) : materialBlochForm label θ (u.gauge θ) = gaugedBlochForm label θ u := by
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    have ht (v dv : ℂ) : gaugePhase θ p.2 *
        (dv+(θ : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*v) +
        (θ : ℂ)*Complex.I*(gaugePhase θ p.2*v) =
        gaugePhase θ p.2*(dv+(θ : ℂ)*Complex.I*((1+correctedGradient p.2 : ℝ) : ℂ)*v) := by
      push_cast
      ring
    change tangentialProfile p.2 * normalProfile label p.1 *
      (‖gaugePhase θ p.2 * (u.tangent p.1 p.2+(θ : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*u.value p.1 p.2) +
        (θ : ℂ)*Complex.I*(gaugePhase θ p.2*u.value p.1 p.2)‖^2 +
        ‖gaugePhase θ p.2*u.normal p.1 p.2‖^2) = _
    rw [ht, norm_mul, norm_mul, phase_norm,one_mul,one_mul]
  have hback (u : PeriodicBlochTrial) : materialBlochForm label θ ((u.gauge (-θ)).gauge θ) =
      materialBlochForm label θ u := by
    have hp (x : ℝ) : gaugePhase θ x * gaugePhase (-θ) x = 1 := by
      rw [gaugePhase,gaugePhase,← Complex.exp_add]
      push_cast
      rw [show (θ : ℂ)*Complex.I*(gaugePrimitive x : ℂ)+(-θ : ℂ)*Complex.I*(gaugePrimitive x : ℂ) = 0
        by ring,Complex.exp_zero]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    have hv (v : ℂ) : gaugePhase θ p.2*(gaugePhase (-θ) p.2*v) = v := by
      rw [← mul_assoc,hp,one_mul]
    have hD (v dv : ℂ) : gaugePhase θ p.2 *
        (gaugePhase (-θ) p.2*(dv+((-θ : ℝ) : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*v) +
          (θ : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*(gaugePhase (-θ) p.2*v)) = dv := by
      rw [show gaugePhase (-θ) p.2*(dv+((-θ : ℝ) : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*v) +
        (θ : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*(gaugePhase (-θ) p.2*v) =
        gaugePhase (-θ) p.2*dv by push_cast; ring]
      exact hv dv
    change tangentialProfile p.2 * normalProfile label p.1 *
      (‖gaugePhase θ p.2 *
        (gaugePhase (-θ) p.2*(u.tangent p.1 p.2+((-θ : ℝ) : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*u.value p.1 p.2) +
          (θ : ℂ)*Complex.I*(correctedGradient p.2 : ℂ)*(gaugePhase (-θ) p.2*u.value p.1 p.2)) +
        (θ : ℂ)*Complex.I*(gaugePhase θ p.2*(gaugePhase (-θ) p.2*u.value p.1 p.2))‖^2 +
        ‖gaugePhase θ p.2*(gaugePhase (-θ) p.2*u.normal p.1 p.2)‖^2) = _
    rw [hD,hv,hv]
  apply congrArg sInf
  apply Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.gauge (-θ),(h (u.gauge (-θ))).symm.trans (hback u)⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.gauge θ,h u⟩

/-- The coefficient of the squared angle in the corrector gauge. -/
@[expose] public noncomputable def materialGaugePotential {M : ℕ}
    (label : Option (Fin M)) (y x : ℝ) : ℝ :=
  (8194/8193 : ℝ)^2 * (tangentialProfile x)⁻¹ * normalProfile label y

/-- The corrected tangential flux is constant along each periodic slice. -/
public theorem corrected_tangential_flux (x : ℝ) :
    tangentialProfile x * (1+correctedGradient x) = 8194/8193 := by
  have hp : tangentialProfile x ≠ 0 := by unfold tangentialProfile; split <;> norm_num
  unfold correctedGradient
  rw [add_sub_cancel]
  field_simp

/-- The mean of the gauge potential is the common squared static speed. -/
public theorem materialGaugePotential_mean {M : ℕ} (label : Option (Fin M)) :
    (∫ p : ℝ × ℝ, materialGaugePotential label p.1 p.2 ∂(cellMeasure.prod cellMeasure)) =
      4097/2731 := by
  have : IsFiniteMeasure cellMeasure := cellFinite
  unfold materialGaugePotential
  rw [show (fun p : ℝ × ℝ => (8194/8193 : ℝ)^2 * (tangentialProfile p.2)⁻¹ * normalProfile label p.1) =
    (fun p : ℝ × ℝ => normalProfile label p.1 * ((8194/8193 : ℝ)^2 * (tangentialProfile p.2)⁻¹))
    by funext p; ring]
  rw [integral_prod_mul (normalProfile label) (fun x => (8194/8193 : ℝ)^2 * (tangentialProfile x)⁻¹),
    normalProfile_integral, integral_const_mul, tangentialProfile_inverse_integral]
  norm_num

/-- The periodic constant in the corrected gauge attains the static
quadratic trial bound of the actual variational infimum. -/
public theorem materialLowest_staticUpper {M : ℕ} (label : Option (Fin M)) (θ : ℝ) :
    materialLowest label θ ≤ (4097/2731)*θ^2 := by
  rw [materialLowest_eq_gauged]
  have hb : BddBelow (Set.range (gaugedBlochForm label θ)) := by
    refine ⟨0,fun _ ⟨u,hu⟩ => ?_⟩
    rw [← hu]
    apply integral_nonneg
    intro p
    have hp : 0 ≤ tangentialProfile p.2 := by unfold tangentialProfile; split <;> norm_num
    exact mul_nonneg (mul_nonneg hp (normalProfile_nonnegative label p.1)) (by positivity)
  refine (ciInf_le hb constantBlochTrial).trans_eq ?_
  have hpoint (p : ℝ × ℝ) : tangentialProfile p.2 * normalProfile label p.1 *
      (‖(0 : ℂ) + (θ : ℂ)*Complex.I*((1+correctedGradient p.2 : ℝ) : ℂ)*1‖^2 +
        ‖(0 : ℂ)‖^2) = θ^2 * materialGaugePotential label p.1 p.2 := by
    simp only [zero_add,mul_one,norm_mul,Complex.norm_I,Complex.norm_real,mul_pow,
      Real.norm_eq_abs,sq_abs,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    have hp : tangentialProfile p.2 ≠ 0 := by
      unfold tangentialProfile
      split <;> norm_num
    unfold correctedGradient materialGaugePotential
    rw [add_sub_cancel]
    field_simp
  change (∫ p : ℝ × ℝ, tangentialProfile p.2 * normalProfile label p.1 *
    (‖(0 : ℂ) + (θ : ℂ)*Complex.I*((1+correctedGradient p.2 : ℝ) : ℂ)*1‖^2 +
      ‖(0 : ℂ)‖^2) ∂(cellMeasure.prod cellMeasure)) = _
  simp only [hpoint, integral_const_mul, materialGaugePotential_mean]
  ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

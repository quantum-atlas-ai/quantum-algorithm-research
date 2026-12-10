module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPeriodicFlux
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Maximum principle for the normal weak equation
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

local notation "leftEnd" => (-(1/2 : ℝ))
local notation "rightEnd" => ((1/2 : ℝ))

private theorem ends_le : leftEnd ≤ rightEnd := by norm_num

private instance : IsFiniteMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- The positive part of a periodic line field remains absolutely continuous. -/
private theorem positivePart_ac (v : PeriodicLineField ℝ) (c : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => max (v.value x-c) 0) leftEnd rightEnd := by
  have hc : AbsolutelyContinuousOnInterval (fun _ => c) leftEnd rightEnd :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hvc := v.absolutelyContinuous.fun_sub hc
  have hl : LipschitzWith 1 (fun x : ℝ => max x 0) := LipschitzWith.id.max_const 0
  exact hl.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hvc

/-- The derivative of the clipped field vanishes off the set above the
threshold. At differentiable points of equality this follows by minimality. -/
private theorem positivePart_deriv (v : PeriodicLineField ℝ) (c : ℝ) :
    ∀ᵐ x ∂cellMeasure, deriv (fun y => max (v.value y-c) 0) x =
      if c < v.value x then v.derivative x else 0 := by
  filter_upwards [v.ae_hasDerivAt] with x hx
  by_cases hv : c < v.value x
  · have hnb : ∀ᶠ y in nhds x, c < v.value y :=
      hx.continuousAt.eventually (lt_mem_nhds hv)
    have he : (fun y => max (v.value y-c) 0) =ᶠ[nhds x] (fun y => v.value y-c) :=
      hnb.mono fun y hy => max_eq_left (sub_nonneg.mpr hy.le)
    have hD := (hx.sub_const c).congr_of_eventuallyEq he
    rw [ite_eq_left hv]
    exact hD.deriv
  · rw [ite_eq_right hv]
    have h0 : max (v.value x-c) 0 = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hv))
    have hmin : IsMinOn (fun y => max (v.value y-c) 0) univ x := by
      intro y _
      change max (v.value x-c) 0 ≤ max (v.value y-c) 0
      rw [h0]
      exact le_max_right _ _
    exact (hmin.isLocalMin (Filter.univ_mem)).deriv_eq_zero

/-- Clipping yields an admissible periodic test field with the same seam. -/
private noncomputable def clippedField (v : PeriodicLineField ℝ) (c : ℝ) :
    PeriodicLineField ℝ := by
  let w := fun y => max (v.value y-c) 0
  have hw : AbsolutelyContinuousOnInterval w leftEnd rightEnd := positivePart_ac v c
  have hc : ContinuousOn w (Icc leftEnd rightEnd) := by
    simpa only [uIcc_of_le ends_le] using hw.continuousOn
  have hwLp : MemLp w 2 cellMeasure := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine MemLp.of_bound ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy => hC y (Ioc_subset_Icc_self hy))
  have hm : AEStronglyMeasurable (deriv w) cellMeasure := hw.intervalIntegrable_deriv.1.aestronglyMeasurable
  refine ⟨w, deriv w, hwLp, v.derivativeL2.mono hm ?_, ?_, by unfold w; rw [v.seam]⟩
  · filter_upwards [positivePart_deriv v c] with y hy
    change deriv w y = _ at hy
    rw [hy]
    split <;> simp
  · intro y hy
    have hsub : uIcc leftEnd y ⊆ uIcc leftEnd rightEnd := by
      rw [uIcc_of_le hy.1, uIcc_of_le ends_le]
      exact Icc_subset_Icc_right hy.2
    rw [(hw.mono hsub).integral_deriv_eq_sub]
    ring


/-- A bound on the source gives an upper bound on every physical periodic
weak solution, by testing with its positive part above that bound. -/
public theorem normalMode_upper {M : ℕ} (label : Option (Fin M)) (κ G : ℝ)
    (rhs : ℝ → ℝ) (v : PeriodicLineField ℝ)
    (hκ : 0 < κ) (hG : 0 ≤ G) (hf : ∀ x, |rhs x| ≤ G)
    (hsource : AEStronglyMeasurable rhs cellMeasure)
    (weak : ∀ w : PeriodicLineField ℝ, (∫ x, rhs x * w.value x ∂cellMeasure) =
      ∫ x, normalProfile label x * modeCross κ v.value w.value v.derivative w.derivative x ∂cellMeasure)
    {x : ℝ} (hx : x ∈ Icc leftEnd rightEnd) :
    v.value x ≤ G/κ^2 := by
  let c := G/κ^2
  let w := clippedField v c
  let q := normalProfile label
  have hw (y : ℝ) : w.value y = max (v.value y-c) 0 := rfl
  have hd : ∀ᵐ y ∂cellMeasure, w.derivative y = if c < v.value y then v.derivative y else 0 :=
    positivePart_deriv v c
  have hQ (y : ℝ) : 1 ≤ q y ∧ |q y| ≤ 2 := by
    rcases normalProfile_binary label y with h | h <;> norm_num [q,h]
  have hcc : 0 ≤ c := by unfold c; positivity
  have hkc : κ^2*c = G := by unfold c; field_simp
  let A := fun y => q y * modeCross κ v.value w.value v.derivative w.derivative y
  let R := fun y => rhs y * w.value y
  let E := fun y => κ^2*(w.value y)^2
  have hA : Integrable A cellMeasure := by
    have hD := w.derivativeL2.integrable_mul v.derivativeL2
    have hV := w.valueL2.integrable_mul v.valueL2
    have hfor : Integrable (modeCross κ v.value w.value v.derivative w.derivative) cellMeasure := by
      unfold modeCross
      simp_rw [mul_assoc]
      change Integrable ((fun y => w.derivative y*v.derivative y) +
        (fun y => κ^2*(w.value y*v.value y))) cellMeasure
      exact hD.add (hV.const_mul (κ^2))
    exact hfor.bdd_mul (c := 2) (normalProfile_integrable label).aestronglyMeasurable <|
      ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact (hQ y).2
  have hR : Integrable R cellMeasure :=
    (w.valueL2.integrable (by norm_num)).bdd_mul hsource (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hf y)
  have hE : Integrable E cellMeasure := by
    change Integrable (fun y => κ^2*(w.value y)^2) cellMeasure
    simp_rw [pow_two (w.value _)]
    exact (w.valueL2.integrable_mul w.valueL2).const_mul (κ^2)
  have hp : E ≤ᵐ[cellMeasure] (A-R) := by
    filter_upwards [hd] with y hy
    have hqn := (hQ y).1
    have hr := le_trans (le_abs_self _) (hf y)
    change κ^2*(w.value y)^2 ≤
      q y * modeCross κ v.value w.value v.derivative w.derivative y - rhs y*w.value y
    unfold modeCross
    by_cases hv : c < v.value y
    · rw [hy, ite_eq_left hv, hw, max_eq_left (sub_nonneg.mpr hv.le)]
      have hV : 0 ≤ v.value y := hcc.trans hv.le
      have hmul := mul_le_mul_of_nonneg_right hqn (show 0 ≤
        v.derivative y * v.derivative y + κ^2*(v.value y-c)*v.value y by
        exact add_nonneg (mul_self_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.le)) hV))
      have hcompare := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hv.le)
      nlinarith only [hmul, hcompare, congrArg (· * (v.value y-c)) hkc, sq_nonneg (v.derivative y)]
    · rw [hy, ite_eq_right hv, hw, max_eq_right (sub_nonpos.mpr (le_of_not_gt hv))]
      norm_num
  have hh := integral_mono_ae hE (hA.sub hR) hp
  rw [integral_sub' hA hR] at hh
  have hwk : (∫ y, R y ∂cellMeasure) = ∫ y, A y ∂cellMeasure := weak w
  rw [hwk, sub_self] at hh
  have hzero : (∫ y, E y ∂cellMeasure) = 0 :=
    le_antisymm hh (integral_nonneg fun y => by unfold E; positivity)
  have he0 : ∀ᵐ y ∂cellMeasure, E y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y => by unfold E; positivity) hE).1 hzero
  have hw0 : ∀ᵐ y ∂cellMeasure, w.value y = 0 := by
    filter_upwards [he0] with y hy
    change κ^2*(w.value y)^2 = 0 at hy
    have hh := (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ hκ.ne')
    rw [pow_two] at hh
    exact (mul_eq_zero.mp hh).elim id id
  have hC : ContinuousOn w.value (Icc leftEnd rightEnd) := by
    simpa only [uIcc_of_le ends_le] using w.absolutelyContinuous.continuousOn
  have hI : w.value x = 0 := by
    apply MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := volume)
      (a := leftEnd) (b := rightEnd) (by norm_num : leftEnd ≠ rightEnd) ?_ hC continuousOn_const hx
    unfold cellMeasure at hw0
    exact (ae_restrict_iff' measurableSet_Icc).2 <| by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hw0,
        show ∀ᵐ y : ℝ ∂volume, y ≠ leftEnd by simp [ae_iff]] with y hy hn hs
      exact hy ⟨lt_of_le_of_ne hs.1 hn.symm,hs.2⟩
  rw [hw] at hI
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hI)


/-- The pointwise magnitude of the separated affine force is bounded by
the same majorant on the marked and empty material. -/
public theorem physical_modeSource_bound {M : ℕ} (label : Option (Fin M)) (j : ℕ) (y : ℝ) :
    |modeSource (modeAlpha j) (modeBeta j) (normalProfile label) y| ≤ sourceMajorant j := by
  have hq : |normalProfile label y| ≤ 2 := by
    rcases normalProfile_binary label y with h | h <;> norm_num [h]
  have h := abs_sub_le (modeAlpha j * normalProfile label y) 0 (modeBeta j)
  simp only [sub_zero, zero_sub, abs_neg, abs_mul] at h
  exact h.trans (by
    unfold sourceMajorant
    have hm := mul_le_mul_of_nonneg_left hq (abs_nonneg (modeAlpha j))
    linarith only [hm])

/-- The actual forced periodic weak solution obeys the two-sided uniform
amplitude bound on the entire closed period. -/
public theorem normalMode_valueBound {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j)
    (v : PeriodicLineField ℝ) (weak : NormalModeEquation label j v) {y : ℝ}
    (hy : y ∈ Icc leftEnd rightEnd) :
    |v.value y| ≤ sourceMajorant j/(modeKappa j)^2 := by
  let G := sourceMajorant j
  let κ := modeKappa j
  let rhs := modeSource (modeAlpha j) (modeBeta j) (normalProfile label)
  have hG : 0 ≤ G := by unfold G sourceMajorant; positivity
  have hk : 0 < κ := (show 0 < 6 * (j : ℝ) by positivity).trans_le (kappa_lower j)
  have hi : Integrable rhs cellMeasure :=
    ((normalProfile_integrable label).const_mul (modeAlpha j)).sub (integrable_const (modeBeta j))
  have hp := normalMode_upper label κ G rhs v hk hG
    (physical_modeSource_bound label j) hi.aestronglyMeasurable weak hy
  have hn : ∀ w : PeriodicLineField ℝ, (∫ x, (-rhs x) * w.value x ∂cellMeasure) =
      ∫ x, normalProfile label x * modeCross κ v.neg.value w.value v.neg.derivative w.derivative x ∂cellMeasure := by
    intro w
    have hl : (fun x => (-rhs x) * w.value x) = fun x => -(rhs x*w.value x) := by
      funext x; ring
    have hr : (fun x => normalProfile label x * modeCross κ v.neg.value w.value v.neg.derivative w.derivative x) =
      fun x => -(normalProfile label x*modeCross κ v.value w.value v.derivative w.derivative x) := by
      funext x; simp only [PeriodicLineField.neg, modeCross]; ring
    rw [hl,hr,integral_neg,integral_neg]
    exact congrArg Neg.neg (weak w)
  have hm := normalMode_upper label κ G (fun x => -rhs x) v.neg hk hG
    (fun x => by rw [abs_neg]; exact physical_modeSource_bound label j x) hi.aestronglyMeasurable.neg hn hy
  exact abs_le.mpr ⟨neg_le.mp hm, hp⟩

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

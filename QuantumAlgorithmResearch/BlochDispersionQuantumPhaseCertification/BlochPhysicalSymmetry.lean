module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPhysical
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRaw

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Symmetry and a trial bound for the physical lowest branch
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Conjugation acts on an actual periodic line field including its
primitive derivative and seam. -/
@[expose] public noncomputable def PeriodicLineField.conjugate (u : PeriodicLineField ℂ) :
    PeriodicLineField ℂ := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  refine ⟨fun x => C (u.value x), fun x => C (u.derivative x),
    u.valueL2.continuousLinearMap_comp C, u.derivativeL2.continuousLinearMap_comp C, ?_, congrArg C u.seam⟩
  intro x hx
  have hd : IntervalIntegrable u.derivative volume (-(1/2 : ℝ)) (1/2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 (u.derivativeL2.integrable (by norm_num))
  have hi : IntervalIntegrable u.derivative volume (-(1/2 : ℝ)) x := hd.mono_set (by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)]
    exact Icc_subset_Icc_right hx.2)
  rw [C.intervalIntegral_comp_comm hi, u.primitive x hx, C.map_add]

/-- Conjugating the same physical field on both axes preserves the two
periodic slice conditions and its normalization. -/
@[expose] public noncomputable def PeriodicBlochTrial.conjugate (u : PeriodicBlochTrial) :
    PeriodicBlochTrial := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  refine ⟨fun y x => C (u.value y x), fun y x => C (u.tangent y x), fun y x => C (u.normal y x), ?_, ?_,
    u.valueL2.continuousLinearMap_comp C, u.tangentL2.continuousLinearMap_comp C,
    u.normalL2.continuousLinearMap_comp C, ?_⟩
  · filter_upwards [u.tangentSlice] with y hy
    obtain ⟨s,hv,hd⟩ := hy
    refine ⟨s.conjugate, ?_, ?_⟩
    · exact congrArg (fun f => fun x => C (f x)) hv
    · exact congrArg (fun f => fun x => C (f x)) hd
  · filter_upwards [u.normalSlice] with x hx
    obtain ⟨s,hv,hd⟩ := hx
    refine ⟨s.conjugate, ?_, ?_⟩
    · exact congrArg (fun f => fun y => C (f y)) hv
    · exact congrArg (fun f => fun y => C (f y)) hd
  · change (∫ p : ℝ × ℝ, ‖(starRingEnd ℂ) (u.value p.1 p.2)‖^2 ∂(cellMeasure.prod cellMeasure)) = 1
    simpa only [Complex.norm_conj] using u.unitMass

/-- Real conductivity and conjugation reverse the magnetic angle exactly. -/
public theorem materialBlochForm_conjugate {M : ℕ} (label : Option (Fin M)) (θ : ℝ)
    (u : PeriodicBlochTrial) :
    materialBlochForm label (-θ) u.conjugate = materialBlochForm label θ u := by
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have h (a b : ℂ) : (starRingEnd ℂ) a + ((-θ : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ) b =
      (starRingEnd ℂ) (a + (θ : ℂ) * Complex.I * b) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  change tangentialProfile p.2 * normalProfile label p.1 *
    (‖(starRingEnd ℂ) (u.tangent p.1 p.2) + ((-θ : ℝ) : ℂ) * Complex.I *
      (starRingEnd ℂ) (u.value p.1 p.2)‖^2 + ‖(starRingEnd ℂ) (u.normal p.1 p.2)‖^2) = _
  rw [h, Complex.norm_conj, Complex.norm_conj]

/-- The physical lowest eigenvalue is even by a map of actual periodic
trials, without any selection of eigenvectors. -/
public theorem materialLowest_even {M : ℕ} (label : Option (Fin M)) (θ : ℝ) :
    materialLowest label (-θ) = materialLowest label θ := by
  have : Nonempty PeriodicBlochTrial := ⟨constantBlochTrial⟩
  have oneSide (t : ℝ) : materialLowest label (-t) ≤ materialLowest label t := by
    apply le_ciInf
    intro u
    have hb : BddBelow (Set.range (materialBlochForm label (-t))) :=
      ⟨0, fun _ ⟨v, hv⟩ => hv ▸ materialBlochForm_nonneg label (-t) v⟩
    exact (ciInf_le hb u.conjugate).trans (le_of_eq (materialBlochForm_conjugate label t u))
  exact le_antisymm (oneSide θ) (by simpa only [neg_neg] using oneSide (-θ))

/-- The periodic constant trial bounds the actual lowest branch on every
angle by the required three-times-square upper bound. -/
public theorem materialLowest_upper {M : ℕ} (label : Option (Fin M)) (θ : ℝ) :
    materialLowest label θ ≤ 3 * θ^2 := by
  have hb : BddBelow (Set.range (materialBlochForm label θ)) :=
    ⟨0, fun _ ⟨u, h⟩ => h ▸ materialBlochForm_nonneg label θ u⟩
  refine (ciInf_le hb constantBlochTrial).trans ?_
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let μ := cellMeasure.prod cellMeasure
  have hmass : μ.real univ = 1 := by
    have h := constantBlochTrial.unitMass
    change (∫ p : ℝ × ℝ, ‖(1 : ℂ)‖^2 ∂μ) = 1 at h
    simpa only [norm_one, one_pow, integral_const, smul_eq_mul, mul_one] using h
  have hn : ‖(θ : ℂ) * Complex.I‖^2 = θ^2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∫ p : ℝ × ℝ, tangentialProfile p.2 * normalProfile label p.1 *
      (‖(0 : ℂ) + (θ : ℂ) * Complex.I * 1‖^2 + ‖(0 : ℂ)‖^2) ∂μ) ≤ _
  simp only [zero_add, mul_one, hn, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  rw [← show (∫ _ : ℝ × ℝ, 3 * θ^2 ∂μ) = 3 * θ^2 by rw [integral_const,hmass,one_smul]]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun p => by
      have h₁ : 0 ≤ tangentialProfile p.2 := by unfold tangentialProfile; split <;> norm_num
      exact mul_nonneg (mul_nonneg h₁ (normalProfile_nonnegative label _)) (sq_nonneg _)
  · exact integrable_const _
  · apply ae_of_all
    intro p
    have h₁ : tangentialProfile p.2 ≤ (3 : ℝ)/2 := by
      unfold tangentialProfile
      split <;> norm_num
    have h₂ : 0 ≤ normalProfile label p.1 ∧ normalProfile label p.1 ≤ 2 := by
      rcases normalProfile_binary label p.1 with h | h <;> norm_num [h]
    have hm := mul_le_mul h₁ h₂.2 h₂.1 (by norm_num : (0 : ℝ) ≤ 3/2)
    exact mul_le_mul_of_nonneg_right (hm.trans_eq (by norm_num)) (sq_nonneg _)

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

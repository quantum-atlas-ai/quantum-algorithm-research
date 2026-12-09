import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerClockSourceEntries
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockSymbol
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockStrictness
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


open MeasureTheory
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Physical time t=βu, where the stored probability is on dimensionless u. -/
noncomputable def dimerThermalTimeLaw (β : ℝ) : Measure ℝ :=
  Measure.map (fun u : ℝ => β*u) (physicalConvolvedTimeLaw β)

theorem dimerThermalTimeLaw_probability {β : ℝ} (hβ : 0<β) :
    IsProbabilityMeasure (dimerThermalTimeLaw β) := by
  let := physicalConvolvedTimeLaw_probability hβ
  unfold dimerThermalTimeLaw
  infer_instance

theorem dimerThermalTimeLaw_phase {β : ℝ} (hβ : 0<β) (J : ℝ) :
    dimerClockPhase (dimerThermalTimeLaw β) J = (fullClockSymbol β (4*J) : ℂ) := by
  unfold dimerClockPhase dimerThermalTimeLaw
  have hf : Measurable (fun u : ℝ => β*u) := (continuous_const.mul continuous_id).measurable
  have hg : Continuous (fun t : ℝ => (Circle.exp (4*J*t) : ℂ)) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  rw [← integral_bohrPhase_physicalConvolvedTimeLaw hβ]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  change Complex.exp (((4*J*(β*u):ℝ):ℂ)*Complex.I) = _
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  congr 1
  push_cast
  ring

theorem dimerColumnMatrix_phase_injective (a : ℝ) :
    Function.Injective (dimerColumnMatrix a) := by
  intro z y h
  have he := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℂ => M 4 14) h
  simp only [dimerColumnMatrix_apply] at he
  change -((4 * Real.exp (-(a^2)) * Real.cosh a : ℝ) : ℂ)*z =
    -((4 * Real.exp (-(a^2)) * Real.cosh a : ℝ) : ℂ)*y at he
  exact mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.cosh_pos _)).ne')) he

/-- With βJ nonzero, every single time differs at an actual matrix entry
from the thermal clock, while its least positive eigenvalue is exactly the same. -/
theorem dimerThermal_single_time_separates_form_gap {β J : ℝ} (hβ : 0<β) (hJ : J≠0) (t : ℝ) :
    dimerNormalizedClockMatrix (Measure.dirac t) β J ≠ dimerNormalizedClockMatrix (dimerThermalTimeLaw β) β J ∧
    sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedClockMatrix (Measure.dirac t) β J) ∧ 0<x}
    = sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedClockMatrix (dimerThermalTimeLaw β) β J) ∧ 0<x} := by
  letI := dimerThermalTimeLaw_probability hβ
  refine ⟨?_, dimerNormalizedClockMatrix_dirac_gap _ _ _ _⟩
  intro h
  have hs : ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/12:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (div_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (by norm_num)).ne'
  have he := dimerColumnMatrix_phase_injective (β*J) ((smul_right_injective _ hs) h)
  have hn := congrArg norm he
  rw [dimerThermalTimeLaw_phase hβ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (fullClockSymbol_pos_le_one β (4*J)).1] at hn
  have hd : ‖dimerClockPhase (Measure.dirac t) J‖=1 := by
    unfold dimerClockPhase
    rw [integral_dirac, Circle.norm_coe]
  rw [hd] at hn
  exact (fullClockSymbol_lt_one_of_ne hβ.ne' (mul_ne_zero (by norm_num) hJ)).ne hn.symm

/-- A literal separating coordinate in the published column-major convention.
Its multiplier is always nonzero. -/
theorem dimerNormalizedClockMatrix_entry_four_fourteen (μ : Measure ℝ) (β J : ℝ) :
    dimerNormalizedClockMatrix μ β J 4 14 = ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/12:ℝ):ℂ) *
      (-((4 * Real.exp (-((β*J)^2)) * Real.cosh (β*J) : ℝ):ℂ) * dimerClockPhase μ J) := by
  change ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/12:ℝ):ℂ) * dimerColumnMatrix (β*J) (dimerClockPhase μ J) 4 14 = _
  rw [dimerColumnMatrix_apply]
  rfl

/-- Single time t, specifically including t=0, changes the (4,14) entry.
This is stronger than an existential witness of matrix inequality. -/
theorem dimerThermal_entry_four_fourteen_ne {β J : ℝ} (hβ : 0<β) (hJ : J≠0) (t : ℝ) :
    dimerNormalizedClockMatrix (Measure.dirac t) β J 4 14 ≠
      dimerNormalizedClockMatrix (dimerThermalTimeLaw β) β J 4 14 := by
  intro he
  simp only [dimerNormalizedClockMatrix_entry_four_fourteen] at he
  have hs : ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/12:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (div_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (by norm_num)).ne'
  have hc : -((4 * Real.exp (-((β*J)^2)) * Real.cosh (β*J):ℝ):ℂ) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
      (Real.cosh_pos _)).ne'
  have hphase := mul_left_cancel₀ hc (mul_left_cancel₀ hs he)
  exact (dimerThermal_single_time_separates_form_gap hβ hJ t).1 (by
    unfold dimerNormalizedClockMatrix
    rw [hphase])

#print axioms dimerThermal_entry_four_fourteen_ne
#print axioms dimerThermal_single_time_separates_form_gap
end QuantumAlgorithmResearch.GibbsParentHamiltonian

module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCellFields
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-!

# Products of genuine one-dimensional periodic fields
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private instance : IsProbabilityMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

/-- A real continuous linear map preserves the periodic primitive
relation, including for the two real coordinates of a complex field. -/
@[expose] public noncomputable def PeriodicLineField.mapContinuous {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : PeriodicLineField E) (L : E →L[ℝ] F) : PeriodicLineField F where
  value x := L (u.value x)
  derivative x := L (u.derivative x)
  valueL2 := u.valueL2.continuousLinearMap_comp L
  derivativeL2 := u.derivativeL2.continuousLinearMap_comp L
  primitive x hx := by
    have he : (-(1/2 : ℝ)) ≤ 1/2 := by norm_num
    have hi := u.intervalIntegrable_derivative.mono_set
      (show uIcc (-(1/2 : ℝ)) x ⊆ uIcc (-(1/2 : ℝ)) (1/2) by
        rw [uIcc_of_le hx.1,uIcc_of_le he]
        exact Icc_subset_Icc_right hx.2)
    rw [L.intervalIntegral_comp_comm hi,u.primitive x hx,L.map_add]
  seam := congrArg L u.seam

/-- Products of independent square-integrable one-dimensional fields are square integrable. -/
public theorem product_memLp {f g : ℝ → ℝ} (hf : MemLp f 2 cellMeasure) (hg : MemLp g 2 cellMeasure) :
    MemLp (fun p : ℝ × ℝ => (f p.1*g p.2 : ℝ)) 2 cellProduct := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => (f p.1*g p.2 : ℝ)) cellProduct :=
    (hf.comp_fst cellMeasure).aestronglyMeasurable.mul (hg.comp_snd cellMeasure).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  simp_rw [norm_mul,mul_pow]
  exact (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
    (hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))

/-- The tensor of a normal and a tangential slice belongs to the actual
periodic domain. All three fields use the ordinary product rule. -/
@[expose] public noncomputable def tensorCellField (v u : PeriodicLineField ℝ) : PeriodicCellField := by
  refine ⟨(fun p => (v.value p.1*u.value p.2 : ℝ),
    fun p => (v.value p.1*u.derivative p.2 : ℝ),
    fun p => (v.derivative p.1*u.value p.2 : ℝ)),?_⟩
  change PeriodicCellData _
  refine ⟨?_,?_,(product_memLp v.valueL2 u.valueL2).continuousLinearMap_comp Complex.ofRealCLM,
    (product_memLp v.valueL2 u.derivativeL2).continuousLinearMap_comp Complex.ofRealCLM,
    (product_memLp v.derivativeL2 u.valueL2).continuousLinearMap_comp Complex.ofRealCLM⟩
  · refine Filter.Eventually.of_forall fun y => ⟨u.mapContinuous (v.value y • Complex.ofRealCLM),?_,?_⟩
    · funext x
      simp [PeriodicLineField.mapContinuous,Complex.real_smul]
    · funext x
      simp [PeriodicLineField.mapContinuous,Complex.real_smul]
  · refine Filter.Eventually.of_forall fun x => ⟨v.mapContinuous (u.value x • Complex.ofRealCLM),?_,?_⟩
    · funext y
      simp [PeriodicLineField.mapContinuous,Complex.real_smul,mul_comm]
    · funext y
      simp [PeriodicLineField.mapContinuous,Complex.real_smul,mul_comm]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

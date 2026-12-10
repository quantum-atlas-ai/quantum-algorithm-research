module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPeriodicFlux
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!

# The linear domain of the actual periodic slices
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The joint Lebesgue measure of the two period coordinates. -/
public noncomputable abbrev cellProduct : Measure (ℝ × ℝ) := cellMeasure.prod cellMeasure

private instance : IsProbabilityMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

private theorem lineEnds : (-(1/2 : ℝ)) ≤ 1/2 := by norm_num

private noncomputable def lineConst (c : ℂ) : PeriodicLineField ℂ where
  value := fun _ => c
  derivative := 0
  valueL2 := memLp_const c
  derivativeL2 := MemLp.zero
  primitive := by intro x hx; simp
  seam := rfl

private noncomputable def lineAdd (u v : PeriodicLineField ℂ) : PeriodicLineField ℂ where
  value := u.value+v.value
  derivative := u.derivative+v.derivative
  valueL2 := u.valueL2.add v.valueL2
  derivativeL2 := u.derivativeL2.add v.derivativeL2
  primitive := by
    intro x hx
    have h (w : PeriodicLineField ℂ) :=
      w.intervalIntegrable_derivative.mono_set (show uIcc (-(1/2 : ℝ)) x ⊆ uIcc (-(1/2 : ℝ)) (1/2) by
        rw [uIcc_of_le hx.1,uIcc_of_le lineEnds]
        exact Icc_subset_Icc_right hx.2)
    change u.value x+v.value x = (u.value (-(1/2))+v.value (-(1/2))) +
      ∫ t in (-(1/2 : ℝ))..x, u.derivative t+v.derivative t
    rw [intervalIntegral.integral_add (h u) (h v),u.primitive x hx,v.primitive x hx]
    abel
  seam := by simp only [Pi.add_apply,u.seam,v.seam]

private noncomputable def lineScale (c : ℂ) (u : PeriodicLineField ℂ) : PeriodicLineField ℂ where
  value := c • u.value
  derivative := c • u.derivative
  valueL2 := u.valueL2.const_smul c
  derivativeL2 := u.derivativeL2.const_smul c
  primitive := by
    intro x hx
    change c • u.value x = c • u.value (-(1/2)) +
      ∫ t in (-(1/2 : ℝ))..x, c • u.derivative t
    rw [intervalIntegral.integral_smul,u.primitive x hx,smul_add]
  seam := by simp only [Pi.smul_apply,u.seam]

/-- Coordinates of a physical field before imposing the periodic slice
conditions and normalizing its mass. -/
public abbrev CellFieldValues := (ℝ × ℝ → ℂ) × (ℝ × ℝ → ℂ) × (ℝ × ℝ → ℂ)

/-- The unnormalized domain uses exactly the same two periodic slice
conditions and square integrability as the physical Rayleigh problem. -/
public structure PeriodicCellData (u : CellFieldValues) : Prop where
  tangentSlice : ∀ᵐ y ∂cellMeasure, ∃ v : PeriodicLineField ℂ,
    v.value = (fun x => u.1 (y,x)) ∧ v.derivative = (fun x => u.2.1 (y,x))
  normalSlice : ∀ᵐ x ∂cellMeasure, ∃ v : PeriodicLineField ℂ,
    v.value = (fun y => u.1 (y,x)) ∧ v.derivative = (fun y => u.2.2 (y,x))
  valueL2 : MemLp u.1 2 cellProduct
  tangentL2 : MemLp u.2.1 2 cellProduct
  normalL2 : MemLp u.2.2 2 cellProduct

/-- Constants, sums and complex scalar multiples preserve the two
physical periodic primitive identities. -/
@[expose] public noncomputable def periodicCellDomain : Submodule ℂ CellFieldValues where
  carrier := {u | PeriodicCellData u}
  zero_mem' := by
    refine ⟨ae_of_all _ ?_,ae_of_all _ ?_,MemLp.zero,MemLp.zero,MemLp.zero⟩
    · exact fun y => ⟨lineConst 0,rfl,rfl⟩
    · exact fun x => ⟨lineConst 0,rfl,rfl⟩
  add_mem' := by
    intro u w hu hw
    change PeriodicCellData u at hu
    change PeriodicCellData w at hw
    refine ⟨?_,?_,hu.valueL2.add hw.valueL2,hu.tangentL2.add hw.tangentL2,hu.normalL2.add hw.normalL2⟩
    · filter_upwards [hu.tangentSlice,hw.tangentSlice] with y huy hwy
      obtain ⟨s,hs,hs'⟩ := huy
      obtain ⟨t,ht,ht'⟩ := hwy
      exact ⟨lineAdd s t,by change s.value+t.value = _; rw [hs,ht]; rfl,
        by change s.derivative+t.derivative = _; rw [hs',ht']; rfl⟩
    · filter_upwards [hu.normalSlice,hw.normalSlice] with x hux hwx
      obtain ⟨s,hs,hs'⟩ := hux
      obtain ⟨t,ht,ht'⟩ := hwx
      exact ⟨lineAdd s t,by change s.value+t.value = _; rw [hs,ht]; rfl,
        by change s.derivative+t.derivative = _; rw [hs',ht']; rfl⟩
  smul_mem' := by
    intro c u hu
    change PeriodicCellData u at hu
    refine ⟨?_,?_,hu.valueL2.const_smul c,hu.tangentL2.const_smul c,hu.normalL2.const_smul c⟩
    · filter_upwards [hu.tangentSlice] with y hy
      obtain ⟨s,hs,hd⟩ := hy
      exact ⟨lineScale c s,by change c • s.value = _; rw [hs]; rfl,
        by change c • s.derivative = _; rw [hd]; rfl⟩
    · filter_upwards [hu.normalSlice] with x hx
      obtain ⟨s,hs,hd⟩ := hx
      exact ⟨lineScale c s,by change c • s.value = _; rw [hs]; rfl,
        by change c • s.derivative = _; rw [hd]; rfl⟩

/-- A physical field before imposing unit mass. -/
public abbrev PeriodicCellField := ↥periodicCellDomain

public theorem PeriodicCellField.data (u : PeriodicCellField) : PeriodicCellData u.val :=
  u.property

/-- Insert a spatially constant periodic field. -/
@[expose] public noncomputable def constantCellField : ℂ →ₗ[ℂ] PeriodicCellField where
  toFun c := ⟨(fun _ => c,0,0),by
    refine ⟨ae_of_all _ fun _ => ⟨lineConst c,rfl,rfl⟩,ae_of_all _ fun _ => ⟨lineConst c,rfl,rfl⟩,
      memLp_const c,MemLp.zero,MemLp.zero⟩⟩
  map_add' c d := by
    apply Subtype.ext
    change (fun _ => c+d, (0 : ((ℝ × ℝ → ℂ) × (ℝ × ℝ → ℂ)))) =
      ((fun _ => c),0)+((fun _ => d),0)
    rw [Prod.mk_add_mk,zero_add]
    rfl
  map_smul' c d := by
    apply Subtype.ext
    change ((fun _ => c • d), (0 : ((ℝ × ℝ → ℂ) × (ℝ × ℝ → ℂ)))) =
      c • ((fun _ => d),0)
    rw [Prod.smul_mk,smul_zero]
    rfl

/-- Forgetting the mass normalization preserves every slice field. -/
@[expose] public noncomputable def PeriodicBlochTrial.toCellField (u : PeriodicBlochTrial) : PeriodicCellField :=
  ⟨(fun p => u.value p.1 p.2,fun p => u.tangent p.1 p.2,fun p => u.normal p.1 p.2),
    by
      change PeriodicCellData _
      exact ⟨u.tangentSlice,u.normalSlice,u.valueL2,u.tangentL2,u.normalL2⟩⟩

/-- Unit-mass field coordinates recover exactly a physical trial. -/
@[expose] public noncomputable def PeriodicCellField.trial (u : PeriodicCellField)
    (hm : (∫ p, ‖u.val.1 p‖^2 ∂cellProduct) = 1) : PeriodicBlochTrial where
  value y x := u.val.1 (y,x)
  tangent y x := u.val.2.1 (y,x)
  normal y x := u.val.2.2 (y,x)
  tangentSlice := u.data.tangentSlice
  normalSlice := u.data.normalSlice
  valueL2 := u.data.valueL2
  tangentL2 := u.data.tangentL2
  normalL2 := u.data.normalL2
  unitMass := hm

/-- Integration on the product period gives the mean of the field value. -/
@[expose] public noncomputable def cellFieldMean : PeriodicCellField →ₗ[ℂ] ℂ where
  toFun u := ∫ p, u.val.1 p ∂cellProduct
  map_add' u w := by
    change (∫ p, u.val.1 p+w.val.1 p ∂cellProduct) = _
    exact integral_add (u.data.valueL2.integrable (by norm_num)) (w.data.valueL2.integrable (by norm_num))
  map_smul' c u := by
    change (∫ p, c • u.val.1 p ∂cellProduct) = c • ∫ p, u.val.1 p ∂cellProduct
    exact integral_smul c _

public theorem cellFieldMean_constant (c : ℂ) : cellFieldMean (constantCellField c) = c := by
  change (∫ _ : ℝ × ℝ, c ∂cellProduct) = c
  simp

/-- The mean-zero subspace of the same periodic slice domain. -/
public noncomputable abbrev MeanZeroCellField := ↥cellFieldMean.ker

/-- Subtract the physical mean. -/
@[expose] public noncomputable def centerCellField (u : PeriodicCellField) : MeanZeroCellField :=
  ⟨u-constantCellField (cellFieldMean u),by
    change cellFieldMean (u-constantCellField (cellFieldMean u)) = 0
    rw [map_sub,cellFieldMean_constant,sub_self]⟩

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

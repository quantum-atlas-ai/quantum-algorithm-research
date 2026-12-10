module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCellPoincare
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

# The completed physical cell energy space
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The complex mass space of the actual product period. -/
public noncomputable abbrev CellL2 := Lp ℂ 2 cellProduct

/-- The two weighted gradient components with their square-sum norm. -/
public noncomputable abbrev CellGradientL2 := WithLp 2 (CellL2 × CellL2)

/-- Conductivity on the physical product-period coordinates. -/
@[expose] public noncomputable def cellConductivity {M : ℕ} (label : Option (Fin M)) (p : ℝ × ℝ) : ℝ :=
  tangentialProfile p.2 * normalProfile label p.1

public theorem cellConductivity_bounds {M : ℕ} (label : Option (Fin M)) (p : ℝ × ℝ) :
    1 ≤ cellConductivity label p ∧ cellConductivity label p ≤ 4 := by
  have ht : 1 ≤ tangentialProfile p.2 ∧ tangentialProfile p.2 ≤ 2 := by
    unfold tangentialProfile
    split <;> norm_num
  have hn : 1 ≤ normalProfile label p.1 ∧ normalProfile label p.1 ≤ 2 := by
    rcases normalProfile_binary label p.1 with h | h <;> norm_num [h]
  exact ⟨one_le_mul_of_one_le_of_one_le ht.1 hn.1,
    (mul_le_mul ht.2 hn.2 (by linarith only [hn.1]) (by norm_num)).trans_eq (by norm_num)⟩

public theorem cellConductivity_measurable {M : ℕ} (label : Option (Fin M)) :
    Measurable (cellConductivity label) := by
  have hp : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
  have hq : Measurable (normalProfile label) := by
    have strip_meas (l r : ℝ) : Measurable (strip l r) := measurable_const.indicator measurableSet_Ioc
    cases label with
    | none => unfold normalProfile; fun_prop
    | some i => unfold normalProfile; fun_prop
  exact (hp.comp measurable_snd).mul (hq.comp measurable_fst)

/-- Reweight a scalar L² class by a measured, pointwise bounded multiplier. -/
public noncomputable def cellL2Multiply (f : ℝ × ℝ → ℂ) (C : ℝ)
    (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ C) : CellL2 →L[ℂ] CellL2 := by
  let H : MemLp f ∞ cellProduct := memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  let B : CellL2 →ₗ[ℂ] CellL2 := {
    toFun u := (H.mul (r := 2) (Lp.memLp u)).toLp (f * (u : ℝ × ℝ → ℂ))
    map_add' u v := by
      apply Lp.ext
      filter_upwards [(H.mul (r := 2) (Lp.memLp (u+v))).coeFn_toLp, Lp.coeFn_add u v,
        Lp.coeFn_add ((H.mul (r := 2) (Lp.memLp u)).toLp (f * (u : ℝ × ℝ → ℂ)))
          ((H.mul (r := 2) (Lp.memLp v)).toLp (f * (v : ℝ × ℝ → ℂ))),
        (H.mul (r := 2) (Lp.memLp u)).coeFn_toLp,(H.mul (r := 2) (Lp.memLp v)).coeFn_toLp] with p ha hb hc hd he
      rw [ha,hc]
      simp only [Pi.add_apply,Pi.mul_apply] at hb ⊢
      rw [hb,hd,he,mul_add]
      rfl
    map_smul' c u := by
      apply Lp.ext
      filter_upwards [(H.mul (r := 2) (Lp.memLp (c • u))).coeFn_toLp,Lp.coeFn_smul c u,
        Lp.coeFn_smul c ((H.mul (r := 2) (Lp.memLp u)).toLp (f * (u : ℝ × ℝ → ℂ))),
        (H.mul (r := 2) (Lp.memLp u)).coeFn_toLp] with p ha hb hc hd
      simp only [RingHom.id_apply]
      rw [ha,hc]
      simp only [Pi.mul_apply,Pi.smul_apply] at hb ⊢
      rw [hb,hd,smul_eq_mul,smul_eq_mul]
      ac_rfl }
  refine B.mkContinuous C fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(H.mul (r := 2) (Lp.memLp u)).coeFn_toLp] with p hp
  change ‖((H.mul (r := 2) (Lp.memLp u)).toLp (f * (u : ℝ × ℝ → ℂ))) p‖ ≤ C * ‖u p‖
  rw [hp,Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

public theorem cellL2Multiply_ae (f : ℝ × ℝ → ℂ) (C : ℝ) (hf : Measurable f)
    (hb : ∀ p, ‖f p‖ ≤ C) (u : CellL2) :
    cellL2Multiply f C hf hb u =ᵐ[cellProduct] fun p => f p * u p :=
  ((memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)).mul (r := 2) (Lp.memLp u)).coeFn_toLp

public theorem cellL2Multiply_norm (f : ℝ × ℝ → ℂ) (C : ℝ) (hf : Measurable f)
    (hb : ∀ p, ‖f p‖ ≤ C) (hC : 0 ≤ C) :
    ‖cellL2Multiply f C hf hb‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [cellL2Multiply_ae f C hf hb u] with p hp
  rw [hp,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

public theorem cellL2_norm_sq (u : CellL2) : ‖u‖^2 = ∫ p, ‖u p‖^2 ∂cellProduct := by
  have h := congrArg Complex.re (L2.inner_def u u)
  change (RCLike.re (⟪u,u⟫_ℂ)) = Complex.re (∫ p, ⟪u p,u p⟫_ℂ ∂cellProduct) at h
  rw [inner_self_eq_norm_sq] at h
  have hre := integral_re (L2.integrable_inner (𝕜 := ℂ) u u)
  change (∫ p, (⟪u p,u p⟫_ℂ).re ∂cellProduct) = (∫ p, ⟪u p,u p⟫_ℂ ∂cellProduct).re at hre
  rw [h,← hre]
  apply integral_congr_ae
  exact ae_of_all _ fun p => inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- A square-integrable physical field has three linear images in the mass space. -/
public noncomputable def cellFieldLp (p : CellFieldValues →ₗ[ℂ] (ℝ × ℝ → ℂ))
    (h : ∀ u : PeriodicCellField, MemLp (p u.val) 2 cellProduct) : PeriodicCellField →ₗ[ℂ] CellL2 where
  toFun u := (h u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(h (u+v)).coeFn_toLp,(h u).coeFn_toLp,(h v).coeFn_toLp,
      Lp.coeFn_add ((h u).toLp _) ((h v).toLp _)] with x huv hu hv hadd
    rw [huv,hadd,Pi.add_apply,hu,hv]
    change p (u.val+v.val) x = _
    rw [map_add,Pi.add_apply]
  map_smul' c u := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(h (c • u)).coeFn_toLp,(h u).coeFn_toLp,
      Lp.coeFn_smul c ((h u).toLp _)] with x hcu hu hsmul
    rw [hcu,hsmul,Pi.smul_apply,hu]
    change p (c • u.val) x = _
    rw [map_smul,Pi.smul_apply]

/-- Field value and its two derivatives as elements of L². -/
public noncomputable def cellValueLp : PeriodicCellField →ₗ[ℂ] CellL2 :=
  cellFieldLp (LinearMap.fst ℂ _ _) fun u => u.data.valueL2

public noncomputable def cellTangentLp : PeriodicCellField →ₗ[ℂ] CellL2 :=
  cellFieldLp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)) fun u => u.data.tangentL2

public noncomputable def cellNormalLp : PeriodicCellField →ₗ[ℂ] CellL2 :=
  cellFieldLp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)) fun u => u.data.normalL2

public theorem cellValueLp_ae (u : PeriodicCellField) : cellValueLp u =ᵐ[cellProduct] u.val.1 :=
  u.data.valueL2.coeFn_toLp

public theorem cellTangentLp_ae (u : PeriodicCellField) : cellTangentLp u =ᵐ[cellProduct] u.val.2.1 :=
  u.data.tangentL2.coeFn_toLp

public theorem cellNormalLp_ae (u : PeriodicCellField) : cellNormalLp u =ᵐ[cellProduct] u.val.2.2 :=
  u.data.normalL2.coeFn_toLp

private theorem sqrtConductivity_bound {M : ℕ} (label : Option (Fin M)) (p : ℝ × ℝ) :
    ‖(Real.sqrt (cellConductivity label p) : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt ((cellConductivity_bounds label p).2.trans_eq (by norm_num))

/-- The square root of the physical cell conductivity as a bounded L² multiplier. -/
public noncomputable def cellSqrtConductivity {M : ℕ} (label : Option (Fin M)) : CellL2 →L[ℂ] CellL2 :=
  cellL2Multiply (fun p => (Real.sqrt (cellConductivity label p) : ℂ)) 2
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      (cellConductivity_measurable label))) (sqrtConductivity_bound label)

public theorem cellSqrtConductivity_ae {M : ℕ} (label : Option (Fin M)) (u : CellL2) :
    cellSqrtConductivity label u =ᵐ[cellProduct] fun p => (Real.sqrt (cellConductivity label p) : ℂ)*u p :=
  cellL2Multiply_ae _ _ _ _ u

/-- The actual zero-angle weighted gradient, with no change to either weak derivative. -/
@[expose] public noncomputable def cellEnergyGradient {M : ℕ} (label : Option (Fin M)) :
    MeanZeroCellField →ₗ[ℂ] CellGradientL2 :=
  (WithLp.linearEquiv 2 ℂ (CellL2 × CellL2)).symm.toLinearMap.comp
    (LinearMap.prod
      ((cellSqrtConductivity label).toLinearMap.comp (cellTangentLp.comp cellFieldMean.ker.subtype))
      ((cellSqrtConductivity label).toLinearMap.comp (cellNormalLp.comp cellFieldMean.ker.subtype)))

/-- The squared norm of the gradient is the physical energy on the original cell. -/
public theorem cellEnergyGradient_sq {M : ℕ} (label : Option (Fin M)) (u : MeanZeroCellField) :
    ‖cellEnergyGradient label u‖^2 = ∫ p, cellConductivity label p *
      (‖u.val.val.2.1 p‖^2+‖u.val.val.2.2 p‖^2) ∂cellProduct := by
  let T := cellSqrtConductivity label (cellTangentLp u.val)
  let N := cellSqrtConductivity label (cellNormalLp u.val)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖T‖^2+‖N‖^2 = _
  rw [cellL2_norm_sq,cellL2_norm_sq,← integral_add ((Lp.memLp T).integrable_norm_pow (by decide))
    ((Lp.memLp N).integrable_norm_pow (by decide))]
  apply integral_congr_ae
  filter_upwards [cellSqrtConductivity_ae label (cellTangentLp u.val),
    cellSqrtConductivity_ae label (cellNormalLp u.val),cellTangentLp_ae u.val,cellNormalLp_ae u.val]
    with p ht hn hu hv
  change ‖T p‖^2+‖N p‖^2 = _
  simp only [T,N,ht,hn,hu,hv,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1).trans (cellConductivity_bounds label p).1),mul_add]

/-- The Poincaré bound controls the mass norm by the weighted gradient. -/
public theorem cellEnergy_value_bound {M : ℕ} (label : Option (Fin M)) (u : MeanZeroCellField) :
    ‖cellValueLp u.val‖ ≤ (1/6 : ℝ)*‖cellEnergyGradient label u‖ := by
  have hm : (∫ p, u.val.val.1 p ∂cellProduct) = 0 := u.property
  have hp := u.val.meanZero_poincare36 hm
  rw [← show ‖cellValueLp u.val‖^2 = ∫ p, ‖u.val.val.1 p‖^2 ∂cellProduct by
    rw [cellL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [cellValueLp_ae u.val] with p h using congrArg (fun z : ℂ => ‖z‖^2) h] at hp
  have hi : Integrable (fun p => (‖u.val.val.2.1 p‖^2+‖u.val.val.2.2 p‖^2)) cellProduct :=
    (u.val.data.tangentL2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (u.val.data.normalL2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hw : Integrable (fun p => cellConductivity label p*(‖u.val.val.2.1 p‖^2+‖u.val.val.2.2 p‖^2))
      cellProduct := by
    refine (hi.const_mul 4).mono' ((cellConductivity_measurable label).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    have hc := cellConductivity_bounds label p
    have hg : 0 ≤ ‖u.val.val.2.1 p‖^2+‖u.val.val.2.2 p‖^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith only [hc.1]) hg)]
    exact mul_le_mul_of_nonneg_right hc.2 hg
  have hg : (∫ p, (‖u.val.val.2.1 p‖^2+‖u.val.val.2.2 p‖^2) ∂cellProduct) ≤
      ‖cellEnergyGradient label u‖^2 := by
    rw [cellEnergyGradient_sq]
    exact integral_mono hi hw fun p =>
      le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) (cellConductivity_bounds label p).1
  have hs := hp.trans hg
  by_contra! hn
  have h := mul_pos (show 0 < 6*‖cellValueLp u.val‖-‖cellEnergyGradient label u‖ by linarith only [hn])
    (show 0 < 6*‖cellValueLp u.val‖+‖cellEnergyGradient label u‖ by
      linarith only [hn,norm_nonneg (cellEnergyGradient label u)])
  nlinarith only [hs,h]

/-- The closure of the true weighted mean-zero gradients is the energy Hilbert space. -/
@[expose] public noncomputable def physicalEnergySpace {M : ℕ} (label : Option (Fin M)) :
    Submodule ℂ CellGradientL2 := (cellEnergyGradient label).range.topologicalClosure

public noncomputable abbrev PhysicalEnergy {M : ℕ} (label : Option (Fin M)) := ↥(physicalEnergySpace label)

public noncomputable instance {M : ℕ} (label : Option (Fin M)) : CompleteSpace (PhysicalEnergy label) :=
  (cellEnergyGradient label).range.isClosed_topologicalClosure.completeSpace_coe

public noncomputable instance {M : ℕ} (label : Option (Fin M)) : InnerProductSpace ℝ (PhysicalEnergy label) :=
  InnerProductSpace.complexToReal

/-- The actual gradient map has dense image by construction. -/
@[expose] public noncomputable def physicalEnergyEmbed {M : ℕ} (label : Option (Fin M)) :
    MeanZeroCellField →ₗ[ℂ] PhysicalEnergy label :=
  (cellEnergyGradient label).codRestrict _ fun u =>
    Submodule.le_topologicalClosure (cellEnergyGradient label).range (LinearMap.mem_range_self _ u)

public theorem physicalEnergyEmbed_dense {M : ℕ} (label : Option (Fin M)) :
    DenseRange (physicalEnergyEmbed label) := by
  intro x
  rw [closure_subtype]
  have he : Subtype.val '' Set.range (physicalEnergyEmbed label) = Set.range (cellEnergyGradient label) := by
    ext y
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,⟨u,rfl⟩,rfl⟩
  rw [he]
  exact x.property

private noncomputable def rawMassMap : MeanZeroCellField →ₗ[ℂ] CellL2 :=
  cellValueLp.comp cellFieldMean.ker.subtype

private theorem rawMassMap_bound {M : ℕ} (label : Option (Fin M)) (u : MeanZeroCellField) :
    ‖rawMassMap u‖ ≤ (1/6 : ℝ)*‖physicalEnergyEmbed label u‖ :=
  cellEnergy_value_bound label u

private noncomputable def boundedExtension {U E F : Type*}
    [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (value : U →ₗ[ℂ] F) (gradient : U →ₗ[ℂ] E) (hd : DenseRange gradient)
    (hb : ∀ u, ‖value u‖ ≤ (1/6 : ℝ)*‖gradient u‖) :
    {g : E →L[ℂ] F // (∀ u, g (gradient u) = value u) ∧ ‖g‖ ≤ 1/6} := by
  refine ⟨value.extendOfNorm gradient, ?_, ?_⟩
  · exact LinearMap.extendOfNorm_eq hd ⟨1/6,hb⟩
  · exact LinearMap.opNorm_extendOfNorm_le hd (by norm_num) hb

private noncomputable def physicalMassExtension {M : ℕ} (label : Option (Fin M)) :
    {g : PhysicalEnergy label →L[ℂ] CellL2 //
      (∀ u : MeanZeroCellField, g (physicalEnergyEmbed label u) = rawMassMap u) ∧ ‖g‖ ≤ 1/6} := by
  refine boundedExtension (U := MeanZeroCellField) (E := PhysicalEnergy label) (F := CellL2)
    rawMassMap (physicalEnergyEmbed label) (physicalEnergyEmbed_dense label) ?_
  intro u
  exact rawMassMap_bound label u

/-- The mass map on the energy completion is the continuous extension of the actual cell value. -/
public noncomputable def physicalMassMap {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℂ] CellL2 :=
  (physicalMassExtension label).val

public theorem physicalMassMap_embed {M : ℕ} (label : Option (Fin M)) (u : MeanZeroCellField) :
    physicalMassMap label (physicalEnergyEmbed label u) = cellValueLp u.val :=
  (physicalMassExtension label).property.1 u

public theorem physicalMassMap_norm {M : ℕ} (label : Option (Fin M)) : ‖physicalMassMap label‖ ≤ 1/6 :=
  (physicalMassExtension label).property.2

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

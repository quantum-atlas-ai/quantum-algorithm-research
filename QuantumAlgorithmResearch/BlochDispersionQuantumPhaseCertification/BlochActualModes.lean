module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochModeBounds
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSeparation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Construct the uniform physical mode family
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

local notation "A" => (-(1/2 : ℝ))
local notation "B" => ((1/2 : ℝ))

private instance : IsFiniteMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- Use the continuous representative on the closed period and set its
exterior extension to zero. Modify a derivative on its exceptional null set
so its pointwise bound is valid on the entire real line. -/
@[expose] public noncomputable def boundedLineField (v : PeriodicLineField ℝ) (C : ℝ)
    (hD : ∀ᵐ y ∂cellMeasure, |v.derivative y| ≤ C) : PeriodicLineField ℝ := by
  let f := (Icc A B).indicator v.value
  let d := fun y => if |v.derivative y| ≤ C then v.derivative y else 0
  have hf (y : ℝ) (hy : y ∈ Icc A B) : f y = v.value y := indicator_of_mem hy _
  have hfa : f =ᵐ[cellMeasure] v.value := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact .of_forall fun y hy => hf y (Ioc_subset_Icc_self hy)
  have hda : d =ᵐ[cellMeasure] v.derivative := hD.mono fun _ hy => ite_eq_left hy
  have hab : A ≤ B := by norm_num
  have hA : A ∈ Icc A B := ⟨le_rfl,hab⟩
  have hB : B ∈ Icc A B := ⟨hab,le_rfl⟩
  refine ⟨f,d,MemLp.ae_eq hfa.symm v.valueL2, MemLp.ae_eq hda.symm v.derivativeL2,?_,?_⟩
  · intro x hx
    rw [hf x hx, hf A hA, v.primitive x hx]
    congr 1
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) hda.symm)
  · rw [hf A hA, hf B hB, v.seam]

/-- The bounded representatives agree almost everywhere with the original
physical field and derivative. -/
public theorem boundedLineField_ae {v : PeriodicLineField ℝ} {C : ℝ}
    (hD : ∀ᵐ y ∂cellMeasure, |v.derivative y| ≤ C) :
    (boundedLineField v C hD).value =ᵐ[cellMeasure] v.value ∧
      (boundedLineField v C hD).derivative =ᵐ[cellMeasure] v.derivative := by
  constructor
  · apply (ae_restrict_iff' measurableSet_Ioc).2
    exact .of_forall fun y hy => indicator_of_mem (Ioc_subset_Icc_self hy) _
  · exact hD.mono fun _ hy => ite_eq_left hy

/-- A redefinition of the representatives on null sets leaves the normal
weak equation unchanged. -/
public theorem normalMode_bound_representative {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (v : PeriodicLineField ℝ) (C : ℝ) (hD : ∀ᵐ y ∂cellMeasure, |v.derivative y| ≤ C)
    (weak : NormalModeEquation label j v) : NormalModeEquation label j (boundedLineField v C hD) := by
  intro test
  rw [weak test]
  obtain ⟨hv,hd⟩ := boundedLineField_ae hD
  apply integral_congr_ae
  filter_upwards [hv,hd] with y h₁ h₂
  unfold modeCross
  rw [h₁,h₂]

/-- The public piecewise solve, with bounded representatives on the whole
real line. -/
@[expose] public noncomputable def actualNormalField {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j) :
    PeriodicLineField ℝ :=
  let S := constructNormalMode label j hj
  boundedLineField S.field (7*sourceMajorant j/modeKappa j) (constructedDerivative_bound label j hj S)

/-- The bounded actual solution satisfies every periodic weak test. -/
public theorem actualNormalField_weak {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j) :
    NormalModeEquation label j (actualNormalField label j hj) :=
  normalMode_bound_representative label j _ _ (constructedDerivative_bound label j hj
    (constructNormalMode label j hj)) (constructNormalMode_weak label j hj)

/-- The actual amplitude and derivative bounds hold for the chosen
representatives at every real coordinate. -/
public theorem actualNormalField_bounds {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j) (x : ℝ) :
    |(actualNormalField label j hj).value x| ≤ sourceMajorant j/(modeKappa j)^2 ∧
    |(actualNormalField label j hj).derivative x| ≤ 7*sourceMajorant j/modeKappa j := by
  have hκ : 0 < modeKappa j := (show 0 < 6 * (j : ℝ) by positivity).trans_le (kappa_lower j)
  have hG : 0 ≤ sourceMajorant j := by unfold sourceMajorant; positivity
  constructor
  · change |(Icc A B).indicator (constructNormalMode label j hj).field.value x| ≤ _
    by_cases hx : x ∈ Icc A B
    · rw [indicator_of_mem hx]
      exact normalMode_valueBound label j hj _ (constructNormalMode_weak label j hj) hx
    · rw [indicator_of_notMem hx, abs_zero]; positivity
  · change |if |(constructNormalMode label j hj).field.derivative x| ≤
      7*sourceMajorant j/modeKappa j then (constructNormalMode label j hj).field.derivative x else 0| ≤ _
    split
    · assumption
    · rw [abs_zero]; positivity

/-- Affine physical forcing against any periodic energy test is integrable. -/
public theorem affineSource_integrable {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (v : PeriodicLineField ℝ) :
    Integrable (fun y => modeSource (modeAlpha j) (modeBeta j) (normalProfile label) y * v.value y) cellMeasure := by
  have h : Integrable (modeSource (modeAlpha j) (modeBeta j) (normalProfile label)) cellMeasure :=
    ((normalProfile_integrable label).const_mul (modeAlpha j)).sub (integrable_const _)
  exact (v.valueL2.integrable (by norm_num)).bdd_mul h.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact physical_modeSource_bound label j y)

/-- The material generates both sides of the cross-tested mode pair. -/
@[expose] public noncomputable def actualSeparatedMode {M : ℕ} (i : Fin M) (j : ℕ)
    (hj : 0 < j) : SeparatedMode i j := by
  let u := actualNormalField (none : Option (Fin M)) j hj
  let v := actualNormalField (some i) j hj
  refine ⟨u.value,v.value,u.derivative,v.derivative,u,v,rfl,rfl,rfl,rfl,
    actualNormalField_weak none j hj, actualNormalField_weak (some i) j hj,?_,
    modeCross_integrable none j u v, modeCross_integrable (some i) j u v,?_,?_⟩
  · intro q w hq hw
    rcases hq with rfl | rfl <;> rcases hw with rfl | rfl
    · exact affineSource_integrable none j u
    · exact affineSource_integrable none j v
    · exact affineSource_integrable (some i) j u
    · exact affineSource_integrable (some i) j v
  · exact fun x => ⟨(actualNormalField_bounds none j hj x).1, (actualNormalField_bounds (some i) j hj x).1⟩
  · exact fun x => ⟨(actualNormalField_bounds none j hj x).2, (actualNormalField_bounds (some i) j hj x).2⟩

/-- The promised material family supplies every mode in the certificate.
The empty mode at index zero is unused. -/
@[expose] public noncomputable def actualPhysicalModeFamily (M : ℕ) : PhysicalModeFamily M :=
  { emptyMode := fun j => if hj : 0 < j then actualNormalField (none : Option (Fin M)) j hj else periodicConstant 0
    emptyWeak := fun j hj => by simpa only [dite_eq_left hj] using actualNormalField_weak (none : Option (Fin M)) j hj
    separated := actualSeparatedMode
    sameEmpty := fun i j hj => by simp only [dite_eq_left hj, actualSeparatedMode] }

/-- The physical tangential factor is nonzero on every odd mode. -/
public theorem modeFactor_odd_ne_zero {j : ℕ} (hj : Odd j) : modeFactor j ≠ 0 := by
  obtain ⟨n, rfl⟩ := hj
  have ha : modeKappa (2*n+1)/4 = Real.pi/2 + (n : ℝ)*Real.pi := by
    unfold modeKappa
    push_cast
    ring
  rw [modeFactor,ha,Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,mul_one]
  exact mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num))

/-- On either physical profile the constant test sees nonzero forcing
for every odd mode. A zero-valued field cannot satisfy its weak equation,
even when the caller supplies arbitrary derivative data. -/
public theorem oddMode_zero_rejected {M : ℕ} (label : Option (Fin M)) {j : ℕ} (hj : Odd j)
    (v : PeriodicLineField ℝ) (hv : v.value = fun _ => 0) :
    ¬ NormalModeEquation label j v := by
  have hp : 0 < j := by obtain ⟨n,rfl⟩ := hj; omega
  have hk : modeKappa j ≠ 0 := ne_of_gt ((show 0 < 6*(j : ℝ) by positivity).trans_le (kappa_lower j))
  have hmass : cellMeasure.real Set.univ = 1 := by
    rw [Measure.real,cellMeasure,Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num
  have hsrc : modeEnergy (modeAlpha j) (modeBeta j) (normalProfile label) (fun _ => 1) =
      (6/8193 : ℝ)*modeFactor j/modeKappa j := by
    unfold modeEnergy
    simp only [modeSource,mul_one]
    rw [integral_sub ((normalProfile_integrable label).const_mul _) (integrable_const _),
      integral_const_mul,normalProfile_integral,integral_const,hmass,one_smul]
    unfold modeAlpha modeBeta
    ring
  intro weak
  have h := weak (periodicConstant 1)
  change modeEnergy (modeAlpha j) (modeBeta j) (normalProfile label) (fun _ => 1) =
    ∫ y, normalProfile label y * modeCross (modeKappa j)
      v.value (fun _ => 1) v.derivative (fun _ => 0) y ∂cellMeasure at h
  simp only [modeCross,hv,zero_mul,mul_zero,add_zero,integral_zero,hsrc] at h
  exact div_ne_zero (mul_ne_zero (by norm_num) (modeFactor_odd_ne_zero hj)) hk h

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

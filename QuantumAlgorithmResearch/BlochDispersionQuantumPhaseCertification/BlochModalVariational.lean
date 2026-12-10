module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPhysical
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRaw

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Variational modal energies fixed by the coefficient
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Bilinear normal form on the periodic test space of a given material. -/
@[expose] public noncomputable def normalModeForm {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (u v : PeriodicLineField ℝ) : ℝ :=
  ∫ y, normalProfile label y * modeCross (modeKappa j) u.value v.value u.derivative v.derivative y ∂cellMeasure

/-- The normal source paired with a periodic trial. -/
@[expose] public noncomputable def normalModeRhs {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (u : PeriodicLineField ℝ) : ℝ :=
  modeEnergy (modeAlpha j) (modeBeta j) (normalProfile label) u.value

/-- The energy of a single positive mode as a variational supremum. This is
a function of the material even before any weak solution is specified. -/
@[expose] public noncomputable def normalModeVariational {M : ℕ} (label : Option (Fin M)) (j : ℕ) : ℝ :=
  ⨆ u : PeriodicLineField ℝ, 2 * normalModeRhs label j u - normalModeForm label j u u

/-- The absolute energy corresponding to the continuous separated forms. -/
@[expose] public noncomputable def materialModalEnergy {M : ℕ} (label : Option (Fin M)) : ℝ :=
  zeroModeEnergy label + ∑' j : ℕ, if 0 < j then normalModeVariational label j else 0

/-- The canonical difference in mode zero or one positive mode. -/
@[expose] public noncomputable def materialModeDifference {M : ℕ} (i : Fin M) (j : ℕ) : ℝ :=
  if 0 < j then normalModeVariational (some i) j - normalModeVariational (none : Option (Fin M)) j
  else zeroModeEnergy (some i) - zeroModeEnergy (none : Option (Fin M))

/-- The interval generator targets the absolute empty baseline plus the
first five canonical mode differences. -/
@[expose] public noncomputable def materialModalCutoff {M : ℕ} (label : Option (Fin M)) : ℝ :=
  match label with
  | none => materialModalEnergy (none : Option (Fin M))
  | some i => materialModalEnergy (none : Option (Fin M)) +
      ∑ j ∈ Finset.range 5, materialModeDifference i j


/-- Products of the two periodic test fields have integrable weighted
energy densities by the L² hypotheses and bounded conductivity. -/
public theorem modeCross_integrable {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (u v : PeriodicLineField ℝ) :
    Integrable (fun y => normalProfile label y *
      modeCross (modeKappa j) u.value v.value u.derivative v.derivative y) cellMeasure := by
  have hd : Integrable (fun y => v.derivative y * u.derivative y) cellMeasure :=
    v.derivativeL2.integrable_mul u.derivativeL2
  have hv : Integrable (fun y => v.value y * u.value y) cellMeasure :=
    v.valueL2.integrable_mul u.valueL2
  have hbase : Integrable (modeCross (modeKappa j) u.value v.value u.derivative v.derivative)
      cellMeasure := by
    unfold modeCross
    simp_rw [mul_assoc]
    change Integrable ((fun y => v.derivative y * u.derivative y) +
      (fun y => (modeKappa j)^2 * (v.value y * u.value y))) cellMeasure
    exact hd.add (hv.const_mul ((modeKappa j)^2))
  exact hbase.bdd_mul (c := 2) (normalProfile_integrable label).aestronglyMeasurable <|
    ae_of_all _ fun y => by
      rcases normalProfile_binary label y with h | h <;> norm_num [h]

/-- Expanding the square of the difference in the physical bilinear form
gives nonnegative energy. -/
private theorem normalModeForm_difference_nonneg {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (u v : PeriodicLineField ℝ) :
    0 ≤ normalModeForm label j u u - 2 * normalModeForm label j v u + normalModeForm label j v v := by
  have Iu := modeCross_integrable label j u u
  have Iuv := (modeCross_integrable label j v u).const_mul 2
  have Iv := modeCross_integrable label j v v
  unfold normalModeForm
  rw [← integral_const_mul, ← integral_sub' Iu Iuv, ← integral_add' (Iu.sub Iuv) Iv]
  apply integral_nonneg
  intro y
  change 0 ≤ normalProfile label y * modeCross (modeKappa j) u.value u.value u.derivative u.derivative y -
    2 * (normalProfile label y * modeCross (modeKappa j) v.value u.value v.derivative u.derivative y) +
    normalProfile label y * modeCross (modeKappa j) v.value v.value v.derivative v.derivative y
  unfold modeCross
  calc
    _ ≤ normalProfile label y * ((u.derivative y - v.derivative y)^2 +
      (modeKappa j)^2 * (u.value y - v.value y)^2) := by
        exact mul_nonneg (normalProfile_nonnegative label y) (by positivity)
    _ = _ := by ring

/-- A genuine periodic weak solution attains the fixed modal supremum. This
identity rules out changing the energy by substituting compatible witnesses. -/
public theorem normalModeVariational_eq_weak {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (v : PeriodicLineField ℝ) (weak : NormalModeEquation label j v) :
    normalModeVariational label j = normalModeRhs label j v := by
  have he : ∀ u, normalModeRhs label j u = normalModeForm label j v u := weak
  have hle (u : PeriodicLineField ℝ) :
      2 * normalModeRhs label j u - normalModeForm label j u u ≤ normalModeRhs label j v := by
    rw [he u, he v]
    linarith only [normalModeForm_difference_nonneg label j u v]
  have hb : BddAbove (Set.range (fun u : PeriodicLineField ℝ =>
      2 * normalModeRhs label j u - normalModeForm label j u u)) :=
    ⟨normalModeRhs label j v, by rintro _ ⟨u, rfl⟩; exact hle u⟩
  have : Nonempty (PeriodicLineField ℝ) := ⟨v⟩
  apply le_antisymm (ciSup_le hle)
  have hv := le_ciSup hb v
  rw [← he v] at hv
  linarith only [hv]


/-- A positive-mode variational problem is bounded above by its affine
source majorant, using the pointwise square completion. -/
private theorem normalModeTrial_le {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j)
    (u : PeriodicLineField ℝ) :
    2 * normalModeRhs label j u - normalModeForm label j u u ≤
      (sourceMajorant j)^2 / (modeKappa j)^2 := by
  let κ := modeKappa j
  let G := sourceMajorant j
  let rhs := modeSource (modeAlpha j) (modeBeta j) (normalProfile label)
  have hk : 0 < κ := (show 0 < 6 * (j : ℝ) by positivity).trans_le (kappa_lower j)
  have hkk : 0 < κ^2 := by positivity
  have hf (y : ℝ) : |rhs y| ≤ G := by
    have hq : |normalProfile label y| ≤ 2 := by
      rcases normalProfile_binary label y with h | h <;> norm_num [h]
    have ht := abs_sub_le (modeAlpha j * normalProfile label y) 0 (modeBeta j)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul] at ht
    exact ht.trans (by
      unfold G sourceMajorant
      have hm := mul_le_mul_of_nonneg_left hq (abs_nonneg (modeAlpha j))
      linarith only [hm])
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  change _ ≤ G^2 / κ^2
  have hrhs : Integrable rhs cellMeasure :=
    ((normalProfile_integrable label).const_mul (modeAlpha j)).sub (integrable_const (modeBeta j))
  have hi : Integrable (fun y => rhs y * u.value y) cellMeasure :=
    (u.valueL2.integrable (by norm_num)).bdd_mul hrhs.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hf y)
  unfold normalModeRhs modeEnergy normalModeForm
  change 2 * (∫ y, rhs y * u.value y ∂cellMeasure) -
    (∫ y, normalProfile label y * modeCross κ u.value u.value u.derivative u.derivative y ∂cellMeasure) ≤ _
  rw [← integral_const_mul, ← integral_sub (hi.const_mul _) (modeCross_integrable label j u u)]
  have hmass : cellMeasure.real Set.univ = 1 := by
    rw [Measure.real, cellMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  calc
    _ ≤ ∫ _ : ℝ, G^2/κ^2 ∂cellMeasure := by
      apply integral_mono ((hi.const_mul _).sub (modeCross_integrable label j u u)) (integrable_const _)
      intro y
      change 2 * (rhs y * u.value y) -
        normalProfile label y * modeCross κ u.value u.value u.derivative u.derivative y ≤ _
      have hq : 1 ≤ normalProfile label y := by
        rcases normalProfile_binary label y with h | h <;> norm_num [h]
      have hn : κ^2 * (u.value y)^2 ≤
          normalProfile label y * modeCross κ u.value u.value u.derivative u.derivative y := by
        have hs : κ^2 * (u.value y)^2 ≤ normalProfile label y * (κ^2 * (u.value y)^2) :=
          le_mul_of_one_le_left (by positivity) hq
        have hv : 0 ≤ normalProfile label y * (u.derivative y)^2 := by
          exact mul_nonneg (by linarith only [hq]) (sq_nonneg _)
        unfold modeCross
        nlinarith only [hs,hv]
      have hsrc : (rhs y)^2 ≤ G^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
      have hcomp : 2 * (rhs y * u.value y) - κ^2 * (u.value y)^2 ≤ G^2 / κ^2 := by
        apply (le_div_iff₀ hkk).2
        nlinarith only [sq_nonneg (κ^2 * u.value y - rhs y), hsrc]
      linarith only [hcomp,hn]
    _ = _ := by rw [integral_const, hmass, one_smul]

/-- The Rayleigh supremum inherits the same upper bound as its trials. -/
public theorem normalModeVariational_upper {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j) :
    normalModeVariational label j ≤ (sourceMajorant j)^2 / (modeKappa j)^2 := by
  have : Nonempty (PeriodicLineField ℝ) := ⟨periodicConstant 0⟩
  exact ciSup_le (normalModeTrial_le label j hj)

/-- The positive-mode variational objective is bounded above. -/
public theorem normalModeVariational_bddAbove {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j) :
    BddAbove (Set.range (fun u : PeriodicLineField ℝ =>
      2 * normalModeRhs label j u - normalModeForm label j u u)) :=
  ⟨(sourceMajorant j)^2 / (modeKappa j)^2,
    by rintro _ ⟨u, rfl⟩; exact normalModeTrial_le label j hj u⟩


/-- The coefficient alone gives nonnegative variational normal-mode energy. -/
public theorem normalModeVariational_nonneg {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j) :
    0 ≤ normalModeVariational label j := by
  have h := le_ciSup (normalModeVariational_bddAbove label j hj) (periodicConstant 0)
  simpa [normalModeVariational, normalModeRhs, modeEnergy, normalModeForm, modeCross, periodicConstant] using h
/-- The individual canonical positive-mode energies admit an absolute
quartic envelope independently of the construction of the weak solutions. -/
public theorem normalModeVariational_quartic {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (hj : 0 < j) :
    |normalModeVariational label j| ≤ 912 * (1/4096 : ℝ)^2 / (j : ℝ)^4 := by
  have hb := normalModeVariational_upper label j hj
  rw [abs_of_nonneg (normalModeVariational_nonneg label j hj)]
  convert modal_quartic_from_cross j (modeKappa j) (1/4096) 1
    (sourceMajorant j) (normalModeVariational label j) hj (kappa_lower j) (by norm_num)
    (by unfold sourceMajorant; positivity) (sourceMajorant_bound j hj) ?_ using 1
  · rw [abs_of_nonneg (normalModeVariational_nonneg label j hj)]
  · ring
  · rw [abs_of_nonneg (normalModeVariational_nonneg label j hj)]
    refine hb.trans ?_
    rw [mul_div_assoc]
    nlinarith only [show 0 ≤ (sourceMajorant j)^2 / (modeKappa j)^2 by positivity]


/-- The absolute empty-cell energy is positive for the canonical modal
definition, independently of any Schur block or arbitrary baseline. -/
public theorem materialModalEnergy_empty_pos (M : ℕ) :
    0 < materialModalEnergy (none : Option (Fin M)) := by
  unfold materialModalEnergy
  apply add_pos_of_pos_of_nonneg (empty_zeroModeEnergy_pos M)
  apply tsum_nonneg
  intro j
  split
  · rename_i hj
    exact normalModeVariational_nonneg _ _ hj
  · exact le_refl 0

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

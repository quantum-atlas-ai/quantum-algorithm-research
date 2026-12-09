module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliGradient
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm

@[expose] public section

/-!
# The CKG source kernel with repeated frequencies retained

Frozen proves the strict CKG Gram kernel for distinct frequencies indexed by
`Fin m`. This module groups the complete finite frequency image, proves that
the Gram integral is unchanged, and uses that existing strict theorem. The
transport from alpha to the physical source weight W is the existing positive
frequency rescaling; it is undone only after each frequency group vanishes.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}
variable {ι : Type*} [Fintype ι]

/-- Reindexing changes neither the operator family nor its complete Gram sum. -/
theorem wplainForm_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (w : ι → ι → ℝ) (ρ : Operator D) (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => w (e a) (e b)) ρ (fun a => A (e a)) X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A X := by
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm
  calc
    _ = ∑ a : κ, ∑ b : ι, ((w (e a) b / 2 : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A (e a)) X) (parentFactor ρ (A b) X) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Fintype.sum_bijective e e.bijective _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_bijective e e.bijective _ _ (fun _ => rfl)

/-- Finite-type adapter for the pinned Frozen distinct-frequency theorem. -/
theorem ckgWplainForm_eq_zero_iff_fintype {β : ℝ} (hβ : 0 < β)
    (ν : ι → ℝ) (hν : Function.Injective ν) (ρ : Operator D)
    (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β (ν a) (ν b)) ρ A X).re = 0 ↔
      ∀ a, parentFactor ρ (A a) X = 0 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := Qatlib.Concepts.GibbsSource.CkgBounds.ckgWplainForm_eq_zero_iff hβ (fun a => ν (e.symm a))
    (hν.comp e.symm.injective) ρ (fun a => A (e.symm a)) X
  rw [wplainForm_equiv e.symm (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β (ν a) (ν b)) ρ A X] at h
  constructor
  · intro hzero a
    have ha := h.mp hzero (e a)
    simpa only [e.symm_apply_apply] using ha
  · intro hall
    exact h.mpr (fun a => hall (e.symm a))

/-- Finite-type adapter for the existing physical alpha-to-W source transport. -/
theorem ckgSourcePlainForm_eq_smulFamily_fintype (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β (ν a) (ν b)) ρ
        (fun a => (Real.exp (β * ν a / 4) : ℂ) • A a) X := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  calc
    _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ (fun a => ν (e.symm a))
        (fun a => A (e.symm a)) X :=
      (wplainForm_equiv e.symm (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν a) (ν b)) ρ A X).symm
    _ = _ := (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm_eq_smulFamily β ρ (fun a => ν (e.symm a))
      (fun a => A (e.symm a)) X).trans
        (wplainForm_equiv e.symm (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β (ν a) (ν b)) ρ
          (fun a => (Real.exp (β * ν a / 4) : ℂ) • A a) X)

theorem ckgSourcePlainForm_re_nonneg {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re := by
  rw [ckgSourcePlainForm_eq_smulFamily_fintype, Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_re_eq]
  exact div_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeightedGram_nonneg hβ ν
    (fun a => parentFactor ρ ((Real.exp (β * ν a / 4) : ℂ) • A a) X)) (by norm_num)

/-- The actual finite image, including frequency zero whenever present. -/
noncomputable def ckgFrequencySet (ν : ι → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image ν

abbrev ckgFrequencyType (ν : ι → ℝ) := {v : ℝ // v ∈ ckgFrequencySet ν}

noncomputable instance ckgFrequencyType_fintype (ν : ι → ℝ) :
    Fintype (ckgFrequencyType ν) := by
  classical
  unfold ckgFrequencyType
  infer_instance

noncomputable def ckgFrequencyOf (ν : ι → ℝ) (a : ι) : ckgFrequencyType ν :=
  ⟨ν a, by classical exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩

/-- Sum all components of one frequency; equal-frequency cross terms remain. -/
noncomputable def ckgFrequencyGroup (ν : ι → ℝ) (A : ι → Operator D)
    (v : ckgFrequencyType ν) : Operator D := by
  classical
  exact ∑ a, if ν a = (v : ℝ) then A a else 0

theorem ckgFrequencyGroup_weightedSum (ν : ι → ℝ) (A : ι → Operator D)
    (f : ℝ → ℂ) :
    (∑ v : ckgFrequencyType ν, f v • ckgFrequencyGroup ν A v) =
      ∑ a, f (ν a) • A a := by
  classical
  unfold ckgFrequencyGroup
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hmem (v : ckgFrequencyType ν) : ν a = (v : ℝ) ↔ v = ckgFrequencyOf ν a := by
    constructor
    · intro h
      exact Subtype.ext h.symm
    · intro h
      subst v
      rfl
  simp [smul_ite, hmem, ckgFrequencyOf]

theorem sum_ckgFrequencyGroup (ν : ι → ℝ) (A : ι → Operator D) :
    ∑ v : ckgFrequencyType ν, ckgFrequencyGroup ν A v = ∑ a, A a := by
  simpa only [one_smul] using ckgFrequencyGroup_weightedSum ν A (fun _ => 1)

theorem parentFactor_ckgFrequencyGroup (ν : ι → ℝ) (A : ι → Operator D)
    (ρ X : Operator D) (v : ckgFrequencyType ν) :
    parentFactor ρ (ckgFrequencyGroup ν A v) X =
      ckgFrequencyGroup ν (fun a => parentFactor ρ (A a) X) v := by
  classical
  unfold ckgFrequencyGroup
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rfl
  · exact Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero ρ X

theorem ckgFrequencyGroup_smul_frequency (ν : ι → ℝ) (A : ι → Operator D)
    (f : ℝ → ℂ) (v : ckgFrequencyType ν) :
    ckgFrequencyGroup ν (fun a => f (ν a) • A a) v =
      f v • ckgFrequencyGroup ν A v := by
  classical
  unfold ckgFrequencyGroup
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h
  · change f (ν a) • A a = f (v : ℝ) • A a
    rw [h]
  · simp

/-- Grouping the finite frequency image leaves the complete real Gram energy unchanged. -/
theorem ckgWplainForm_re_eq_grouped {β : ℝ} (hβ : 0 < β)
    (ν : ι → ℝ) (ρ : Operator D) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β (ν a) (ν b)) ρ A X).re =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b : ckgFrequencyType ν => Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β a b) ρ
        (ckgFrequencyGroup ν A) X).re := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_re_eq, Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_re_eq]
  apply congrArg (fun x : ℝ => x / 2)
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeightedGram_eq_integral hβ, Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeightedGram_eq_integral hβ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    have hsum : (∑ v : ckgFrequencyType ν, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgBump β v t : ℂ) •
        parentFactor ρ (ckgFrequencyGroup ν A v) X) =
        ∑ a, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgBump β (ν a) t : ℂ) • parentFactor ρ (A a) X := by
      simp_rw [parentFactor_ckgFrequencyGroup]
      exact ckgFrequencyGroup_weightedSum ν (fun a => parentFactor ρ (A a) X)
        (fun v => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgBump β v t : ℂ))
    dsimp only
    rw [hsum]

/-- The strict source kernel is characterized by complete equal-frequency groups. -/
theorem ckgSourcePlainForm_eq_zero_iff_frequencyGroups {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 ↔
      ∀ v : ckgFrequencyType ν, parentFactor ρ (ckgFrequencyGroup ν A v) X = 0 := by
  classical
  rw [ckgSourcePlainForm_eq_smulFamily_fintype,
    ckgWplainForm_re_eq_grouped hβ]
  rw [ckgWplainForm_eq_zero_iff_fintype hβ (fun v : ckgFrequencyType ν => (v : ℝ))
    Subtype.val_injective]
  constructor
  · intro hall v
    have h := hall v
    rw [ckgFrequencyGroup_smul_frequency ν A
      (fun r => (Real.exp (β * r / 4) : ℂ)) v, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul] at h
    have he : (Real.exp (β * (v : ℝ) / 4) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have h' := congrArg (fun M : Operator D =>
      (Real.exp (β * (v : ℝ) / 4) : ℂ)⁻¹ • M) h
    simpa only [smul_smul, inv_mul_cancel₀ he, one_smul, smul_zero] using h'
  · intro hall v
    rw [ckgFrequencyGroup_smul_frequency ν A
      (fun r => (Real.exp (β * r / 4) : ℂ)) v, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hall v, smul_zero]

/-- Zero physical CKG energy forces the unfiltered total proposal factor to vanish. -/
theorem ckgSourcePlainForm_parentFactor_sum_eq_zero {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D)
    (hzero : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0) :
    parentFactor ρ (∑ a, A a) X = 0 := by
  have hgroups := (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ ν A X).mp hzero
  rw [← sum_ckgFrequencyGroup ν A, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum]
  exact Finset.sum_eq_zero fun v _ => hgroups v

end QuantumAlgorithmResearch.GibbsParentHamiltonian

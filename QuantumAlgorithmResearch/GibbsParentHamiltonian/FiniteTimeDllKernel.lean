module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CkgSourceKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllParent
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeEvolution
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteFourierRecovery
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# Finite positive-time nodes for the plain DLL source

A strictly positive finite combination of actual phased Gaussian DLL plain
energies vanishes if and only if the CKG plain source form vanishes, once a
concrete left inverse of Bohr-phase evaluation on `ckgFrequencyType ν` is
supplied. Equal frequencies stay inside `ckgFrequencyGroup`; the inverse
recovers each whole group and then cancels the strictly positive real
Gaussian filter. No scalar-commutant, kernel, or `hcmp` hypothesis enters
this equivalence.

`physicalDllTimePlainEnergy` is the existing complete phased source. The only
new energy here is its positive finite combination `physicalDllNodeEnergy`.
For the original normalized `3n` local Pauli family the node energy has the
Gibbs square-root zero line because the existing CKG plain kernel does.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- The actual Gaussian DLL filter is a positive real at every frequency. -/
theorem dllGaussianFilter_pos (β ν : ℝ) : 0 < dllGaussianFilter β ν := by
  unfold dllGaussianFilter
  exact Real.exp_pos _

/-- Rank-one mass: the plain real part is half the squared parent factor. -/
theorem dllGaussianPlainForm_re_eq_half_hs
    {ι : Type*} [Fintype ι] (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (dllGaussianPlainForm β ρ ν A X).re =
      (1 / 2) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (parentFactor ρ (filteredBohrSum (dllGaussianFilter β) ν A) X)
        (parentFactor ρ (filteredBohrSum (dllGaussianFilter β) ν A) X)).re := by
  rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re (1 / 2) _

/-- The plain form vanishes exactly when its filtered parent factor does. -/
theorem dllGaussianPlainForm_re_eq_zero_iff_filteredParent
    {ι : Type*} [Fintype ι] (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (dllGaussianPlainForm β ρ ν A X).re = 0 ↔
      parentFactor ρ (filteredBohrSum (dllGaussianFilter β) ν A) X = 0 := by
  rw [dllGaussianPlainForm_re_eq_half_hs]
  constructor
  · intro h
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    exact Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_self_re_zero_iff ((mul_eq_zero.mp h).resolve_left hhalf)
  · intro h
    rw [h, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_zero_left, Complex.zero_re, mul_zero]

/-- Phased labels with one frequency form one coherent group. -/
theorem filteredBohrSum_bohrPhased_eq_frequencyGroup
    {ι : Type*} [Fintype ι] (q : ℝ → ℝ) (ν : ι → ℝ) (t : ℝ)
    (A : ι → Operator D) :
    filteredBohrSum q ν (bohrPhasedFamily ν t A) =
      ∑ v : ckgFrequencyType ν,
        ((q (v : ℝ) : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t) • ckgFrequencyGroup ν A v := by
  unfold filteredBohrSum bohrPhasedFamily
  simp_rw [smul_smul]
  exact (ckgFrequencyGroup_weightedSum ν A
    (fun r => (q r : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase r t)).symm

theorem parentFactor_filteredBohrPhased_eq_frequencyGroup
    {ι : Type*} [Fintype ι] (q : ℝ → ℝ) (ν : ι → ℝ) (t : ℝ)
    (ρ : Operator D) (A : ι → Operator D) (X : Operator D) :
    parentFactor ρ (filteredBohrSum q ν (bohrPhasedFamily ν t A)) X =
      ∑ v : ckgFrequencyType ν,
        ((q (v : ℝ) : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t) •
          parentFactor ρ (ckgFrequencyGroup ν A v) X := by
  rw [filteredBohrSum_bohrPhased_eq_frequencyGroup, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum]
  simp_rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul]

/-- Move the real filter onto the group after the common Bohr phase. -/
theorem parentFactor_filteredBohrPhased_eq_phaseSmul
    {ι : Type*} [Fintype ι] (β : ℝ) (ν : ι → ℝ) (t : ℝ)
    (ρ : Operator D) (A : ι → Operator D) (X : Operator D) :
    parentFactor ρ
        (filteredBohrSum (dllGaussianFilter β) ν (bohrPhasedFamily ν t A)) X =
      ∑ v : ckgFrequencyType ν, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t •
        ((dllGaussianFilter β (v : ℝ) : ℂ) •
          parentFactor ρ (ckgFrequencyGroup ν A v) X) := by
  rw [parentFactor_filteredBohrPhased_eq_frequencyGroup]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm ((dllGaussianFilter β (v : ℝ) : ℂ)) (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t), mul_smul]

/-- A zero CKG plain form kills every phased DLL plain form. -/
theorem dllGaussianPlainForm_phased_re_eq_zero_of_ckgSourcePlainForm
    {β : ℝ} (hβ : 0 < β) {ι : Type*} [Fintype ι]
    (ν : ι → ℝ) (ρ : Operator D) (A : ι → Operator D) (X : Operator D)
    (hzero : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0) (t : ℝ) :
    (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re = 0 := by
  rw [dllGaussianPlainForm_re_eq_zero_iff_filteredParent,
    parentFactor_filteredBohrPhased_eq_frequencyGroup]
  apply Finset.sum_eq_zero
  intro v _
  rw [(ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ ν A X).mp hzero v,
    smul_zero]

/-- Positive finite phased DLL samples see the same zero set as the CKG source.
`R` is a left inverse of phase evaluation on distinct frequencies. -/
theorem dllGaussianPhasedNode_re_eq_zero_iff_ckgSourcePlainForm
    {β : ℝ} (hβ : 0 < β) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ν : ι → ℝ) [DecidableEq (ckgFrequencyType ν)]
    (ρ : Operator D) (A : ι → Operator D)
    (weights times : κ → ℝ) (hw : ∀ i, 0 < weights i)
    (R : ckgFrequencyType ν → κ → ℂ)
    (hR : ∀ a b : ckgFrequencyType ν,
      ∑ i, R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (b : ℝ) (times i) = if a = b then 1 else 0)
    (X : Operator D) :
    (∑ i, weights i *
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (times i) A) X).re = 0) ↔
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 := by
  constructor
  · intro hsum
    have hpt : ∀ i,
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (times i) A) X).re = 0 := by
      have hnn : ∀ i ∈ (Finset.univ : Finset κ), 0 ≤ weights i *
          (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (times i) A) X).re :=
        fun i _ => mul_nonneg (le_of_lt (hw i))
          (dllGaussianPlainForm_re_nonneg β ρ ν _ X)
      intro i
      exact (mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i))).resolve_left
        (ne_of_gt (hw i))
    have hgroup : ∀ a : ckgFrequencyType ν,
        parentFactor ρ (ckgFrequencyGroup ν A a) X = 0 := by
      intro a
      have hsample : ∀ i, ∑ u : ckgFrequencyType ν, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (u : ℝ) (times i) •
          ((dllGaussianFilter β (u : ℝ) : ℂ) •
            parentFactor ρ (ckgFrequencyGroup ν A u) X) = 0 := by
        intro i
        rw [← parentFactor_filteredBohrPhased_eq_phaseSmul β ν (times i) ρ A X]
        exact (dllGaussianPlainForm_re_eq_zero_iff_filteredParent β ρ ν
          (bohrPhasedFamily ν (times i) A) X).mp (hpt i)
      have hrec := finiteRecovery_smul_sum
        (fun (i : κ) (u : ckgFrequencyType ν) => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (u : ℝ) (times i)) R hR
        (fun (u : ckgFrequencyType ν) => (dllGaussianFilter β (u : ℝ) : ℂ) •
          parentFactor ρ (ckgFrequencyGroup ν A u) X) a
      have hleft : ∑ i, R a i • (∑ u : ckgFrequencyType ν, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (u : ℝ) (times i) •
          ((dllGaussianFilter β (u : ℝ) : ℂ) •
            parentFactor ρ (ckgFrequencyGroup ν A u) X)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hsample i]
        exact smul_zero _
      have hc : (dllGaussianFilter β (a : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (dllGaussianFilter_pos β (a : ℝ)))
      exact (smul_eq_zero.mp (hleft.symm.trans hrec).symm).resolve_left hc
    exact (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ ν A X).mpr hgroup
  · intro hckg
    apply Finset.sum_eq_zero
    intro i _
    rw [dllGaussianPlainForm_phased_re_eq_zero_of_ckgSourcePlainForm
      hβ ν ρ A X hckg (times i), mul_zero]

/-- Positive finite combination of the existing complete phased DLL source. -/
noncomputable def physicalDllNodeEnergy {P ι : Type*} [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (weights times : ι → ℝ) (X : Operator D) : ℝ :=
  ∑ i, weights i * physicalDllTimePlainEnergy H hH β (times i) A X

theorem physicalDllNodeEnergy_nonneg {P ι : Type*} [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) (X : Operator D) :
    0 ≤ physicalDllNodeEnergy H hH β A weights times X := by
  unfold physicalDllNodeEnergy physicalDllTimePlainEnergy
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (Finset.sum_nonneg fun p _ =>
    dllGaussianPlainForm_re_nonneg β (hermGibbs H hH β)
      (hermPhysicalBohrFrequencies H hH) _ X)

/-- The same frequency left inverse serves every proposal of one Hamiltonian. -/
theorem physicalDllNodeEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero
    {P κ : Type*} [Fintype P] [Fintype κ]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (weights times : κ → ℝ) (hw : ∀ i, 0 < weights i)
    (R : ckgFrequencyType (hermPhysicalBohrFrequencies H hH) → κ → ℂ)
    [DecidableEq (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))]
    (hR : ∀ a b : ckgFrequencyType (hermPhysicalBohrFrequencies H hH),
      ∑ i, R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (b : ℝ) (times i) = if a = b then 1 else 0)
    (X : Operator D) :
    physicalDllNodeEnergy H hH β A weights times X = 0 ↔
      physicalCkgPlainEnergy H hH β A X = 0 := by
  unfold physicalDllNodeEnergy physicalDllTimePlainEnergy physicalCkgPlainEnergy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  constructor
  · intro hz
    have hnn : ∀ p ∈ (Finset.univ : Finset P), 0 ≤ ∑ i, weights i *
        (dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
          (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
            (hermPhysicalBohrFamily H hH (A p))) X).re := by
      intro p _
      exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i))
        (dllGaussianPlainForm_re_nonneg β (hermGibbs H hH β)
          (hermPhysicalBohrFrequencies H hH) _ X)
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    apply Finset.sum_eq_zero
    intro p hp
    exact (dllGaussianPhasedNode_re_eq_zero_iff_ckgSourcePlainForm hβ
      (hermPhysicalBohrFrequencies H hH) (hermGibbs H hH β)
      (hermPhysicalBohrFamily H hH (A p)) weights times hw R hR X).mp (hterms p hp)
  · intro hz
    have hnn : ∀ p ∈ (Finset.univ : Finset P),
        0 ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
          (hermPhysicalBohrFamily H hH (A p)) X).re :=
      fun p _ => ckgSourcePlainForm_re_nonneg hβ (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH) _ X
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    apply Finset.sum_eq_zero
    intro p hp
    exact (dllGaussianPhasedNode_re_eq_zero_iff_ckgSourcePlainForm hβ
      (hermPhysicalBohrFrequencies H hH) (hermGibbs H hH β)
      (hermPhysicalBohrFamily H hH (A p)) weights times hw R hR X).mpr (hterms p hp)

/-- The original normalized full Pauli node energy has the Gibbs zero line. -/
theorem physicalLocalPauliDllNodeEnergy_eq_zero_iff
    {n : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : κ → ℝ) (hw : ∀ i, 0 < weights i)
    (R : ckgFrequencyType (hermPhysicalBohrFrequencies H hH) → κ → ℂ)
    [DecidableEq (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))]
    (hR : ∀ a b : ckgFrequencyType (hermPhysicalBohrFrequencies H hH),
      ∑ i, R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (b : ℝ) (times i) = if a = b then 1 else 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    exact (physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ X).mp
      ((physicalDllNodeEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero
        H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw R hR X).mp hzero)
  · rintro ⟨c, hc⟩
    exact (physicalDllNodeEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero
      H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw R hR X).mpr
      ((physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ X).mpr ⟨c, hc⟩)

/-- A matrix outside the Gibbs line has positive node energy. -/
theorem physicalLocalPauliDllNodeEnergy_pos_off_gibbs
    {n : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : κ → ℝ) (hw : ∀ i, 0 < weights i)
    (R : ckgFrequencyType (hermPhysicalBohrFrequencies H hH) → κ → ℂ)
    [DecidableEq (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))]
    (hR : ∀ a b : ckgFrequencyType (hermPhysicalBohrFrequencies H hH),
      ∑ i, R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (b : ℝ) (times i) = if a = b then 1 else 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X := by
  have hne : physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≠ 0 := by
    intro hzero
    exact hX ((physicalLocalPauliDllNodeEnergy_eq_zero_iff
      hn H hH hβ weights times hw R hR X).mp hzero)
  exact lt_of_le_of_ne (physicalDllNodeEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    weights times (fun i => (hw i).le) X) (Ne.symm hne)



/-- An explicit positive nonaliasing step, using the actual distinct frequency image. -/
noncomputable def dllFrequencyStep {ι : Type*} [Fintype ι] (ν : ι → ℝ) : ℝ :=
  Real.pi / ((∑ v : ckgFrequencyType ν, |(v : ℝ)|) + 1)

theorem dllFrequencyStep_pos {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    0 < dllFrequencyStep ν :=
  (bohrPhase_injective_sum_abs (fun v : ckgFrequencyType ν => (v : ℝ))
    Subtype.val_injective).1

theorem dllFrequencyStep_nonalias {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    Function.Injective
      (fun v : ckgFrequencyType ν => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) (dllFrequencyStep ν)) :=
  (bohrPhase_injective_sum_abs (fun v : ckgFrequencyType ν => (v : ℝ))
    Subtype.val_injective).2

/-- The finite image has no more labels than the original complete source. -/
theorem dllFrequency_card_le {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    Fintype.card (ckgFrequencyType ν) ≤ Fintype.card ι := by
  classical
  apply Fintype.card_le_of_surjective (ckgFrequencyOf ν)
  intro v
  have hv : (v : ℝ) ∈ Finset.univ.image ν := by
    simpa only [ckgFrequencySet] using v.property
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv
  refine ⟨a, Subtype.ext ?_⟩
  change ν a = (v : ℝ)
  exact ha

/-- The actual physical frequency set is nonempty, including for a degenerate H. -/
theorem physicalDllFrequency_card_pos [NeZero D] (H : Operator D) (hH : H.IsHermitian) :
    0 < Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) := by
  letI : Nonempty (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) :=
    ⟨ckgFrequencyOf (hermPhysicalBohrFrequencies H hH) (0, 0)⟩
  exact Fintype.card_pos

/-- No more than D² nodes are required by the full-frequency construction.
This is not an n-independent or minimal node count. -/
theorem physicalDllFrequency_card_le (H : Operator D) (hH : H.IsHermitian) :
    Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) ≤ D * D := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    dllFrequency_card_le (hermPhysicalBohrFrequencies H hH)

/-- Physical Gibbs-kernel theorem on an explicit equally spaced time grid.
No left inverse, nonaliasing, kernel, or commutation hypothesis remains. -/
theorem physicalLocalPauliDllGridEnergy_eq_zero_iff
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (weights : Fin (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))) → ℝ)
    (hw : ∀ i, 0 < weights i) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights
      (fun i => (i : ℝ) * dllFrequencyStep (hermPhysicalBohrFrequencies H hH)) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  classical
  obtain ⟨R, hR⟩ := finiteFourierRecovery
    (fun v : ckgFrequencyType (hermPhysicalBohrFrequencies H hH) => (v : ℝ))
    (dllFrequencyStep (hermPhysicalBohrFrequencies H hH))
    (dllFrequencyStep_nonalias (hermPhysicalBohrFrequencies H hH))
  exact physicalLocalPauliDllNodeEnergy_eq_zero_iff hn H hH hβ weights _ hw R hR X

/-- Uniform positive weights on the actual full-frequency grid; the physical
half-time mass is already inside physicalDllTimePlainEnergy, hence weights sum to one. -/
noncomputable def physicalDllUniformGridEnergy {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (X : Operator D) : ℝ :=
  physicalDllNodeEnergy H hH β A
    (fun _ : Fin (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))) =>
      1 / (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) : ℝ))
    (fun i => (i : ℝ) * dllFrequencyStep (hermPhysicalBohrFrequencies H hH)) X

theorem physicalDllUniformGridWeights_mass [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) :
    (∑ _ : Fin (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))),
      1 / (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) : ℝ)) = 1 := by
  have hpos : (0 : ℝ) < Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) :=
    by exact_mod_cast physicalDllFrequency_card_pos H hH
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Fully specified finite positive DLL grid with the original full Pauli source. -/
theorem physicalLocalPauliDllUniformGridEnergy_eq_zero_iff
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  apply physicalLocalPauliDllGridEnergy_eq_zero_iff hn H hH hβ _ _ X
  intro i
  have hpos : (0 : ℝ) < Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) :=
    by exact_mod_cast physicalDllFrequency_card_pos H hH
  exact one_div_pos.mpr hpos

/-- Positivity off the Gibbs line, not a uniform spectral lower bound. -/
theorem physicalLocalPauliDllUniformGridEnergy_pos_off_gibbs
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hne : physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≠ 0 :=
    fun hz => hX ((physicalLocalPauliDllUniformGridEnergy_eq_zero_iff hn H hH hβ X).mp hz)
  have hnonneg : 0 ≤ physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalDllNodeEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) _ _ (fun _ => by positivity) X
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

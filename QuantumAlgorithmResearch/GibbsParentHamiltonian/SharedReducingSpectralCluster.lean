import QuantumAlgorithmResearch.GibbsParentHamiltonian.CompressedObservableTransport
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralFrame
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullMonomialPopulation
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.CenteredResidualProjection
import Qatlib.Concepts.GibbsSource.SpectralGeom.CompressedObservableTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-! Shared reducing blocks identify actual spectral clusters and their positive gaps.
Spectral cuts retain complete eigenspaces, including all repeated eigenvalues. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Coefficients in the actual complete source eigenbasis determine an operator. -/
theorem source_eq_of_eigenoperator_coefficients
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (X Y : Operator D)
    (h : ∀ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X=
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) Y) : X=Y := by
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_expansion L hL X, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_expansion L hL Y]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun c => c • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) (h i))

/-- An eigenoperator has zero coefficient at every distinct actual eigenvalue. -/
theorem source_eigenvector_coefficient_eq_zero
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (X : Operator D) (lam : ℝ) (hX : L X=(lam:ℂ) • X)
    (i : Fin D × Fin D) (hne : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠lam) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X=0 := by
  have h := hL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply, hX, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right,
    Qatlib.Concepts.GibbsSource.CkgBounds.star_ofReal] at h
  have hz : (((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-lam:ℝ):ℂ)) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X=0 := by
    rw [Complex.ofReal_sub, sub_mul, h, sub_self]
  have hn : (((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-lam:ℝ):ℂ))≠0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  exact (mul_eq_zero.mp hz).resolve_left hn

/-- A value-saturated cut fixes every eigenoperator with its selected value. -/
theorem sourceSpectralCut_fixed_of_eigenvalue
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (S : Finset (Fin D × Fin D)) (X : Operator D) (lam : ℝ)
    (hX : L X=(lam:ℂ) • X)
    (hselected : ∀ i, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i=lam → i∈S) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X=X := by
  classical
  apply source_eq_of_eigenoperator_coefficients L hL
  intro i
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_coefficient]
  by_cases hi : i∈S
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, source_eigenvector_coefficient_eq_zero L hL X lam hX i
      (fun he => hi (hselected i he))]

/-- A cut vanishes on an eigenoperator whose value is absent from the cut. -/
theorem sourceSpectralCut_zero_of_eigenvalue
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (S : Finset (Fin D × Fin D)) (X : Operator D) (lam : ℝ)
    (hX : L X=(lam:ℂ) • X)
    (hexcluded : ∀ i∈S, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠lam) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X=0 := by
  classical
  change (∑ i∈S, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)=0
  apply Finset.sum_eq_zero
  intro i hi
  rw [source_eigenvector_coefficient_eq_zero L hL X lam hX i (hexcluded i hi), zero_smul]

/-- Commutation with the parent passes to a cut containing complete eigenspaces.
The separation hypothesis rules out a partial cut through a repeated value. -/
theorem sourceSpectralCut_commute_of_separated
    (L Q : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (S : Finset (Fin D × Fin D))
    (hsep : ∀ i∈S, ∀ j, j∉S → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL j)
    (hcomm : ∀ X, L (Q X)=Q (L X)) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S (Q X)=Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X) := by
  classical
  have heigen (i : Fin D × Fin D) :
      L (Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i))=
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i:ℂ) • Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) := by
    rw [hcomm, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply, map_smul]
  have hcut (i : Fin D × Fin D) :
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S (Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i))=
        Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)) := by
    rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_eigenoperator]
    by_cases hi : i∈S
    · rw [ite_eq_left hi]
      apply sourceSpectralCut_fixed_of_eigenvalue L hL S _ _ (heigen i)
      intro j hj
      by_contra hjS
      exact hsep i hi j hjS hj.symm
    · rw [ite_eq_right hi, map_zero]
      exact sourceSpectralCut_zero_of_eigenvalue L hL S _ _ (heigen i)
        (fun j hj => hsep j hj i hi)
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_expansion L hL X]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl (fun i _ => congrArg
    (fun Y => Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X • Y) (hcut i))

/-- Positive low cuts are automatically saturated, including a repeated endpoint. -/
theorem sourcePositiveLowProjection_commute
    (L Q : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hcomm : ∀ X, L (Q X)=Q (L X)) (t : ℝ) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t (Q X)=Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X) := by
  classical
  apply sourceSpectralCut_commute_of_separated L Q hL _ _ hcomm X
  intro i hi j hj he
  apply hj
  have hm := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa only [← he] using hm⟩

/-- Absorption of self-adjoint maps is symmetric under taking adjoints. -/
theorem source_selfAdjoint_absorption_symm
    (P Q : Operator D →ₗ[ℂ] Operator D)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hQP : ∀ X, Q (P X)=P X) (X : Operator D) : P (Q X)=P X := by
  apply sub_eq_zero.mp
  have hzero (Y : Operator D) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P (Q X)-P X) Y=0 := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, hP, hP, hQ, hQP, sub_self]
  by_contra hn
  have hp := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hn
  have hz := congrArg Complex.re (hzero (P (Q X)-P X))
  norm_num only [Complex.zero_re] at hz
  linarith

private theorem shared_normSq_neg (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (-X) (-X)).re=(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_neg, neg_mul_neg]

/-- A saturated spectral cluster close to a trial range inside a reducing
block lies entirely in that block. The conclusion holds at arbitrary rank. -/
theorem source_projection_range_in_reducing_block
    (P R Q : Operator D →ₗ[ℂ] Operator D)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hRR : ∀ X, R (R X)=R X) (hQQ : ∀ X, Q (Q X)=Q X)
    (hQP : ∀ X, Q (P X)=P X) (hRQ : ∀ X, R (Q X)=Q (R X))
    {ε : ℝ} (hε : 0≤ε) (hε1 : ε<1)
    (hclose : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-R X) (P X-R X)).re≤ε^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
    (X : Operator D) : Q (R X)=R X := by
  let Y := R X-Q (R X)
  have hRY : R Y=Y := by simp only [Y, map_sub, hRQ, hRR]
  have hQY : Q Y=0 := by simp only [Y, map_sub, hQQ, sub_self]
  have hPY : P Y=0 := by
    rw [← source_selfAdjoint_absorption_symm P Q hP hQ hQP Y, hQY, map_zero]
  have hY : Y=0 := by
    by_contra hn
    have hp := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hn
    have hc := hclose Y
    rw [hPY, hRY, zero_sub, shared_normSq_neg] at hc
    have he : ε^2<1 := by nlinarith
    nlinarith
  exact (sub_eq_zero.mp hY).symm

/-- The original residual certificate places the complete selected cluster
inside the reducing block containing the actual trial range. -/
theorem source_centeredResidual_reducing_block
    (L P Q : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hPP : ∀ X, P (P X)=P X) (hQQ : ∀ X, Q (Q X)=Q X)
    (hQP : ∀ X, Q (P X)=P X) (hcomm : ∀ X, L (Q X)=Q (L X))
    (G : Operator D) (hPG : P G=0)
    (hker : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • G)
    {r : ℕ} (F : (Fin r → ℂ) →ₗ[ℂ] Operator D) (hF : Function.Injective F)
    (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin D × Fin D)) (hcount : S.card=r)
    (hsaturated : ∀ i∈S, ∀ j, j∉S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL j)
    {c ρ d : ℝ} (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i∉S → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      d^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-c)^2)
    (hres : ∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-(c:ℂ) • F v)
      (L (F v)-(c:ℂ) • F v)).re≤ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (X : Operator D) : Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X :=
  source_projection_range_in_reducing_block P (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S) Q hP hQ
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_idempotent L hL S) hQQ hQP
    (sourceSpectralCut_commute_of_separated L Q hL S hsaturated hcomm)
    (div_nonneg hρ hd.le) ((div_lt_one hd).mpr hsmall)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate
      L P hL hP hPP G hPG hker F hF hspan S hcount hρ hd hsmall hsep hres) X


/-- On a shared block, a complete matching spectral cut absorbs each selected
eigenoperator of the other parent. -/
theorem source_spectralCut_absorption_of_sharedBlock
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M)
    (S T : Finset (Fin D × Fin D))
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
    (hagree : ∀ X, L (Q X)=M (Q X))
    (hmatch : ∀ i∈S, ∀ j,
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM j=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i → j∈T)
    (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X := by
  classical
  change Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T
    (∑ i∈S, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  congr 1
  have hQi := hQL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_eigenoperator, ite_eq_left hi] at hQi
  have he := hagree (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)
  rw [hQi] at he
  apply sourceSpectralCut_fixed_of_eigenvalue M hM T _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i)
    (he.symm.trans (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i))
  exact hmatch i hi

/-- Two saturated clusters selected by the same value predicate coincide
when both lie in a block on which the actual parents agree. -/
theorem source_sharedBlock_spectralCut_eq
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M)
    (S T : Finset (Fin D × Fin D)) (p : ℝ → Prop)
    (hS : ∀ i, i∈S ↔ p (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i))
    (hT : ∀ i, i∈T ↔ p (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM i))
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
    (hQM : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T X)
    (hagree : ∀ X, L (Q X)=M (Q X)) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T ∧
      L.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S)=M.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T) := by
  have hML := source_spectralCut_absorption_of_sharedBlock L M Q hL hM S T hQL hagree
    (fun i hi j he => (hT j).mpr (by rw [he]; exact (hS i).mp hi))
  have hLM := source_spectralCut_absorption_of_sharedBlock M L Q hM hL T S hQM
    (fun X => (hagree X).symm)
    (fun i hi j he => (hS j).mpr (by rw [he]; exact (hT i).mp hi))
  have heq : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T := by
    ext X i j
    have h := source_selfAdjoint_absorption_symm
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut M hM T)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint L hL S) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint M hM T) hML X
    exact congrFun (congrFun (h.symm.trans (hLM X)) i) j
  refine ⟨heq, ?_⟩
  apply LinearMap.ext
  intro X
  have h := hagree (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
  rw [hQL] at h
  simpa only [LinearMap.comp_apply, ← heq] using h

/-- The entire positive low cluster, with every degeneracy retained, is
identical across the shared block. -/
theorem source_sharedBlock_positiveLow_eq
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M) (t : ℝ)
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)
    (hQM : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)
    (hagree : ∀ X, L (Q X)=M (Q X)) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t ∧
      L.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t)=M.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t) := by
  apply source_sharedBlock_spectralCut_eq L M Q hL hM
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t)
    (fun lam => 0<lam ∧ lam≤t) _ _ hQL hQM hagree
  · intro i
    simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes]
  · intro i
    simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes]

/-- Every genuine nonzero eigenoperator has its value in the actual complete list. -/
theorem source_eigenvalue_attained_of_eigenvector
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (X : Operator D) (hX : X≠0) (lam : ℝ) (he : L X=(lam:ℂ) • X) :
    ∃ i : Fin D × Fin D, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i=lam := by
  classical
  by_contra h
  have hc (i : Fin D × Fin D) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X=0 :=
    source_eigenvector_coefficient_eq_zero L hL X lam he i (fun hi => h ⟨i, hi⟩)
  have hn := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hX
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.source_hsNormSq_eq_sum_coefficients L hL] at hn
  simp only [hc, Complex.normSq_zero, Finset.sum_const_zero] at hn
  exact (lt_irrefl 0) hn

theorem sourcePositiveGap_le_of_eigenvector
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (X : Operator D) (hX : X≠0) (lam : ℝ) (hlam : 0<lam)
    (he : L X=(lam:ℂ) • X) : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL≤lam := by
  obtain ⟨i, hi⟩ := source_eigenvalue_attained_of_eigenvector L hL X hX lam he
  have hp : 0<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i := by simpa only [hi] using hlam
  simpa only [hi] using Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_le_eigenvalue L hL i hp

/-- A nonempty actual positive low cut contains a minimizer of the full
positive spectrum, independently of all higher eigenvalues. -/
theorem sourcePositiveGap_low_attained
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (t : ℝ)
    (hne : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).Nonempty) :
    ∃ i∈Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL := by
  obtain ⟨j, hj⟩ := hne
  have hjp := (Finset.mem_filter.mp hj).2
  have hspec : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum L hL).Nonempty :=
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff L hL).mpr ⟨j, hjp.1⟩
  have ht : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL≤t :=
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_le_eigenvalue L hL j hjp.1).trans hjp.2
  obtain ⟨i, hi, he⟩ := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained L hL hspec
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, by simpa only [he] using ht⟩, he⟩

/-- The first positive eigenvalue of one parent is an actual eigenvalue of
the other once its low cut lies inside their shared block. -/
theorem sourcePositiveGap_le_of_shared_low
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M) (t : ℝ)
    (hne : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).Nonempty)
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)
    (hagree : ∀ X, L (Q X)=M (Q X)) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM≤Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL := by
  obtain ⟨i, hi, he⟩ := sourcePositiveGap_low_attained L hL t hne
  have hQi := hQL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_eigenoperator, ite_eq_left hi] at hQi
  have heig := hagree (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)
  rw [hQi] at heig
  have hp : 0<Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL := by
    simpa only [he] using (Finset.mem_filter.mp hi).2.1
  apply sourcePositiveGap_le_of_eigenvector M hM (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hL i) _ hp
  rw [← heig, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply, he]

theorem source_sharedBlock_positiveGap_eq
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M) (t : ℝ)
    (hneL : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).Nonempty)
    (hneM : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t).Nonempty)
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)
    (hQM : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)
    (hagree : ∀ X, L (Q X)=M (Q X)) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM :=
  le_antisymm (sourcePositiveGap_le_of_shared_low M L Q hM hL t hneM hQM
    (fun X => (hagree X).symm))
    (sourcePositiveGap_le_of_shared_low L M Q hL hM t hneL hQL hagree)

/-- A rank-one positive low cut is precisely the complete first-positive
spectral projection, including the full multiplicity of its value. -/
theorem sourcePositiveLowProjection_eq_gap_of_card_one
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (t : ℝ)
    (hcard : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).card=1) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL) := by
  classical
  obtain ⟨j, hS⟩ := Finset.card_eq_one.mp hcard
  have hj : j∈Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t := by rw [hS]; simp
  obtain ⟨i, hi, he⟩ := sourcePositiveGap_low_attained L hL t ⟨j, hj⟩
  have hij : i=j := by simpa only [hS, Finset.mem_singleton] using hi
  rw [hij] at he
  have ht : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL≤t := by
    rw [← he]
    exact (Finset.mem_filter.mp hj).2.2
  have hsets : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL) := by
    ext k
    constructor
    · intro hk
      have hkj : k=j := by simpa only [hS, Finset.mem_singleton] using hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (Finset.mem_filter.mp hj).2.1, he.le⟩
    · intro hk
      obtain ⟨_, hp, hle⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp, hle.trans ht⟩
  exact congrArg (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL) hsets

/-- Shared-block rank-one low clusters identify both genuine gaps and
the complete associated slow projections. -/
theorem source_sharedBlock_rankOne_gap_and_projection
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M) (t : ℝ)
    (hcardL : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).card=1)
    (hcardM : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t).card=1)
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)
    (hQM : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)
    (hagree : ∀ X, L (Q X)=M (Q X)) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM ∧
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM) := by
  have hneL : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).Nonempty := Finset.card_pos.mp (by omega)
  have hneM : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨source_sharedBlock_positiveGap_eq L M Q hL hM t hneL hneM hQL hQM hagree, ?_⟩
  rw [← sourcePositiveLowProjection_eq_gap_of_card_one L hL t hcardL,
    ← sourcePositiveLowProjection_eq_gap_of_card_one M hM t hcardM]
  exact (source_sharedBlock_positiveLow_eq L M Q hL hM t hQL hQM hagree).1


/-- A positive low cutoff supplies saturation automatically. -/
theorem source_centeredResidual_positiveLow_reducing_block
    (L P Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hPP : ∀ X, P (P X)=P X) (hQQ : ∀ X, Q (Q X)=Q X)
    (hQP : ∀ X, Q (P X)=P X) (hcomm : ∀ X, L (Q X)=Q (L X))
    (G : Operator D) (hPG : P G=0)
    (hker : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • G)
    {r : ℕ} (F : (Fin r → ℂ) →ₗ[ℂ] Operator D) (hF : Function.Injective F)
    (hspan : LinearMap.range F=LinearMap.range P)
    (t : ℝ) (hcount : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).card=r)
    {c ρ d : ℝ} (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      d^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-c)^2)
    (hres : ∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-(c:ℂ) • F v)
      (L (F v)-(c:ℂ) • F v)).re≤ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (X : Operator D) :
    Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X := by
  classical
  apply source_centeredResidual_reducing_block L P Q hL hP hQ hPP hQQ hQP hcomm
    G hPG hker F hF hspan _ hcount _ hρ hd hsmall hsep hres X
  intro i hi j hj he
  apply hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
    simpa only [← he] using (Finset.mem_filter.mp hi).2⟩

/-- Centered residuals on one arbitrary complex trial frame identify two
actual positive low clusters inside a shared reducing block. The exterior
separation and both spectral counts refer to the original parents. -/
theorem source_centeredResidual_shared_positiveLow
    (L M P Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hPP : ∀ X, P (P X)=P X) (hQQ : ∀ X, Q (Q X)=Q X)
    (hQP : ∀ X, Q (P X)=P X)
    (hcommL : ∀ X, L (Q X)=Q (L X)) (hcommM : ∀ X, M (Q X)=Q (M X))
    (hagree : ∀ X, L (Q X)=M (Q X))
    (G : Operator D) (hPG : P G=0)
    (hkerL : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • G)
    (hkerM : ∀ Z, M Z=0 → ∃ a : ℂ, Z=a • G)
    {r : ℕ} (hr : 0<r) (F : (Fin r → ℂ) →ₗ[ℂ] Operator D)
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (t : ℝ) (hcountL : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).card=r)
    (hcountM : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t).card=r)
    {cL ρL dL cM ρM dM : ℝ}
    (hρL : 0≤ρL) (hdL : 0<dL) (hsmallL : ρL<dL)
    (hρM : 0≤ρM) (hdM : 0<dM) (hsmallM : ρM<dM)
    (hsepL : ∀ i, i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      dL^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-cL)^2)
    (hsepM : ∀ i, i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM i≠0 →
      dM^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM i-cM)^2)
    (hresL : ∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-(cL:ℂ) • F v)
      (L (F v)-(cL:ℂ) • F v)).re≤ρL^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (hresM : ∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (M (F v)-(cM:ℂ) • F v)
      (M (F v)-(cM:ℂ) • F v)).re≤ρM^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t ∧
    L.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t)=M.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t) ∧
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM ∧
    (r=1 → Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM)) := by
  have hQL := source_centeredResidual_positiveLow_reducing_block L P Q hL hP hQ
    hPP hQQ hQP hcommL G hPG hkerL F hF hspan t hcountL hρL hdL hsmallL hsepL hresL
  have hQM := source_centeredResidual_positiveLow_reducing_block M P Q hM hP hQ
    hPP hQQ hQP hcommM G hPG hkerM F hF hspan t hcountM hρM hdM hsmallM hsepM hresM
  have heq := source_sharedBlock_positiveLow_eq L M Q hL hM t hQL hQM hagree
  refine ⟨heq.1, heq.2, source_sharedBlock_positiveGap_eq L M Q hL hM t
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hQL hQM hagree, ?_⟩
  intro hr1
  exact (source_sharedBlock_rankOne_gap_and_projection L M Q hL hM t
    (hcountL.trans hr1) (hcountM.trans hr1) hQL hQM hagree).2


private theorem shared_hsInner_add_left (A B C : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A+B) C=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A C+Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner B C := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

private theorem shared_hsInner_add_right (A B C : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A (B+C)=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A B+Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A C := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_add, Matrix.trace_add]

/-- Self-adjoint source maps are determined by their real quadratic forms. -/
theorem source_selfAdjoint_eq_of_real_quadratic
    (L M : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M)
    (hform : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re=(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (M X)).re) : L=M := by
  let T := L-M
  have hT : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint T := by
    intro X Y
    change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L X-M X) Y=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L Y-M Y)
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, hL, hM]
  have hz (X : Operator D) : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (T X)).re=0 := by
    change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X-M X)).re=0
    rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, Complex.sub_re, hform, sub_self]
  apply LinearMap.ext
  intro X
  apply sub_eq_zero.mp
  change T X=0
  by_contra hne
  have hp := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hne
  have h := hz (X+T X)
  rw [map_add, shared_hsInner_add_left, shared_hsInner_add_right, shared_hsInner_add_right,
    ← hT X (T X)] at h
  simp only [Complex.add_re, hz] at h
  linarith

/-- Linear conjugation on all complex operator coordinates. -/
noncomputable def sourceUnitaryConjugation (U : Operator D) :
    Operator D →ₗ[ℂ] Operator D where
  toFun := Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
  map_add' X Y := by simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Transport of an actual source operator through the specified energy basis. -/
noncomputable def sourceUnitaryTransport (U : Operator D)
    (L : Operator D →ₗ[ℂ] Operator D) : Operator D →ₗ[ℂ] Operator D :=
  (sourceUnitaryConjugation U).comp (L.comp (sourceUnitaryConjugation Uᴴ))

theorem sourceUnitaryConjugation_adjoint
    (U : Operator D) (hU : Uᴴ*U=1) (X Y : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U X) Y=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ Y) := by
  conv_lhs => arg 2; rw [← Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse U Y hU]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_hsInner U X _ hU

theorem sourceUnitaryTransport_selfAdjoint
    (U : Operator D) (hU : Uᴴ*U=1)
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (sourceUnitaryTransport U L) := by
  intro X Y
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (L (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X))) Y=
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (L (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ Y)))
  rw [sourceUnitaryConjugation_adjoint U hU, hL]
  have h := sourceUnitaryConjugation_adjoint Uᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU)
    X (L (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ Y))
  simpa only [Matrix.conjTranspose_conjTranspose] using h

theorem sourceUnitaryTransport_form
    (U : Operator D) (hU : Uᴴ*U=1)
    (L : Operator D →ₗ[ℂ] Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sourceUnitaryTransport U L X)=
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X) (L (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)) := by
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (L (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))=_
  conv_lhs => arg 1; rw [← Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse U X hU]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_hsInner U _ _ hU

theorem fullParentOp_selfAdjoint
    {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (A : ι → Operator D)
    (hsymm : ∀ a b, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a b=Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern b a) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β kern A) := by
  intro X Y
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right]
  exact Finset.sum_congr rfl (fun p _ =>
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSelfAdjoint_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian _) _ hsymm _ X Y)

theorem fullParentOp_form
    {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β kern A X)).re=
      ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern) (gibbsDiag lam β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (A p)) X).re := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Complex.re_sum]
  exact Finset.sum_congr rfl (fun p _ =>
    (Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_eq_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian _) _ _ X).symm)

/-- A chosen-frame quadratic-form identity identifies the complete actual
parent operator. This is applied below to the original plain and damped sources. -/
theorem source_eq_chosenFrame_parentOp
    {ι : Type*} [Fintype ι]
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (U : Operator D) (hU : Uᴴ*U=1)
    (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ) (A : ι → Operator D)
    (hsymm : ∀ a b, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a b=Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern b a)
    (hform : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re=
      ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern) (gibbsDiag lam β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (A p)) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)).re) :
    L=sourceUnitaryTransport U (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β kern A) := by
  apply source_selfAdjoint_eq_of_real_quadratic L _
    hL (sourceUnitaryTransport_selfAdjoint U hU _ (fullParentOp_selfAdjoint lam β kern A hsymm))
  intro X
  rw [sourceUnitaryTransport_form U hU, fullParentOp_form, hform]

/-- The complete original plain parent in any diagonalizing frame and any
isometric complex proposal mixing. -/
theorem physicalCkgPlainParentOp_chosenFrame
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (U : Operator D) (lam : Fin D → ℝ)
    (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam) (β : ℝ)
    (A : ι → Operator D) (mix : κ → ι → ℂ) (hmix : ComplexClosureFrame mix) :
    physicalCkgPlainParentOp H hH β A=
      sourceUnitaryTransport U (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun _ => 1)
        (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (complexClosureMix mix A p))) := by
  apply source_eq_chosenFrame_parentOp _ (physicalCkgPlainParentOp_selfAdjoint H hH β A)
    U hU lam β (fun _ => 1) _
  · intro a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one]
    exact Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β _ _
  · intro X
    rw [← physicalCkgPlainEnergy_eq_parentOp,
      ← physicalCkgPlainEnergy_complexClosureMix H hH β mix hmix A]
    unfold physicalCkgPlainEnergy
    apply Finset.sum_congr rfl
    intro p _
    unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm
    rw [chosenSpectral_wplain H hH U lam hU hdiag β (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β)
      (complexClosureMix mix A p) X]
    congr 2
    funext a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one]

/-- The complete original damped parent retains its physical factor two
under the same chosen-frame and complex-proposal transformations. -/
theorem physicalCkgDampedParentOp_chosenFrame
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (U : Operator D) (lam : Fin D → ℝ)
    (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam) (β : ℝ)
    (A : ι → Operator D) (mix : κ → ι → ℂ) (hmix : ComplexClosureFrame mix) :
    physicalCkgDampedParentOp H hH β A=
      sourceUnitaryTransport U (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun w => 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β w)
        (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (complexClosureMix mix A p))) := by
  apply source_eq_chosenFrame_parentOp _ (physicalCkgDampedParentOp_selfAdjoint H hH β A)
    U hU lam β (fun w => 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β w) _
  · intro a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight]
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β, ← neg_sub (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b), Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  · intro X
    rw [← physicalCkgDampedEnergy_eq_parentOp,
      ← physicalCkgDampedEnergy_complexClosureMix H hH β mix hmix A]
    unfold physicalCkgDampedEnergy
    apply Finset.sum_congr rfl
    intro p _
    have hweight (rho : Operator D) (nu : (Fin D × Fin D) → ℝ)
        (B : (Fin D × Fin D) → Operator D) (Y : Operator D) :
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β rho nu B Y=
          Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => 2*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (nu a) (nu b)*
            Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (nu a-nu b))) rho B Y := by
      simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm,
        mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    rw [hweight, chosenSpectral_wplain H hH U lam hU hdiag β
      (fun a b => 2*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β a b*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (a-b)))
      (complexClosureMix mix A p) X]
    congr 2
    funext a b
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullWeight
    ring


/-- The actual population projection in the chosen energy coordinates. -/
def sourcePopulationProjection : Operator D →ₗ[ℂ] Operator D where
  toFun X := Matrix.diagonal (fun i => X i i)
  map_add' X Y := by ext i j; by_cases h : i=j <;> simp [h]
  map_smul' c X := by ext i j; simp [Matrix.diagonal_apply]

theorem sourcePopulationProjection_selfAdjoint :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (sourcePopulationProjection (D:=D)) := by
  intro X Y
  simp [sourcePopulationProjection, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, Matrix.diagonal_apply, apply_ite, ite_mul]

theorem sourcePopulationProjection_idempotent (X : Operator D) :
    sourcePopulationProjection (sourcePopulationProjection X)=sourcePopulationProjection X := by
  simp [sourcePopulationProjection]

/-- A self-adjoint parent reducing an orthogonal projection's range commutes
with the entire projection. -/
theorem source_selfAdjoint_commute_of_invariant
    (L Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hinv : ∀ X, Q (L (Q X))=L (Q X)) (X : Operator D) :
    L (Q X)=Q (L X) := by
  have hi (Y : Operator D) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (Q X)) Y=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q (L X)) Y := by
    calc
      _ = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q (L (Q X))) Y := by rw [hinv]
      _ = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (Q X)) (Q Y) := hQ _ _
      _ = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) (L (Q Y)) := hL _ _
      _ = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Q (L (Q Y))) := hQ _ _
      _ = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L (Q Y)) := by rw [hinv]
      _ = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L X) (Q Y) := (hL _ _).symm
      _ = _ := (hQ _ _).symm
  apply sub_eq_zero.mp
  by_contra hn
  have hp := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hn
  have hz : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (Q X)-Q (L X)) (L (Q X)-Q (L X))=0 := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, hi, sub_self]
  have he := congrArg Complex.re hz
  norm_num only [Complex.zero_re] at he
  linarith

/-- One-sparse physical transition families have the proved common population
action, with every complex coordinate and proposal retained. -/
theorem fullParentOp_monomial_population
    {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0=1) (A : ι → Operator D)
    (hA : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A p)) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β kern A (sourcePopulationProjection X)=
      Matrix.diagonal (fullPopulationMatrix lam β A *ᵥ (fun i => X i i)) := by
  have h := fullGramMatrix_monomial_diagonal_mulVec lam β kern hkern A hA
    (fun i => X i i)
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A *ᵥ
    Qatlib.Concepts.GibbsSource.SourceForms.fullVec (sourcePopulationProjection X)=_ at h
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_mulVec] at h
  ext i j
  exact congrFun h (i,j)

theorem fullParentOp_monomial_population_commute
    {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0=1) (A : ι → Operator D)
    (hA : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A p))
    (hsymm : ∀ a b, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a b=Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern b a)
    (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β kern A (sourcePopulationProjection X)=
      sourcePopulationProjection (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β kern A X) := by
  apply source_selfAdjoint_commute_of_invariant _ _ (fullParentOp_selfAdjoint lam β kern A hsymm)
    sourcePopulationProjection_selfAdjoint _ X
  intro Y
  rw [fullParentOp_monomial_population lam β kern hkern A hA]
  simp [sourcePopulationProjection]

/-- Population projection expressed in the original physical coordinates. -/
noncomputable def sourcePhysicalPopulationProjection (U : Operator D) :
    Operator D →ₗ[ℂ] Operator D :=
  sourceUnitaryTransport U sourcePopulationProjection

theorem sourcePhysicalPopulationProjection_selfAdjoint
    (U : Operator D) (hU : Uᴴ*U=1) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (sourcePhysicalPopulationProjection U) :=
  sourceUnitaryTransport_selfAdjoint U hU _ sourcePopulationProjection_selfAdjoint

theorem sourcePhysicalPopulationProjection_idempotent
    (U : Operator D) (hU : Uᴴ*U=1) (X : Operator D) :
    sourcePhysicalPopulationProjection U (sourcePhysicalPopulationProjection U X)=
      sourcePhysicalPopulationProjection U X := by
  change Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (sourcePopulationProjection
    (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
      (sourcePopulationProjection (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))))=_
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_leftInverse U _ hU, sourcePopulationProjection_idempotent]
  rfl

/-- The shared population block is derived for the original complete physical
plain and damped parents from a complex isometric one-sparse proposal frame. -/
theorem physicalCkg_chosenMonomial_population
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (U : Operator D) (lam : Fin D → ℝ)
    (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam) (β : ℝ)
    (A : ι → Operator D) (mix : κ → ι → ℂ) (hmix : ComplexClosureFrame mix)
    (hsparse : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (complexClosureMix mix A p))) :
    (∀ X, physicalCkgPlainParentOp H hH β A (sourcePhysicalPopulationProjection U X)=
      sourcePhysicalPopulationProjection U (physicalCkgPlainParentOp H hH β A X)) ∧
    (∀ X, physicalCkgDampedParentOp H hH β A (sourcePhysicalPopulationProjection U X)=
      sourcePhysicalPopulationProjection U (physicalCkgDampedParentOp H hH β A X)) ∧
    (∀ X, physicalCkgPlainParentOp H hH β A (sourcePhysicalPopulationProjection U X)=
      physicalCkgDampedParentOp H hH β A (sourcePhysicalPopulationProjection U X)) := by
  let B := fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (complexClosureMix mix A p)
  have hp := physicalCkgPlainParentOp_chosenFrame H hH U lam hU hdiag β A mix hmix
  have hd := physicalCkgDampedParentOp_chosenFrame H hH U lam hU hdiag β A mix hmix
  have hplain : ∀ a b, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β (fun _ => 1) a b=
      Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β (fun _ => 1) b a := by
    intro a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one]
    exact Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β _ _
  have hdamped : ∀ a b, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β (fun w => 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β w) a b=
      Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β (fun w => 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β w) b a := by
    intro a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight]
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β, ← neg_sub (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b), Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  have hzero : 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β 0=1 := by norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  constructor
  · intro X
    rw [hp]
    change Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun _ => 1) B
      (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
        (sourcePopulationProjection (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))))=
      Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (sourcePopulationProjection
        (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
          (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun _ => 1) B (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))))
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_leftInverse U _ hU, Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_leftInverse U _ hU,
      fullParentOp_monomial_population_commute lam β (fun _ => 1) rfl B hsparse hplain]
  constructor
  · intro X
    rw [hd]
    change Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun w => 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β w) B
      (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
        (sourcePopulationProjection (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))))=
      Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (sourcePopulationProjection
        (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
          (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun w => 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β w) B (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))))
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_leftInverse U _ hU, Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_leftInverse U _ hU,
      fullParentOp_monomial_population_commute lam β _ hzero B hsparse hdamped]
  · intro X
    rw [hp, hd]
    change Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun _ => 1) B
      (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
        (sourcePopulationProjection (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))))=
      Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun w => 2*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β w) B
        (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U
          (sourcePopulationProjection (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)))))
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_leftInverse U _ hU,
      fullParentOp_monomial_population lam β (fun _ => 1) rfl B hsparse,
      fullParentOp_monomial_population lam β _ hzero B hsparse]


/-- End-to-end common-cluster certificate for the complete original normalized
local Pauli sources. The population block is derived from the supplied exact
diagonalization and sparse complex proposal frame. Only the actual spectral
counts, exterior separations, and centered residual estimates remain inputs. -/
theorem physicalLocalPauliCkg_chosenMonomial_shared_positiveLow
    {n : ℕ} {κ : Type*} [Fintype κ] (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (U : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam)
    {β : ℝ} (hβ : 0<β)
    (mix : κ → (Fin n × Fin 3) → ℂ) (hmix : ComplexClosureFrame mix)
    (hsparse : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (complexClosureMix mix (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p)))
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs H hH β))=0)
    (hpopulation : ∀ X, sourcePhysicalPopulationProjection U (P X)=P X)
    {r : ℕ} (hr : 0<r)
    (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (t : ℝ) :
    let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let M := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hM := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    ∀ (_ : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).card=r)
      (_ : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t).card=r)
      {cL ρL dL cM ρM dM : ℝ},
    0≤ρL → 0<dL → ρL<dL → 0≤ρM → 0<dM → ρM<dM →
    (∀ i, i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      dL^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-cL)^2) →
    (∀ i, i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM i≠0 →
      dM^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM i-cM)^2) →
    (∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-(cL:ℂ) • F v) (L (F v)-(cL:ℂ) • F v)).re≤
      ρL^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) →
    (∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (M (F v)-(cM:ℂ) • F v) (M (F v)-(cM:ℂ) • F v)).re≤
      ρM^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) →
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t ∧
    L.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t)=M.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t) ∧
    physicalLocalPauliCkgPlainPositiveGap n H hH β=
      physicalLocalPauliCkgDampedPositiveGap n H hH β ∧
    (r=1 → Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM)) := by
  dsimp only
  intro hcountL hcountM cL ρL dL cM ρM dM hρL hdL hsmallL hρM hdM hsmallM
    hsepL hsepM hresL hresM
  have hb := physicalCkg_chosenMonomial_population H hH U lam hU hdiag β
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) mix hmix hsparse
  exact source_centeredResidual_shared_positiveLow
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    P (sourcePhysicalPopulationProjection U)
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    hP (sourcePhysicalPopulationProjection_selfAdjoint U hU)
    hPP (sourcePhysicalPopulationProjection_idempotent U hU)
    hpopulation hb.1 hb.2.1 hb.2.2
    (CFC.sqrt (hermGibbs H hH β)) hPG
    (fun Z hZ => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    (fun Z hZ => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    hr F hF hspan t hcountL hcountM hρL hdL hsmallL hρM hdM hsmallM
    hsepL hsepM hresL hresM

/-- The actual lifted compressions, and hence their entire ordered spectra,
agree inside a shared saturated positive cluster. -/
theorem source_sharedBlock_positiveLow_lifted_eq
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M) (t κ : ℝ)
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)
    (hQM : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)
    (hagree : ∀ X, L (Q X)=M (Q X)) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t) L κ=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t) M κ := by
  obtain ⟨hR, hLR⟩ := source_sharedBlock_positiveLow_eq L M Q hL hM t hQL hQM hagree
  apply LinearMap.ext
  intro X
  have hX := LinearMap.congr_fun hLR X
  change L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=
    M (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X) at hX
  simp only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_apply, hR]
  rw [hR] at hX
  rw [hX]

set_option maxHeartbeats 800000 in
theorem source_sharedBlock_positiveLow_ordered_eq
    (L M Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hM : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint M) (t κ : ℝ)
    (hQL : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t X)
    (hQM : ∀ X, Q (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t X)
    (hagree : ∀ X, L (Q X)=M (Q X))
    (k : Fin (Fintype.card (Fin D × Fin D))) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t) L κ)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint _ _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint L hL _) hL κ) k=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t) M κ)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint _ _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint M hM _) hM κ) k := by
  congr 1
  exact source_sharedBlock_positiveLow_lifted_eq L M Q hL hM t κ hQL hQM hagree

#print axioms sourceSpectralCut_commute_of_separated
#print axioms source_projection_range_in_reducing_block
#print axioms source_sharedBlock_spectralCut_eq
#print axioms source_sharedBlock_positiveGap_eq
#print axioms source_sharedBlock_rankOne_gap_and_projection
#print axioms source_centeredResidual_shared_positiveLow
#print axioms source_selfAdjoint_eq_of_real_quadratic
#print axioms physicalCkgPlainParentOp_chosenFrame
#print axioms physicalCkgDampedParentOp_chosenFrame
#print axioms physicalCkg_chosenMonomial_population
#print axioms physicalLocalPauliCkg_chosenMonomial_shared_positiveLow
#print axioms source_sharedBlock_positiveLow_ordered_eq

end QuantumAlgorithmResearch.GibbsParentHamiltonian

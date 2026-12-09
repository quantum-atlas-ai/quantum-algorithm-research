import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllCertifiedNodeSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeUpperComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-! Translating every time of a finite DLL rule gives a unitarily equivalent
parent. The eigenspace multiplicities and the empty-spectrum convention are retained. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

/-- Diagonal real quadratic values determine an HS-self-adjoint complex-linear parent. -/
theorem sourceSelfAdjoint_ext_realEnergy (L N : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hN : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint N)
    (h : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (N X)).re) : L = N := by
  let C := L-N
  have hc : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint C := by
    intro X Y
    simp only [C, LinearMap.sub_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, hL X Y, hN X Y]
  have hzero (X) : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (C X)).re = 0 := by
    simp only [C, LinearMap.sub_apply, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, Complex.sub_re, h, sub_self]
  have hz : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues C hc = 0 := by
    funext i
    have e := hzero (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator C hc i)
    rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re] at e
    exact (mul_eq_zero.mp e).resolve_right (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero C hc i)).ne'
  exact sub_eq_zero.mp ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_eq_zero_iff C).mp
    ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian C hc).eigenvalues_eq_zero_iff.mp hz))

private def vectorEquiv (D : ℕ) : Operator D ≃ₗ[ℂ] ((Fin D × Fin D) → ℂ) where
  toFun := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector
  invFun := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector
  left_inv := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector_vector
  right_inv := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector_unvector
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem source_charpoly (L : Operator D →ₗ[ℂ] Operator D) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L).charpoly = L.charpoly := by
  have h : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L).toLin' = (vectorEquiv D).conj L := by
    apply LinearMap.ext
    intro x
    change Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L *ᵥ x = Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector x))
    simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector_unvector] using Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_mulVec L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector x)
  rw [← Matrix.charpoly_toLin', h, LinearEquiv.charpoly_conj]

/-- Genuine physical time evolution assembled as a complex linear equivalence. -/
noncomputable def sourceClockTimeEquiv (H : Operator D) (hH : H.IsHermitian) (s : ℝ) :
    Operator D ≃ₗ[ℂ] Operator D where
  toFun := physicalRealTimeEvolution H hH s
  invFun := physicalRealTimeEvolution H hH (-s)
  left_inv := fun X => by simpa only [neg_neg] using
    physicalRealTimeEvolution_neg_inverse_source H hH (-s) X
  right_inv := physicalRealTimeEvolution_neg_inverse_source H hH s
  map_add' := by
    intro X Y
    apply hermEnergyCoordinates_injective H hH
    simp only [hermEnergyCoordinates_add, hermEnergyCoordinates_physicalRealTimeEvolution]
    ext i j
    simp [bohrEvolution, mul_add]
  map_smul' := physicalRealTimeEvolution_smul_nodes H hH s

variable {P ι : Type*} [Fintype P] [Fintype ι]

/-- A global shift of any finite clock is equivalent to evolving its input in
the opposite direction. No restriction on the signed weights or temperature. -/
theorem physicalDllNodeEnergy_translate [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (q times : ι → ℝ) (s : ℝ) (X : Operator D) :
    physicalDllNodeEnergy H hH β A q (fun i => times i+s) X =
      physicalDllNodeEnergy H hH β A q times (physicalRealTimeEvolution H hH (-s) X) := by
  simp only [physicalDllNodeEnergy, physicalDllTimePlainEnergy_eq_evolved,
    physicalRealTimeEvolution_add_nodes, neg_add]

/-- Equality of actual parent maps, including off-diagonal action. -/
theorem physicalDllNodeParentOp_translate [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (q times : ι → ℝ) (s : ℝ) :
    physicalDllNodeParentOp H hH β A q (fun i => times i+s) =
      (sourceClockTimeEquiv H hH s).conj (physicalDllNodeParentOp H hH β A q times) := by
  let e := sourceClockTimeEquiv H hH s
  let L := physicalDllNodeParentOp H hH β A q times
  have hL := physicalDllNodeParentOp_selfAdjoint H hH β A q times
  have he (X Y) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e X) (e Y) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := hsInner_physicalRealTimeEvolution H hH s X Y
  have hid (X Y) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e X) Y = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (e.symm Y) := by
    conv_lhs => rw [← e.apply_symm_apply Y, he]
  have hid' (X Y) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (e Y) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e.symm X) Y := by
    conv_lhs => rw [← e.apply_symm_apply X, he]
  apply sourceSelfAdjoint_ext_realEnergy _ _ (physicalDllNodeParentOp_selfAdjoint H hH β A q (fun i => times i+s))
  · intro X Y
    change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e (L (e.symm X))) Y = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (e (L (e.symm Y)))
    rw [hid, hid']
    exact hL _ _
  · intro X
    change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllNodeParentOp H hH β A q (fun i => times i+s) X)).re =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (e (L (e.symm X)))).re
    rw [hid', ← physicalDllNodeEnergy_eq_parentOp, physicalDllNodeEnergy_translate]
    exact physicalDllNodeEnergy_eq_parentOp H hH β A q times _

/-- Simultaneous translation preserves the full Hermitian eigenvalue list,
including multiplicities, not merely a variational lower bound. -/
theorem physicalDllNodeEigenvalues_translate [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (q times : ι → ℝ) (s : ℝ) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues _ (physicalDllNodeParentOp_selfAdjoint H hH β A q (fun i => times i+s)) =
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues _ (physicalDllNodeParentOp_selfAdjoint H hH β A q times) := by
  apply (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr
  rw [source_charpoly, source_charpoly, physicalDllNodeParentOp_translate,
    LinearEquiv.charpoly_conj]

theorem physicalLocalPauliDllNodePositiveGap_translate (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (q times : ι → ℝ) (s : ℝ) :
    physicalLocalPauliDllNodePositiveGap n H hH β q (fun i => times i+s) =
      physicalLocalPauliDllNodePositiveGap n H hH β q times := by
  have hsp : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum _ (physicalDllNodeParentOp_selfAdjoint H hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) q (fun i => times i+s)) =
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum _ (physicalDllNodeParentOp_selfAdjoint H hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) q times) := by
    unfold Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum
    rw [physicalDllNodeEigenvalues_translate]
  unfold physicalLocalPauliDllNodePositiveGap Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap
  simp only [hsp]

/-- No choice of single real time can alter the positive spectral gap, for
any fixed real atom weight and any temperature, even with a larger kernel. -/
theorem physicalLocalPauliDllNodePositiveGap_singleTime (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β c t : ℝ) :
    physicalLocalPauliDllNodePositiveGap n H hH β (fun _ : Unit => c) (fun _ => t) =
      physicalLocalPauliDllNodePositiveGap n H hH β (fun _ : Unit => c) (fun _ => 0) := by
  simpa only [zero_add] using physicalLocalPauliDllNodePositiveGap_translate n H hH β
    (fun _ : Unit => c) (fun _ => 0) t

#print axioms physicalDllNodeEigenvalues_translate
#print axioms physicalLocalPauliDllNodePositiveGap_singleTime

end QuantumAlgorithmResearch.GibbsParentHamiltonian
